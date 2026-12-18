import OMAStatements.S_mo_179065

open OMA.S_mo_179065

/-! ### Section 1: Part 1 — Universal Properties of the Hereditary Operator `H(C)` -/

private theorem inTC_trans {S : MemStruct} {x y z : S.U}
    (h1 : InTC S x y) (h2 : InTC S y z) : InTC S x z := by
  induction h1 with
  | base hxy => exact InTC.step hxy h2
  | step hxz _ ih => exact InTC.step hxz (ih h2)

private theorem inTCRefl_trans {S : MemStruct} {x y z : S.U}
    (h1 : InTCRefl S x y) (h2 : InTCRefl S y z) : InTCRefl S x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (inTC_trans h1 h2)

private theorem part1_hereditary (S : MemStruct) (C : S.U → Prop) :
    (∀ x, Hereditary S C x → C x) ∧
    IsTransitive S (Hereditary S C) ∧
    (∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, T x → C x) ↔ (∀ x, T x → Hereditary S C x))) ∧
    (∀ x, Hereditary S (Hereditary S C) x ↔ Hereditary S C x) ∧
    (∀ C2 : S.U → Prop, (∀ x, C x → C2 x) →
      ∀ x, Hereditary S C x → Hereditary S C2 x) ∧
    (∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, Hereditary S C x ↔ T x) ↔
        (∀ x, T x → C x) ∧
        (∀ R : S.U → Prop, IsTransitive S R → (∀ x, R x → C x) → ∀ x, R x → T x))) := by
  have hSub : ∀ x, Hereditary S C x → C x := fun x hx => hx x (Or.inl rfl)
  have hTrans : IsTransitive S (Hereditary S C) := by
    intro x y hy hxy z hzx
    exact hy z (inTCRefl_trans hzx (Or.inr (InTC.base hxy)))
  have hGalois : ∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, T x → C x) ↔ (∀ x, T x → Hereditary S C x)) := by
    intro T hT
    constructor
    · intro hTC y hy x hxy
      have hTx : T x := by
        rcases hxy with rfl | htc
        · exact hy
        · induction htc with
          | base hmem => exact hT _ _ hy hmem
          | step hmem _ ih => exact hT _ _ (ih hy) hmem
      exact hTC x hTx
    · intro hTH x hx
      exact hSub x (hTH x hx)
  have hIdem : ∀ x, Hereditary S (Hereditary S C) x ↔ Hereditary S C x := by
    intro x
    constructor
    · intro hx; exact hx x (Or.inl rfl)
    · intro hx y hyx z hzy
      exact hx z (inTCRefl_trans hzy hyx)
  have hMono : ∀ C2 : S.U → Prop, (∀ x, C x → C2 x) →
      ∀ x, Hereditary S C x → Hereditary S C2 x := by
    intro C2 h12 x hx y hyx
    exact h12 y (hx y hyx)
  refine ⟨hSub, hTrans, hGalois, hIdem, hMono, ?_⟩
  intro T hT
  constructor
  · intro hIff
    refine ⟨fun x hx => hSub x ((hIff x).mpr hx), fun R hR hRC x hx => ?_⟩
    exact (hIff x).mp (((hGalois R hR).mp hRC) x hx)
  · rintro ⟨hTC, hMax⟩ x
    constructor
    · intro hx
      exact hMax (Hereditary S C) hTrans hSub x hx
    · intro hx
      exact ((hGalois T hT).mp hTC) x hx

/-! ### Section 2: Part 2 — `Def1`, `LStage`, `LOmega`, Minimality, and Automorphisms -/

private theorem def1_self_of_trans (S : MemStruct) (M : S.U → Prop)
    (hM : IsTransitive S M) (x : S.U) (hx : M x) : Def1 S M x := by
  refine ⟨fun z hz => hM z x hx hz, 1, fun _ => x,
    .mem ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩, fun _ => hx, ?_⟩
  intro z _
  rfl

private theorem def1_trans (S : MemStruct) (M : S.U → Prop) (hM : IsTransitive S M) :
    IsTransitive S (Def1 S M) := by
  intro x y hy hxy
  exact def1_self_of_trans S M hM x (hy.1 x hxy)

private theorem lStage_trans (S : MemStruct) : ∀ n : Nat, IsTransitive S (LStage S n)
  | 0 => fun _ _ hy _ => False.elim hy
  | n + 1 => def1_trans S (LStage S n) (lStage_trans S n)

private theorem lStage_mono (S : MemStruct) (m n : Nat) (hmn : m ≤ n) :
    ∀ x, LStage S m x → LStage S n x := by
  induction hmn with
  | refl => intro _ hx; exact hx
  | step _ ih =>
    intro x hx
    exact def1_self_of_trans S (LStage S _) (lStage_trans S _) x (ih x hx)

private theorem lOmega_trans (S : MemStruct) : IsTransitive S (LOmega S) := by
  rintro x y ⟨n, hy⟩ hxy
  exact ⟨n, lStage_trans S n x y hy hxy⟩

private theorem satisfies_aut (S : MemStruct) (σ : MemAut S) :
    ∀ {n : Nat} (φ : FOFormula n) (env : Fin n → S.U),
      Satisfies S (fun _ => True) (fun i => σ.toFun (env i)) φ ↔
      Satisfies S (fun _ => True) env φ
  | _, .eq i j, env => by
    dsimp only [Satisfies]
    constructor
    · intro h
      have h' := congrArg σ.invFun h
      rw [σ.left_inv, σ.left_inv] at h'
      exact h'
    · intro h; rw [h]
  | _, .mem i j, env => σ.map_mem (env i) (env j)
  | _, .bot, _ => Iff.rfl
  | _, .imp φ ψ, env => by
    dsimp only [Satisfies]
    have h1 := satisfies_aut S σ φ env
    have h2 := satisfies_aut S σ ψ env
    exact ⟨fun h hp => h2.mp (h (h1.mpr hp)), fun h hp => h2.mpr (h (h1.mp hp))⟩
  | _, .all φ, env => by
    dsimp only [Satisfies]
    constructor
    · intro h a _
      have hcons : (fun i => σ.toFun (envCons a env i)) = envCons (σ.toFun a) (fun i => σ.toFun (env i)) := by
        funext i
        rcases i with ⟨k, hk⟩
        cases k <;> rfl
      have hs := h (σ.toFun a) trivial
      rw [← hcons] at hs
      exact (satisfies_aut S σ φ (envCons a env)).mp hs
    · intro h a _
      have hcons : (fun i => σ.toFun (envCons (σ.invFun a) env i)) = envCons a (fun i => σ.toFun (env i)) := by
        funext i
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => exact σ.right_inv a
        | succ _ => rfl
      have hs := (satisfies_aut S σ φ (envCons (σ.invFun a) env)).mpr (h (σ.invFun a) trivial)
      rw [hcons] at hs
      exact hs

private theorem def1_aut_fix (S : MemStruct) (σ : MemAut S) (M : S.U → Prop)
    (hfix : ∀ y, M y → σ.toFun y = y) (x : S.U) (hx : Def1 S M x) : σ.toFun x = x := by
  apply S.ext
  intro z
  constructor
  · intro hz
    have hz' : S.mem (σ.toFun (σ.invFun z)) (σ.toFun x) := by rw [σ.right_inv]; exact hz
    have hmem : S.mem (σ.invFun z) x := (σ.map_mem (σ.invFun z) x).mp hz'
    have hMz : M (σ.invFun z) := hx.1 (σ.invFun z) hmem
    have hEq : σ.invFun z = z := by rw [← hfix (σ.invFun z) hMz, σ.right_inv z]
    rw [← hEq]
    exact hmem
  · intro hz
    have hMz : M z := hx.1 z hz
    rw [← hfix z hMz]
    exact (σ.map_mem z x).mpr hz

private theorem lStage_aut_fix (S : MemStruct) (σ : MemAut S) :
    ∀ (n : Nat) (x : S.U), LStage S n x → σ.toFun x = x
  | 0, _, hx => False.elim hx
  | n + 1, x, hx => def1_aut_fix S σ (LStage S n) (lStage_aut_fix S σ n) x hx

private theorem part2_def1_L (S : MemStruct) :
    (∀ M : S.U → Prop, IsTransitive S M →
      (∀ x, M x → Def1 S M x) ∧ IsTransitive S (Def1 S M)) ∧
    (∀ n : Nat, IsTransitive S (LStage S n)) ∧
    (∀ m n : Nat, m ≤ n → ∀ x, LStage S m x → LStage S n x) ∧
    IsTransitive S (LOmega S) ∧
    (∀ x, Hereditary S (LOmega S) x ↔ LOmega S x) ∧
    (∀ T : S.U → Prop,
      (∀ M : S.U → Prop, (∀ y, M y → T y) → ∀ x, Def1 S M x → T x) →
      ∀ x, LOmega S x → T x) ∧
    (∀ (σ : MemAut S),
      (∀ x, LOmega S x → σ.toFun x = x) ∧
      (∀ x, GlobalOD S x → σ.toFun x = x)) := by
  have hLOTrans := lOmega_trans S
  have hHer : ∀ x, Hereditary S (LOmega S) x ↔ LOmega S x := by
    have hG := (part1_hereditary S (LOmega S)).2.2.1 (LOmega S) hLOTrans
    intro x
    exact ⟨fun hx => hx x (Or.inl rfl), fun hx => (hG.mp (fun _ h => h)) x hx⟩
  have hMin : ∀ T : S.U → Prop,
      (∀ M : S.U → Prop, (∀ y, M y → T y) → ∀ x, Def1 S M x → T x) →
      ∀ x, LOmega S x → T x := by
    intro T hT x ⟨n, hnx⟩
    have hstep : ∀ k : Nat, ∀ y, LStage S k y → T y := by
      intro k
      induction k with
      | zero => intro _ hy; exact False.elim hy
      | succ k ih => intro y hy; exact hT (LStage S k) ih y hy
    exact hstep n x hnx
  refine ⟨fun M hM => ⟨def1_self_of_trans S M hM, def1_trans S M hM⟩,
    lStage_trans S, lStage_mono S, hLOTrans, hHer, hMin, ?_⟩
  intro σ
  refine ⟨fun x ⟨n, hnx⟩ => lStage_aut_fix S σ n x hnx, ?_⟩
  rintro x ⟨φ, hsat, huniq⟩
  have hsat' : Satisfies S (fun _ => True) (fun _ => σ.toFun x) φ :=
    (satisfies_aut S σ φ (fun _ => x)).mpr hsat
  exact huniq (σ.toFun x) hsat'

/-! ### Section 3: Formula Builders and Finite-Domain Definability -/

private def foNot {n : Nat} (φ : FOFormula n) : FOFormula n :=
  .imp φ .bot

private def foOr {n : Nat} (φ ψ : FOFormula n) : FOFormula n :=
  .imp (foNot φ) ψ

private def foAnd {n : Nat} (φ ψ : FOFormula n) : FOFormula n :=
  foNot (.imp φ (foNot ψ))

private def foEx {n : Nat} (φ : FOFormula (n + 1)) : FOFormula n :=
  foNot (.all (foNot φ))

private def foIff {n : Nat} (φ ψ : FOFormula n) : FOFormula n :=
  foAnd (.imp φ ψ) (.imp ψ φ)

private def finListFun {α : Type} : (l : List α) → Fin l.length → α
  | [], i => Fin.elim0 i
  | a :: _, ⟨0, _⟩ => a
  | _ :: l, ⟨k + 1, hk⟩ => finListFun l ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem finListFun_mem {α : Type} :
    ∀ (l : List α) (i : Fin l.length), finListFun l i ∈ l
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => List.mem_cons_self ..
  | a :: l, ⟨k + 1, hk⟩ => List.mem_cons_of_mem a (finListFun_mem l ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private def weakenLastFO : ∀ {m : Nat}, FOFormula m → FOFormula (m + 1)
  | _, .eq i j => .eq i.castSucc j.castSucc
  | _, .mem i j => .mem i.castSucc j.castSucc
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (weakenLastFO φ) (weakenLastFO ψ)
  | _, .all φ => .all (weakenLastFO φ)

private theorem satisfies_weakenLastFO (S : MemStruct) (M : S.U → Prop) :
    ∀ {m : Nat} (φ : FOFormula m) (env : Fin (m + 1) → S.U),
      Satisfies S M env (weakenLastFO φ) ↔ Satisfies S M (fun i => env i.castSucc) φ
  | _, .eq _ _, _ => Iff.rfl
  | _, .mem _ _, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .imp φ ψ, env => by
    dsimp only [weakenLastFO, Satisfies]
    have h1 := satisfies_weakenLastFO S M φ env
    have h2 := satisfies_weakenLastFO S M ψ env
    exact ⟨fun h hp => h2.mp (h (h1.mpr hp)), fun h hp => h2.mpr (h (h1.mp hp))⟩
  | _, .all φ, env => by
    dsimp only [weakenLastFO, Satisfies]
    constructor
    · intro h a ha
      have hs := (satisfies_weakenLastFO S M φ (envCons a env)).mp (h a ha)
      have hEq : (fun i => envCons a env i.castSucc) = envCons a (fun i => env i.castSucc) := by
        funext i
        rcases i with ⟨k, hk⟩
        cases k <;> rfl
      rw [hEq] at hs
      exact hs
    · intro h a ha
      have hEq : (fun i => envCons a env i.castSucc) = envCons a (fun i => env i.castSucc) := by
        funext i
        rcases i with ⟨k, hk⟩
        cases k <;> rfl
      apply (satisfies_weakenLastFO S M φ (envCons a env)).mpr
      rw [hEq]
      exact h a ha

private theorem satisfies_weakenLastFO_one (S : MemStruct) (M : S.U → Prop)
    (φ : FOFormula 1) (z y : S.U) :
    Satisfies S M (envCons z (fun _ => y)) (weakenLastFO φ) ↔
    Satisfies S M (fun _ => z) φ := by
  have hEq : (fun i : Fin 1 => envCons z (fun _ => y) i.castSucc) = (fun _ => z) := by
    funext i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ _ => exact absurd hk (by omega)
  rw [satisfies_weakenLastFO, hEq]

private def orEqForm : (k : Nat) → FOFormula (k + 1)
  | 0 => .bot
  | k + 1 =>
    foOr (.eq ⟨0, Nat.zero_lt_succ (k + 1)⟩ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      (weakenLastFO (orEqForm k))

private theorem satisfies_orEqForm (S : MemStruct) (hDec : DecidableEq S.U) (M : S.U → Prop) :
    ∀ (k : Nat) (z : S.U) (p : Fin k → S.U),
      Satisfies S M (envCons z p) (orEqForm k) ↔ ∃ i : Fin k, z = p i
  | 0, _, _ => by
    dsimp only [orEqForm, Satisfies]
    exact ⟨False.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | k + 1, z, p => by
    dsimp only [orEqForm, foOr, foNot, Satisfies]
    have ih := satisfies_orEqForm S hDec M k z (fun i => p i.castSucc)
    have hEqEnv : (fun i : Fin (k + 1) => envCons z p i.castSucc) =
        envCons z (fun i : Fin k => p i.castSucc) := by
      funext i
      rcases i with ⟨r, hr⟩
      cases r <;> rfl
    have hw := satisfies_weakenLastFO S M (orEqForm k) (envCons z p)
    rw [hEqEnv] at hw
    constructor
    · intro h
      cases hDec z (p ⟨k, Nat.lt_succ_self k⟩) with
      | isTrue hEq => exact ⟨⟨k, Nat.lt_succ_self k⟩, hEq⟩
      | isFalse hNe =>
        rcases ih.mp (hw.mp (h hNe)) with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩
    · rintro ⟨i, hi⟩ hNe
      rcases i with ⟨r, hr⟩
      by_cases hrk : r = k
      · subst hrk
        exact False.elim (hNe hi)
      · have hlt : r < k := by omega
        exact hw.mpr (ih.mpr ⟨⟨r, hlt⟩, hi⟩)

private theorem def1_of_finite_list (S : MemStruct) (hDec : DecidableEq S.U)
    (M : S.U → Prop) (x : S.U) (l : List S.U)
    (hlM : ∀ a ∈ l, M a) (hlx : ∀ z, S.mem z x ↔ z ∈ l) : Def1 S M x := by
  refine ⟨fun z hz => hlM z ((hlx z).mp hz), l.length, finListFun l, orEqForm l.length,
    fun i => hlM (finListFun l i) (finListFun_mem l i), ?_⟩
  intro z _
  rw [hlx z, satisfies_orEqForm S hDec M l.length z (finListFun l)]
  have hMemIff : ∀ (xs : List S.U), z ∈ xs ↔ ∃ i : Fin xs.length, z = finListFun xs i := by
    intro xs
    induction xs with
    | nil =>
      exact ⟨(fun h => nomatch h), fun ⟨i, _⟩ => Fin.elim0 i⟩
    | cons a rest ih =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        | tail _ ht =>
          rcases ih.mp ht with ⟨⟨k, hk⟩, hEq⟩
          exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, hEq⟩
      · rintro ⟨⟨k, hk⟩, hEq⟩
        cases k with
        | zero => rw [hEq]; exact List.mem_cons_self ..
        | succ k' =>
          exact List.mem_cons_of_mem a (ih.mpr ⟨⟨k', Nat.lt_of_succ_lt_succ hk⟩, hEq⟩)
  exact hMemIff l

/-! ### Section 4: Part 3 — Concrete Hereditarily Finite Universe `hfModel` (`V_ω`) -/

private theorem pow2_gt : ∀ m : Nat, m < 2 ^ m
  | 0 => Nat.zero_lt_one
  | m + 1 => by
    have ih := pow2_gt m
    rw [Nat.pow_succ]
    omega

private theorem ackMem_lt {a b : Nat} (h : ackMem a b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hle : b ≤ a := by omega
    have hb : b < 2 ^ a := Nat.lt_of_le_of_lt hle (pow2_gt a)
    unfold ackMem at h
    rw [Nat.div_eq_of_lt hb] at h
    simp at h

private theorem hf_acc : ∀ x : Nat, Acc ackMem x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    exact Acc.intro x (fun y hy => ih y (ackMem_lt hy))

private def ackMembersAux (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => if (n / 2 ^ k) % 2 = 1 then k :: ackMembersAux n k else ackMembersAux n k

private theorem mem_ackMembersAux (n : Nat) :
    ∀ (m a : Nat), a ∈ ackMembersAux n m ↔ a < m ∧ ackMem a n
  | 0, a => by
    dsimp only [ackMembersAux]
    exact ⟨(fun h => nomatch h), fun ⟨h, _⟩ => absurd h (Nat.not_lt_zero a)⟩
  | k + 1, a => by
    dsimp only [ackMembersAux]
    by_cases hbit : (n / 2 ^ k) % 2 = 1
    · rw [if_pos hbit]
      constructor
      · intro h
        cases h with
        | head => exact ⟨Nat.lt_succ_self k, hbit⟩
        | tail _ ht =>
          rcases (mem_ackMembersAux n k a).mp ht with ⟨hlt, hmem⟩
          exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self k), hmem⟩
      · rintro ⟨hlt, hmem⟩
        by_cases hak : a = k
        · subst hak; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem k ((mem_ackMembersAux n k a).mpr ⟨by omega, hmem⟩)
    · rw [if_neg hbit]
      constructor
      · intro h
        rcases (mem_ackMembersAux n k a).mp h with ⟨hlt, hmem⟩
        exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self k), hmem⟩
      · rintro ⟨hlt, hmem⟩
        have hne : a ≠ k := by intro hEq; subst hEq; exact hbit hmem
        exact (mem_ackMembersAux n k a).mpr ⟨by omega, hmem⟩

private theorem mem_ackMembers (n a : Nat) : a ∈ ackMembersAux n n ↔ ackMem a n := by
  rw [mem_ackMembersAux]
  exact ⟨fun h => h.2, fun h => ⟨ackMem_lt h, h⟩⟩

private theorem hf_in_lStage : ∀ n : Nat, LStage hfModel (n + 1) n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply def1_of_finite_list hfModel (inferInstance : DecidableEq Nat) (LStage hfModel n) n (ackMembersAux n n)
    · intro (a : Nat) ha
      have hmem : ackMem a n := (mem_ackMembers n a).mp ha
      have hlt : a < n := ackMem_lt hmem
      exact lStage_mono hfModel (a + 1) n hlt a (ih a hlt)
    · intro z
      exact (mem_ackMembers n z).symm

private theorem part3_hf :
    (∀ x : hfModel.U, Acc hfModel.mem x) ∧
    (¬ LStage hfModel 0 (0 : Nat) ∧ LStage hfModel 1 (0 : Nat)) ∧
    (¬ LStage hfModel 1 (1 : Nat) ∧ LStage hfModel 2 (1 : Nat)) ∧
    (¬ LStage hfModel 2 (2 : Nat) ∧ LStage hfModel 3 (2 : Nat)) ∧
    (∀ x : hfModel.U, LOmega hfModel x) := by
  have h10 : LStage hfModel 1 (0 : Nat) := hf_in_lStage 0
  have h21 : LStage hfModel 2 (1 : Nat) := hf_in_lStage 1
  have h32 : LStage hfModel 3 (2 : Nat) := hf_in_lStage 2
  have hn11 : ¬ LStage hfModel 1 (1 : Nat) := fun h =>
    h.1 (0 : Nat) (by unfold hfModel ackMem; decide)
  have hn22 : ¬ LStage hfModel 2 (2 : Nat) := fun h =>
    hn11 (h.1 (1 : Nat) (by unfold hfModel ackMem; decide))
  exact ⟨hf_acc, ⟨fun h => h, h10⟩, ⟨hn11, h21⟩, ⟨hn22, h32⟩, fun (x : Nat) => ⟨x + 1, hf_in_lStage x⟩⟩

/-! ### Section 5: Part 4 — Concrete Universe `omegaModel = V_ω ∪ {ω, {ω}}` -/

private theorem omega_acc : ∀ x : omegaModel.U, Acc omegaModel.mem x := by
  have hInl : ∀ a : Nat, Acc omegaModel.mem (Sum.inl a) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      refine Acc.intro (Sum.inl a) (fun y hy => ?_)
      cases y with
      | inl b => exact ih b (ackMem_lt hy)
      | inr f => cases f <;> exact False.elim hy
  have hOmega : Acc omegaModel.mem (Sum.inr false) := by
    refine Acc.intro (Sum.inr false) (fun y hy => ?_)
    cases y with
    | inl b => exact hInl b
    | inr f => cases f <;> exact False.elim hy
  intro x
  cases x with
  | inl a => exact hInl a
  | inr b =>
    cases b with
    | false => exact hOmega
    | true =>
      refine Acc.intro (Sum.inr true) (fun y hy => ?_)
      cases y with
      | inl _ => exact False.elim hy
      | inr f =>
        cases f with
        | false => exact hOmega
        | true => exact False.elim hy

private theorem vnOrd_ge : ∀ k : Nat, k ≤ vnOrd k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := vnOrd_ge k
    have hpow : 0 < 2 ^ (vnOrd k) := Nat.two_pow_pos (vnOrd k)
    dsimp only [vnOrd]
    omega

private theorem ackMem_vnOrd_succ (k : Nat) : ackMem (vnOrd k) (vnOrd (k + 1)) := by
  change ((vnOrd k + 2 ^ vnOrd k) / 2 ^ vnOrd k) % 2 = 1
  have hlt : vnOrd k < 2 ^ vnOrd k := pow2_gt (vnOrd k)
  have hpos : 0 < 2 ^ vnOrd k := Nat.two_pow_pos (vnOrd k)
  rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]

private theorem ackMem_bound_lt : ∀ (B c : Nat), (∀ a, ackMem a c → a < B) → c < 2 ^ B
  | 0, c, h => by
    by_cases hc : c = 0
    · subst hc; decide
    · exfalso
      have hpos : 0 < c := Nat.pos_of_ne_zero hc
      have hex : ∀ m : Nat, 0 < m → ∃ a : Nat, ackMem a m := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro hm
          by_cases hmod : m % 2 = 1
          · exact ⟨0, by unfold ackMem; simp [hmod]⟩
          · have hm2 : 0 < m / 2 := by omega
            have hlt : m / 2 < m := by omega
            rcases ihm (m / 2) hlt hm2 with ⟨a, ha⟩
            refine ⟨a + 1, ?_⟩
            unfold ackMem at ha ⊢
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
            exact ha
      rcases hex c hpos with ⟨a, ha⟩
      exact absurd (h a ha) (Nat.not_lt_zero a)
  | B + 1, c, h => by
    have hdiv : c / 2 < 2 ^ B := ackMem_bound_lt B (c / 2) (fun a ha => by
      have ha' : ackMem (a + 1) c := by
        unfold ackMem at ha ⊢
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        exact ha
      have hlt := h (a + 1) ha'
      omega)
    rw [Nat.pow_succ]
    omega

private theorem omega_lStage_bounded :
    ∀ n : Nat, ∃ B : Nat, ∀ x : omegaModel.U, LStage omegaModel n x → ∃ a < B, x = Sum.inl a
  | 0 => ⟨0, fun _ hx => False.elim hx⟩
  | n + 1 => by
    rcases omega_lStage_bounded n with ⟨B, hB⟩
    refine ⟨2 ^ B, fun x hx => ?_⟩
    cases x with
    | inl c =>
      have hc : c < 2 ^ B := ackMem_bound_lt B c (fun a ha => by
        rcases hB (Sum.inl a) (hx.1 (Sum.inl a) ha) with ⟨a', ha'B, hEq⟩
        cases hEq
        exact ha'B)
      exact ⟨c, hc, rfl⟩
    | inr flag =>
      cases flag with
      | false =>
        exfalso
        rcases hB (Sum.inl (vnOrd B)) (hx.1 (Sum.inl (vnOrd B)) ⟨B, rfl⟩) with ⟨a', ha'B, hEq⟩
        cases hEq
        have hge := vnOrd_ge B
        omega
      | true =>
        exfalso
        rcases hB (Sum.inr false) (hx.1 (Sum.inr false) trivial) with ⟨_, _, hEq⟩
        cases hEq

private theorem omega_inl_in_lStage : ∀ a : Nat, LStage omegaModel (a + 1) (Sum.inl a) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    apply def1_of_finite_list omegaModel (inferInstance : DecidableEq (Nat ⊕ Bool))
      (LStage omegaModel a) (Sum.inl a) ((ackMembersAux a a).map Sum.inl)
    · intro y hy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hmem : ackMem b a := (mem_ackMembers a b).mp hb
      have hlt : b < a := ackMem_lt hmem
      exact lStage_mono omegaModel (b + 1) a hlt (Sum.inl b) (ih b hlt)
    · intro z
      cases z with
      | inl b =>
        constructor
        · intro hmem
          exact List.mem_map.mpr ⟨b, (mem_ackMembers a b).mpr hmem, rfl⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨c, hc, hEq⟩
          cases hEq
          exact (mem_ackMembers a b).mp hc
      | inr f =>
        constructor
        · intro h; cases f <;> exact False.elim h
        · intro h
          rcases List.mem_map.mp h with ⟨_, _, hEq⟩
          cases hEq

private theorem omega_lOmega_iff (x : omegaModel.U) :
    LOmega omegaModel x ↔ ∃ n : Nat, x = Sum.inl n := by
  constructor
  · rintro ⟨k, hk⟩
    rcases omega_lStage_bounded k with ⟨_, hB⟩
    rcases hB x hk with ⟨a, _, hEq⟩
    exact ⟨a, hEq⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, omega_inl_in_lStage n⟩

private def phiOmega : FOFormula 1 :=
  foAnd
    (foEx (.mem ⟨0, by decide⟩ ⟨1, by decide⟩))
    (.all (.imp (.mem ⟨0, by decide⟩ ⟨1, by decide⟩)
      (foEx (foAnd (.mem ⟨0, by decide⟩ ⟨2, by decide⟩) (.mem ⟨1, by decide⟩ ⟨0, by decide⟩)))))

private theorem satisfies_phiOmega_iff (x : omegaModel.U) :
    Satisfies omegaModel (fun _ => True) (fun _ => x) phiOmega ↔ x = Sum.inr false := by
  constructor
  · intro hsat
    cases x with
    | inl a =>
      exfalso
      apply hsat
      intro hne hall
      apply hne
      intro y _ hy
      cases y with
      | inr f => cases f <;> exact False.elim hy
      | inl m =>
        have hNoChain : ∀ (d m : Nat), a - m ≤ d → ackMem m a → False := by
          intro d
          induction d with
          | zero =>
            intro m hd hm
            have hlt := ackMem_lt hm
            omega
          | succ d ih =>
            intro m hd hm
            apply hall (Sum.inl m) trivial hm
            intro z _ hzm
            apply hzm
            intro hza hmz
            cases z with
            | inr f => cases f <;> exact False.elim hza
            | inl m' =>
              have hlt : m < m' := ackMem_lt hmz
              exact ih m' (by omega) hza
        exact hNoChain a m (Nat.sub_le a m) hy
    | inr flag =>
      cases flag with
      | false => rfl
      | true =>
        exfalso
        apply hsat
        intro _ hall
        apply hall (Sum.inr false) trivial trivial
        intro z _ hz
        apply hz
        intro hz1 hz2
        cases z with
        | inl _ => exact False.elim hz1
        | inr f =>
          cases f with
          | false => exact False.elim hz2
          | true => exact False.elim hz1
  · rintro rfl
    intro h
    apply h
    · intro hne
      exact hne (Sum.inl (vnOrd 0)) trivial ⟨0, rfl⟩
    · intro y _ hy hno
      cases y with
      | inr f => cases f <;> exact False.elim hy
      | inl m =>
        rcases hy with ⟨k, rfl⟩
        apply hno (Sum.inl (vnOrd (k + 1))) trivial
        intro hpair
        exact hpair ⟨k + 1, rfl⟩ (ackMem_vnOrd_succ k)

private def phiSingOmega : FOFormula 1 :=
  foEx (foAnd (.mem ⟨0, by decide⟩ ⟨1, by decide⟩) (weakenLastFO phiOmega))

private theorem satisfies_phiSingOmega_iff (x : omegaModel.U) :
    Satisfies omegaModel (fun _ => True) (fun _ => x) phiSingOmega ↔ x = Sum.inr true := by
  constructor
  · intro hsat
    cases x with
    | inl a =>
      exfalso
      apply hsat
      intro y _ hy
      apply hy
      intro hmem hph
      have hEq := (satisfies_phiOmega_iff y).mp
        ((satisfies_weakenLastFO_one omegaModel (fun _ => True) phiOmega y (Sum.inl a)).mp hph)
      rw [hEq] at hmem
      exact False.elim hmem
    | inr flag =>
      cases flag with
      | false =>
        exfalso
        apply hsat
        intro y _ hy
        apply hy
        intro hmem hph
        have hEq := (satisfies_phiOmega_iff y).mp
          ((satisfies_weakenLastFO_one omegaModel (fun _ => True) phiOmega y (Sum.inr false)).mp hph)
        rw [hEq] at hmem
        exact False.elim hmem
      | true => rfl
  · rintro rfl
    intro hno
    apply hno (Sum.inr false) trivial
    intro hpair
    apply hpair trivial
    exact (satisfies_weakenLastFO_one omegaModel (fun _ => True) phiOmega
      (Sum.inr false) (Sum.inr true)).mpr
      ((satisfies_phiOmega_iff (Sum.inr false)).mpr rfl)

private def foOrList : List (FOFormula 1) → FOFormula 1
  | [] => .bot
  | φ :: rest => foOr φ (foOrList rest)

private def decIsVnOrdAux (b : Nat) : (k : Nat) → Decidable (∃ j < k, b = vnOrd j)
  | 0 => isFalse (fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _))
  | k + 1 =>
    match (inferInstance : Decidable (b = vnOrd k)) with
    | isTrue hEq => isTrue ⟨k, Nat.lt_succ_self k, hEq⟩
    | isFalse hNe =>
      match decIsVnOrdAux b k with
      | isTrue h => isTrue (by rcases h with ⟨j, hj, hEq⟩; exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), hEq⟩)
      | isFalse hNo =>
        isFalse (fun ⟨j, hj, hEq⟩ =>
          if hjk : j = k then hNe (hjk ▸ hEq)
          else hNo ⟨j, by omega, hEq⟩)

private def decIsVnOrd (b : Nat) : Decidable (∃ k : Nat, b = vnOrd k) :=
  match decIsVnOrdAux b (b + 1) with
  | isTrue h => isTrue (by rcases h with ⟨k, _, hEq⟩; exact ⟨k, hEq⟩)
  | isFalse hNo =>
    isFalse (fun ⟨k, hEq⟩ =>
      have hk : k ≤ b := by rw [hEq]; exact vnOrd_ge k
      hNo ⟨k, by omega, hEq⟩)

private def inlFormulaAux : Nat → Nat → FOFormula 1
  | 0, _ => .bot
  | fuel + 1, a =>
    let fs := (ackMembersAux a a).map (inlFormulaAux fuel)
    .all (foIff (.mem ⟨0, by decide⟩ ⟨1, by decide⟩) (weakenLastFO (foOrList fs)))

private theorem satisfies_foOrList_map (fuel : Nat)
    (ih : ∀ b < fuel, ∀ z : omegaModel.U,
      Satisfies omegaModel (fun _ => True) (fun _ => z) (inlFormulaAux fuel b) ↔ z = Sum.inl b) :
    ∀ (l : List Nat), (∀ b ∈ l, b < fuel) → ∀ z : omegaModel.U,
      Satisfies omegaModel (fun _ => True) (fun _ => z) (foOrList (l.map (inlFormulaAux fuel))) ↔
      ∃ b ∈ l, z = Sum.inl b
  | [], _, _ =>
    ⟨fun h => False.elim h, fun ⟨_, hb, _⟩ => nomatch hb⟩
  | b :: rest, hlt, z => by
    have hb : b < fuel := hlt b (List.mem_cons_self ..)
    have hrest := satisfies_foOrList_map fuel ih rest (fun c hc => hlt c (List.mem_cons_of_mem b hc)) z
    constructor
    · intro h
      cases (inferInstance : DecidableEq (Nat ⊕ Bool)) z (Sum.inl b) with
      | isTrue hzb => exact ⟨b, List.mem_cons_self .., hzb⟩
      | isFalse hzb =>
        have hnp : ¬ Satisfies omegaModel (fun _ => True) (fun _ => z) (inlFormulaAux fuel b) :=
          fun hp => hzb ((ih b hb z).mp hp)
        rcases hrest.mp (h hnp) with ⟨c, hc, hzc⟩
        exact ⟨c, List.mem_cons_of_mem b hc, hzc⟩
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | head =>
        intro hnp
        exact False.elim (hnp ((ih b hb (Sum.inl b)).mpr rfl))
      | tail _ ht =>
        intro _
        exact hrest.mpr ⟨c, ht, rfl⟩

private theorem satisfies_inlFormulaAux :
    ∀ (fuel a : Nat), a < fuel → ∀ y : omegaModel.U,
      Satisfies omegaModel (fun _ => True) (fun _ => y) (inlFormulaAux fuel a) ↔ y = Sum.inl a
  | 0, a, hlt, _ => absurd hlt (Nat.not_lt_zero a)
  | fuel + 1, a, hlt, y => by
    have hSub : ∀ b ∈ ackMembersAux a a, b < fuel := by
      intro b hb
      have hba : b < a := ackMem_lt ((mem_ackMembers a b).mp hb)
      omega
    have hList : ∀ z : omegaModel.U,
        Satisfies omegaModel (fun _ => True) (fun _ => z)
          (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) ↔
        ∃ b ∈ ackMembersAux a a, z = Sum.inl b :=
      satisfies_foOrList_map fuel (satisfies_inlFormulaAux fuel) (ackMembersAux a a) hSub
    constructor
    · intro hsat
      apply omegaModel.ext
      intro z
      have hz := hsat z trivial
      constructor
      · intro hzy
        have hfor : Satisfies omegaModel (fun _ => True) (fun _ => z)
            (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) := by
          cases z with
          | inl b =>
            cases (inferInstance : Decidable ((a / 2 ^ b) % 2 = 1)) with
            | isTrue hba =>
              exact (hList (Sum.inl b)).mpr ⟨b, (mem_ackMembers a b).mpr hba, rfl⟩
            | isFalse hnba =>
              exfalso
              apply hz
              intro himp1 _
              have hsat1 := (satisfies_weakenLastFO_one omegaModel (fun _ => True)
                (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) (Sum.inl b) y).mp (himp1 hzy)
              rcases (hList (Sum.inl b)).mp hsat1 with ⟨c, hc, hEq⟩
              cases hEq
              exact hnba ((mem_ackMembers a b).mp hc)
          | inr flag =>
            exfalso
            apply hz
            intro himp1 _
            have hsat1 := (satisfies_weakenLastFO_one omegaModel (fun _ => True)
              (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) (Sum.inr flag) y).mp (himp1 hzy)
            rcases (hList (Sum.inr flag)).mp hsat1 with ⟨_, _, hEq⟩
            cases hEq
        rcases (hList z).mp hfor with ⟨b, hb, rfl⟩
        exact (mem_ackMembers a b).mp hb
      · intro hza
        cases z with
        | inr f => cases f <;> exact False.elim hza
        | inl b =>
          have hb : b ∈ ackMembersAux a a := (mem_ackMembers a b).mpr hza
          have hfor : Satisfies omegaModel (fun _ => True) (envCons (Sum.inl b) (fun _ => y))
              (weakenLastFO (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel)))) :=
            (satisfies_weakenLastFO_one omegaModel (fun _ => True)
              (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) (Sum.inl b) y).mpr
              ((hList (Sum.inl b)).mpr ⟨b, hb, rfl⟩)
          cases y with
          | inl y0 =>
            cases (inferInstance : Decidable ((y0 / 2 ^ b) % 2 = 1)) with
            | isTrue hbm => exact hbm
            | isFalse hnbm =>
              exfalso
              apply hz
              intro _ himp2
              exact hnbm (himp2 hfor)
          | inr flag =>
            cases flag with
            | false =>
              cases decIsVnOrd b with
              | isTrue hbm => exact hbm
              | isFalse hnbm =>
                exfalso
                apply hz
                intro _ himp2
                exact hnbm (himp2 hfor)
            | true =>
              exfalso
              apply hz
              intro _ himp2
              exact himp2 hfor
    · rintro rfl z _ hpair
      apply hpair
      · intro hza
        cases z with
        | inr f => cases f <;> exact False.elim hza
        | inl b =>
          exact (satisfies_weakenLastFO_one omegaModel (fun _ => True)
            (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) (Sum.inl b) (Sum.inl a)).mpr
            ((hList (Sum.inl b)).mpr ⟨b, (mem_ackMembers a b).mpr hza, rfl⟩)
      · intro hfor
        have hfor' := (satisfies_weakenLastFO_one omegaModel (fun _ => True)
          (foOrList ((ackMembersAux a a).map (inlFormulaAux fuel))) z (Sum.inl a)).mp hfor
        rcases (hList z).mp hfor' with ⟨b, hb, rfl⟩
        exact (mem_ackMembers a b).mp hb

private theorem omega_all_globalOD (x : omegaModel.U) : GlobalOD omegaModel x := by
  cases x with
  | inl a =>
    exact ⟨inlFormulaAux (a + 1) a,
      (satisfies_inlFormulaAux (a + 1) a (Nat.lt_succ_self a) (Sum.inl a)).mpr rfl,
      fun y hy => (satisfies_inlFormulaAux (a + 1) a (Nat.lt_succ_self a) y).mp hy⟩
  | inr flag =>
    cases flag with
    | false =>
      exact ⟨phiOmega, (satisfies_phiOmega_iff (Sum.inr false)).mpr rfl,
        fun y hy => (satisfies_phiOmega_iff y).mp hy⟩
    | true =>
      exact ⟨phiSingOmega, (satisfies_phiSingOmega_iff (Sum.inr true)).mpr rfl,
        fun y hy => (satisfies_phiSingOmega_iff y).mp hy⟩

private def maxInl : List (Nat ⊕ Bool) → Nat
  | [] => 0
  | Sum.inl a :: rest => Nat.max a (maxInl rest)
  | Sum.inr _ :: rest => maxInl rest

private theorem le_maxInl : ∀ (l : List (Nat ⊕ Bool)) (a : Nat), Sum.inl a ∈ l → a ≤ maxInl l
  | [], _, h => nomatch h
  | Sum.inl b :: rest, a, h => by
    cases h with
    | head => exact Nat.le_max_left b (maxInl rest)
    | tail _ ht => exact Nat.le_trans (le_maxInl rest a ht) (Nat.le_max_right b (maxInl rest))
  | Sum.inr _ :: rest, a, h => by
    cases h with
    | tail _ ht => exact le_maxInl rest a ht

private theorem omega_not_finDef_omega : ¬ FinDef omegaModel (Sum.inr false) := by
  rintro ⟨l, hsub, _⟩
  let M := maxInl l
  have hmem : Sum.inl (vnOrd (M + 1)) ∈ l := hsub (Sum.inl (vnOrd (M + 1))) ⟨M + 1, rfl⟩
  have hle : vnOrd (M + 1) ≤ M := le_maxInl l (vnOrd (M + 1)) hmem
  have hge : M + 1 ≤ vnOrd (M + 1) := vnOrd_ge (M + 1)
  omega

private theorem omega_finDef_inl (a : Nat) : FinDef omegaModel (Sum.inl a) := by
  refine ⟨(ackMembersAux a a).map Sum.inl, ?_⟩
  apply def1_of_finite_list omegaModel (inferInstance : DecidableEq (Nat ⊕ Bool))
    (fun z => z ∈ (ackMembersAux a a).map Sum.inl) (Sum.inl a)
    ((ackMembersAux a a).map Sum.inl) (fun _ h => h)
  intro z
  cases z with
  | inl b =>
    constructor
    · intro hmem
      exact List.mem_map.mpr ⟨b, (mem_ackMembers a b).mpr hmem, rfl⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨c, hc, hEq⟩
      cases hEq
      exact (mem_ackMembers a b).mp hc
  | inr f =>
    constructor
    · intro h; cases f <;> exact False.elim h
    · intro h
      rcases List.mem_map.mp h with ⟨_, _, hEq⟩
      cases hEq

private theorem part4_omega :
    (∀ x : omegaModel.U, Acc omegaModel.mem x) ∧
    (∀ x : omegaModel.U, LOmega omegaModel x ↔ ∃ n : Nat, x = Sum.inl n) ∧
    Hereditary omegaModel (GlobalOD omegaModel) (Sum.inr false) ∧
    Hereditary omegaModel (GlobalOD omegaModel) (Sum.inr true) ∧
    ¬ LOmega omegaModel (Sum.inr false) ∧
    ¬ LOmega omegaModel (Sum.inr true) ∧
    FinDef omegaModel (Sum.inr true) ∧
    (∀ x : omegaModel.U, Hereditary omegaModel (FinDef omegaModel) x ↔ LOmega omegaModel x) := by
  have hNotLO_omega : ¬ LOmega omegaModel (Sum.inr false) := by
    intro h
    rcases (omega_lOmega_iff (Sum.inr false)).mp h with ⟨_, hEq⟩
    cases hEq
  have hNotLO_sing : ¬ LOmega omegaModel (Sum.inr true) := by
    intro h
    rcases (omega_lOmega_iff (Sum.inr true)).mp h with ⟨_, hEq⟩
    cases hEq
  have hFinDef_sing : FinDef omegaModel (Sum.inr true) := by
    refine ⟨[Sum.inr false], ?_⟩
    apply def1_of_finite_list omegaModel (inferInstance : DecidableEq (Nat ⊕ Bool))
      (fun z => z ∈ [Sum.inr false]) (Sum.inr true) [Sum.inr false] (fun _ h => h)
    intro z
    cases z with
    | inl _ =>
      exact ⟨False.elim, fun h => by cases h with | tail _ ht => nomatch ht⟩
    | inr f =>
      cases f with
      | false => exact ⟨fun _ => List.mem_cons_self .., fun _ => trivial⟩
      | true =>
        exact ⟨False.elim, fun h => by cases h with | tail _ ht => nomatch ht⟩
  have hHerFinDef : ∀ x : omegaModel.U,
      Hereditary omegaModel (FinDef omegaModel) x ↔ LOmega omegaModel x := by
    intro x
    constructor
    · intro hHer
      cases x with
      | inl a => exact (omega_lOmega_iff (Sum.inl a)).mpr ⟨a, rfl⟩
      | inr flag =>
        cases flag with
        | false => exact False.elim (omega_not_finDef_omega (hHer (Sum.inr false) (Or.inl rfl)))
        | true =>
          exact False.elim (omega_not_finDef_omega
            (hHer (Sum.inr false) (Or.inr (InTC.base trivial))))
    · intro hLO
      rcases (omega_lOmega_iff x).mp hLO with ⟨a, rfl⟩
      intro y hy
      have hyInl : ∃ b : Nat, y = Sum.inl b := by
        rcases hy with rfl | htc
        · exact ⟨a, rfl⟩
        · have hstep : ∀ {u v : omegaModel.U}, InTC omegaModel u v →
              (∃ c : Nat, v = Sum.inl c) → ∃ b : Nat, u = Sum.inl b := by
            intro u v h
            induction h with
            | @base u' _ hmem =>
              rintro ⟨c, rfl⟩
              cases u' with
              | inl b => exact ⟨b, rfl⟩
              | inr f => cases f <;> exact False.elim hmem
            | @step u' _ _ hmem _ ih =>
              intro hv
              rcases ih hv with ⟨c, rfl⟩
              cases u' with
              | inl b => exact ⟨b, rfl⟩
              | inr f => cases f <;> exact False.elim hmem
          exact hstep htc ⟨a, rfl⟩
      rcases hyInl with ⟨b, rfl⟩
      exact omega_finDef_inl b
  exact ⟨omega_acc, omega_lOmega_iff,
    fun y _ => omega_all_globalOD y,
    fun y _ => omega_all_globalOD y,
    hNotLO_omega, hNotLO_sing, hFinDef_sing, hHerFinDef⟩

/-! ### Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_179065.main :=
  ⟨part1_hereditary, part2_def1_L, part3_hf, part4_omega⟩
