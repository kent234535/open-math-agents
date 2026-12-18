import OMAStatements.S_mo_219270

/-!
# Proof of MathOverflow 219270: Intertwiners and Clebsch-Gordan Coefficients

Complete first-principles proof of `OMA.S_mo_219270.main`:
- Part 1: Schur's Lemma, finite direct-sum selection rule, and multiplicity-free Clebsch-Gordan
  uniqueness over an arbitrary field `K` and group `G`.
- Part 2: Unitarity of diagonal translation on `c₀₀(ℤ × ℤ)`, irreducibility and Schur property
  of every character `V_λ` (`λ ∈ ℚ×`), existence of a nonzero densely-defined intertwiner
  `c₀₀(ℤ × ℤ) → V_λ`, and vanishing of every `ℓ²`-bounded intertwiner (via geometric growth
  when `λ² ≠ 1` and disjointly-supported translates when `λ² = 1`).
- Part 3: Concrete compact/finite-group contrast for `G = ℤ/2ℤ` (`z2RegRep ≅ V_+ ⊕ V_-`).
-/

namespace OMA.P_mo_219270

open OMA.S_mo_219270

/-! ## 1. Field, Representation, and Finite-Sum Helpers -/

private theorem kfield_add_zero {K : Type} (F : KField K) (a : K) : F.add a F.zero = a :=
  (F.add_comm a F.zero).trans (F.zero_add a)

private theorem kfield_neg_add {K : Type} (F : KField K) (a : K) : F.add (F.neg a) a = F.zero :=
  (F.add_comm (F.neg a) a).trans (F.add_neg a)

private theorem kfield_inv_mul {K : Type} (F : KField K) (a : K) (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one :=
  (F.mul_comm (F.inv a) a).trans (F.mul_inv a ha)

private theorem grep_add_zero {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (x : M) : R.add x R.zero = x :=
  (R.add_comm x R.zero).trans (R.zero_add x)

private theorem grep_neg_add {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (x : M) : R.add (R.neg x) x = R.zero :=
  (R.add_comm (R.neg x) x).trans (R.add_neg x)

private theorem grep_add_left_cancel {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {x y z : M} (h : R.add x y = R.add x z) : y = z := by
  have h1 := congrArg (R.add (R.neg x)) h
  rw [← R.add_assoc, ← R.add_assoc, grep_neg_add R x, R.zero_add, R.zero_add] at h1
  exact h1

private theorem grep_eq_of_add_neg_zero {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {x y : M} (h : R.add x (R.neg y) = R.zero) : x = y := by
  have h1 := congrArg (fun z => R.add z y) h
  rw [R.add_assoc, grep_neg_add R y, grep_add_zero R x, R.zero_add] at h1
  exact h1

private theorem grep_smul_zero {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (c : K) : R.smul c R.zero = R.zero := by
  have h : R.add (R.smul c R.zero) (R.smul c R.zero) = R.add (R.smul c R.zero) R.zero := by
    rw [← R.smul_add, R.zero_add, grep_add_zero]
  exact grep_add_left_cancel R h

private theorem grep_zero_smul {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) (x : M) : R.smul F.zero x = R.zero := by
  have h : R.add (R.smul F.zero x) (R.smul F.zero x) = R.add (R.smul F.zero x) R.zero := by
    rw [← R.add_smul, F.zero_add, grep_add_zero]
  exact grep_add_left_cancel R h

private theorem grep_smul_cancel_right {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) {c₁ c₂ : K} {x : M} (hx : x ≠ R.zero)
    (h : R.smul c₁ x = R.smul c₂ x) : c₁ = c₂ := by
  by_cases hne : F.add c₁ (F.neg c₂) = F.zero
  · have h1 := congrArg (fun z => F.add z c₂) hne
    rw [F.add_assoc, kfield_neg_add F c₂, kfield_add_zero F c₁, F.zero_add] at h1
    exact h1
  · exfalso
    have hsm : R.smul (F.add c₁ (F.neg c₂)) x = R.zero := by
      rw [R.add_smul, h, ← R.add_smul, F.add_neg, grep_zero_smul]
    have hx0 : x = R.zero := by
      calc x = R.smul F.one x := (R.one_smul x).symm
        _ = R.smul (F.mul (F.inv (F.add c₁ (F.neg c₂))) (F.add c₁ (F.neg c₂))) x := by
              rw [kfield_inv_mul F _ hne]
        _ = R.smul (F.inv (F.add c₁ (F.neg c₂))) (R.smul (F.add c₁ (F.neg c₂)) x) :=
              R.mul_smul _ _ x
        _ = R.smul (F.inv (F.add c₁ (F.neg c₂))) R.zero := by rw [hsm]
        _ = R.zero := grep_smul_zero R _
    exact hx hx0

private theorem inter_map_zero {K : Type} {F : KField K} {G : Grp} {M N : Type}
    {R₁ : GRep F G M} {R₂ : GRep F G N} (Φ : Intertwiner R₁ R₂) :
    Φ.fn R₁.zero = R₂.zero := by
  have h : R₂.add (Φ.fn R₁.zero) (Φ.fn R₁.zero) = R₂.add (Φ.fn R₁.zero) R₂.zero := by
    rw [← Φ.map_add, R₁.zero_add, grep_add_zero]
  exact grep_add_left_cancel R₂ h

private theorem inter_map_neg {K : Type} {F : KField K} {G : Grp} {M N : Type}
    {R₁ : GRep F G M} {R₂ : GRep F G N} (Φ : Intertwiner R₁ R₂) (x : M) :
    Φ.fn (R₁.neg x) = R₂.neg (Φ.fn x) := by
  have h : R₂.add (Φ.fn x) (Φ.fn (R₁.neg x)) = R₂.add (Φ.fn x) (R₂.neg (Φ.fn x)) := by
    rw [← Φ.map_add, R₁.add_neg, inter_map_zero, R₂.add_neg]
  exact grep_add_left_cancel R₂ h

private def inter_comp {K : Type} {F : KField K} {G : Grp} {M N P : Type}
    {R₁ : GRep F G M} {R₂ : GRep F G N} {R₃ : GRep F G P}
    (Ψ : Intertwiner R₂ R₃) (Φ : Intertwiner R₁ R₂) : Intertwiner R₁ R₃ where
  fn := fun x => Ψ.fn (Φ.fn x)
  map_add := fun x y => by rw [Φ.map_add, Ψ.map_add]
  map_smul := fun c x => by rw [Φ.map_smul, Ψ.map_smul]
  map_act := fun g x => by rw [Φ.map_act, Ψ.map_act]

private theorem inter_map_finSum {K : Type} {F : KField K} {G : Grp} {M N : Type}
    {R₁ : GRep F G M} {R₂ : GRep F G N} (Φ : Intertwiner R₁ R₂) :
    ∀ {n : Nat} (f : Fin n → M),
      Φ.fn (finSum R₁.zero R₁.add f) = finSum R₂.zero R₂.add (fun i => Φ.fn (f i))
  | 0, _ => inter_map_zero Φ
  | n + 1, f => by
    dsimp only [finSum]
    rw [Φ.map_add, inter_map_finSum Φ]

private theorem finSum_zero_of_all {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) :
    ∀ {n : Nat} (f : Fin n → M), (∀ i : Fin n, f i = R.zero) →
      finSum R.zero R.add f = R.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp only [finSum]
    rw [finSum_zero_of_all R (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
        h ⟨n, Nat.lt_succ_self n⟩, R.zero_add]

private theorem finSum_eq_single {K : Type} {F : KField K} {G : Grp} {M : Type}
    (R : GRep F G M) :
    ∀ {n : Nat} (k₀ : Fin n) (f : Fin n → M),
      (∀ k : Fin n, k ≠ k₀ → f k = R.zero) →
      finSum R.zero R.add f = f k₀
  | 0, k₀, _, _ => Fin.elim0 k₀
  | n + 1, k₀, f, h => by
    dsimp only [finSum]
    by_cases hlast : k₀.1 = n
    · have hk₀ : k₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [finSum_zero_of_all R (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (fun heq => by
              have : i.1 = k₀.1 := congrArg Fin.val heq
              omega)),
          R.zero_add, hk₀]
    · have hlt : k₀.1 < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k₀ := fun heq => by
        have : n = k₀.1 := congrArg Fin.val heq
        exact hlast this.symm
      rw [h ⟨n, Nat.lt_succ_self n⟩ hne, grep_add_zero]
      exact finSum_eq_single R ⟨k₀.1, hlt⟩ (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun k hk => h ⟨k.1, Nat.lt_succ_of_lt k.2⟩ (fun heq => by have hv : k.1 = k₀.1 := congrArg Fin.val heq; exact hk (Fin.ext hv)))

/-! ## 2. Proof of Part 1: Schur's Lemma, Selection Rule, Clebsch-Gordan Uniqueness -/

private def kerSubrep {K : Type} {F : KField K} {G : Grp} {M N : Type}
    {R₁ : GRep F G M} {R₂ : GRep F G N} (Φ : Intertwiner R₁ R₂) : Subrep R₁ where
  mem := fun x => Φ.fn x = R₂.zero
  zero_mem := inter_map_zero Φ
  add_mem := fun hx hy => by rw [Φ.map_add, hx, hy, R₂.zero_add]
  smul_mem := fun c _ hx => by rw [Φ.map_smul, hx, grep_smul_zero]
  act_mem := fun g _ hx => by
    rw [Φ.map_act, hx]
    have h0 : R₂.act g R₂.zero = R₂.zero := by
      have h : R₂.add (R₂.act g R₂.zero) (R₂.act g R₂.zero) = R₂.add (R₂.act g R₂.zero) R₂.zero := by
        rw [← R₂.act_add, R₂.zero_add, grep_add_zero]
      exact grep_add_left_cancel R₂ h
    exact h0

private def imSubrep {K : Type} {F : KField K} {G : Grp} {M N : Type}
    {R₁ : GRep F G M} {R₂ : GRep F G N} (Φ : Intertwiner R₁ R₂) : Subrep R₂ where
  mem := fun y => ∃ x : M, Φ.fn x = y
  zero_mem := ⟨R₁.zero, inter_map_zero Φ⟩
  add_mem := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨R₁.add x₁ x₂, by rw [Φ.map_add, hx₁, hx₂]⟩
  smul_mem := fun c _ ⟨x, hx⟩ => ⟨R₁.smul c x, by rw [Φ.map_smul, hx]⟩
  act_mem := fun g _ ⟨x, hx⟩ => ⟨R₁.act g x, by rw [Φ.map_act, hx]⟩

private theorem part1a_schur {K : Type} (F : KField K) (G : Grp) {M N : Type}
    (R₁ : GRep F G M) (R₂ : GRep F G N)
    (hirr₁ : IsIrreducible R₁) (hirr₂ : IsIrreducible R₂)
    (Φ : Intertwiner R₁ R₂) (hnez : ∃ v : M, Φ.fn v ≠ R₂.zero) :
    IsBijective Φ.fn := by
  rcases hnez with ⟨v₀, hv₀⟩
  constructor
  · -- Injectivity via ker(Φ)
    rcases hirr₁.2 (kerSubrep Φ) with hker0 | hkerAll
    · intro x y hxy
      have hdiff : (kerSubrep Φ).mem (R₁.add x (R₁.neg y)) := by
        change Φ.fn (R₁.add x (R₁.neg y)) = R₂.zero
        rw [Φ.map_add, inter_map_neg, hxy, R₂.add_neg]
      exact grep_eq_of_add_neg_zero R₁ (hker0 _ hdiff)
    · exact absurd (hkerAll v₀) hv₀
  · -- Surjectivity via im(Φ)
    rcases hirr₂.2 (imSubrep Φ) with him0 | himAll
    · exfalso
      exact hv₀ (him0 (Φ.fn v₀) ⟨v₀, rfl⟩)
    · exact himAll

private theorem part1b_selection {K : Type} (F : KField K) (G : Grp) {W : Type} (RW : GRep F G W)
    (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k))
    (D : DirectSumDecomp RW m V RV)
    (hirrV : ∀ k : Fin m, IsIrreducible (RV k))
    {M : Type} (RM : GRep F G M) (hirrM : IsIrreducible RM)
    (T : Intertwiner RW RM) (hnez : ∃ w : W, T.fn w ≠ RM.zero) :
    ∃ (k : Fin m) (Φ : Intertwiner (RV k) RM), IsBijective Φ.fn := by
  have hstep : ∀ n : Nat, n ≤ m →
      (∃ (k : Fin m) (Φ : Intertwiner (RV k) RM), IsBijective Φ.fn) ∨
      (∀ k : Fin m, k.1 < n → ∀ v : V k, T.fn ((D.incl k).fn v) = RM.zero) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact Or.inr (fun k hk => by omega)
    | succ n ih =>
      intro hle
      rcases ih (Nat.le_of_succ_le hle) with hfound | hall
      · exact Or.inl hfound
      · let kn : Fin m := ⟨n, hle⟩
        let Φn : Intertwiner (RV kn) RM := inter_comp T (D.incl kn)
        rcases (hirrV kn).2 (kerSubrep Φn) with hker0 | hkerAll
        · rcases (hirrV kn).1 with ⟨v₀, hv₀⟩
          have hv₀' : Φn.fn v₀ ≠ RM.zero := fun hz => hv₀ (hker0 v₀ hz)
          exact Or.inl ⟨kn, Φn, part1a_schur F G (RV kn) RM (hirrV kn) hirrM Φn ⟨v₀, hv₀'⟩⟩
        · refine Or.inr (fun k hk v => ?_)
          by_cases heq : k.1 = n
          · have hkeq : k = kn := Fin.ext heq
            subst hkeq
            exact hkerAll v
          · exact hall k (by omega) v
  rcases hstep m (Nat.le_refl m) with hfound | hall
  · exact hfound
  · exfalso
    rcases hnez with ⟨w₀, hw₀⟩
    have hzero : T.fn w₀ = RM.zero := by
      calc T.fn w₀
        _ = T.fn (finSum RW.zero RW.add (fun k => (D.incl k).fn ((D.proj k).fn w₀))) := by
              rw [D.sum_incl_proj w₀]
        _ = finSum RM.zero RM.add (fun k => T.fn ((D.incl k).fn ((D.proj k).fn w₀))) :=
              inter_map_finSum T _
        _ = RM.zero := finSum_zero_of_all RM _ (fun k => hall k k.2 _)
    exact hw₀ hzero

private theorem part1c_uniqueness {K : Type} (F : KField K) (G : Grp) {W : Type} (RW : GRep F G W)
    (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k))
    (D : DirectSumDecomp RW m V RV)
    (hirrV : ∀ k : Fin m, IsIrreducible (RV k))
    {M : Type} (RM : GRep F G M) (hirrM : IsIrreducible RM) (hschurM : HasSchur RM)
    (k₀ : Fin m) (ψ : RepIso (RV k₀) RM)
    (huniq : ∀ k : Fin m, k ≠ k₀ → ¬ ∃ Φ : Intertwiner (RV k) RM, IsBijective Φ.fn)
    (T : Intertwiner RW RM) :
    ∃ c : K,
      (∀ w : W, T.fn w = RM.smul c (ψ.toInter.fn ((D.proj k₀).fn w))) ∧
      (∀ c' : K, (∀ w : W, T.fn w = RM.smul c' (ψ.toInter.fn ((D.proj k₀).fn w))) → c' = c) := by
  have hzero_ne : ∀ k : Fin m, k ≠ k₀ → ∀ v : V k, T.fn ((D.incl k).fn v) = RM.zero := by
    intro k hk
    let Φk : Intertwiner (RV k) RM := inter_comp T (D.incl k)
    rcases (hirrV k).2 (kerSubrep Φk) with hker0 | hkerAll
    · exfalso
      rcases (hirrV k).1 with ⟨v₀, hv₀⟩
      have hv₀' : Φk.fn v₀ ≠ RM.zero := fun hz => hv₀ (hker0 v₀ hz)
      exact huniq k hk ⟨Φk, part1a_schur F G (RV k) RM (hirrV k) hirrM Φk ⟨v₀, hv₀'⟩⟩
    · exact hkerAll
  let E : Intertwiner RM RM := inter_comp (inter_comp T (D.incl k₀)) ψ.invInter
  rcases hschurM E with ⟨c, hc⟩
  refine ⟨c, ?_, ?_⟩
  · intro w
    calc T.fn w
      _ = T.fn (finSum RW.zero RW.add (fun k => (D.incl k).fn ((D.proj k).fn w))) := by
            rw [D.sum_incl_proj w]
      _ = finSum RM.zero RM.add (fun k => T.fn ((D.incl k).fn ((D.proj k).fn w))) :=
            inter_map_finSum T _
      _ = T.fn ((D.incl k₀).fn ((D.proj k₀).fn w)) :=
            finSum_eq_single RM k₀ _ (fun k hk => hzero_ne k hk _)
      _ = E.fn (ψ.toInter.fn ((D.proj k₀).fn w)) := by
            dsimp only [E, inter_comp]
            rw [ψ.left_inv]
      _ = RM.smul c (ψ.toInter.fn ((D.proj k₀).fn w)) := hc _
  · intro c' hc'
    rcases hirrM.1 with ⟨y₀, hy₀⟩
    let w₀ : W := (D.incl k₀).fn (ψ.invInter.fn y₀)
    have hproj : ψ.toInter.fn ((D.proj k₀).fn w₀) = y₀ := by
      dsimp only [w₀]
      rw [D.proj_incl_self, ψ.right_inv]
    have h1 := hc' w₀
    have h2 : T.fn w₀ = RM.smul c y₀ := by
      dsimp only [w₀]
      exact hc y₀
    rw [hproj] at h1
    exact grep_smul_cancel_right RM hy₀ (h1.symm.trans h2)

/-! ## 3. Exact Rational (`RatQ`) Arithmetic and Order Helpers -/

private theorem qAdd_assoc (x y z : RatQ) : qAdd (qAdd x y) z = qAdd x (qAdd y z) :=
  ratKField.add_assoc x y z

private theorem qZero_add (x : RatQ) : qAdd qZero x = x :=
  ratKField.zero_add x

private theorem qAdd_comm (x y : RatQ) : qAdd x y = qAdd y x :=
  ratKField.add_comm x y

private theorem qAdd_zero (x : RatQ) : qAdd x qZero = x :=
  (qAdd_comm x qZero).trans (qZero_add x)

private theorem qAdd_neg (x : RatQ) : qAdd x (qNeg x) = qZero :=
  ratKField.add_neg x

private theorem qNeg_add (x : RatQ) : qAdd (qNeg x) x = qZero :=
  (qAdd_comm (qNeg x) x).trans (qAdd_neg x)

private theorem qMul_assoc (x y z : RatQ) : qMul (qMul x y) z = qMul x (qMul y z) :=
  ratKField.mul_assoc x y z

private theorem qOne_mul (x : RatQ) : qMul qOne x = x :=
  ratKField.one_mul x

private theorem qMul_comm (x y : RatQ) : qMul x y = qMul y x :=
  ratKField.mul_comm x y

private theorem qMul_one (x : RatQ) : qMul x qOne = x :=
  (qMul_comm x qOne).trans (qOne_mul x)

private theorem qLeft_distrib (x y z : RatQ) : qMul x (qAdd y z) = qAdd (qMul x y) (qMul x z) :=
  ratKField.left_distrib x y z

private theorem qRight_distrib (x y z : RatQ) : qMul (qAdd x y) z = qAdd (qMul x z) (qMul y z) := by
  rw [qMul_comm, qLeft_distrib, qMul_comm z x, qMul_comm z y]

private theorem qMul_inv (x : RatQ) (hx : x ≠ qZero) : qMul x (qInv x) = qOne :=
  ratKField.mul_inv x hx

private theorem qInv_mul (x : RatQ) (hx : x ≠ qZero) : qMul (qInv x) x = qOne :=
  (qMul_comm (qInv x) x).trans (qMul_inv x hx)

private theorem qMul_zero (x : RatQ) : qMul x qZero = qZero := by
  induction x using Quot.ind with
  | _ a =>
    apply Quot.sound
    unfold qEquiv qPairMul qDen
    rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

private theorem qZero_mul (x : RatQ) : qMul qZero x = qZero :=
  (qMul_comm qZero x).trans (qMul_zero x)

private theorem qMul_neg (x y : RatQ) : qMul x (qNeg y) = qNeg (qMul x y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Quot.sound
      unfold qEquiv qPairMul qPairNeg qDen
      rw [Int.mul_neg, Int.neg_mul]

private theorem qNeg_neg (x : RatQ) : qNeg (qNeg x) = x := by
  induction x using Quot.ind with
  | _ a =>
    apply Quot.sound
    unfold qEquiv qPairNeg
    rw [Int.neg_neg]

private theorem qMul_ne_zero {x y : RatQ} (hx : x ≠ qZero) (hy : y ≠ qZero) :
    qMul x y ≠ qZero := by
  intro h
  have : y = qZero := by
    calc y = qMul qOne y := (qOne_mul y).symm
      _ = qMul (qMul (qInv x) x) y := by rw [qInv_mul x hx]
      _ = qMul (qInv x) (qMul x y) := qMul_assoc _ _ _
      _ = qMul (qInv x) qZero := by rw [h]
      _ = qZero := qMul_zero _
  exact hy this

private theorem qPow_add (lam : RatQ) (hlam : lam ≠ qZero) (g h : Int) :
    qPow lam (g + h) = qMul (qPow lam g) (qPow lam h) := by
  have hact := (charRep lam hlam).act_mul g h qOne
  change qMul (qPow lam (g + h)) qOne = qMul (qPow lam g) (qMul (qPow lam h) qOne) at hact
  rw [qMul_one, qMul_one] at hact
  exact hact

private def qOfNat (n : Nat) : RatQ := Quot.mk qEquiv ⟨Int.ofNat n, 0⟩

private theorem qOfNat_add (a b : Nat) : qOfNat (a + b) = qAdd (qOfNat a) (qOfNat b) := by
  apply Quot.sound
  unfold qEquiv qPairAdd qDen
  change Int.ofNat (a + b) * 1 = (Int.ofNat a * 1 + Int.ofNat b * 1) * 1
  rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
  rfl

private theorem qOfNat_ne_zero {n : Nat} (hn : 0 < n) : qOfNat n ≠ qZero := by
  intro h
  have hle : qLe (qOfNat n) qZero := by rw [h]; exact Int.le_refl _
  change (n : Int) * 1 ≤ 0 * 1 at hle
  omega

private theorem qLe_refl (x : RatQ) : qLe x x := by
  induction x using Quot.ind with
  | _ a => exact Int.le_refl _

private theorem qLe_trans {x y z : RatQ} (hxy : qLe x y) (hyz : qLe y z) : qLe x z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        change a.num * qDen b ≤ b.num * qDen a at hxy
        change b.num * qDen c ≤ c.num * qDen b at hyz
        change a.num * qDen c ≤ c.num * qDen a
        have hda : 0 < qDen a := Int.ofNat_lt.mpr (Nat.succ_pos _)
        have hdb : 0 < qDen b := Int.ofNat_lt.mpr (Nat.succ_pos _)
        have hdc : 0 < qDen c := Int.ofNat_lt.mpr (Nat.succ_pos _)
        have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hdc)
        have h2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt hda)
        have h3 : a.num * qDen c * qDen b ≤ c.num * qDen a * qDen b := by
          calc a.num * qDen c * qDen b
            _ = a.num * qDen b * qDen c := by ac_rfl
            _ ≤ b.num * qDen a * qDen c := h1
            _ = b.num * qDen c * qDen a := by ac_rfl
            _ ≤ c.num * qDen b * qDen a := h2
            _ = c.num * qDen a * qDen b := by ac_rfl
        exact Int.le_of_mul_le_mul_right h3 hdb

private theorem qLe_total (x y : RatQ) : qLe x y ∨ qLe y x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      exact Int.le_total (a.num * qDen b) (b.num * qDen a)

private theorem qLe_add_right {x y : RatQ} (z : RatQ) (h : qLe x y) :
    qLe (qAdd x z) (qAdd y z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        change a.num * qDen b ≤ b.num * qDen a at h
        change (a.num * qDen c + c.num * qDen a) * Int.ofNat ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) ≤
          (b.num * qDen c + c.num * qDen b) * Int.ofNat ((a.denPred + 1) * (c.denPred + 1) - 1 + 1)
        have hd1 : Int.ofNat ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) = qDen b * qDen c := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        have hd2 : Int.ofNat ((a.denPred + 1) * (c.denPred + 1) - 1 + 1) = qDen a * qDen c := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        rw [hd1, hd2, Int.add_mul, Int.add_mul]
        have hdc : 0 ≤ qDen c * qDen c :=
          Int.mul_nonneg (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos _)))
            (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos _)))
        have h1 : a.num * qDen c * (qDen b * qDen c) ≤ b.num * qDen c * (qDen a * qDen c) := by
          calc a.num * qDen c * (qDen b * qDen c)
            _ = (a.num * qDen b) * (qDen c * qDen c) := by ac_rfl
            _ ≤ (b.num * qDen a) * (qDen c * qDen c) := Int.mul_le_mul_of_nonneg_right h hdc
            _ = b.num * qDen c * (qDen a * qDen c) := by ac_rfl
        have h2 : c.num * qDen a * (qDen b * qDen c) = c.num * qDen b * (qDen a * qDen c) := by ac_rfl
        rw [h2]
        exact Int.add_le_add_right h1 _

private theorem qLe_mul_nonneg_right {x y z : RatQ} (hxy : qLe x y) (hz : qLe qZero z) :
    qLe (qMul x z) (qMul y z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        change a.num * qDen b ≤ b.num * qDen a at hxy
        change 0 * qDen c ≤ c.num * 1 at hz
        rw [Int.zero_mul, Int.mul_one] at hz
        change (a.num * c.num) * Int.ofNat ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) ≤
          (b.num * c.num) * Int.ofNat ((a.denPred + 1) * (c.denPred + 1) - 1 + 1)
        have hd1 : Int.ofNat ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) = qDen b * qDen c := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        have hd2 : Int.ofNat ((a.denPred + 1) * (c.denPred + 1) - 1 + 1) = qDen a * qDen c := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        rw [hd1, hd2]
        have hcz : 0 ≤ c.num * qDen c :=
          Int.mul_nonneg hz (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos _)))
        calc a.num * c.num * (qDen b * qDen c)
          _ = (a.num * qDen b) * (c.num * qDen c) := by ac_rfl
          _ ≤ (b.num * qDen a) * (c.num * qDen c) := Int.mul_le_mul_of_nonneg_right hxy hcz
          _ = b.num * c.num * (qDen a * qDen c) := by ac_rfl

private theorem qSq_nonneg (x : RatQ) : qLe qZero (qMul x x) := by
  induction x using Quot.ind with
  | _ a =>
    change 0 * Int.ofNat ((a.denPred + 1) * (a.denPred + 1) - 1 + 1) ≤ (a.num * a.num) * 1
    rw [Int.zero_mul, Int.mul_one]
    by_cases h : 0 ≤ a.num
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a.num := by omega
      have h2 := Int.mul_nonneg h' h'
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2
      exact h2

private theorem qInv_nonneg {x : RatQ} (hx : qLe qZero x) (hne : x ≠ qZero) :
    qLe qZero (qInv x) := by
  rcases qLe_total qZero (qInv x) with h | h
  · exact h
  · exfalso
    have h1 : qLe (qMul (qInv x) x) (qMul qZero x) := qLe_mul_nonneg_right h hx
    rw [qInv_mul x hne, qZero_mul] at h1
    exact (by decide : ¬ ((1 : Int) * 1 ≤ 0 * 1)) h1

private theorem qArchimedean (C : RatQ) : ∃ N : Nat, 0 < N ∧ ¬ qLe (qOfNat N) C := by
  induction C using Quot.ind with
  | _ a =>
    refine ⟨a.num.natAbs + 1, Nat.succ_pos _, ?_⟩
    intro h
    change ((a.num.natAbs + 1 : Nat) : Int) * qDen a ≤ a.num * 1 at h
    unfold qDen at h
    simp only [Int.ofNat_eq_natCast] at h
    have h1 : a.num ≤ (a.num.natAbs : Int) := Int.le_natAbs
    have hd : (1 : Int) ≤ ((a.denPred + 1 : Nat) : Int) := by omega
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * ((a.denPred + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)
    omega

private theorem qGeom_unbounded {u : RatQ} (hu1 : qLe qOne u) (hne : u ≠ qOne) (M : RatQ) :
    ∃ n : Nat, ¬ qLe (qNatPow u n) M := by
  let eps : RatQ := qAdd u (qNeg qOne)
  have heps_nn : qLe qZero eps := by
    have h := qLe_add_right (qNeg qOne) hu1
    rw [qAdd_neg] at h
    exact h
  have heps_ne : eps ≠ qZero := by
    intro h
    have hu : u = qOne := by
      calc u = qAdd u qZero := (qAdd_zero u).symm
        _ = qAdd u (qAdd (qNeg qOne) qOne) := by rw [qNeg_add]
        _ = qAdd (qAdd u (qNeg qOne)) qOne := (qAdd_assoc u (qNeg qOne) qOne).symm
        _ = qAdd qZero qOne := by change qAdd eps qOne = _; rw [h]
        _ = qOne := qZero_add qOne
    exact hne hu
  have hu_eq : u = qAdd qOne eps := by
    calc u = qAdd qZero u := (qZero_add u).symm
      _ = qAdd (qAdd qOne (qNeg qOne)) u := by rw [qAdd_neg]
      _ = qAdd qOne (qAdd (qNeg qOne) u) := qAdd_assoc _ _ _
      _ = qAdd qOne eps := by rw [qAdd_comm (qNeg qOne) u]
  have hbernoulli : ∀ n : Nat, qLe (qAdd qOne (qMul (qOfNat n) eps)) (qNatPow u n) := by
    intro n
    induction n with
    | zero =>
      dsimp only [qNatPow]
      have h0 : qOfNat 0 = qZero := rfl
      rw [h0, qZero_mul, qAdd_zero]
      exact qLe_refl qOne
    | succ n ih =>
      dsimp only [qNatPow]
      have h01 : qLe qZero qOne := by change (0 : Int) * 1 ≤ 1 * 1; decide
      have hu_nn : qLe qZero u := qLe_trans h01 hu1
      have h1 : qLe (qMul (qAdd qOne (qMul (qOfNat n) eps)) u) (qMul (qNatPow u n) u) :=
        qLe_mul_nonneg_right ih hu_nn
      have h2 : qLe (qAdd qOne (qMul (qOfNat (n + 1)) eps))
          (qMul (qAdd qOne (qMul (qOfNat n) eps)) u) := by
        have hstep : qMul (qAdd qOne (qMul (qOfNat n) eps)) u =
            qAdd (qAdd qOne (qMul (qOfNat (n + 1)) eps))
              (qMul (qMul (qOfNat n) eps) eps) := by
          have hone : qOfNat 1 = qOne := rfl
          calc qMul (qAdd qOne (qMul (qOfNat n) eps)) u
            _ = qMul (qAdd qOne (qMul (qOfNat n) eps)) (qAdd qOne eps) := by rw [hu_eq]
            _ = qAdd (qMul (qAdd qOne (qMul (qOfNat n) eps)) qOne)
                     (qMul (qAdd qOne (qMul (qOfNat n) eps)) eps) := qLeft_distrib _ _ _
            _ = qAdd (qAdd qOne (qMul (qOfNat n) eps))
                     (qAdd (qMul qOne eps) (qMul (qMul (qOfNat n) eps) eps)) := by
                  rw [qMul_one, qRight_distrib]
            _ = qAdd (qAdd qOne (qMul (qOfNat n) eps))
                     (qAdd eps (qMul (qMul (qOfNat n) eps) eps)) := by rw [qOne_mul]
            _ = qAdd (qAdd (qAdd qOne (qMul (qOfNat n) eps)) eps)
                     (qMul (qMul (qOfNat n) eps) eps) := (qAdd_assoc _ _ _).symm
            _ = qAdd (qAdd qOne (qAdd (qMul (qOfNat n) eps) eps))
                     (qMul (qMul (qOfNat n) eps) eps) := by rw [qAdd_assoc qOne]
            _ = qAdd (qAdd qOne (qMul (qOfNat (n + 1)) eps))
                     (qMul (qMul (qOfNat n) eps) eps) := by
                  rw [qOfNat_add n 1, hone, qRight_distrib, qOne_mul]
        rw [hstep]
        have hnn : qLe qZero (qMul (qMul (qOfNat n) eps) eps) := by
          have hnn1 : qLe qZero (qOfNat n) := by
            change 0 * 1 ≤ (n : Int) * 1
            omega
          have hnn2 := qLe_mul_nonneg_right hnn1 heps_nn
          rw [qZero_mul] at hnn2
          have hnn3 := qLe_mul_nonneg_right hnn2 heps_nn
          rw [qZero_mul] at hnn3
          exact hnn3
        have h3 := qLe_add_right (qAdd qOne (qMul (qOfNat (n + 1)) eps)) hnn
        rw [qZero_add, qAdd_comm (qMul (qMul (qOfNat n) eps) eps)] at h3
        exact h3
      exact qLe_trans h2 h1
  rcases qArchimedean (qMul (qAdd M (qNeg qOne)) (qInv eps)) with ⟨N, _, hN⟩
  refine ⟨N, ?_⟩
  intro hle
  have h1 : qLe (qAdd qOne (qMul (qOfNat N) eps)) M := qLe_trans (hbernoulli N) hle
  have h2 := qLe_add_right (qNeg qOne) h1
  rw [qAdd_comm qOne (qMul (qOfNat N) eps), qAdd_assoc, qAdd_neg, qAdd_zero] at h2
  have h3 := qLe_mul_nonneg_right h2 (qInv_nonneg heps_nn heps_ne)
  rw [qMul_assoc, qMul_inv eps heps_ne, qMul_one] at h3
  exact hN h3

/-! ## 4. Proof of Part 2: Non-Compact Unitary Phenomenon on `c₀₀(ℤ × ℤ)` -/

private theorem finSum_qAdd_add :
    ∀ {n : Nat} (f g : Fin n → RatQ),
      finSum qZero qAdd (fun i => qAdd (f i) (g i)) =
      qAdd (finSum qZero qAdd f) (finSum qZero qAdd g)
  | 0, _, _ => (qZero_add qZero).symm
  | n + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_qAdd_add (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    rw [qAdd_assoc, qAdd_assoc]
    congr 1
    rw [← qAdd_assoc, qAdd_comm (finSum qZero qAdd (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)),
        qAdd_assoc]

private theorem finSum_qAdd_congr :
    ∀ {n : Nat} {f g : Fin n → RatQ}, (∀ i : Fin n, f i = g i) →
      finSum qZero qAdd f = finSum qZero qAdd g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    dsimp only [finSum]
    rw [finSum_qAdd_congr (fun i : Fin n => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
        h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_qAdd_split (a : Nat) :
    ∀ (b : Nat) (f : Fin (a + b) → RatQ),
      finSum qZero qAdd f =
      qAdd (finSum qZero qAdd (fun i : Fin a => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩))
           (finSum qZero qAdd (fun j : Fin b => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩))
  | 0, f => by
    dsimp only [finSum]
    rw [qAdd_zero]
    rfl
  | b + 1, f => by
    have hih := finSum_qAdd_split a b (fun i : Fin (a + b) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    dsimp only [finSum]
    have h1 : finSum qZero qAdd (fun i : Fin (a + b) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        qAdd (finSum qZero qAdd (fun i : Fin a => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a (b + 1))⟩))
             (finSum qZero qAdd (fun j : Fin b => f ⟨a + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 a)⟩)) :=
      hih
    rw [← qAdd_assoc]
    exact congrArg (fun x => qAdd x (f ⟨a + b, Nat.lt_succ_self (a + b)⟩)) h1

private theorem finSum_qAdd_cast {m n : Nat} (h : m = n) (f : Fin m → RatQ) (g : Fin n → RatQ)
    (hfg : ∀ (i : Fin m) (j : Fin n), i.1 = j.1 → f i = g j) :
    finSum qZero qAdd f = finSum qZero qAdd g := by
  subst h
  exact finSum_qAdd_congr (fun i => hfg i i rfl)

private theorem finSum_qAdd_zero :
    ∀ {n : Nat} (f : Fin n → RatQ), (∀ i : Fin n, f i = qZero) →
      finSum qZero qAdd f = qZero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp only [finSum]
    rw [finSum_qAdd_zero (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
        h ⟨n, Nat.lt_succ_self n⟩, qZero_add]

private theorem finSum_qAdd_single :
    ∀ {n : Nat} (i₀ : Fin n) (f : Fin n → RatQ),
      (∀ i : Fin n, i ≠ i₀ → f i = qZero) →
      finSum qZero qAdd f = f i₀
  | 0, i₀, _, _ => Fin.elim0 i₀
  | n + 1, i₀, f, h => by
    dsimp only [finSum]
    by_cases hlast : i₀.1 = n
    · have hi₀ : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [finSum_qAdd_zero (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (fun heq => by
              have : i.1 = i₀.1 := congrArg Fin.val heq
              omega)),
          qZero_add, hi₀]
    · have hlt : i₀.1 < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i₀ := fun heq => by
        have : n = i₀.1 := congrArg Fin.val heq
        exact hlast this.symm
      rw [h ⟨n, Nat.lt_succ_self n⟩ hne, qAdd_zero]
      exact finSum_qAdd_single ⟨i₀.1, hlt⟩ (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i hi => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (fun heq => by have hv : i.1 = i₀.1 := congrArg Fin.val heq; exact hi (Fin.ext hv)))

private theorem finSum_shift_1d (h : Int → RatQ) (B K : Nat) (k : Int)
    (hk : k.natAbs ≤ K) (hv : ∀ x : Int, B < x.natAbs → h x = qZero) :
    finSum qZero qAdd (fun i : Fin (2 * (B + K) + 1) =>
      h (Int.ofNat i.1 - Int.ofNat (B + K) - k)) =
    finSum qZero qAdd (fun i : Fin (2 * B + 1) =>
      h (Int.ofNat i.1 - Int.ofNat B)) := by
  let L : Nat := (Int.ofNat K + k).toNat
  have hL_eq : (L : Int) = (K : Int) + k := by
    dsimp only [L]
    simp only [Int.ofNat_eq_natCast]
    have hnn : 0 ≤ (K : Int) + k := by omega
    exact Int.toNat_of_nonneg hnn
  have hL_le : L ≤ 2 * K := by omega
  let R : Nat := 2 * K - L
  have htot : (L + (2 * B + 1)) + R = 2 * (B + K) + 1 := by omega
  let F : Fin ((L + (2 * B + 1)) + R) → RatQ := fun i =>
    h (Int.ofNat i.1 - Int.ofNat (B + K) - k)
  have hcast : finSum qZero qAdd (fun i : Fin (2 * (B + K) + 1) =>
        h (Int.ofNat i.1 - Int.ofNat (B + K) - k)) =
      finSum qZero qAdd F :=
    finSum_qAdd_cast htot.symm _ F (fun i j hij => by dsimp only [F]; rw [hij])
  rw [hcast, finSum_qAdd_split (L + (2 * B + 1)) R F,
      finSum_qAdd_split L (2 * B + 1)]
  have hleft : finSum qZero qAdd (fun i : Fin L =>
      F ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right L (2 * B + 1)))
        (Nat.le_add_right (L + (2 * B + 1)) R)⟩) = qZero := by
    apply finSum_qAdd_zero
    intro i
    dsimp only [F]
    apply hv
    simp only [Int.ofNat_eq_natCast]
    omega
  have hright : finSum qZero qAdd (fun j : Fin R =>
      F ⟨(L + (2 * B + 1)) + j.1, Nat.add_lt_add_left j.2 (L + (2 * B + 1))⟩) = qZero := by
    apply finSum_qAdd_zero
    intro j
    dsimp only [F]
    apply hv
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [hleft, hright, qZero_add, qAdd_zero]
  apply finSum_qAdd_congr
  intro j
  dsimp only [F]
  have harg : Int.ofNat (L + j.1) - Int.ofNat (B + K) - k = Int.ofNat j.1 - Int.ofNat B := by
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [harg]

private theorem boxSum_shift_eq (g : Int × Int → RatQ) (B K : Nat) (k : Int)
    (hk : k.natAbs ≤ K) (hv : VanishesOutside g B) :
    boxSum (fun p => g (p.1 - k, p.2 - k)) (B + K) = boxSum g B := by
  unfold boxSum
  have hinner : ∀ i : Fin (2 * (B + K) + 1),
      finSum qZero qAdd (fun j : Fin (2 * (B + K) + 1) =>
        g (Int.ofNat i.1 - Int.ofNat (B + K) - k, Int.ofNat j.1 - Int.ofNat (B + K) - k)) =
      finSum qZero qAdd (fun j : Fin (2 * B + 1) =>
        g (Int.ofNat i.1 - Int.ofNat (B + K) - k, Int.ofNat j.1 - Int.ofNat B)) := by
    intro i
    exact finSum_shift_1d (fun y => g (Int.ofNat i.1 - Int.ofNat (B + K) - k, y)) B K k hk
      (fun y hy => hv _ (Or.inr hy))
  rw [finSum_qAdd_congr hinner]
  exact finSum_shift_1d
    (fun x => finSum qZero qAdd (fun j : Fin (2 * B + 1) => g (x, Int.ofNat j.1 - Int.ofNat B)))
    B K k hk
    (fun x hx => finSum_qAdd_zero _ (fun j => hv _ (Or.inl hx)))

private theorem boxSum_add (g₁ g₂ : Int × Int → RatQ) (B : Nat) :
    boxSum (fun p => qAdd (g₁ p) (g₂ p)) B = qAdd (boxSum g₁ B) (boxSum g₂ B) := by
  unfold boxSum
  rw [← finSum_qAdd_add]
  apply finSum_qAdd_congr
  intro i
  exact finSum_qAdd_add _ _

private theorem boxSum_congr {g₁ g₂ : Int × Int → RatQ} (B : Nat) (h : ∀ p, g₁ p = g₂ p) :
    boxSum g₁ B = boxSum g₂ B := by
  unfold boxSum
  apply finSum_qAdd_congr
  intro i
  apply finSum_qAdd_congr
  intro j
  exact h _

private theorem boxSum_single (p₀ : Int × Int) (v : RatQ) (B : Nat)
    (hx : p₀.1.natAbs ≤ B) (hy : p₀.2.natAbs ≤ B) :
    boxSum (fun p => if p₀ = p then v else qZero) B = v := by
  unfold boxSum
  let ix : Nat := (p₀.1 + Int.ofNat B).toNat
  let iy : Nat := (p₀.2 + Int.ofNat B).toNat
  have hix_eq : (ix : Int) = p₀.1 + (B : Int) := by
    dsimp only [ix]; simp only [Int.ofNat_eq_natCast]; exact Int.toNat_of_nonneg (by omega)
  have hiy_eq : (iy : Int) = p₀.2 + (B : Int) := by
    dsimp only [iy]; simp only [Int.ofNat_eq_natCast]; exact Int.toNat_of_nonneg (by omega)
  have hix_lt : ix < 2 * B + 1 := by omega
  have hiy_lt : iy < 2 * B + 1 := by omega
  rw [finSum_qAdd_single ⟨ix, hix_lt⟩]
  · rw [finSum_qAdd_single ⟨iy, hiy_lt⟩]
    · have hp : p₀ = (Int.ofNat ix - Int.ofNat B, Int.ofNat iy - Int.ofNat B) :=
        Prod.ext (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
      simp only [hp, ↓reduceIte]
    · intro j hj
      have hne : p₀ ≠ (Int.ofNat ix - Int.ofNat B, Int.ofNat j.1 - Int.ofNat B) := by
        intro heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h2
        apply hj
        apply Fin.ext
        dsimp only
        simp only [Int.ofNat_eq_natCast] at h2
        omega
      simp only [hne, ↓reduceIte]
  · intro i hi
    apply finSum_qAdd_zero
    intro j
    have hne : p₀ ≠ (Int.ofNat i.1 - Int.ofNat B, Int.ofNat j.1 - Int.ofNat B) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      dsimp only at h1
      apply hi
      apply Fin.ext
      dsimp only
      simp only [Int.ofNat_eq_natCast] at h1
      omega
    simp only [hne, ↓reduceIte]

private def listBound : List ((Int × Int) × RatQ) → Nat
  | [] => 0
  | ((x, y), _) :: t => max (max x.natAbs y.natAbs) (listBound t)

private theorem evalRaw_zero_outside :
    ∀ (l : List ((Int × Int) × RatQ)) (p : Int × Int),
      listBound l < p.1.natAbs ∨ listBound l < p.2.natAbs → evalRaw l p = qZero
  | [], _, _ => rfl
  | ((x, y), _) :: t, (px, py), h => by
    dsimp only [evalRaw, listBound] at h ⊢
    have hne : (x, y) ≠ (px, py) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      omega
    simp only [hne, ↓reduceIte]
    apply evalRaw_zero_outside t (px, py)
    omega

private theorem evalRaw_act_eq (k : Int) (l : List ((Int × Int) × RatQ)) (p : Int × Int) :
    evalRaw (l.map (fun kv => ((kv.1.1 + k, kv.1.2 + k), kv.2))) p =
    evalRaw l (p.1 - k, p.2 - k) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨x, y⟩, v⟩
    dsimp only [List.map, evalRaw]
    have hiff : (x + k, y + k) = p ↔ (x, y) = (p.1 - k, p.2 - k) := by
      rcases p with ⟨px, py⟩
      constructor
      · intro h
        exact Prod.ext (by have := congrArg Prod.fst h; dsimp only at this; omega)
                       (by have := congrArg Prod.snd h; dsimp only at this; omega)
      · intro h
        exact Prod.ext (by have := congrArg Prod.fst h; dsimp only at this; omega)
                       (by have := congrArg Prod.snd h; dsimp only at this; omega)
    by_cases h : (x + k, y + k) = p
    · have h' : (x, y) = (p.1 - k, p.2 - k) := hiff.mp h
      simp only [h, h', ↓reduceIte, ih]
    · have h' : (x, y) ≠ (p.1 - k, p.2 - k) := fun h2 => h (hiff.mpr h2)
      simp only [h, h', ↓reduceIte, ih]

private theorem evalRaw_append_eq (l₁ l₂ : List ((Int × Int) × RatQ)) (p : Int × Int) :
    evalRaw (l₁ ++ l₂) p = qAdd (evalRaw l₁ p) (evalRaw l₂ p) := by
  induction l₁ with
  | nil => exact (qZero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨q, v⟩
    dsimp only [List.cons_append, evalRaw]
    by_cases h : q = p
    · simp only [h, ↓reduceIte, ih, qAdd_assoc]
    · simp only [h, ↓reduceIte, ih]

private theorem evalRaw_smul_eq (c : RatQ) (l : List ((Int × Int) × RatQ)) (p : Int × Int) :
    evalRaw (l.map (fun kv => (kv.1, qMul c kv.2))) p = qMul c (evalRaw l p) := by
  induction l with
  | nil => exact (qMul_zero c).symm
  | cons hd tl ih =>
    rcases hd with ⟨q, v⟩
    dsimp only [List.map, evalRaw]
    by_cases h : q = p
    · simp only [h, ↓reduceIte, ih, qLeft_distrib]
    · simp only [h, ↓reduceIte, ih]

private theorem fsEval_act (k : Int) (f : FinSupp2) (p : Int × Int) :
    fsEval (finSupp2Rep.act k f) p = fsEval f (p.1 - k, p.2 - k) := by
  induction f using Quot.ind with
  | _ l => exact evalRaw_act_eq k l p

private theorem fsEval_add (f g : FinSupp2) (p : Int × Int) :
    fsEval (finSupp2Rep.add f g) p = qAdd (fsEval f p) (fsEval g p) := by
  induction f using Quot.ind with
  | _ l₁ =>
    induction g using Quot.ind with
    | _ l₂ => exact evalRaw_append_eq l₁ l₂ p

private theorem fsEval_smul (c : RatQ) (f : FinSupp2) (p : Int × Int) :
    fsEval (finSupp2Rep.smul c f) p = qMul c (fsEval f p) := by
  induction f using Quot.ind with
  | _ l => exact evalRaw_smul_eq c l p

private theorem part2_unitary (k : Int) (f : FinSupp2) (s : RatQ)
    (hs : IsNormSq f s) : IsNormSq (finSupp2Rep.act k f) s := by
  rcases hs with ⟨B, hv, hsEq⟩
  refine ⟨B + k.natAbs, ?_, ?_⟩
  · intro p hp
    dsimp only
    have hact := fsEval_act k f p
    rw [hact]
    apply hv
    omega
  · rw [hsEq]
    have hcongr : boxSum (fun p => qMul (fsEval (finSupp2Rep.act k f) p)
          (fsEval (finSupp2Rep.act k f) p)) (B + k.natAbs) =
        boxSum (fun p => qMul (fsEval f (p.1 - k, p.2 - k))
          (fsEval f (p.1 - k, p.2 - k))) (B + k.natAbs) :=
      boxSum_congr (B + k.natAbs) (fun p => by rw [fsEval_act])
    rw [hcongr]
    exact (boxSum_shift_eq (fun p => qMul (fsEval f p) (fsEval f p)) B k.natAbs k (Nat.le_refl _) hv).symm

private theorem part2_normSq_exists (f : FinSupp2) : ∃ s : RatQ, IsNormSq f s := by
  induction f using Quot.ind with
  | _ l =>
    refine ⟨boxSum (fun p => qMul (fsEval (Quot.mk finSuppEq l) p)
        (fsEval (Quot.mk finSuppEq l) p)) (listBound l), listBound l, ?_, rfl⟩
    intro p hp
    change qMul (evalRaw l p) (evalRaw l p) = qZero
    rw [evalRaw_zero_outside l p hp, qZero_mul]

private theorem charRep_irreducible (lam : RatQ) (hlam : lam ≠ qZero) :
    IsIrreducible (charRep lam hlam) := by
  refine ⟨⟨qOne, ratKField.zero_ne_one.symm⟩, fun S => ?_⟩
  by_cases h1 : S.mem qOne
  · right
    intro x
    have hx := S.smul_mem x h1
    change S.mem (qMul x qOne) at hx
    rw [qMul_one] at hx
    exact hx
  · left
    intro x hx
    by_cases hx0 : x = qZero
    · exact hx0
    · exfalso
      have h2 := S.smul_mem (qInv x) hx
      change S.mem (qMul (qInv x) x) at h2
      rw [qInv_mul x hx0] at h2
      exact h1 h2

private theorem charRep_schur (lam : RatQ) (hlam : lam ≠ qZero) :
    HasSchur (charRep lam hlam) := by
  intro T
  refine ⟨T.fn qOne, fun x => ?_⟩
  have h := T.map_smul x qOne
  change T.fn (qMul x qOne) = qMul x (T.fn qOne) at h
  rw [qMul_one, qMul_comm] at h
  exact h

private def evalInterRaw (lam : RatQ) : List ((Int × Int) × RatQ) → RatQ
  | [] => qZero
  | ((x, _), v) :: t => qAdd (qMul v (qPow lam x)) (evalInterRaw lam t)

private theorem evalInterRaw_eq_boxSum (lam : RatQ) :
    ∀ (l : List ((Int × Int) × RatQ)) (B : Nat), listBound l ≤ B →
      evalInterRaw lam l = boxSum (fun p => qMul (evalRaw l p) (qPow lam p.1)) B
  | [], B, _ => by
    dsimp only [evalInterRaw]
    unfold boxSum
    exact (finSum_qAdd_zero _ (fun _ => finSum_qAdd_zero _ (fun _ => qZero_mul _))).symm
  | ((x, y), v) :: t, B, hB => by
    dsimp only [evalInterRaw, listBound] at hB ⊢
    have hBt : listBound t ≤ B := by omega
    have hx : x.natAbs ≤ B := by omega
    have hy : y.natAbs ≤ B := by omega
    rw [evalInterRaw_eq_boxSum lam t B hBt]
    have hsplit : (fun p : Int × Int => qMul (evalRaw (((x, y), v) :: t) p) (qPow lam p.1)) =
        (fun p : Int × Int =>
          qAdd (if (x, y) = p then qMul v (qPow lam p.1) else qZero)
               (qMul (evalRaw t p) (qPow lam p.1))) := by
      funext p
      dsimp only [evalRaw]
      by_cases hp : (x, y) = p
      · simp only [hp, ↓reduceIte, qRight_distrib]
      · simp only [hp, ↓reduceIte, qZero_add]
    rw [hsplit, boxSum_add]
    congr 1
    have hsing : boxSum (fun p => if (x, y) = p then qMul v (qPow lam p.1) else qZero) B =
        boxSum (fun p => if (x, y) = p then qMul v (qPow lam x) else qZero) B := by
      apply boxSum_congr
      intro p
      by_cases hp : (x, y) = p
      · subst hp; simp only [↓reduceIte]
      · simp only [hp, ↓reduceIte]
    rw [hsing, boxSum_single (x, y) (qMul v (qPow lam x)) B hx hy]

private theorem evalInterRaw_append (lam : RatQ) (l₁ l₂ : List ((Int × Int) × RatQ)) :
    evalInterRaw lam (l₁ ++ l₂) = qAdd (evalInterRaw lam l₁) (evalInterRaw lam l₂) := by
  induction l₁ with
  | nil => exact (qZero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨⟨x, y⟩, v⟩
    dsimp only [List.cons_append, evalInterRaw]
    rw [ih, qAdd_assoc]

private theorem evalInterRaw_smul (lam c : RatQ) (l : List ((Int × Int) × RatQ)) :
    evalInterRaw lam (l.map (fun kv => (kv.1, qMul c kv.2))) = qMul c (evalInterRaw lam l) := by
  induction l with
  | nil => exact (qMul_zero c).symm
  | cons hd tl ih =>
    rcases hd with ⟨⟨x, y⟩, v⟩
    dsimp only [List.map, evalInterRaw]
    rw [ih, qLeft_distrib, qMul_assoc]

private theorem evalInterRaw_act (lam : RatQ) (hlam : lam ≠ qZero) (k : Int)
    (l : List ((Int × Int) × RatQ)) :
    evalInterRaw lam (l.map (fun kv => ((kv.1.1 + k, kv.1.2 + k), kv.2))) =
    qMul (qPow lam k) (evalInterRaw lam l) := by
  induction l with
  | nil => exact (qMul_zero _).symm
  | cons hd tl ih =>
    rcases hd with ⟨⟨x, y⟩, v⟩
    dsimp only [List.map, evalInterRaw]
    rw [ih, qPow_add lam hlam x k, qLeft_distrib]
    congr 1
    rw [qMul_comm (qPow lam x) (qPow lam k), ← qMul_assoc,
        qMul_comm v (qPow lam k), qMul_assoc]

private theorem part2_nonzero_intertwiner (lam : RatQ) (hlam : lam ≠ qZero) :
    ∃ T : Intertwiner finSupp2Rep (charRep lam hlam), ∃ f : FinSupp2, T.fn f ≠ qZero := by
  let fn : FinSupp2 → RatQ :=
    Quot.lift (evalInterRaw lam) (fun l₁ l₂ h => by
      let B := max (listBound l₁) (listBound l₂)
      rw [evalInterRaw_eq_boxSum lam l₁ B (Nat.le_max_left _ _),
          evalInterRaw_eq_boxSum lam l₂ B (Nat.le_max_right _ _)]
      exact boxSum_congr B (fun p => by rw [h p]))
  let T : Intertwiner finSupp2Rep (charRep lam hlam) :=
    { fn := fn
      map_add := fun f g => by
        induction f using Quot.ind with
        | _ l₁ =>
          induction g using Quot.ind with
          | _ l₂ => exact evalInterRaw_append lam l₁ l₂
      map_smul := fun c f => by
        induction f using Quot.ind with
        | _ l => exact evalInterRaw_smul lam c l
      map_act := fun k f => by
        induction f using Quot.ind with
        | _ l => exact evalInterRaw_act lam hlam k l }
  refine ⟨T, Quot.mk finSuppEq [((0, 0), qOne)], ?_⟩
  change qAdd (qMul qOne qOne) qZero ≠ qZero
  rw [qOne_mul, qAdd_zero]
  exact ratKField.zero_ne_one.symm

private theorem isNormSq_add_disjoint {f g : FinSupp2} {s₁ s₂ : RatQ}
    (hf : IsNormSq f s₁) (hg : IsNormSq g s₂)
    (hdisj : ∀ p : Int × Int, fsEval f p = qZero ∨ fsEval g p = qZero) :
    IsNormSq (finSupp2Rep.add f g) (qAdd s₁ s₂) := by
  rcases hf with ⟨B₁, hv₁, hs₁⟩
  rcases hg with ⟨B₂, hv₂, hs₂⟩
  let B := B₁ + B₂
  have hs₁' : s₁ = boxSum (fun p => qMul (fsEval f p) (fsEval f p)) B := by
    rw [hs₁]
    have h := boxSum_shift_eq (fun p => qMul (fsEval f p) (fsEval f p)) B₁ B₂ 0 (Nat.zero_le _) hv₁
    have hcongr : boxSum (fun p => qMul (fsEval f (p.1 - 0, p.2 - 0))
          (fsEval f (p.1 - 0, p.2 - 0))) (B₁ + B₂) =
        boxSum (fun p => qMul (fsEval f p) (fsEval f p)) (B₁ + B₂) :=
      boxSum_congr (B₁ + B₂) (fun p => by rw [Int.sub_zero, Int.sub_zero])
    rw [hcongr] at h
    exact h.symm
  have hs₂' : s₂ = boxSum (fun p => qMul (fsEval g p) (fsEval g p)) B := by
    rw [hs₂]
    have h := boxSum_shift_eq (fun p => qMul (fsEval g p) (fsEval g p)) B₂ B₁ 0 (Nat.zero_le _) hv₂
    have hcongr : boxSum (fun p => qMul (fsEval g (p.1 - 0, p.2 - 0))
          (fsEval g (p.1 - 0, p.2 - 0))) (B₂ + B₁) =
        boxSum (fun p => qMul (fsEval g p) (fsEval g p)) (B₂ + B₁) :=
      boxSum_congr (B₂ + B₁) (fun p => by rw [Int.sub_zero, Int.sub_zero])
    rw [hcongr] at h
    have hcomm : B₂ + B₁ = B := Nat.add_comm B₂ B₁
    rw [hcomm] at h
    exact h.symm
  have hpt : ∀ p : Int × Int,
      qMul (fsEval (finSupp2Rep.add f g) p) (fsEval (finSupp2Rep.add f g) p) =
      qAdd (qMul (fsEval f p) (fsEval f p)) (qMul (fsEval g p) (fsEval g p)) := by
    intro p
    rw [fsEval_add]
    rcases hdisj p with hfp | hgp
    · rw [hfp, qZero_add, qZero_mul, qZero_add]
    · rw [hgp, qAdd_zero, qZero_mul, qAdd_zero]
  refine ⟨B, ?_, ?_⟩
  · intro p hp
    dsimp only
    rw [hpt p]
    have h1 : qMul (fsEval f p) (fsEval f p) = qZero := hv₁ p (by omega)
    have h2 : qMul (fsEval g p) (fsEval g p) = qZero := hv₂ p (by omega)
    rw [h1, h2, qZero_add]
  · rw [hs₁', hs₂', ← boxSum_add]
    exact (boxSum_congr B hpt).symm

private theorem isNormSq_smul_unit {c : RatQ} (hc : qMul c c = qOne)
    {f : FinSupp2} {s : RatQ} (hf : IsNormSq f s) :
    IsNormSq (finSupp2Rep.smul c f) s := by
  rcases hf with ⟨B, hv, hs⟩
  have hpt : ∀ p : Int × Int,
      qMul (fsEval (finSupp2Rep.smul c f) p) (fsEval (finSupp2Rep.smul c f) p) =
      qMul (fsEval f p) (fsEval f p) := by
    intro p
    rw [fsEval_smul]
    calc qMul (qMul c (fsEval f p)) (qMul c (fsEval f p))
      _ = qMul (qMul c c) (qMul (fsEval f p) (fsEval f p)) := by
            rw [qMul_assoc, ← qMul_assoc (fsEval f p), qMul_comm (fsEval f p) c,
                qMul_assoc, ← qMul_assoc c]
      _ = qMul qOne (qMul (fsEval f p) (fsEval f p)) := by rw [hc]
      _ = qMul (fsEval f p) (fsEval f p) := qOne_mul _
  refine ⟨B, fun p hp => by dsimp only; rw [hpt p]; exact hv p hp, ?_⟩
  rw [hs]
  exact (boxSum_congr B hpt).symm

private def partialSum (mkTerm : Nat → FinSupp2) : Nat → FinSupp2
  | 0 => finSupp2Rep.zero
  | n + 1 => finSupp2Rep.add (partialSum mkTerm n) (mkTerm n)

private theorem part2_no_l2_bounded (lam : RatQ) (hlam : lam ≠ qZero)
    (S : Intertwiner finSupp2Rep (charRep lam hlam)) (hbdd : IsL2Bounded S)
    (f : FinSupp2) : S.fn f = qZero := by
  by_cases hf0 : S.fn f = qZero
  · exact hf0
  · exfalso
    rcases hbdd with ⟨C, hC⟩
    rcases part2_normSq_exists f with ⟨s, hs⟩
    let a : RatQ := S.fn f
    have ha_ne : a ≠ qZero := hf0
    have ha2_ne : qMul a a ≠ qZero := qMul_ne_zero ha_ne ha_ne
    have ha2_nn : qLe qZero (qMul a a) := qSq_nonneg a
    let u : RatQ := qMul lam lam
    have hu_ne : u ≠ qZero := qMul_ne_zero hlam hlam
    have hu_nn : qLe qZero u := qSq_nonneg lam
    by_cases hu1 : u = qOne
    · -- Case 2: λ² = 1 (unitary characters λ = ±1): disjointly-supported translates
      have hpow_sq : ∀ k : Int, qMul (qPow lam k) (qPow lam k) = qOne := by
        intro k
        have hnat : ∀ (x : RatQ) (n : Nat), qMul x x = qOne →
            qMul (qNatPow x n) (qNatPow x n) = qOne := by
          intro x n hx
          induction n with
          | zero => exact qOne_mul qOne
          | succ n ih =>
            dsimp only [qNatPow]
            calc qMul (qMul (qNatPow x n) x) (qMul (qNatPow x n) x)
              _ = qMul (qMul (qNatPow x n) (qNatPow x n)) (qMul x x) := by
                    rw [qMul_assoc, ← qMul_assoc x, qMul_comm x (qNatPow x n),
                        qMul_assoc, ← qMul_assoc (qNatPow x n)]
              _ = qMul qOne qOne := by rw [ih, hx]
              _ = qOne := qOne_mul qOne
        cases k with
        | ofNat n => exact hnat lam n hu1
        | negSucc n =>
          have hinv_sq : qMul (qInv lam) (qInv lam) = qOne := by
            have h1 : qMul (qMul (qInv lam) (qInv lam)) (qMul lam lam) = qOne := by
              rw [qMul_assoc, ← qMul_assoc (qInv lam) lam, qInv_mul lam hlam,
                  qOne_mul, qInv_mul lam hlam]
            change qMul lam lam = qOne at hu1
            rw [hu1, qMul_one] at h1
            exact h1
          exact hnat (qInv lam) (n + 1) hinv_sq
      -- Get a bounding box B for f itself
      rcases (by
        induction f using Quot.ind with
        | _ l => exact ⟨listBound l, fun p hp => evalRaw_zero_outside l p hp⟩
        : ∃ B : Nat, ∀ p : Int × Int, B < p.1.natAbs ∨ B < p.2.natAbs → fsEval f p = qZero) with ⟨B, hBf⟩
      let step : Nat := 2 * B + 1
      let mkTerm : Nat → FinSupp2 := fun j =>
        finSupp2Rep.smul (qPow lam (Int.ofNat (j * step)))
          (finSupp2Rep.act (Int.ofNat (j * step)) f)

      have hterm_supp : ∀ (j : Nat) (p : Int × Int),
          fsEval (mkTerm j) p ≠ qZero →
          Int.ofNat (j * step) - Int.ofNat B ≤ p.1 ∧ p.1 ≤ Int.ofNat (j * step) + Int.ofNat B := by
        intro j p hne
        dsimp only [mkTerm] at hne
        rw [fsEval_smul, fsEval_act] at hne
        have hfne : fsEval f (p.1 - Int.ofNat (j * step), p.2 - Int.ofNat (j * step)) ≠ qZero := by
          intro hz
          apply hne
          rw [hz, qMul_zero]
        by_cases hbd : B < (p.1 - Int.ofNat (j * step)).natAbs
        · exact absurd (hBf _ (Or.inl hbd)) hfne
        · simp only [Int.ofNat_eq_natCast] at hbd ⊢; omega
      have hps_supp : ∀ (n : Nat) (p : Int × Int),
          Int.ofNat (n * step) - Int.ofNat B ≤ p.1 → fsEval (partialSum mkTerm n) p = qZero := by
        intro n
        induction n with
        | zero => intro _ _; rfl
        | succ n ih =>
          intro p hp
          dsimp only [partialSum]
          rw [fsEval_add]
          have h1 : fsEval (partialSum mkTerm n) p = qZero := ih p (by
            have : n * step ≤ (n + 1) * step := Nat.mul_le_mul_right step (Nat.le_succ n)
            simp only [Int.ofNat_eq_natCast] at hp ⊢; omega)
          have h2 : fsEval (mkTerm n) p = qZero := by
            by_cases hnz : fsEval (mkTerm n) p = qZero
            · exact hnz
            · exfalso
              have hbd := hterm_supp n p hnz
              have hstep_eq : (n + 1) * step = n * step + (2 * B + 1) := by
                rw [Nat.succ_mul]
              simp only [Int.ofNat_eq_natCast] at hp hbd; omega
          rw [h1, h2, qZero_add]
      have hps_val : ∀ n : Nat, S.fn (partialSum mkTerm n) = qMul (qOfNat n) a := by
        intro n
        induction n with
        | zero =>
          dsimp only [partialSum]
          have h0 : qOfNat 0 = qZero := rfl
          rw [h0, qZero_mul]
          exact inter_map_zero S
        | succ n ih =>
          dsimp only [partialSum, mkTerm]
          have hact := S.map_act (Int.ofNat (n * step)) f
          rw [S.map_add, ih, S.map_smul, hact]
          change qAdd (qMul (qOfNat n) a)
            (qMul (qPow lam (Int.ofNat (n * step))) (qMul (qPow lam (Int.ofNat (n * step))) a)) =
            qMul (qOfNat (n + 1)) a
          rw [← qMul_assoc, hpow_sq, qOne_mul, qOfNat_add n 1, qRight_distrib]
          have hone : qOfNat 1 = qOne := rfl
          rw [hone, qOne_mul]
      have hps_norm : ∀ n : Nat, IsNormSq (partialSum mkTerm n) (qMul (qOfNat n) s) := by
        intro n
        induction n with
        | zero =>
          dsimp only [partialSum]
          have h0 : qOfNat 0 = qZero := rfl
          rw [h0, qZero_mul]
          refine ⟨0, fun _ _ => qZero_mul _, ?_⟩
          unfold boxSum
          exact (finSum_qAdd_zero _ (fun _ => finSum_qAdd_zero _ (fun _ => qZero_mul _))).symm
        | succ n ih =>
          dsimp only [partialSum]
          have hterm_ns : IsNormSq (mkTerm n) s :=
            isNormSq_smul_unit (hpow_sq _) (part2_unitary _ f s hs)
          have hdisj : ∀ p : Int × Int, fsEval (partialSum mkTerm n) p = qZero ∨ fsEval (mkTerm n) p = qZero := by
            intro p
            by_cases hp : Int.ofNat (n * step) - Int.ofNat B ≤ p.1
            · exact Or.inl (hps_supp n p hp)
            · right
              by_cases hnz : fsEval (mkTerm n) p = qZero
              · exact hnz
              · exfalso
                have hbd := hterm_supp n p hnz
                simp only [Int.ofNat_eq_natCast] at hp hbd; omega
          have hadd := isNormSq_add_disjoint ih hterm_ns hdisj
          have hmul : qAdd (qMul (qOfNat n) s) s = qMul (qOfNat (n + 1)) s := by
            rw [qOfNat_add n 1, qRight_distrib]
            have hone : qOfNat 1 = qOne := rfl
            rw [hone, qOne_mul]
          rw [hmul] at hadd
          exact hadd
      rcases qArchimedean (qMul (qMul C s) (qInv (qMul a a))) with ⟨N, hNpos, hN⟩
      have hbdN := hC (partialSum mkTerm N) (qMul (qOfNat N) s) (hps_norm N)
      rw [hps_val N] at hbdN
      have hNne : qOfNat N ≠ qZero := qOfNat_ne_zero hNpos
      have hNnn : qLe qZero (qOfNat N) := by
        change 0 * 1 ≤ (N : Int) * 1; omega
      have hstep1 := qLe_mul_nonneg_right hbdN (qInv_nonneg hNnn hNne)
      have hstep2 := qLe_mul_nonneg_right hstep1 (qInv_nonneg ha2_nn ha2_ne)
      have hlhs : qMul (qMul (qMul (qMul (qOfNat N) a) (qMul (qOfNat N) a)) (qInv (qOfNat N)))
          (qInv (qMul a a)) = qOfNat N := by
        have hsq : qMul (qMul (qOfNat N) a) (qMul (qOfNat N) a) =
            qMul (qMul (qOfNat N) (qOfNat N)) (qMul a a) := by
          rw [qMul_assoc, ← qMul_assoc a, qMul_comm a (qOfNat N),
              qMul_assoc, ← qMul_assoc (qOfNat N)]
        rw [hsq, qMul_assoc (qMul (qOfNat N) (qOfNat N)) (qMul a a) (qInv (qOfNat N)),
            qMul_comm (qMul a a) (qInv (qOfNat N)),
            ← qMul_assoc (qMul (qOfNat N) (qOfNat N)) (qInv (qOfNat N)) (qMul a a),
            qMul_assoc (qOfNat N) (qOfNat N) (qInv (qOfNat N)),
            qMul_inv (qOfNat N) hNne, qMul_one,
            qMul_assoc (qOfNat N) (qMul a a) (qInv (qMul a a)),
            qMul_inv (qMul a a) ha2_ne, qMul_one]
      have hrhs : qMul (qMul (qMul C (qMul (qOfNat N) s)) (qInv (qOfNat N))) (qInv (qMul a a)) =
          qMul (qMul C s) (qInv (qMul a a)) := by
        congr 1
        calc qMul (qMul C (qMul (qOfNat N) s)) (qInv (qOfNat N))
          _ = qMul (qMul C s) (qMul (qOfNat N) (qInv (qOfNat N))) := by
                rw [qMul_comm (qOfNat N) s, ← qMul_assoc C s (qOfNat N), qMul_assoc]
          _ = qMul (qMul C s) qOne := by rw [qMul_inv (qOfNat N) hNne]
          _ = qMul C s := qMul_one _
      rw [hlhs, hrhs] at hstep2
      exact hN hstep2
    · -- Case 1: λ² ≠ 1: geometric growth along k = +n (if λ² > 1) or k = -(n+1) (if λ² < 1)
      have hnat_sq : ∀ (x : RatQ) (n : Nat),
          qMul (qNatPow x n) (qNatPow x n) = qNatPow (qMul x x) n := by
        intro x n
        induction n with
        | zero => exact qOne_mul qOne
        | succ n ih =>
          dsimp only [qNatPow]
          calc qMul (qMul (qNatPow x n) x) (qMul (qNatPow x n) x)
            _ = qMul (qMul (qNatPow x n) (qNatPow x n)) (qMul x x) := by
                  rw [qMul_assoc, ← qMul_assoc x, qMul_comm x (qNatPow x n),
                      qMul_assoc, ← qMul_assoc (qNatPow x n)]
            _ = qMul (qNatPow (qMul x x) n) (qMul x x) := by rw [ih]
      rcases qLe_total qOne u with hge | hle
      · -- Subcase 1a: u > 1
        rcases qGeom_unbounded hge hu1 (qMul (qMul C s) (qInv (qMul a a))) with ⟨n, hn⟩
        have hbd := hC (finSupp2Rep.act (Int.ofNat n) f) s (part2_unitary (Int.ofNat n) f s hs)
        have hact := S.map_act (Int.ofNat n) f
        rw [hact] at hbd
        change qLe (qMul (qMul (qNatPow lam n) a) (qMul (qNatPow lam n) a)) (qMul C s) at hbd
        have hlhs : qMul (qMul (qNatPow lam n) a) (qMul (qNatPow lam n) a) =
            qMul (qNatPow u n) (qMul a a) := by
          calc qMul (qMul (qNatPow lam n) a) (qMul (qNatPow lam n) a)
            _ = qMul (qMul (qNatPow lam n) (qNatPow lam n)) (qMul a a) := by
                  rw [qMul_assoc, ← qMul_assoc a, qMul_comm a (qNatPow lam n),
                      qMul_assoc, ← qMul_assoc (qNatPow lam n)]
            _ = qMul (qNatPow u n) (qMul a a) := by rw [hnat_sq lam n]
        rw [hlhs] at hbd
        have hstep := qLe_mul_nonneg_right hbd (qInv_nonneg ha2_nn ha2_ne)
        rw [qMul_assoc, qMul_inv (qMul a a) ha2_ne, qMul_one] at hstep
        exact hn hstep
      · -- Subcase 1b: 0 < u < 1, so v = u⁻¹ > 1
        let v : RatQ := qInv u
        have hv_eq : v = qMul (qInv lam) (qInv lam) := by
          have h1 : qMul (qMul (qInv lam) (qInv lam)) u = qOne := by
            dsimp only [u]
            rw [qMul_assoc, ← qMul_assoc (qInv lam) lam, qInv_mul lam hlam,
                qOne_mul, qInv_mul lam hlam]
          calc v = qMul qOne v := (qOne_mul v).symm
            _ = qMul (qMul (qMul (qInv lam) (qInv lam)) u) v := by rw [h1]
            _ = qMul (qMul (qInv lam) (qInv lam)) (qMul u v) := qMul_assoc _ _ _
            _ = qMul (qMul (qInv lam) (qInv lam)) qOne := by rw [qMul_inv u hu_ne]
            _ = qMul (qInv lam) (qInv lam) := qMul_one _
        have hv1 : qLe qOne v := by
          have h1 := qLe_mul_nonneg_right hle (qInv_nonneg hu_nn hu_ne)
          rw [qMul_inv u hu_ne, qOne_mul] at h1
          exact h1
        have hv_ne1 : v ≠ qOne := by
          intro h
          have : u = qOne := by
            calc u = qMul u qOne := (qMul_one u).symm
              _ = qMul u v := by rw [h]
              _ = qOne := qMul_inv u hu_ne
          exact hu1 this
        rcases qGeom_unbounded hv1 hv_ne1 (qMul (qMul C s) (qInv (qMul a a))) with ⟨n, hn⟩
        cases n with
        | zero =>
          -- n = 0 means ¬ (1 ≤ M), use n = 1 instead (since v ≥ 1 → v^1 ≥ 1)
          have hbd := hC (finSupp2Rep.act (Int.negSucc 0) f) s (part2_unitary (Int.negSucc 0) f s hs)
          have hact := S.map_act (Int.negSucc 0) f
          rw [hact] at hbd
          change qLe (qMul (qMul (qNatPow (qInv lam) 1) a) (qMul (qNatPow (qInv lam) 1) a)) (qMul C s) at hbd
          have hlhs : qMul (qMul (qNatPow (qInv lam) 1) a) (qMul (qNatPow (qInv lam) 1) a) =
              qMul v (qMul a a) := by
            dsimp only [qNatPow]
            rw [qOne_mul, hv_eq, qMul_assoc, ← qMul_assoc a, qMul_comm a (qInv lam),
                qMul_assoc, ← qMul_assoc (qInv lam)]
          rw [hlhs] at hbd
          have hstep := qLe_mul_nonneg_right hbd (qInv_nonneg ha2_nn ha2_ne)
          rw [qMul_assoc, qMul_inv (qMul a a) ha2_ne, qMul_one] at hstep
          exact hn (qLe_trans hv1 hstep)
        | succ m =>
          have hbd := hC (finSupp2Rep.act (Int.negSucc m) f) s (part2_unitary (Int.negSucc m) f s hs)
          have hact := S.map_act (Int.negSucc m) f
          rw [hact] at hbd
          change qLe (qMul (qMul (qNatPow (qInv lam) (m + 1)) a)
            (qMul (qNatPow (qInv lam) (m + 1)) a)) (qMul C s) at hbd
          have hlhs : qMul (qMul (qNatPow (qInv lam) (m + 1)) a)
              (qMul (qNatPow (qInv lam) (m + 1)) a) =
              qMul (qNatPow v (m + 1)) (qMul a a) := by
            calc qMul (qMul (qNatPow (qInv lam) (m + 1)) a) (qMul (qNatPow (qInv lam) (m + 1)) a)
              _ = qMul (qMul (qNatPow (qInv lam) (m + 1)) (qNatPow (qInv lam) (m + 1))) (qMul a a) := by
                    rw [qMul_assoc, ← qMul_assoc a, qMul_comm a (qNatPow (qInv lam) (m + 1)),
                        qMul_assoc, ← qMul_assoc (qNatPow (qInv lam) (m + 1))]
              _ = qMul (qNatPow v (m + 1)) (qMul a a) := by rw [hnat_sq (qInv lam) (m + 1), ← hv_eq]
          rw [hlhs] at hbd
          have hstep := qLe_mul_nonneg_right hbd (qInv_nonneg ha2_nn ha2_ne)
          rw [qMul_assoc, qMul_inv (qMul a a) ha2_ne, qMul_one] at hstep
          exact hn hstep

/-! ## 5. Proof of Part 3: Concrete Finite / Compact Contrast (`G = ℤ/2ℤ`) -/

private theorem z2Triv_irreducible : IsIrreducible z2TrivRep := by
  refine ⟨⟨qOne, ratKField.zero_ne_one.symm⟩, fun S => ?_⟩
  by_cases h1 : S.mem qOne
  · right
    intro x
    have hx := S.smul_mem x h1
    change S.mem (qMul x qOne) at hx
    rw [qMul_one] at hx
    exact hx
  · left
    intro x hx
    by_cases hx0 : x = qZero
    · exact hx0
    · exfalso
      have h2 := S.smul_mem (qInv x) hx
      change S.mem (qMul (qInv x) x) at h2
      rw [qInv_mul x hx0] at h2
      exact h1 h2

private theorem z2Triv_schur : HasSchur z2TrivRep := by
  intro T
  refine ⟨T.fn qOne, fun x => ?_⟩
  have h := T.map_smul x qOne
  change T.fn (qMul x qOne) = qMul x (T.fn qOne) at h
  rw [qMul_one, qMul_comm] at h
  exact h

private theorem z2Sign_irreducible : IsIrreducible z2SignRep := by
  refine ⟨⟨qOne, ratKField.zero_ne_one.symm⟩, fun S => ?_⟩
  by_cases h1 : S.mem qOne
  · right
    intro x
    have hx := S.smul_mem x h1
    change S.mem (qMul x qOne) at hx
    rw [qMul_one] at hx
    exact hx
  · left
    intro x hx
    by_cases hx0 : x = qZero
    · exact hx0
    · exfalso
      have h2 := S.smul_mem (qInv x) hx
      change S.mem (qMul (qInv x) x) at h2
      rw [qInv_mul x hx0] at h2
      exact h1 h2

private theorem z2Sign_schur : HasSchur z2SignRep := by
  intro T
  refine ⟨T.fn qOne, fun x => ?_⟩
  have h := T.map_smul x qOne
  change T.fn (qMul x qOne) = qMul x (T.fn qOne) at h
  rw [qMul_one, qMul_comm] at h
  exact h

private theorem z2Triv_not_iso_sign :
    ¬ ∃ Φ : Intertwiner z2TrivRep z2SignRep, IsBijective Φ.fn := by
  rintro ⟨Φ, hinj, _⟩
  have hact := Φ.map_act true qOne
  change Φ.fn qOne = qNeg (Φ.fn qOne) at hact
  have h2z : qAdd (Φ.fn qOne) (Φ.fn qOne) = qZero := by
    calc qAdd (Φ.fn qOne) (Φ.fn qOne)
      _ = qAdd (Φ.fn qOne) (qNeg (Φ.fn qOne)) := by rw [← hact]
      _ = qZero := qAdd_neg _
  have hmul : qMul (qOfNat 2) (Φ.fn qOne) = qZero := by
    rw [qOfNat_add 1 1, qRight_distrib]
    have hone : qOfNat 1 = qOne := rfl
    rw [hone, qOne_mul]
    exact h2z
  have hzero : Φ.fn qOne = qZero := by
    have h2ne : qOfNat 2 ≠ qZero := qOfNat_ne_zero (by decide)
    calc Φ.fn qOne = qMul qOne (Φ.fn qOne) := (qOne_mul _).symm
      _ = qMul (qMul (qInv (qOfNat 2)) (qOfNat 2)) (Φ.fn qOne) := by rw [qInv_mul _ h2ne]
      _ = qMul (qInv (qOfNat 2)) (qMul (qOfNat 2) (Φ.fn qOne)) := qMul_assoc _ _ _
      _ = qMul (qInv (qOfNat 2)) qZero := by rw [hmul]
      _ = qZero := qMul_zero _
  have h00 : Φ.fn qOne = Φ.fn qZero := hzero.trans (inter_map_zero Φ).symm
  exact ratKField.zero_ne_one (hinj qOne qZero h00).symm

private def qHalf : RatQ := Quot.mk qEquiv ⟨1, 1⟩

private theorem qHalf_add_self : qAdd qHalf qHalf = qOne := by
  apply Quot.sound
  unfold qEquiv qPairAdd qDen
  decide

private theorem z2_decomp_nonempty :
    Nonempty (DirectSumDecomp z2RegRep 2 (fun _ => RatQ) z2Summands) := by
  let incl0 : Intertwiner z2TrivRep z2RegRep :=
    { fn := fun x => (x, x)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun (b : Bool) _ => by cases b <;> rfl }
  let incl1 : Intertwiner z2SignRep z2RegRep :=
    { fn := fun x => (x, qNeg x)
      map_add := fun x y => by
        refine Prod.ext rfl ?_
        induction x using Quot.ind with
        | _ a =>
          induction y using Quot.ind with
          | _ b =>
            apply Quot.sound
            unfold qEquiv qPairAdd qPairNeg qDen
            rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      map_smul := fun c x => Prod.ext rfl (qMul_neg c x).symm
      map_act := fun (b : Bool) x => by
        cases b
        · rfl
        · exact Prod.ext rfl (qNeg_neg x) }
  let proj0 : Intertwiner z2RegRep z2TrivRep :=
    { fn := fun p => qMul qHalf (qAdd p.1 p.2)
      map_add := fun x y => by
        change qMul qHalf (qAdd (qAdd x.1 y.1) (qAdd x.2 y.2)) =
          qAdd (qMul qHalf (qAdd x.1 x.2)) (qMul qHalf (qAdd y.1 y.2))
        rw [← qLeft_distrib]
        congr 1
        rw [qAdd_assoc, qAdd_assoc]
        congr 1
        rw [← qAdd_assoc y.1 x.2, qAdd_comm y.1 x.2, qAdd_assoc]
      map_smul := fun c x => by
        change qMul qHalf (qAdd (qMul c x.1) (qMul c x.2)) =
          qMul c (qMul qHalf (qAdd x.1 x.2))
        rw [← qLeft_distrib, ← qMul_assoc, qMul_comm qHalf c, qMul_assoc]
      map_act := fun (b : Bool) x => by
        cases b
        · rfl
        · change qMul qHalf (qAdd x.2 x.1) = qMul qHalf (qAdd x.1 x.2)
          rw [qAdd_comm] }
  let proj1 : Intertwiner z2RegRep z2SignRep :=
    { fn := fun p => qMul qHalf (qAdd p.1 (qNeg p.2))
      map_add := fun x y => by
        have hneg_add : qNeg (qAdd x.2 y.2) = qAdd (qNeg x.2) (qNeg y.2) := by
          induction x.2 using Quot.ind with
          | _ a =>
            induction y.2 using Quot.ind with
            | _ b =>
              apply Quot.sound
              unfold qEquiv qPairAdd qPairNeg qDen
              rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
        change qMul qHalf (qAdd (qAdd x.1 y.1) (qNeg (qAdd x.2 y.2))) =
          qAdd (qMul qHalf (qAdd x.1 (qNeg x.2))) (qMul qHalf (qAdd y.1 (qNeg y.2)))
        rw [hneg_add, ← qLeft_distrib]
        congr 1
        rw [qAdd_assoc, qAdd_assoc]
        congr 1
        rw [← qAdd_assoc y.1 (qNeg x.2), qAdd_comm y.1 (qNeg x.2), qAdd_assoc]
      map_smul := fun c x => by
        change qMul qHalf (qAdd (qMul c x.1) (qNeg (qMul c x.2))) =
          qMul c (qMul qHalf (qAdd x.1 (qNeg x.2)))
        rw [← qMul_neg, ← qLeft_distrib, ← qMul_assoc, qMul_comm qHalf c, qMul_assoc]
      map_act := fun (b : Bool) x => by
        cases b
        · rfl
        · change qMul qHalf (qAdd x.2 (qNeg x.1)) = qNeg (qMul qHalf (qAdd x.1 (qNeg x.2)))
          rw [← qMul_neg]
          congr 1
          have hneg : qNeg (qAdd x.1 (qNeg x.2)) = qAdd (qNeg x.1) (qNeg (qNeg x.2)) := by
            induction x.1 using Quot.ind with
            | _ a =>
              induction (qNeg x.2) using Quot.ind with
              | _ b =>
                apply Quot.sound
                unfold qEquiv qPairAdd qPairNeg qDen
                rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
          rw [hneg, qNeg_neg, qAdd_comm] }
  refine ⟨{
    incl := fun k => match k with
      | ⟨0, _⟩ => incl0
      | ⟨1, _⟩ => incl1
    proj := fun k => match k with
      | ⟨0, _⟩ => proj0
      | ⟨1, _⟩ => proj1
    proj_incl_self := fun k v => by
      match k with
      | ⟨0, _⟩ =>
        change qMul qHalf (qAdd v v) = v
        rw [qLeft_distrib, ← qRight_distrib, qHalf_add_self, qOne_mul]
      | ⟨1, _⟩ =>
        change qMul qHalf (qAdd v (qNeg (qNeg v))) = v
        rw [qNeg_neg, qLeft_distrib, ← qRight_distrib, qHalf_add_self, qOne_mul]
    proj_incl_ne := fun {j k} hjk v => by
      match j, k with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hjk
      | ⟨0, _⟩, ⟨1, _⟩ =>
        change qMul qHalf (qAdd v (qNeg v)) = qZero
        rw [qAdd_neg, qMul_zero]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change qMul qHalf (qAdd v (qNeg v)) = qZero
        rw [qAdd_neg, qMul_zero]
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hjk
    sum_incl_proj := fun w => by
      dsimp only [finSum]
      rcases w with ⟨a, b⟩
      apply Prod.ext
      · change qAdd (qAdd qZero (qMul qHalf (qAdd a b))) (qMul qHalf (qAdd a (qNeg b))) = a
        rw [qZero_add, ← qLeft_distrib, qAdd_assoc, ← qAdd_assoc b a, qAdd_comm b a,
            qAdd_assoc a b (qNeg b), qAdd_neg, qAdd_zero,
            qLeft_distrib, ← qRight_distrib, qHalf_add_self, qOne_mul]
      · change qAdd (qAdd qZero (qMul qHalf (qAdd a b))) (qNeg (qMul qHalf (qAdd a (qNeg b)))) = b
        rw [qZero_add, ← qMul_neg, ← qLeft_distrib]
        have hneg : qNeg (qAdd a (qNeg b)) = qAdd (qNeg a) b := by
          have h : qNeg (qAdd a (qNeg b)) = qAdd (qNeg a) (qNeg (qNeg b)) := by
            induction a using Quot.ind with
            | _ x =>
              induction (qNeg b) using Quot.ind with
              | _ y =>
                apply Quot.sound
                unfold qEquiv qPairAdd qPairNeg qDen
                rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
          rw [h, qNeg_neg]
        rw [hneg, qAdd_assoc, ← qAdd_assoc b (qNeg a), qAdd_comm b (qNeg a),
            ← qAdd_assoc a (qAdd (qNeg a) b), ← qAdd_assoc a (qNeg a) b, qAdd_neg, qZero_add,
            qLeft_distrib, ← qRight_distrib, qHalf_add_self, qOne_mul]
  }⟩

end OMA.P_mo_219270

/-! ## 6. Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_219270.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K F G M N R₁ R₂ hirr₁ hirr₂ Φ hnez
    exact OMA.P_mo_219270.part1a_schur F G R₁ R₂ hirr₁ hirr₂ Φ hnez
  · intro K F G W RW m V RV D hirrV M RM hirrM T hnez
    exact OMA.P_mo_219270.part1b_selection F G RW m V RV D hirrV RM hirrM T hnez
  · intro K F G W RW m V RV D hirrV M RM hirrM hschurM k₀ ψ huniq T
    exact OMA.P_mo_219270.part1c_uniqueness F G RW m V RV D hirrV RM hirrM hschurM k₀ ψ huniq T
  · refine ⟨OMA.P_mo_219270.part2_unitary, OMA.P_mo_219270.part2_normSq_exists, ?_⟩
    intro lam hlam
    exact ⟨OMA.P_mo_219270.charRep_irreducible lam hlam,
           OMA.P_mo_219270.charRep_schur lam hlam,
           OMA.P_mo_219270.part2_nonzero_intertwiner lam hlam,
           OMA.P_mo_219270.part2_no_l2_bounded lam hlam⟩
  · exact ⟨OMA.P_mo_219270.z2Triv_irreducible,
           OMA.P_mo_219270.z2Triv_schur,
           OMA.P_mo_219270.z2Sign_irreducible,
           OMA.P_mo_219270.z2Sign_schur,
           OMA.P_mo_219270.z2Triv_not_iso_sign,
           OMA.P_mo_219270.z2_decomp_nonempty⟩
