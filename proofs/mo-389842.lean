import OMAStatements.S_mo_389842

namespace OMA.P_mo_389842

open OMA.S_mo_389842

/-! ### Section 1: Martin Cone Filter and Countable-Fragment Stabilization -/

private theorem martinFilter_sigma_complete (P : DegreePoset) (S : Nat → P.base.D → Prop)
    (h : ∀ n, InMartinFilter P (S n)) :
    InMartinFilter P (fun d => ∀ n, S n d) := by
  let c : Nat → P.base.D := fun n => Classical.choose (h n)
  have hc : ∀ n d, P.base.le (c n) d → S n d := fun n => Classical.choose_spec (h n)
  refine ⟨P.cbound c, fun d hd n => ?_⟩
  exact hc n d (P.base.le_trans (c n) (P.cbound c) d (P.le_cbound c n) hd)

private theorem cone_stabilizes_of_hasConeProp (P : DegreePoset) (S : P.base.D → Prop)
    (h : HasConeProp P S) :
    ∃ c₀ : P.base.D, ∀ d₁ d₂ : P.base.D,
      P.base.le c₀ d₁ → P.base.le c₀ d₂ → (S d₁ ↔ S d₂) := by
  rcases h with ⟨c₀, hc₀⟩ | ⟨c₀, hc₀⟩
  · exact ⟨c₀, fun d₁ d₂ h₁ h₂ => ⟨fun _ => hc₀ d₂ h₂, fun _ => hc₀ d₁ h₁⟩⟩
  · exact ⟨c₀, fun d₁ d₂ h₁ h₂ =>
      ⟨fun hs => False.elim (hc₀ d₁ h₁ hs), fun hs => False.elim (hc₀ d₂ h₂ hs)⟩⟩

private theorem martin_cone_fragment_stabilization (P : DegreePoset) (A : Nat → PointedInfFormula)
    (hcone : ∀ n, HasConeProp P (fun a => PSat P.base a (fun _ => a) (A n))) :
    ∃ c : P.base.D, ∀ d : P.base.D, P.base.le c d →
      ∀ n, PSat P.base c (fun _ => c) (A n) ↔ PSat P.base d (fun _ => d) (A n) := by
  have hstab : ∀ n, ∃ c₀ : P.base.D, ∀ d₁ d₂ : P.base.D,
      P.base.le c₀ d₁ → P.base.le c₀ d₂ →
      (PSat P.base d₁ (fun _ => d₁) (A n) ↔ PSat P.base d₂ (fun _ => d₂) (A n)) :=
    fun n => cone_stabilizes_of_hasConeProp P _ (hcone n)
  let c : Nat → P.base.D := fun n => Classical.choose (hstab n)
  have hc : ∀ n d₁ d₂, P.base.le (c n) d₁ → P.base.le (c n) d₂ →
      (PSat P.base d₁ (fun _ => d₁) (A n) ↔ PSat P.base d₂ (fun _ => d₂) (A n)) :=
    fun n => Classical.choose_spec (hstab n)
  refine ⟨P.cbound c, fun d hd n => ?_⟩
  exact hc n (P.cbound c) d (P.le_cbound c n)
    (P.base.le_trans (c n) (P.cbound c) d (P.le_cbound c n) hd)

/-! ### Section 2: Lower-Cone Relativization Bridge -/

private theorem sat_relativize_aux (P : Poset) (a : P.D) (φ : PosetInfFormula) :
    ∀ (ρ : Nat → (lowerConePoset P a).D),
      Sat (lowerConePoset P a) ρ φ ↔ PSat P a (fun i => (ρ i).1) (relativize φ) := by
  induction φ with
  | eq i j =>
    intro ρ
    simp only [Sat, relativize, PSat, evalTerm]
    exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩
  | le i j =>
    intro _
    rfl
  | bot =>
    intro _
    rfl
  | imp φ ψ ih₁ ih₂ =>
    intro ρ
    simp only [Sat, relativize, PSat, ih₁ ρ, ih₂ ρ]
  | bigConj f ih =>
    intro ρ
    simp only [Sat, relativize, PSat]
    exact ⟨fun h n => (ih n ρ).mp (h n), fun h n => (ih n ρ).mpr (h n)⟩
  | all φ ih =>
    intro ρ
    simp only [Sat, relativize, PSat, evalTerm]
    constructor
    · intro hall x hx
      have h1 := (ih (consEnv ⟨x, hx⟩ ρ)).mp (hall ⟨x, hx⟩)
      have heq : (fun i => (consEnv ⟨x, hx⟩ ρ i).1) = consEnv x (fun i => (ρ i).1) := by
        funext i; cases i <;> rfl
      rw [heq] at h1
      exact h1
    · intro hall x
      have h1 := hall x.1 x.2
      have heq : (fun i => (consEnv x ρ i).1) = consEnv x.1 (fun i => (ρ i).1) := by
        funext i; cases i <;> rfl
      rw [← heq] at h1
      exact (ih (consEnv x ρ)).mpr h1

private theorem sat_relativize (P : Poset) (a : P.D) (φ : PosetInfFormula) :
    Sat (lowerConePoset P a) (fun _ => ⟨a, P.le_refl a⟩) φ ↔
    PSat P a (fun _ => a) (relativize φ) :=
  sat_relativize_aux P a φ (fun _ => ⟨a, P.le_refl a⟩)

/-! ### Section 3: Scott's Isomorphism Theorem for Countable Posets -/

private theorem sat_closedAt (M : Poset) (φ : PosetInfFormula) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Nat → M.D),
      ClosedAt k φ → (∀ i, i < k → ρ₁ i = ρ₂ i) →
      (Sat M ρ₁ φ ↔ Sat M ρ₂ φ) := by
  induction φ with
  | eq i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ h
    simp only [Sat, h i hi, h j hj]
  | le i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ h
    simp only [Sat, h i hi, h j hj]
  | bot =>
    intro _ _ _ _ _
    rfl
  | imp φ ψ ih₁ ih₂ =>
    intro k ρ₁ ρ₂ ⟨h1, h2⟩ h
    simp only [Sat, ih₁ k ρ₁ ρ₂ h1 h, ih₂ k ρ₁ ρ₂ h2 h]
  | bigConj f ih =>
    intro k ρ₁ ρ₂ hcl h
    simp only [Sat]
    exact ⟨fun hs n => (ih n k ρ₁ ρ₂ (hcl n) h).mp (hs n),
           fun hs n => (ih n k ρ₁ ρ₂ (hcl n) h).mpr (hs n)⟩
  | all φ ih =>
    intro k ρ₁ ρ₂ hcl h
    simp only [Sat]
    constructor
    · intro hall a
      refine (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hcl ?_).mp (hall a)
      intro i hi
      cases i with
      | zero => rfl
      | succ m => exact h m (by omega)
    · intro hall a
      refine (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hcl ?_).mpr (hall a)
      intro i hi
      cases i with
      | zero => rfl
      | succ m => exact h m (by omega)

private def TypeEq (M N : Poset) (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) : Prop :=
  ∀ φ : PosetInfFormula, ClosedAt k φ → (Sat M ρM φ ↔ Sat N ρN φ)

private theorem typeEq_symm {M N : Poset} {k : Nat} {ρM : Nat → M.D} {ρN : Nat → N.D}
    (h : TypeEq M N k ρM ρN) : TypeEq N M k ρN ρM :=
  fun φ hcl => (h φ hcl).symm

private theorem typeEq_forth (M N : Poset) (eN : Nat → N.D) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) (hTeq : TypeEq M N k ρM ρN) (a : M.D) :
    ∃ b : N.D, TypeEq M N (k + 1) (consEnv a ρM) (consEnv b ρN) := by
  apply Classical.byContradiction
  intro hno
  have hdiff : ∀ n : Nat, ∃ ψ : PosetInfFormula,
      ClosedAt (k + 1) ψ ∧
      Sat M (consEnv a ρM) ψ ∧
      ¬ Sat N (consEnv (eN n) ρN) ψ := by
    intro n
    have hnot : ¬ TypeEq M N (k + 1) (consEnv a ρM) (consEnv (eN n) ρN) :=
      fun ht => hno ⟨eN n, ht⟩
    have hex : ∃ φ : PosetInfFormula, ClosedAt (k + 1) φ ∧
        ¬ (Sat M (consEnv a ρM) φ ↔ Sat N (consEnv (eN n) ρN) φ) := by
      apply Classical.byContradiction
      intro hall
      apply hnot
      intro φ hcl
      apply Classical.byContradiction
      intro hne
      exact hall ⟨φ, hcl, hne⟩
    rcases hex with ⟨φ, hcl, hne⟩
    by_cases hm : Sat M (consEnv a ρM) φ
    · refine ⟨φ, hcl, hm, fun hn => hne ⟨fun _ => hn, fun _ => hm⟩⟩
    · refine ⟨PosetInfFormula.imp φ PosetInfFormula.bot, ⟨hcl, trivial⟩, hm, ?_⟩
      intro hn
      apply hne
      exact ⟨fun h1 => False.elim (hm h1), fun h2 => False.elim (hn h2)⟩
  let ψ : Nat → PosetInfFormula := fun n => Classical.choose (hdiff n)
  have hψ_cl : ∀ n, ClosedAt (k + 1) (ψ n) := fun n => (Classical.choose_spec (hdiff n)).1
  have hψM : ∀ n, Sat M (consEnv a ρM) (ψ n) := fun n => (Classical.choose_spec (hdiff n)).2.1
  have hψN : ∀ n, ¬ Sat N (consEnv (eN n) ρN) (ψ n) := fun n => (Classical.choose_spec (hdiff n)).2.2
  let Φ : PosetInfFormula := PosetInfFormula.bigConj ψ
  let exΦ : PosetInfFormula :=
    PosetInfFormula.imp
      (PosetInfFormula.all (PosetInfFormula.imp Φ PosetInfFormula.bot))
      PosetInfFormula.bot
  have hexΦ_cl : ClosedAt k exΦ := ⟨⟨hψ_cl, trivial⟩, trivial⟩
  have hM_sat : Sat M ρM exΦ := by
    intro hall
    exact hall a hψM
  have hN_sat : Sat N ρN exΦ := (hTeq exΦ hexΦ_cl).mp hM_sat
  apply hN_sat
  intro b hb
  rcases heN b with ⟨n, rfl⟩
  exact hψN n (hb n)

private theorem typeEq_back (M N : Poset) (eM : Nat → M.D) (heM : ∀ x : M.D, ∃ n, eM n = x)
    (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) (hTeq : TypeEq M N k ρM ρN) (b : N.D) :
    ∃ a : M.D, TypeEq M N (k + 1) (consEnv a ρM) (consEnv b ρN) := by
  rcases typeEq_forth N M eM heM k ρN ρM (typeEq_symm hTeq) b with ⟨a, ha⟩
  exact ⟨a, typeEq_symm ha⟩

private def envOfList {α : Type} (d₀ : α) : List α → Nat → α
  | [], _ => d₀
  | x :: xs, n => consEnv x (envOfList d₀ xs) n

private theorem mem_pair_exists_idx {α β : Type} (d₁ : α) (d₂ : β) :
    ∀ (L : List (α × β)) (x : α) (y : β), (x, y) ∈ L →
      ∃ i : Nat, i < L.length ∧
        envOfList d₁ (L.map Prod.fst) i = x ∧
        envOfList d₂ (L.map Prod.snd) i = y := by
  intro L
  induction L with
  | nil =>
    intro _ _ h
    cases h
  | cons p rest ih =>
    intro x y hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨0, Nat.zero_lt_succ _, rfl, rfl⟩
    · rcases ih x y htail with ⟨i, hi, hx, hy⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi, hx, hy⟩

private noncomputable def zigzag (M N : Poset) (eM : Nat → M.D) (eN : Nat → N.D)
    (heM : ∀ x : M.D, ∃ n, eM n = x) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0)) :
    Nat → { L : List (M.D × N.D) //
      TypeEq M N L.length
        (envOfList (eM 0) (L.map Prod.fst))
        (envOfList (eN 0) (L.map Prod.snd)) }
  | 0 => ⟨[], h0⟩
  | k + 1 =>
    let prev := zigzag M N eM eN heM heN h0 k
    if k % 2 = 0 then
      let a := eM (k / 2)
      let h := typeEq_forth M N eN heN prev.1.length _ _ prev.2 a
      ⟨(a, Classical.choose h) :: prev.1, Classical.choose_spec h⟩
    else
      let b := eN (k / 2)
      let h := typeEq_back M N eM heM prev.1.length _ _ prev.2 b
      ⟨(Classical.choose h, b) :: prev.1, Classical.choose_spec h⟩

private theorem zigzag_step_mem (M N : Poset) (eM : Nat → M.D) (eN : Nat → N.D)
    (heM : ∀ x : M.D, ∃ n, eM n = x) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0))
    (k : Nat) (p : M.D × N.D) (hp : p ∈ (zigzag M N eM eN heM heN h0 k).1) :
    p ∈ (zigzag M N eM eN heM heN h0 (k + 1)).1 := by
  dsimp only [zigzag]
  split
  · exact List.mem_cons_of_mem _ hp
  · exact List.mem_cons_of_mem _ hp

private theorem zigzag_mono (M N : Poset) (eM : Nat → M.D) (eN : Nat → N.D)
    (heM : ∀ x : M.D, ∃ n, eM n = x) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0)) :
    ∀ k₁ k₂, k₁ ≤ k₂ → ∀ p,
      p ∈ (zigzag M N eM eN heM heN h0 k₁).1 →
      p ∈ (zigzag M N eM eN heM heN h0 k₂).1 := by
  intro k₁ k₂ hle p hp
  induction hle with
  | refl => exact hp
  | @step m _ ih => exact zigzag_step_mem M N eM eN heM heN h0 m p ih

private theorem zigzag_covM (M N : Poset) (eM : Nat → M.D) (eN : Nat → N.D)
    (heM : ∀ x : M.D, ∃ n, eM n = x) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0))
    (x : M.D) : ∃ (k : Nat) (y : N.D), (x, y) ∈ (zigzag M N eM eN heM heN h0 k).1 := by
  rcases heM x with ⟨n, rfl⟩
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hhead : ∃ y : N.D, (eM ((2 * n) / 2), y) ∈ (zigzag M N eM eN heM heN h0 (2 * n + 1)).1 := by
    dsimp only [zigzag]
    rw [if_pos hmod]
    exact ⟨_, List.mem_cons_self⟩
  rw [hdiv] at hhead
  exact ⟨2 * n + 1, hhead⟩

private theorem zigzag_covN (M N : Poset) (eM : Nat → M.D) (eN : Nat → N.D)
    (heM : ∀ x : M.D, ∃ n, eM n = x) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0))
    (y : N.D) : ∃ (k : Nat) (x : M.D), (x, y) ∈ (zigzag M N eM eN heM heN h0 k).1 := by
  rcases heN y with ⟨n, rfl⟩
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hhead : ∃ x : M.D, (x, eN ((2 * n + 1) / 2)) ∈ (zigzag M N eM eN heM heN h0 (2 * n + 2)).1 := by
    dsimp only [zigzag]
    rw [if_neg hmod]
    exact ⟨_, List.mem_cons_self⟩
  rw [hdiv] at hhead
  exact ⟨2 * n + 2, hhead⟩

private theorem zigzag_compat (M N : Poset) (eM : Nat → M.D) (eN : Nat → N.D)
    (heM : ∀ x : M.D, ∃ n, eM n = x) (heN : ∀ y : N.D, ∃ n, eN n = y)
    (h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0))
    {k₁ k₂ : Nat} {x₁ x₂ : M.D} {y₁ y₂ : N.D}
    (h₁ : (x₁, y₁) ∈ (zigzag M N eM eN heM heN h0 k₁).1)
    (h₂ : (x₂, y₂) ∈ (zigzag M N eM eN heM heN h0 k₂).1) :
    (x₁ = x₂ ↔ y₁ = y₂) ∧ (M.le x₁ x₂ ↔ N.le y₁ y₂) := by
  let k := Nat.max k₁ k₂
  have hm₁ : (x₁, y₁) ∈ (zigzag M N eM eN heM heN h0 k).1 :=
    zigzag_mono M N eM eN heM heN h0 k₁ k (Nat.le_max_left k₁ k₂) _ h₁
  have hm₂ : (x₂, y₂) ∈ (zigzag M N eM eN heM heN h0 k).1 :=
    zigzag_mono M N eM eN heM heN h0 k₂ k (Nat.le_max_right k₁ k₂) _ h₂
  rcases mem_pair_exists_idx (eM 0) (eN 0) _ x₁ y₁ hm₁ with ⟨i, hi, hxi, hyi⟩
  rcases mem_pair_exists_idx (eM 0) (eN 0) _ x₂ y₂ hm₂ with ⟨j, hj, hxj, hyj⟩
  have hTeq := (zigzag M N eM eN heM heN h0 k).2
  have heq := hTeq (PosetInfFormula.eq i j) ⟨hi, hj⟩
  have hle := hTeq (PosetInfFormula.le i j) ⟨hi, hj⟩
  simp only [Sat, hxi, hxj, hyi, hyj] at heq hle
  exact ⟨heq, hle⟩

private theorem scott_iso (M N : Poset) (hcM : IsCountable M.D) (hcN : IsCountable N.D)
    (heq : PosetElemEquiv M N) : Nonempty (PosetIso M N) := by
  rcases hcM with ⟨eM, heM⟩
  rcases hcN with ⟨eN, heN⟩
  have h0 : TypeEq M N 0 (fun _ => eM 0) (fun _ => eN 0) :=
    fun φ hcl => heq φ hcl (fun _ => eM 0) (fun _ => eN 0)
  have hLeft : ∀ x : M.D, ∃ y : N.D, ∃ k : Nat,
      (x, y) ∈ (zigzag M N eM eN heM heN h0 k).1 := by
    intro x
    rcases zigzag_covM M N eM eN heM heN h0 x with ⟨k, y, hxy⟩
    exact ⟨y, k, hxy⟩
  have hRight : ∀ y : N.D, ∃ x : M.D, ∃ k : Nat,
      (x, y) ∈ (zigzag M N eM eN heM heN h0 k).1 := by
    intro y
    rcases zigzag_covN M N eM eN heM heN h0 y with ⟨k, x, hxy⟩
    exact ⟨x, k, hxy⟩
  let toF : M.D → N.D := fun x => Classical.choose (hLeft x)
  let invF : N.D → M.D := fun y => Classical.choose (hRight y)
  have htoF : ∀ x, ∃ k, (x, toF x) ∈ (zigzag M N eM eN heM heN h0 k).1 :=
    fun x => Classical.choose_spec (hLeft x)
  have hinvF : ∀ y, ∃ k, (invF y, y) ∈ (zigzag M N eM eN heM heN h0 k).1 :=
    fun y => Classical.choose_spec (hRight y)
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      rcases htoF x with ⟨k₁, h₁⟩
      rcases hinvF (toF x) with ⟨k₂, h₂⟩
      exact (zigzag_compat M N eM eN heM heN h0 h₂ h₁).1.mpr rfl
    right_inv := fun y => by
      rcases hinvF y with ⟨k₁, h₁⟩
      rcases htoF (invF y) with ⟨k₂, h₂⟩
      exact (zigzag_compat M N eM eN heM heN h0 h₂ h₁).1.mp rfl
    map_le := fun x₁ x₂ => by
      rcases htoF x₁ with ⟨k₁, h₁⟩
      rcases htoF x₂ with ⟨k₂, h₂⟩
      exact (zigzag_compat M N eM eN heM heN h0 h₁ h₂).2
  }⟩

/-! ### Section 4: Strong-Cone Consequences, Obstruction, and Concrete Witnesses -/

private theorem strongCone_lower_iso (P : Poset) (c : P.D)
    (hcnt : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (hstrong : IsStrongConeBase P c) (d : P.D) (hcd : P.le c d) :
    Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d)) := by
  refine scott_iso (lowerConePoset P c) (lowerConePoset P d) (hcnt c) (hcnt d) ?_
  intro φ hcl ρc ρd
  have h1 : Sat (lowerConePoset P c) ρc φ ↔
      Sat (lowerConePoset P c) (fun _ => ⟨c, P.le_refl c⟩) φ :=
    sat_closedAt (lowerConePoset P c) φ 0 ρc _ hcl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  have h2 : Sat (lowerConePoset P d) ρd φ ↔
      Sat (lowerConePoset P d) (fun _ => ⟨d, P.le_refl d⟩) φ :=
    sat_closedAt (lowerConePoset P d) φ 0 ρd _ hcl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  rw [h1, h2, sat_relativize P c φ, sat_relativize P d φ]
  exact hstrong d hcd (relativize φ)

private theorem strongCone_obstruction (P : Poset)
    (hcnt : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (hjump : ∀ c : P.D, ∃ d : P.D, P.le c d ∧
      ¬ Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d))) :
    ¬ ∃ c : P.D, IsStrongConeBase P c := by
  rintro ⟨c, hc⟩
  rcases hjump c with ⟨d, hcd, hno⟩
  exact hno (strongCone_lower_iso P c hcnt hc d hcd)

private theorem powerset_witness :
    powersetDegreePoset.base.le (fun _ => False) (fun n => n = 0) ∧
    ¬ powersetDegreePoset.base.le (fun n => n = 0) (fun _ => False) :=
  ⟨fun _ h => False.elim h, fun h => h 0 rfl⟩

private theorem natPoset_lower_countable (a : Nat) :
    IsCountable (lowerConePoset natPoset a).D := by
  refine ⟨fun k => ⟨Nat.min k a, Nat.min_le_right k a⟩, ?_⟩
  intro y
  exact ⟨y.1, Subtype.ext (Nat.min_eq_left y.2)⟩

private theorem natPoset_iso_lower_bound (c : Nat)
    (iso : PosetIso (lowerConePoset natPoset c) (lowerConePoset natPoset (c + 1))) :
    ∀ (k : Nat) (hk : Nat.le k (c + 1)), Nat.le k (iso.invFun ⟨k, hk⟩).1 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Nat.zero_le _
  | succ m ih =>
    intro hm
    have hm' : Nat.le m (c + 1) := Nat.le_trans (Nat.le_succ m) hm
    let ym : (lowerConePoset natPoset (c + 1)).D := ⟨m, hm'⟩
    let ym1 : (lowerConePoset natPoset (c + 1)).D := ⟨m + 1, hm⟩
    let vm : Nat := (iso.invFun ym).1
    let vm1 : Nat := (iso.invFun ym1).1
    have hih : m ≤ vm := ih hm'
    have hle : vm ≤ vm1 := by
      have h1 : (lowerConePoset natPoset (c + 1)).le
          (iso.toFun (iso.invFun ym)) (iso.toFun (iso.invFun ym1)) := by
        rw [iso.right_inv ym, iso.right_inv ym1]
        exact Nat.le_succ m
      exact (iso.map_le (iso.invFun ym) (iso.invFun ym1)).mpr h1
    have hne : vm ≠ vm1 := by
      intro heq
      have hsub : iso.invFun ym = iso.invFun ym1 := Subtype.ext heq
      have h2 := congrArg iso.toFun hsub
      rw [iso.right_inv ym, iso.right_inv ym1] at h2
      have h3 : m = m + 1 := congrArg Subtype.val h2
      omega
    have hres : m + 1 ≤ vm1 := by omega
    exact hres

private theorem natPoset_no_strongCone : ¬ ∃ c : natPoset.D, IsStrongConeBase natPoset c := by
  apply strongCone_obstruction natPoset natPoset_lower_countable
  intro (c : Nat)
  refine ⟨c + 1, show Nat.le c (c + 1) from Nat.le_succ c, ?_⟩
  rintro ⟨iso⟩
  let v : Nat := (iso.invFun ⟨c + 1, Nat.le_refl (c + 1)⟩).1
  have h1 : c + 1 ≤ v := natPoset_iso_lower_bound c iso (c + 1) (Nat.le_refl (c + 1))
  have h2 : v ≤ c := (iso.invFun ⟨c + 1, Nat.le_refl (c + 1)⟩).2
  omega

end OMA.P_mo_389842

open OMA.P_mo_389842 in
theorem OMA.solution : type_of% @OMA.S_mo_389842.main :=
  ⟨martinFilter_sigma_complete,
   martin_cone_fragment_stabilization,
   sat_relativize,
   scott_iso,
   strongCone_lower_iso,
   strongCone_obstruction,
   powerset_witness,
   natPoset_lower_countable,
   natPoset_no_strongCone⟩
