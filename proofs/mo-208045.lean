import OMAStatements.S_mo_208045

open OMA.S_mo_208045

/-! ### 1. Elementary Group, Additive Group, and Closure Helpers -/

private theorem inv_one' {G : Type} [Group G] : (1 : G)⁻¹ = 1 := by
  calc (1 : G)⁻¹ = 1⁻¹ * 1 := (mul_one _).symm
    _ = 1 := inv_mul_cancel 1

private theorem neg_zero' {M : Type} [AddCommGroup M] : -(0 : M) = 0 := by
  calc -(0 : M) = -0 + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

private theorem sub_zero' {M : Type} [AddCommGroup M] (a : M) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero', add_zero]

private theorem genClosure_mono {G : Type} [Group G] {S T : G → Prop}
    (h : ∀ x, S x → T x) {x : G} (hx : GenClosure S x) : GenClosure T x := by
  induction hx with
  | of hs => exact GenClosure.of (h _ hs)
  | one => exact GenClosure.one
  | mul _ _ ih1 ih2 => exact GenClosure.mul ih1 ih2
  | inv _ ih => exact GenClosure.inv ih

private theorem genClosure_le_subgroup {G : Type} [Group G] {S : G → Prop}
    {H : Subgroup' G} (h : ∀ x, S x → H.mem x) {x : G} (hx : GenClosure S x) : H.mem x := by
  induction hx with
  | of hs => exact h _ hs
  | one => exact H.one_mem
  | mul _ _ ih1 ih2 => exact H.mul_mem ih1 ih2
  | inv _ ih => exact H.inv_mem ih

private theorem addGenClosure_le_subgroup {M : Type} [AddCommGroup M] {S : M → Prop}
    {H : AddSubgroup' M} (h : ∀ x, S x → H.mem x) {x : M} (hx : AddGenClosure S x) : H.mem x := by
  induction hx with
  | of hs => exact h _ hs
  | zero => exact H.zero_mem
  | add _ _ ih1 ih2 => exact H.add_mem ih1 ih2
  | neg _ ih => exact H.neg_mem ih

private theorem act_zero {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (q : Q) : α.act q 0 = 0 := by
  have h1 : α.act q 0 + α.act q 0 = α.act q 0 := by
    rw [← α.act_add, add_zero]
  have h2 := congrArg (-(α.act q 0) + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

private theorem act_neg {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (q : Q) (m : M) : α.act q (-m) = -α.act q m := by
  have h1 : α.act q (-m) + α.act q m = 0 := by
    rw [← α.act_add, neg_add_cancel, act_zero]
  have h2 := congrArg (· + -α.act q m) h1
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

private theorem act_sub {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (q : Q) (a b : M) : α.act q (a - b) = α.act q a - α.act q b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, act_neg]

/-! ### 2. Part 1: Perfect Radical `P(G)` and Hypoabelianity of `π₁(BG^+) = G / P(G)` -/

private def mkPi1 {G : Type} [Group G] (g : G) : QuillenPi1 G :=
  Quotient.mk (cosetSetoid (perfectRadical G)) g

private theorem perfectRadical_maximal {G : Type} [Group G] (H : Subgroup' G)
    (hH : IsPerfect H) {x : G} (hx : H.mem x) : (perfectRadical G).mem x :=
  GenClosure.of ⟨H, hH, hx⟩

private theorem perfectRadical_isPerfect (G : Type) [Group G] :
    IsPerfect (perfectRadical G) := by
  intro x hx
  induction hx with
  | of h =>
    rcases h with ⟨H, hH, hxH⟩
    exact genClosure_mono (by
      intro y hy
      rcases hy with ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, b, perfectRadical_maximal H hH ha, perfectRadical_maximal H hH hb, rfl⟩)
      (hH _ hxH)
  | one => exact (derivedSubgroup (perfectRadical G)).one_mem
  | mul _ _ ih1 ih2 => exact (derivedSubgroup (perfectRadical G)).mul_mem ih1 ih2
  | inv _ ih => exact (derivedSubgroup (perfectRadical G)).inv_mem ih

private theorem mkPi1_mul {G : Type} [Group G] (a b : G) :
    mkPi1 a * mkPi1 b = mkPi1 (a * b) := rfl

private theorem mkPi1_inv {G : Type} [Group G] (a : G) :
    (mkPi1 a)⁻¹ = mkPi1 a⁻¹ := rfl

private theorem mkPi1_eq_one_iff {G : Type} [Group G] (a : G) :
    mkPi1 a = (1 : QuillenPi1 G) ↔ (perfectRadical G).mem a := by
  constructor
  · intro h
    have hrel : (cosetSetoid (perfectRadical G)).r a 1 := Quotient.exact h
    have hmem : (perfectRadical G).mem (a⁻¹ * 1) := hrel
    rw [mul_one] at hmem
    have hinv := (perfectRadical G).inv_mem hmem
    rw [inv_inv] at hinv
    exact hinv
  · intro ha
    apply Quotient.sound
    show (perfectRadical G).mem (a⁻¹ * 1)
    rw [mul_one]
    exact (perfectRadical G).inv_mem ha

private theorem quillenPi1_perfect_trivial {G : Type} [Group G]
    (Q' : Subgroup' (QuillenPi1 G)) (hQ' : IsPerfect Q') :
    ∀ q : QuillenPi1 G, Q'.mem q → q = 1 := by
  let H : Subgroup' G :=
    { mem := fun g => Q'.mem (mkPi1 g)
      one_mem := Q'.one_mem
      mul_mem := fun ha hb => Q'.mul_mem ha hb
      inv_mem := fun ha => Q'.inv_mem ha }
  have hP_le_H : ∀ x : G, (perfectRadical G).mem x → H.mem x := by
    intro x hx
    show Q'.mem (mkPi1 x)
    rw [(mkPi1_eq_one_iff x).mpr hx]
    exact Q'.one_mem
  have hlift : ∀ q : QuillenPi1 G, (derivedSubgroup Q').mem q →
      ∃ d : G, (derivedSubgroup H).mem d ∧ mkPi1 d = q := by
    intro q hq
    induction hq with
    | of h =>
      rcases h with ⟨qa, qb, hqa, hqb, rfl⟩
      rcases Quotient.exists_rep qa with ⟨a, rfl⟩
      rcases Quotient.exists_rep qb with ⟨b, rfl⟩
      exact ⟨a * b * a⁻¹ * b⁻¹, GenClosure.of ⟨a, b, hqa, hqb, rfl⟩, rfl⟩
    | one => exact ⟨1, GenClosure.one, rfl⟩
    | mul _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1, hd1, heq1⟩
      rcases ih2 with ⟨d2, hd2, heq2⟩
      refine ⟨d1 * d2, GenClosure.mul hd1 hd2, ?_⟩
      rw [← mkPi1_mul, heq1, heq2]
    | inv _ ih =>
      rcases ih with ⟨d, hd, heq⟩
      refine ⟨d⁻¹, GenClosure.inv hd, ?_⟩
      rw [← mkPi1_inv, heq]
  have hH_perf : IsPerfect H := by
    intro h hh
    have hq : (derivedSubgroup Q').mem (mkPi1 h) := hQ' _ hh
    rcases hlift _ hq with ⟨d, hd, hdeq⟩
    have hrel : (perfectRadical G).mem (d⁻¹ * h) := Quotient.exact hdeq
    have hdh_der : (derivedSubgroup H).mem (d⁻¹ * h) :=
      genClosure_mono (by
        intro y hy
        rcases hy with ⟨a, b, ha, hb, rfl⟩
        exact ⟨a, b, hP_le_H a ha, hP_le_H b hb, rfl⟩)
        (perfectRadical_isPerfect G _ hrel)
    have hprod := (derivedSubgroup H).mul_mem hd hdh_der
    rw [← mul_assoc, mul_inv_cancel, one_mul] at hprod
    exact hprod
  intro q hq
  rcases Quotient.exists_rep q with ⟨g, rfl⟩
  exact (mkPi1_eq_one_iff g).mpr (perfectRadical_maximal H hH_perf hq)

private theorem part1_perfectRadical (G : Type) [Group G] :
    IsPerfect (perfectRadical G) ∧
    (∀ H : Subgroup' G, IsPerfect H → ∀ x : G, H.mem x → (perfectRadical G).mem x) ∧
    (∀ q : QuillenPi1 G, (perfectRadical (QuillenPi1 G)).mem q → q = 1) :=
  ⟨perfectRadical_isPerfect G,
   fun H hH _ hx => perfectRadical_maximal H hH hx,
   quillenPi1_perfect_trivial (perfectRadical (QuillenPi1 G))
     (perfectRadical_isPerfect (QuillenPi1 G))⟩

/-! ### 3. Part 2: Chain Homotopy for Inner Automorphisms & Vanishing of `H₁(P; ℤ)` -/

private def mkBar {H : Type} {n : Nat} (l : List (Int × (Fin n → H))) : BarChain H n :=
  Quotient.mk (freeAbSetoid _) l

private theorem evalChain_append {α : Type} (u v : List (Int × α)) (x : α) :
    evalChain (u ++ v) x = evalChain u x + evalChain v x := by
  induction u with
  | nil => simp [evalChain]
  | cons p xs ih =>
    rcases p with ⟨k, a⟩
    simp only [List.cons_append, evalChain, ih]
    omega

private theorem evalChain_scale {α : Type} (m : Int) (u : List (Int × α)) (x : α) :
    evalChain (u.map (fun p => (m * p.1, p.2))) x = m * evalChain u x := by
  induction u with
  | nil => simp [evalChain]
  | cons p xs ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, evalChain, ih, Int.mul_add]
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hxa]

private theorem evalChain_neg {α : Type} (u : List (Int × α)) (x : α) :
    evalChain (u.map (fun p => (-p.1, p.2))) x = -evalChain u x := by
  induction u with
  | nil => simp [evalChain]
  | cons p xs ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, evalChain, ih]
    by_cases hxa : x = a
    · simp [hxa]; omega
    · simp [hxa]

private theorem listExtend_append {α β : Type} (φ : α → List (Int × β))
    (u v : List (Int × α)) :
    listExtend φ (u ++ v) = listExtend φ u ++ listExtend φ v := by
  induction u with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, a⟩
    simp [listExtend, ih]

private theorem listExtend_map_single {α β : Type} (f : α → β) (l : List (Int × α)) :
    listExtend (fun a => [(1, f a)]) l = l.map (fun p => (p.1, f p.2)) := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, a⟩
    simp [listExtend, ih]

private theorem freeAbExtend_add {α β : Type} (φ : α → List (Int × β)) (a b : FreeAb α) :
    freeAbExtend φ (a + b) = freeAbExtend φ a + freeAbExtend φ b := by
  refine Quotient.inductionOn₂ a b ?_
  intro l₁ l₂
  apply Quotient.sound; intro x
  show evalChain (listExtend φ (l₁ ++ l₂)) x = evalChain (listExtend φ l₁ ++ listExtend φ l₂) x
  rw [listExtend_append]

private theorem freeAbExtend_neg {α β : Type} (φ : α → List (Int × β)) (a : FreeAb α) :
    freeAbExtend φ (-a) = -freeAbExtend φ a := by
  refine Quotient.inductionOn a ?_
  intro l
  apply Quotient.sound; intro u
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨m, s⟩
    show evalChain (listExtend φ ((-m, s) :: qs.map (fun r => (-r.1, r.2)))) u =
         evalChain ((listExtend φ ((m, s) :: qs)).map (fun r => (-r.1, r.2))) u
    rw [evalChain_neg] at ih ⊢
    have hfn : (fun p : Int × β => (-(m * p.1), p.2)) = (fun p : Int × β => ((-m) * p.1, p.2)) := by
      funext p; rw [Int.neg_mul]
    simp only [listExtend, evalChain_append, evalChain_scale, ih, Int.neg_mul]
    rw [hfn, evalChain_scale (-m), Int.neg_mul]
    omega

private theorem signInt_succ (k : Nat) : signInt (k + 1) = -signInt k := by
  simp only [signInt]
  by_cases hk : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    simp [hk, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [hk, h1]

private theorem signInt_mul_signInt (a b : Nat) :
    signInt a * signInt b = signInt (a + b) := by
  simp only [signInt]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : ¬ ((a + b) % 2 = 0) := by omega
    simp [ha, hb, hab]
  · have hab : ¬ ((a + b) % 2 = 0) := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

private def conjDegen {H : Type} [Group H] (x : H) (n : Nat) (i : Fin (n + 1))
    (t : Fin n → H) : Fin (n + 1) → H :=
  fun j =>
    if hj : j.val < i.val then
      x * t ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ i.isLt)⟩ * x⁻¹
    else if hj2 : j.val = i.val then
      x
    else
      t ⟨j.val - 1, by omega⟩

private def conjHomotopyList {H : Type} [Group H] (x : H) (n : Nat)
    (t : Fin n → H) : List (Int × (Fin (n + 1) → H)) :=
  let rec go (k : Nat) (hk : k ≤ n + 1) : List (Int × (Fin (n + 1) → H)) :=
    match k with
    | 0 => []
    | m + 1 => (signInt m, conjDegen x n ⟨m, hk⟩ t) :: go m (Nat.le_of_succ_le hk)
  go (n + 1) (Nat.le_refl _)

private noncomputable def conjHomotopy {H : Type} [Group H] (x : H) (n : Nat) :
    BarChain H n → BarChain H (n + 1) :=
  freeAbExtend (conjHomotopyList x n)

private theorem barFace_conjDegen_lt {H : Type} [Group H] (x : H) (k : Nat)
    (m : Fin (k + 2)) (i : Fin (k + 3)) (hmi : i.val < m.val)
    (t : Fin (k + 1) → H) :
    barFace (k + 1) i (conjDegen x (k + 1) m t) =
      conjDegen x k ⟨m.val - 1, by omega⟩ (barFace k ⟨i.val, by omega⟩ t) := by
  funext j
  simp only [barFace, conjDegen]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    by_cases hjm : j.val < m.val - 1
    · have h1 : j.val + 1 < m.val := by omega
      simp [h1, hjm]
    · simp only [hjm, ↓reduceDIte]
      by_cases hjmeq : j.val = m.val - 1
      · have h1 : ¬ (j.val + 1 < m.val) := by omega
        have h2 : j.val + 1 = m.val := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos hjmeq]
      · have h1 : ¬ (j.val + 1 < m.val) := by omega
        have h2 : ¬ (j.val + 1 = m.val) := by omega
        simp only [h1, h2, hjmeq, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
  · have hilt : i.val < k + 2 := by omega
    have hiltk : i.val < k + 1 := by omega
    simp only [hi0, hilt, hiltk, ↓reduceDIte]
    by_cases hjm : j.val < m.val - 1
    · simp only [hjm, ↓reduceDIte]
      by_cases hj1 : j.val < i.val - 1
      · have h1 : j.val < m.val := by omega
        simp [hj1, h1]
      · simp only [hj1, ↓reduceIte]
        by_cases hj2 : j.val = i.val - 1
        · have h1 : i.val - 1 < m.val := by omega
          have h2 : i.val < m.val := hmi
          simp only [hj2, ↓reduceIte, h1, h2, ↓reduceDIte]
          simp only [mul_assoc, inv_mul_cancel_left]
        · have h1 : j.val + 1 < m.val := by omega
          simp [hj2, h1]
    · simp only [hjm, ↓reduceDIte]
      have hj_gt1 : ¬ (j.val < i.val - 1) := by omega
      have hj_gt2 : ¬ (j.val = i.val - 1) := by omega
      simp only [hj_gt1, hj_gt2, ↓reduceIte]
      by_cases hjmeq : j.val = m.val - 1
      · have h1 : ¬ (j.val + 1 < m.val) := by omega
        have h2 : j.val + 1 = m.val := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos hjmeq]
      · have h1 : ¬ (j.val + 1 < m.val) := by omega
        have h2 : ¬ (j.val + 1 = m.val) := by omega
        have h3 : ¬ (j.val - 1 < i.val - 1) := by omega
        have h4 : ¬ (j.val - 1 = i.val - 1) := by omega
        simp only [h1, h2, hjmeq, ↓reduceDIte, ↓reduceIte, h3, h4]
        congr 1; apply Fin.ext; dsimp; omega

private theorem barFace_conjDegen_gt {H : Type} [Group H] (x : H) (k : Nat)
    (m : Fin (k + 2)) (i : Fin (k + 3)) (hmi : m.val + 1 < i.val)
    (t : Fin (k + 1) → H) :
    barFace (k + 1) i (conjDegen x (k + 1) m t) =
      conjDegen x k ⟨m.val, by omega⟩ (barFace k ⟨i.val - 1, by omega⟩ t) := by
  funext j
  simp only [barFace, conjDegen]
  have hi0 : i.val ≠ 0 := by omega
  have hi10 : i.val - 1 ≠ 0 := by omega
  simp only [hi0, hi10, ↓reduceDIte]
  by_cases hilt : i.val < k + 2
  · have hilt' : i.val - 1 < k + 1 := by omega
    simp only [hilt, hilt', ↓reduceDIte]
    by_cases hjm : j.val < m.val
    · have h1 : j.val < i.val - 1 := by omega
      have h2 : j.val < i.val - 1 - 1 := by omega
      simp [hjm, h1, h2]
    · simp only [hjm, ↓reduceDIte]
      by_cases hjmeq : j.val = m.val
      · have h1 : j.val < i.val - 1 := by omega
        rw [if_pos h1, dif_pos hjmeq, dif_pos hjmeq]
      · simp only [hjmeq, ↓reduceDIte]
        by_cases hj1 : j.val < i.val - 1
        · have h1 : j.val - 1 < i.val - 1 - 1 := by omega
          simp only [hj1, h1, ↓reduceIte]
        · simp only [hj1, ↓reduceIte]
          by_cases hj2 : j.val = i.val - 1
          · have h1 : ¬ (i.val - 1 < m.val) := by omega
            have h2 : ¬ (i.val - 1 = m.val) := by omega
            have h3 : ¬ (i.val < m.val) := by omega
            have h4 : ¬ (i.val = m.val) := by omega
            have h5 : ¬ (j.val - 1 < i.val - 1 - 1) := by omega
            have h6 : j.val - 1 = i.val - 1 - 1 := by omega
            rw [if_pos hj2, if_neg h5, if_pos h6]
            simp only [h1, h2, h3, h4, ↓reduceDIte]
          · have h1 : ¬ (j.val + 1 < m.val) := by omega
            have h2 : ¬ (j.val + 1 = m.val) := by omega
            have h3 : ¬ (j.val - 1 < i.val - 1 - 1) := by omega
            have h4 : ¬ (j.val - 1 = i.val - 1 - 1) := by omega
            simp only [hj2, ↓reduceIte, h1, h2, h3, h4, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
  · have hilt' : ¬ (i.val - 1 < k + 1) := by omega
    simp only [hilt, hilt', ↓reduceDIte]

private theorem barFace_conjDegen_diag {H : Type} [Group H] (x : H) (n : Nat)
    (m : Nat) (hm : m < n) (t : Fin n → H) :
    barFace n ⟨m + 1, by omega⟩ (conjDegen x n ⟨m, by omega⟩ t) =
      barFace n ⟨m + 1, by omega⟩ (conjDegen x n ⟨m + 1, by omega⟩ t) := by
  funext j
  simp only [barFace, conjDegen]
  have h1 : m + 1 ≠ 0 := by omega
  have h2 : m + 1 < n + 1 := by omega
  simp only [h1, h2, ↓reduceDIte]
  by_cases hj1 : j.val < m + 1 - 1
  · have ha : j.val < m := by omega
    have hb : j.val < m + 1 := by omega
    simp only [hj1, ↓reduceIte, ha, hb, ↓reduceDIte]
  · simp only [hj1, ↓reduceIte]
    by_cases hj2 : j.val = m + 1 - 1
    · have ha1 : ¬ (m + 1 - 1 < m) := by omega
      have ha2 : m + 1 - 1 = m := by omega
      have ha3 : ¬ (m + 1 < m) := by omega
      have ha4 : ¬ (m + 1 = m) := by omega
      have hb1 : m + 1 - 1 < m + 1 := by omega
      have hb2 : ¬ (m + 1 < m + 1) := by omega
      rw [if_pos hj2, dif_neg ha1, dif_pos ha2, dif_neg ha3, dif_neg ha4, dif_pos hb1, dif_neg hb2, if_pos hj2]
      rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    · have ha1 : ¬ (j.val + 1 < m) := by omega
      have ha2 : ¬ (j.val + 1 = m) := by omega
      have hb1 : ¬ (j.val + 1 < m + 1) := by omega
      have hb2 : ¬ (j.val + 1 = m + 1) := by omega
      simp only [hj2, ↓reduceIte, ha1, ha2, hb1, hb2, ↓reduceDIte]

private theorem barFace_conjDegen_zero {H : Type} [Group H] (x : H) (n : Nat)
    (t : Fin n → H) :
    barFace n ⟨0, by omega⟩ (conjDegen x n ⟨0, by omega⟩ t) = t := by
  funext j
  simp [barFace, conjDegen]

private theorem barFace_conjDegen_last {H : Type} [Group H] (x : H) (n : Nat)
    (t : Fin n → H) :
    barFace n ⟨n + 1, by omega⟩ (conjDegen x n ⟨n, by omega⟩ t) =
      fun j => x * t j * x⁻¹ := by
  funext j
  have h2 : ¬ (n + 1 < n + 1) := by omega
  have hj : j.val < n := j.isLt
  simp [barFace, conjDegen, h2, hj]

private def sumFinInt : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | m + 1, f => f ⟨m, Nat.lt_succ_self m⟩ + sumFinInt m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem sumFinInt_add (k : Nat) (f g : Fin k → Int) :
    sumFinInt k (fun i => f i + g i) = sumFinInt k f + sumFinInt k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinInt, ih]
    omega

private theorem sumFinInt_zero (k : Nat) : sumFinInt k (fun _ => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [sumFinInt, ih]

private theorem sumFinInt_const_mul (k : Nat) (c : Int) (f : Fin k → Int) :
    sumFinInt k (fun i => c * f i) = c * sumFinInt k f := by
  induction k with
  | zero => simp [sumFinInt]
  | succ m ih => simp only [sumFinInt, ih, Int.mul_add]

private theorem sumFinInt_comm (a b : Nat) (f : Fin a → Fin b → Int) :
    sumFinInt a (fun i => sumFinInt b (fun j => f i j)) =
      sumFinInt b (fun j => sumFinInt a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumFinInt]
    exact (sumFinInt_zero b).symm
  | succ m ih =>
    simp only [sumFinInt, ih]
    rw [← sumFinInt_add]

private theorem sumFinInt_split_zero (k : Nat) (f : Fin (k + 1) → Int) :
    sumFinInt (k + 1) f = f ⟨0, Nat.zero_lt_succ k⟩ +
      sumFinInt k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction k with
  | zero => simp [sumFinInt]
  | succ m ih =>
    change f ⟨m + 1, _⟩ + sumFinInt (m + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
           f ⟨0, _⟩ + (f ⟨m + 1, _⟩ + sumFinInt m (fun i => f ⟨i.val + 1, _⟩))
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    dsimp only
    omega

private theorem evalChain_barBoundaryList_eq {H : Type} [Group H] (n : Nat)
    (s : Fin (n + 1) → H) (u : Fin n → H) :
    evalChain (barBoundaryList n s) u =
      sumFinInt (n + 2) (fun i =>
        @ite _ (u = barFace n i s) (Classical.propDecidable _) (signInt i.val) 0) := by
  simp only [barBoundaryList]
  suffices ∀ (k : Nat) (hk : k ≤ n + 2),
      evalChain (barBoundaryList.go n s k hk) u =
        sumFinInt k (fun i =>
          @ite _ (u = barFace n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ s)
            (Classical.propDecidable _) (signInt i.val) 0) from
    this (n + 2) (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [barBoundaryList.go, evalChain, sumFinInt, ih (Nat.le_of_succ_le hk)]

private theorem evalChain_listExtend_conjHomotopy {H : Type} [Group H] (x : H) (n : Nat)
    (t : Fin n → H) (u : Fin n → H) :
    evalChain (listExtend (barBoundaryList n) (conjHomotopyList x n t)) u =
      sumFinInt (n + 1) (fun m =>
        sumFinInt (n + 2) (fun i =>
          @ite _ (u = barFace n i (conjDegen x n m t)) (Classical.propDecidable _)
            (signInt (m.val + i.val)) 0)) := by
  simp only [conjHomotopyList]
  suffices ∀ (k : Nat) (hk : k ≤ n + 1),
      evalChain (listExtend (barBoundaryList n) (conjHomotopyList.go x n t k hk)) u =
        sumFinInt k (fun m =>
          sumFinInt (n + 2) (fun i =>
            @ite _ (u = barFace n i (conjDegen x n ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩ t))
              (Classical.propDecidable _) (signInt (m.val + i.val)) 0)) from
    this (n + 1) (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ r ih =>
    change evalChain ((barBoundaryList n (conjDegen x n ⟨r, hk⟩ t)).map (fun p => (signInt r * p.1, p.2)) ++
        listExtend (barBoundaryList n) (conjHomotopyList.go x n t r (Nat.le_of_succ_le hk))) u =
      sumFinInt (n + 2) (fun i => @ite _ (u = barFace n i (conjDegen x n ⟨r, hk⟩ t))
        (Classical.propDecidable _) (signInt (r + i.val)) 0) +
      sumFinInt r (fun m => sumFinInt (n + 2) (fun i =>
        @ite _ (u = barFace n i (conjDegen x n ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.le_of_succ_le hk)⟩ t))
          (Classical.propDecidable _) (signInt (m.val + i.val)) 0))
    rw [evalChain_append, evalChain_scale, evalChain_barBoundaryList_eq,
        ih (Nat.le_of_succ_le hk), ← sumFinInt_const_mul]
    congr 1
    apply congrArg (sumFinInt (n + 2))
    funext i
    by_cases h : u = barFace n i (conjDegen x n ⟨r, hk⟩ t)
    · simp [h, signInt_mul_signInt]
    · simp [h]

private theorem evalChain_conjHomotopyList_eq {H : Type} [Group H] (x : H) (k : Nat)
    (s : Fin k → H) (u : Fin (k + 1) → H) :
    evalChain (conjHomotopyList x k s) u =
      sumFinInt (k + 1) (fun m =>
        @ite _ (u = conjDegen x k m s) (Classical.propDecidable _) (signInt m.val) 0) := by
  simp only [conjHomotopyList]
  suffices ∀ (r : Nat) (hr : r ≤ k + 1),
      evalChain (conjHomotopyList.go x k s r hr) u =
        sumFinInt r (fun m =>
          @ite _ (u = conjDegen x k ⟨m.val, Nat.lt_of_lt_of_le m.isLt hr⟩ s)
            (Classical.propDecidable _) (signInt m.val) 0) from
    this (k + 1) (Nat.le_refl _)
  intro r hr
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [conjHomotopyList.go, evalChain, sumFinInt, ih (Nat.le_of_succ_le hr)]

private theorem evalChain_listExtend_barBoundary_conjHomotopy {H : Type} [Group H]
    (x : H) (k : Nat) (t : Fin (k + 1) → H) (u : Fin (k + 1) → H) :
    evalChain (listExtend (conjHomotopyList x k) (barBoundaryList k t)) u =
      sumFinInt (k + 2) (fun i =>
        sumFinInt (k + 1) (fun m =>
          @ite _ (u = conjDegen x k m (barFace k i t)) (Classical.propDecidable _)
            (signInt (i.val + m.val)) 0)) := by
  simp only [barBoundaryList]
  suffices ∀ (r : Nat) (hr : r ≤ k + 2),
      evalChain (listExtend (conjHomotopyList x k) (barBoundaryList.go k t r hr)) u =
        sumFinInt r (fun i =>
          sumFinInt (k + 1) (fun m =>
            @ite _ (u = conjDegen x k m (barFace k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ t))
              (Classical.propDecidable _) (signInt (i.val + m.val)) 0)) from
    this (k + 2) (Nat.le_refl _)
  intro r hr
  induction r with
  | zero => rfl
  | succ j ih =>
    change evalChain ((conjHomotopyList x k (barFace k ⟨j, hr⟩ t)).map (fun p => (signInt j * p.1, p.2)) ++
        listExtend (conjHomotopyList x k) (barBoundaryList.go k t j (Nat.le_of_succ_le hr))) u =
      sumFinInt (k + 1) (fun m => @ite _ (u = conjDegen x k m (barFace k ⟨j, hr⟩ t))
        (Classical.propDecidable _) (signInt (j + m.val)) 0) +
      sumFinInt j (fun i => sumFinInt (k + 1) (fun m =>
        @ite _ (u = conjDegen x k m (barFace k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩ t))
          (Classical.propDecidable _) (signInt (i.val + m.val)) 0))
    rw [evalChain_append, evalChain_scale, evalChain_conjHomotopyList_eq,
        ih (Nat.le_of_succ_le hr), ← sumFinInt_const_mul]
    congr 1
    apply congrArg (sumFinInt (k + 1))
    funext m
    by_cases h : u = conjDegen x k m (barFace k ⟨j, hr⟩ t)
    · simp [h, signInt_mul_signInt]
    · simp [h]

private theorem sumFinInt_double_triangle (k : Nat)
    (F : Fin (k + 2) → Fin (k + 3) → Int)
    (G : Fin (k + 3) → Fin (k + 2) → Int)
    (hlt : ∀ (m : Fin (k + 2)) (i : Fin (k + 3)), (h : i.val < m.val) →
      F m i + G ⟨i.val, by omega⟩ ⟨m.val - 1, by omega⟩ = 0)
    (hgt : ∀ (m : Fin (k + 2)) (i : Fin (k + 3)), (h : m.val + 1 < i.val) →
      F m i + G ⟨i.val - 1, by omega⟩ ⟨m.val, by omega⟩ = 0)
    (hdiag : ∀ (m : Nat) (hm : m < k + 1),
      F ⟨m, by omega⟩ ⟨m + 1, by omega⟩ + F ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ = 0) :
    sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => F m i)) +
    sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m => G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩)) =
      F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
      F ⟨k + 1, Nat.lt_succ_self _⟩ ⟨k + 2, Nat.lt_succ_self _⟩ := by
  have hsplitF : ∀ m : Fin (k + 2),
      sumFinInt (k + 3) (fun i => F m i) =
        sumFinInt (k + 3) (fun i => if i.val < m.val then F m i else 0) +
        (F m ⟨m.val, by omega⟩ + F m ⟨m.val + 1, by omega⟩) +
        sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F m i else 0) := by
    intro m
    have hpt : ∀ i : Fin (k + 3),
        F m i =
          (if i.val < m.val then F m i else 0) +
          ((if i.val = m.val then F m i else 0) + (if i.val = m.val + 1 then F m i else 0)) +
          (if m.val + 1 < i.val then F m i else 0) := by
      intro i
      by_cases h1 : i.val < m.val
      · have h2 : i.val ≠ m.val := by omega
        have h3 : i.val ≠ m.val + 1 := by omega
        have h4 : ¬ (m.val + 1 < i.val) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]; omega
      · by_cases h2 : i.val = m.val
        · have h3 : i.val ≠ m.val + 1 := by omega
          have h4 : ¬ (m.val + 1 < i.val) := by omega
          rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]; omega
        · by_cases h3 : i.val = m.val + 1
          · have h4 : ¬ (m.val + 1 < i.val) := by omega
            rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]; omega
          · have h4 : m.val + 1 < i.val := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte]; omega
    have hsum_eq : ∀ (n : Nat) (p : Fin n → Int) (j : Fin n),
        sumFinInt n (fun i => if i.val = j.val then p i else 0) = p j := by
      intro n p j
      induction n with
      | zero => exact Fin.elim0 j
      | succ r ih =>
        change (if r = j.val then p ⟨r, Nat.lt_succ_self r⟩ else 0) +
               sumFinInt r (fun i => if i.val = j.val then p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = p j
        by_cases hj : j.val = r
        · have hfeq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hj
          subst hfeq
          have hrest : sumFinInt r (fun i => if i.val = r then p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
            have h0 : (fun i : Fin r => if i.val = r then p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = fun _ => 0 := by
              funext i; exact if_neg (by omega)
            rw [h0, sumFinInt_zero]
          simp [hrest]
        · have hjlt : j.val < r := by omega
          have hne : r ≠ j.val := by omega
          simp only [hne, ↓reduceIte, Int.zero_add]
          exact ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hjlt⟩
    calc sumFinInt (k + 3) (fun i => F m i)
        = sumFinInt (k + 3) (fun i =>
            (if i.val < m.val then F m i else 0) +
            ((if i.val = m.val then F m i else 0) + (if i.val = m.val + 1 then F m i else 0)) +
            (if m.val + 1 < i.val then F m i else 0)) := by
          apply congrArg (sumFinInt (k + 3)); funext i; exact hpt i
      _ = sumFinInt (k + 3) (fun i => if i.val < m.val then F m i else 0) +
          (sumFinInt (k + 3) (fun i => if i.val = m.val then F m i else 0) +
           sumFinInt (k + 3) (fun i => if i.val = m.val + 1 then F m i else 0)) +
          sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F m i else 0) := by
          rw [sumFinInt_add, sumFinInt_add, sumFinInt_add]
      _ = _ := by
          rw [hsum_eq (k + 3) (F m) ⟨m.val, by omega⟩,
              hsum_eq (k + 3) (F m) ⟨m.val + 1, by omega⟩]
  have hG_split :
      sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m => G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩)) =
        sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m => if i.val ≤ m.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) +
        sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m => if m.val < i.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) := by
    rw [← sumFinInt_add]
    apply congrArg (sumFinInt (k + 2)); funext i
    rw [← sumFinInt_add]
    apply congrArg (sumFinInt (k + 1)); funext m
    by_cases h : i.val ≤ m.val
    · have h2 : ¬ (m.val < i.val) := by omega
      simp [h, h2]
    · have h2 : m.val < i.val := by omega
      simp [h, h2]
  have hcancel_lt :
      sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => if i.val < m.val then F m i else 0)) +
      sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m => if i.val ≤ m.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) = 0 := by
    rw [sumFinInt_split_zero (k + 1) (fun m => sumFinInt (k + 3) (fun i => if i.val < m.val then F m i else 0))]
    have h0 : sumFinInt (k + 3) (fun i => if i.val < 0 then F ⟨0, Nat.zero_lt_succ _⟩ i else 0) = 0 := by
      have hf : (fun i : Fin (k + 3) => if i.val < 0 then F ⟨0, Nat.zero_lt_succ _⟩ i else 0) = fun _ => 0 := by
        funext i; simp
      rw [hf, sumFinInt_zero]
    rw [h0, Int.zero_add]
    have hdrop : ∀ m : Fin (k + 1),
        sumFinInt (k + 3) (fun i => if i.val < m.val + 1 then F ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ i else 0) =
          sumFinInt (k + 2) (fun i => if i.val ≤ m.val then F ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
      intro m
      change (if k + 2 < m.val + 1 then F ⟨m.val + 1, _⟩ ⟨k + 2, _⟩ else 0) +
             sumFinInt (k + 2) (fun i => if i.val < m.val + 1 then F ⟨m.val + 1, _⟩ ⟨i.val, _⟩ else 0) = _
      have hlast : ¬ (k + 2 < m.val + 1) := by omega
      simp only [hlast, ↓reduceIte, Int.zero_add]
      apply congrArg (sumFinInt (k + 2)); funext i
      have hiff : i.val < m.val + 1 ↔ i.val ≤ m.val := by omega
      by_cases h : i.val ≤ m.val
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have hrew : sumFinInt (k + 1) (fun m => sumFinInt (k + 3) (fun i => if i.val < m.val + 1 then F ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ i else 0)) =
        sumFinInt (k + 1) (fun m => sumFinInt (k + 2) (fun i => if i.val ≤ m.val then F ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0)) := by
      apply congrArg (sumFinInt (k + 1)); funext m; exact hdrop m
    rw [hrew, sumFinInt_comm (k + 1) (k + 2), ← sumFinInt_add]
    have hzero : (fun i : Fin (k + 2) =>
        sumFinInt (k + 1) (fun m => if i.val ≤ m.val then F ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) +
        sumFinInt (k + 1) (fun m => if i.val ≤ m.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) =
        fun _ => 0 := by
      funext i
      rw [← sumFinInt_add]
      have hinner : (fun m : Fin (k + 1) =>
          (if i.val ≤ m.val then F ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) +
          (if i.val ≤ m.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) = fun _ => 0 := by
        funext m
        by_cases h : i.val ≤ m.val
        · simp only [h, ↓reduceIte]
          have hlt' : i.val < m.val + 1 := by omega
          exact hlt ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hlt'
        · simp [h]
      rw [hinner, sumFinInt_zero]
    rw [hzero, sumFinInt_zero]
  have hcancel_gt :
      sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F m i else 0)) +
      sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m => if m.val < i.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) = 0 := by
    have hF_peel :
        sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F m i else 0)) =
        sumFinInt (k + 1) (fun m => sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ i else 0)) := by
      change sumFinInt (k + 3) (fun i => if (k + 1) + 1 < i.val then F ⟨k + 1, Nat.lt_succ_self _⟩ i else 0) +
             sumFinInt (k + 1) (fun m => sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ i else 0)) = _
      have hlastm : sumFinInt (k + 3) (fun i => if (k + 1) + 1 < i.val then F ⟨k + 1, Nat.lt_succ_self _⟩ i else 0) = 0 := by
        have hf : (fun i : Fin (k + 3) => if (k + 1) + 1 < i.val then F ⟨k + 1, Nat.lt_succ_self _⟩ i else 0) = fun _ => 0 := by
          funext i; exact if_neg (by omega)
        rw [hf, sumFinInt_zero]
      rw [hlastm, Int.zero_add]
    rw [hF_peel]
    have hshift : ∀ m : Fin (k + 1),
        sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ i else 0) =
          sumFinInt (k + 2) (fun i => if m.val < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) := by
      intro m
      rw [sumFinInt_split_zero (k + 2)]
      have h0 : ¬ (m.val + 1 < 0) := by omega
      simp only [h0, ↓reduceIte, Int.zero_add]
      apply congrArg (sumFinInt (k + 2)); funext i
      have hiff : m.val + 1 < i.val + 1 ↔ m.val < i.val := by omega
      by_cases h : m.val < i.val
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have hrew : sumFinInt (k + 1) (fun m => sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ i else 0)) =
        sumFinInt (k + 1) (fun m => sumFinInt (k + 2) (fun i => if m.val < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0)) := by
      apply congrArg (sumFinInt (k + 1)); funext m; exact hshift m
    rw [hrew, sumFinInt_comm (k + 1) (k + 2), ← sumFinInt_add]
    have hzero : (fun i : Fin (k + 2) =>
        sumFinInt (k + 1) (fun m => if m.val < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) +
        sumFinInt (k + 1) (fun m => if m.val < i.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) =
        fun _ => 0 := by
      funext i
      rw [← sumFinInt_add]
      have hinner : (fun m : Fin (k + 1) =>
          (if m.val < i.val then F ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) +
          (if m.val < i.val then G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩ else 0)) = fun _ => 0 := by
        funext m
        by_cases h : m.val < i.val
        · simp only [h, ↓reduceIte]
          have hgt' : m.val + 1 < i.val + 1 := by omega
          exact hgt ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hgt'
        · simp [h]
      rw [hinner, sumFinInt_zero]
    rw [hzero, sumFinInt_zero]
  have htel : ∀ (r : Nat) (hr : r ≤ k + 1),
      sumFinInt (r + 1) (fun m =>
        F ⟨m.val, by omega⟩ ⟨m.val, by omega⟩ + F ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩) =
      F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
      F ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
    intro r hr
    induction r with
    | zero => simp [sumFinInt]
    | succ s ih =>
      change (F ⟨s + 1, _⟩ ⟨s + 1, _⟩ + F ⟨s + 1, _⟩ ⟨s + 2, _⟩) +
             sumFinInt (s + 1) (fun m => F ⟨m.val, by omega⟩ ⟨m.val, by omega⟩ + F ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩) =
             F ⟨0, _⟩ ⟨0, _⟩ + F ⟨s + 1, _⟩ ⟨s + 2, _⟩
      rw [ih (Nat.le_of_succ_le hr)]
      have hd := hdiag s (by omega)
      omega
  have hF_total :
      sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => F m i)) =
        sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => if i.val < m.val then F m i else 0)) +
        sumFinInt (k + 2) (fun m => F m ⟨m.val, by omega⟩ + F m ⟨m.val + 1, by omega⟩) +
        sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F m i else 0)) := by
    calc sumFinInt (k + 2) (fun m => sumFinInt (k + 3) (fun i => F m i))
        = sumFinInt (k + 2) (fun m =>
            sumFinInt (k + 3) (fun i => if i.val < m.val then F m i else 0) +
            (F m ⟨m.val, by omega⟩ + F m ⟨m.val + 1, by omega⟩) +
            sumFinInt (k + 3) (fun i => if m.val + 1 < i.val then F m i else 0)) := by
          apply congrArg (sumFinInt (k + 2)); funext m; exact hsplitF m
      _ = _ := by rw [sumFinInt_add, sumFinInt_add]
  have hdiag_tot :
      sumFinInt (k + 2) (fun m => F m ⟨m.val, by omega⟩ + F m ⟨m.val + 1, by omega⟩) =
        F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
        F ⟨k + 1, Nat.lt_succ_self _⟩ ⟨k + 2, Nat.lt_succ_self _⟩ :=
    htel (k + 1) (Nat.le_refl _)
  rw [hF_total, hG_split, hdiag_tot]
  omega

private theorem conjHomotopy_spec {H : Type} [Group H] (x : H) (n : Nat) (c : BarChain H n)
    (hc : IsBarCycle n c) :
    barBoundary n (conjHomotopy x n c) = c - barChainMap (fun y => x * y * x⁻¹) n c := by
  cases n with
  | zero =>
    refine Quotient.inductionOn c ?_
    intro l
    apply Quotient.sound; intro u
    show evalChain (listExtend (barBoundaryList 0) (listExtend (conjHomotopyList x 0) l)) u =
         evalChain (l ++ (listExtend (fun t => [(1, fun i => x * t i * x⁻¹)]) l).map (fun p => (-p.1, p.2))) u
    have hzero_bd : ∀ s : Fin 1 → H, evalChain (barBoundaryList 0 s) u = 0 := by
      intro s
      simp only [barBoundaryList, barBoundaryList.go, evalChain, signInt]
      have heq : barFace 0 ⟨1, by omega⟩ s = barFace 0 ⟨0, by omega⟩ s :=
        funext fun j => Fin.elim0 j
      rw [heq]
      by_cases hu : u = barFace 0 ⟨0, by omega⟩ s
      · simp only [hu, ↓reduceIte]; omega
      · simp only [hu, ↓reduceIte]; rfl
    have hlhs : ∀ m : List (Int × (Fin 1 → H)), evalChain (listExtend (barBoundaryList 0) m) u = 0 := by
      intro m
      induction m with
      | nil => rfl
      | cons p xs ih =>
        rcases p with ⟨a, s⟩
        simp [listExtend, evalChain_append, evalChain_scale, hzero_bd s, ih]
    rw [hlhs, evalChain_append, evalChain_neg, listExtend_map_single]
    have hmap_id : l.map (fun p => (p.1, fun i : Fin 0 => x * p.2 i * x⁻¹)) = l := by
      induction l with
      | nil => rfl
      | cons p xs ih =>
        rcases p with ⟨a, s⟩
        simp only [List.map_cons, ih]
        congr 2; funext i; exact Fin.elim0 i
    rw [hmap_id]
    omega
  | succ k =>
    have hcyc : barBoundary k c = 0 := hc
    have hmain : barBoundary (k + 1) (conjHomotopy x (k + 1) c) +
        conjHomotopy x k (barBoundary k c) =
        c - barChainMap (fun y => x * y * x⁻¹) (k + 1) c := by
      refine Quotient.inductionOn c ?_
      intro l
      apply Quotient.sound; intro u
      show evalChain (listExtend (barBoundaryList (k + 1)) (listExtend (conjHomotopyList x (k + 1)) l) ++
                      listExtend (conjHomotopyList x k) (listExtend (barBoundaryList k) l)) u =
           evalChain (l ++ (listExtend (fun t => [(1, fun i => x * t i * x⁻¹)]) l).map (fun p => (-p.1, p.2))) u
      rw [evalChain_append, evalChain_append, evalChain_neg, listExtend_map_single]
      induction l with
      | nil => simp [listExtend, evalChain]
      | cons p xs ih =>
        rcases p with ⟨a, t⟩
        simp only [listExtend, listExtend_append, List.map_cons, evalChain_append]
        have hscale_ext : ∀ {α β : Type} (φ : α → List (Int × β)) (m : Int) (v : List (Int × α)) (z : β),
            evalChain (listExtend φ (v.map (fun q => (m * q.1, q.2)))) z =
              m * evalChain (listExtend φ v) z := by
          intro α β φ m v z
          induction v with
          | nil => simp [listExtend, evalChain]
          | cons q qs ihq =>
            rcases q with ⟨r, w⟩
            simp only [List.map_cons, listExtend, evalChain_append, evalChain_scale, ihq, Int.mul_add]
            rw [Int.mul_assoc]
        rw [hscale_ext, hscale_ext]
        have hbasis :
            evalChain (listExtend (barBoundaryList (k + 1)) (conjHomotopyList x (k + 1) t)) u +
            evalChain (listExtend (conjHomotopyList x k) (barBoundaryList k t)) u =
            (@ite _ (u = t) (Classical.propDecidable _) (1 : Int) 0) -
            (@ite _ (u = fun i => x * t i * x⁻¹) (Classical.propDecidable _) (1 : Int) 0) := by
          rw [evalChain_listExtend_conjHomotopy, evalChain_listExtend_barBoundary_conjHomotopy]
          let F : Fin (k + 2) → Fin (k + 3) → Int := fun m i =>
            @ite _ (u = barFace (k + 1) i (conjDegen x (k + 1) m t)) (Classical.propDecidable _)
              (signInt (m.val + i.val)) 0
          let G : Fin (k + 3) → Fin (k + 2) → Int := fun i m =>
            if hi : i.val < k + 2 then
              if hm : m.val < k + 1 then
                @ite _ (u = conjDegen x k ⟨m.val, hm⟩ (barFace k ⟨i.val, hi⟩ t))
                  (Classical.propDecidable _) (signInt (i.val + m.val)) 0
              else 0
            else 0
          have hGeq :
              sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m =>
                @ite _ (u = conjDegen x k m (barFace k i t)) (Classical.propDecidable _)
                  (signInt (i.val + m.val)) 0)) =
              sumFinInt (k + 2) (fun i => sumFinInt (k + 1) (fun m =>
                G ⟨i.val, by omega⟩ ⟨m.val, by omega⟩)) := by
            apply congrArg (sumFinInt (k + 2)); funext i
            apply congrArg (sumFinInt (k + 1)); funext m
            simp [G, i.isLt, m.isLt]
          rw [hGeq]
          have htri := sumFinInt_double_triangle k F G
            (by
              intro m i hmi
              simp only [F, G, show i.val < k + 2 by omega, show m.val - 1 < k + 1 by omega, ↓reduceDIte]
              rw [barFace_conjDegen_lt x k m i hmi t]
              have hsign : signInt (m.val + i.val) = -signInt (i.val + (m.val - 1)) := by
                have heq : m.val + i.val = (i.val + (m.val - 1)) + 1 := by omega
                rw [heq, signInt_succ]
              by_cases hu : u = conjDegen x k ⟨m.val - 1, by omega⟩ (barFace k ⟨i.val, by omega⟩ t)
              · simp only [hu, ↓reduceIte, hsign]; omega
              · simp [hu])
            (by
              intro m i hmi
              simp only [F, G, show i.val - 1 < k + 2 by omega, show m.val < k + 1 by omega, ↓reduceDIte]
              rw [barFace_conjDegen_gt x k m i hmi t]
              have hsign : signInt (m.val + i.val) = -signInt ((i.val - 1) + m.val) := by
                have heq : m.val + i.val = ((i.val - 1) + m.val) + 1 := by omega
                rw [heq, signInt_succ]
              by_cases hu : u = conjDegen x k ⟨m.val, by omega⟩ (barFace k ⟨i.val - 1, by omega⟩ t)
              · simp only [hu, ↓reduceIte, hsign]; omega
              · simp [hu])
            (by
              intro m hm
              simp only [F]
              rw [barFace_conjDegen_diag x (k + 1) m hm t]
              have hsign : signInt (m + 1 + (m + 1)) = -signInt (m + (m + 1)) := by
                have heq : m + 1 + (m + 1) = (m + (m + 1)) + 1 := by omega
                rw [heq, signInt_succ]
              by_cases hu : u = barFace (k + 1) ⟨m + 1, by omega⟩ (conjDegen x (k + 1) ⟨m + 1, by omega⟩ t)
              · simp only [hu, ↓reduceIte, hsign]; omega
              · simp [hu])
          rw [htri]
          simp only [F]
          rw [barFace_conjDegen_zero x (k + 1) t, barFace_conjDegen_last x (k + 1) t]
          have hs0 : signInt (0 + 0) = 1 := rfl
          have hs1 : signInt ((k + 1) + (k + 2)) = -1 := by
            simp only [signInt]
            have hodd : ¬ (((k + 1) + (k + 2)) % 2 = 0) := by omega
            simp [hodd]
          rw [hs0, hs1]
          by_cases hu1 : u = t <;> by_cases hu2 : u = fun i => x * t i * x⁻¹
          · rw [if_pos hu1, if_pos hu2, if_pos hu2]; rfl
          · rw [if_pos hu1, if_neg hu2, if_neg hu2]; rfl
          · rw [if_neg hu1, if_pos hu2, if_pos hu2]; rfl
          · rw [if_neg hu1, if_neg hu2, if_neg hu2]; rfl
        have hstep : a * (evalChain (listExtend (barBoundaryList (k + 1)) (conjHomotopyList x (k + 1) t)) u +
            evalChain (listExtend (conjHomotopyList x k) (barBoundaryList k t)) u) =
            (@ite _ (u = t) (Classical.propDecidable _) a 0) -
            (@ite _ (u = fun i => x * t i * x⁻¹) (Classical.propDecidable _) a 0) := by
          rw [hbasis]
          by_cases hu1 : u = t <;> by_cases hu2 : u = fun i => x * t i * x⁻¹
          · rw [if_pos hu1, if_pos hu1, if_pos hu2, if_pos hu2]; simp only [Int.sub_self, Int.mul_zero]
          · rw [if_pos hu1, if_pos hu1, if_neg hu2, if_neg hu2]; simp only [Int.sub_zero, Int.mul_one]
          · rw [if_neg hu1, if_neg hu1, if_pos hu2, if_pos hu2]; simp only [Int.zero_sub, Int.mul_neg, Int.mul_one]
          · rw [if_neg hu1, if_neg hu1, if_neg hu2, if_neg hu2]; simp only [Int.sub_self, Int.mul_zero]
        simp only [evalChain]
        have hmul_add := Int.mul_add a
          (evalChain (listExtend (barBoundaryList (k + 1)) (conjHomotopyList x (k + 1) t)) u)
          (evalChain (listExtend (conjHomotopyList x k) (barBoundaryList k t)) u)
        omega
    rw [hcyc] at hmain
    have h0 : conjHomotopy x k 0 = 0 := rfl
    rw [h0, add_zero] at hmain
    exact hmain

private theorem inner_conj_homology_id (G : Type) [Group G] (n : Nat) (p : G)
    (hp : (perfectRadical G).mem p)
    (x : GroupHomology (SubgroupCarrier (perfectRadical G)) n) :
    (conjHomologyAction G n).act p x = x := by
  refine Quotient.inductionOn x ?_
  intro c
  apply Quotient.sound
  let p' : SubgroupCarrier (perfectRadical G) := ⟨p, hp⟩
  refine ⟨-conjHomotopy p' n c.val, ?_⟩
  have hfun : conjOnPerfectRadical p = (fun y : SubgroupCarrier (perfectRadical G) => p' * y * p'⁻¹) := by
    funext y; apply Subtype.ext; rfl
  show barBoundary n (-conjHomotopy p' n c.val) =
       barChainMap (conjOnPerfectRadical p) n c.val - c.val
  rw [barBoundary, freeAbExtend_neg, ← barBoundary,
      conjHomotopy_spec p' n c.val c.property, hfun,
      sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]

private theorem perfect_H1_eq_zero {P : Type} [Group P] (hP : IsPerfect (topSubgroup P))
    (x : GroupHomology P 1) : x = 0 := by
  have h1_rel : ∀ a b : P,
      IsBarBoundary 1 (mkBar [(1, fun _ : Fin 1 => a), (1, fun _ : Fin 1 => b), (-1, fun _ : Fin 1 => a * b)]) := by
    intro a b
    let t : Fin 2 → P := fun i => if i.val = 0 then a else b
    refine ⟨mkBar [(1, t)], ?_⟩
    apply Quotient.sound; intro u
    have hf0 : barFace 1 ⟨0, by omega⟩ t = fun _ => b := by funext j; simp [barFace, t]
    have hf1 : barFace 1 ⟨1, by omega⟩ t = fun _ => a * b := by funext j; simp [barFace, t]
    have hf2 : barFace 1 ⟨2, by omega⟩ t = fun _ => a := by funext j; simp [barFace, t]
    show evalChain (listExtend (barBoundaryList 1) [(1, t)]) u =
         evalChain [(1, fun _ => a), (1, fun _ => b), (-1, fun _ => a * b)] u
    simp only [listExtend, List.append_nil, Int.one_mul,
               barBoundaryList, barBoundaryList.go, hf0, hf1, hf2, evalChain]
    have hs0 : signInt 0 = 1 := rfl
    have hs1 : signInt 1 = -1 := rfl
    have hs2 : signInt 2 = 1 := rfl
    rw [hs0, hs1, hs2]
    simp only [List.map_cons, List.map_nil, evalChain]
    omega
  have hB_add : ∀ {c₁ c₂ : BarChain P 1}, IsBarBoundary 1 c₁ → IsBarBoundary 1 c₂ →
      IsBarBoundary 1 (c₁ + c₂) := by
    intro c₁ c₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    exact ⟨b₁ + b₂, by change freeAbExtend (barBoundaryList 1) (b₁ + b₂) = c₁ + c₂; rw [freeAbExtend_add]; exact congrArg₂ (· + ·) hb₁ hb₂⟩
  have hB_neg : ∀ {c : BarChain P 1}, IsBarBoundary 1 c → IsBarBoundary 1 (-c) := by
    intro c ⟨b, hb⟩
    exact ⟨-b, by change freeAbExtend (barBoundaryList 1) (-b) = -c; rw [freeAbExtend_neg]; exact congrArg (-·) hb⟩
  let single1 : P → BarChain P 1 := fun g => mkBar [(1, fun _ => g)]
  have hmul_b : ∀ a b : P, IsBarBoundary 1 (single1 a + single1 b - single1 (a * b)) := by
    intro a b
    have h := h1_rel a b
    have heq : single1 a + single1 b - single1 (a * b) =
        mkBar [(1, fun _ : Fin 1 => a), (1, fun _ : Fin 1 => b), (-1, fun _ : Fin 1 => a * b)] := by
      apply Quotient.sound; intro u
      show evalChain ([(1, fun _ => a)] ++ [(1, fun _ => b)] ++ [(-1, fun _ => a * b)]) u = _
      rfl
    rw [heq]; exact h
  have hone_b : IsBarBoundary 1 (single1 1) := by
    have h := hmul_b 1 1
    rw [mul_one, add_sub_cancel_right] at h
    exact h
  have hinv_b : ∀ a : P, IsBarBoundary 1 (single1 a + single1 a⁻¹) := by
    intro a
    have h := hmul_b a a⁻¹
    rw [mul_inv_cancel] at h
    have h2 := hB_add h hone_b
    rw [sub_add_cancel] at h2
    exact h2
  have hcomm_b : ∀ a b : P, IsBarBoundary 1 (single1 (a * b * a⁻¹ * b⁻¹)) := by
    intro a b
    have h1 := hmul_b (a * b * a⁻¹) b⁻¹
    have h2 := hmul_b (a * b) a⁻¹
    have h3 := hmul_b a b
    have h4 := hinv_b a
    have h5 := hinv_b b
    have hsum := hB_add (hB_add (hB_neg h1) (hB_neg h2)) (hB_add (hB_neg h3) (hB_add h4 h5))
    have heq : -(single1 (a * b * a⁻¹) + single1 b⁻¹ - single1 (a * b * a⁻¹ * b⁻¹)) +
        -(single1 (a * b) + single1 a⁻¹ - single1 (a * b * a⁻¹)) +
        (-(single1 a + single1 b - single1 (a * b)) +
         ((single1 a + single1 a⁻¹) + (single1 b + single1 b⁻¹))) =
        single1 (a * b * a⁻¹ * b⁻¹) := by
      let A := single1 a
      let B := single1 b
      let Ai := single1 a⁻¹
      let Bi := single1 b⁻¹
      let AB := single1 (a * b)
      let ABAi := single1 (a * b * a⁻¹)
      let C := single1 (a * b * a⁻¹ * b⁻¹)
      show -(ABAi + Bi - C) + -(AB + Ai - ABAi) + (-(A + B - AB) + ((A + Ai) + (B + Bi))) = C
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
      have p1 : C + (-Bi + -ABAi) + (ABAi + (-Ai + -AB)) = C + -Bi + -Ai + -AB := by
        calc C + (-Bi + -ABAi) + (ABAi + (-Ai + -AB))
            = C + -Bi + (-ABAi + ABAi) + (-Ai + -AB) := by simp only [add_assoc]
          _ = C + -Bi + -Ai + -AB := by rw [neg_add_cancel, add_zero, ← add_assoc]
      have p2 : (AB + (-B + -A)) + ((A + Ai) + (B + Bi)) = AB + Ai + Bi := by
        calc (AB + (-B + -A)) + ((A + Ai) + (B + Bi))
            = AB + -B + (-A + A) + Ai + (B + Bi) := by simp only [add_assoc]
          _ = AB + (-B + (Ai + B)) + Bi := by rw [neg_add_cancel, add_zero]; simp only [add_assoc]
          _ = AB + (-B + B + Ai) + Bi := by rw [add_comm Ai B, ← add_assoc (-B) B Ai]
          _ = AB + Ai + Bi := by rw [neg_add_cancel, zero_add]
      rw [p1, p2]
      calc C + -Bi + -Ai + -AB + (AB + Ai + Bi)
          = C + -Bi + -Ai + (-AB + AB) + Ai + Bi := by simp only [add_assoc]
        _ = C + -Bi + (-Ai + Ai) + Bi := by rw [neg_add_cancel, add_zero]; simp only [add_assoc]
        _ = C + (-Bi + Bi) := by rw [neg_add_cancel, add_zero, add_assoc]
        _ = C := by rw [neg_add_cancel, add_zero]
    rw [heq] at hsum
    exact hsum
  have hall_single : ∀ g : P, IsBarBoundary 1 (single1 g) := by
    intro g
    have hg : (derivedSubgroup (topSubgroup P)).mem g := hP g trivial
    induction hg with
    | of h =>
      rcases h with ⟨a, b, _, _, rfl⟩
      exact hcomm_b a b
    | one => exact hone_b
    | @mul u v _ _ ih1 ih2 =>
      have h := hB_add (hB_add ih1 ih2) (hB_neg (hmul_b u v))
      have heq : single1 u + single1 v + -(single1 u + single1 v - single1 (u * v)) = single1 (u * v) := by
        rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm (single1 (u * v)), ← add_assoc,
            add_neg_cancel, zero_add]
      rw [heq] at h; exact h
    | @inv u _ ih =>
      have h := hB_add (hinv_b u) (hB_neg ih)
      have heq : single1 u + single1 u⁻¹ + -single1 u = single1 u⁻¹ := by
        rw [add_comm (single1 u), add_assoc, add_neg_cancel, add_zero]
      rw [heq] at h; exact h
  have hscale_b : ∀ (k : Int) (g : P),
      IsBarBoundary 1 (mkBar [(k, fun _ : Fin 1 => g)]) := by
    intro k g
    have hnat : ∀ n : Nat, IsBarBoundary 1 (mkBar [(Int.ofNat n, fun _ : Fin 1 => g)]) := by
      intro n
      induction n with
      | zero =>
        refine ⟨0, ?_⟩
        apply Quotient.sound; intro u
        show evalChain [] u = evalChain [(0, fun _ => g)] u
        simp [evalChain]
      | succ m ih =>
        have h := hB_add ih (hall_single g)
        have heq : mkBar [(Int.ofNat m, fun _ : Fin 1 => g)] + single1 g =
            mkBar [(Int.ofNat (m + 1), fun _ : Fin 1 => g)] := by
          apply Quotient.sound; intro u
          show evalChain ([(Int.ofNat m, fun _ => g)] ++ [(1, fun _ => g)]) u = _
          simp only [List.cons_append, List.nil_append, evalChain]
          by_cases hu : u = fun _ => g
          · simp only [hu, ↓reduceIte]; rfl
          · simp only [hu, ↓reduceIte]; rfl
        rw [heq] at h; exact h
    cases k with
    | ofNat n => exact hnat n
    | negSucc n =>
      have h := hB_neg (hnat (n + 1))
      have heq : -(mkBar [(Int.ofNat (n + 1), fun _ : Fin 1 => g)]) =
          mkBar [(Int.negSucc n, fun _ : Fin 1 => g)] := by
        apply Quotient.sound; intro u
        show evalChain [(-Int.ofNat (n + 1), fun _ => g)] u = _
        rfl
      rw [heq] at h; exact h
  refine Quotient.inductionOn x ?_
  intro c
  apply Quotient.sound
  show IsBarBoundary 1 (c.val - 0)
  rw [sub_zero']
  refine Quotient.inductionOn c.val ?_
  intro l
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons p xs ih =>
    rcases p with ⟨k, t⟩
    have ht : t = fun _ : Fin 1 => t ⟨0, Nat.zero_lt_one⟩ := by
      funext i; congr 1; apply Fin.ext; omega
    have hcons : mkBar ((k, t) :: xs) =
        mkBar [(k, fun _ : Fin 1 => t ⟨0, Nat.zero_lt_one⟩)] + mkBar xs := by
      apply Quotient.sound; intro u; rw [ht]; rfl
    rw [show Quotient.mk (freeAbSetoid _) ((k, t) :: xs) = mkBar ((k, t) :: xs) from rfl, hcons]
    exact hB_add (hscale_b k (t ⟨0, Nat.zero_lt_one⟩)) ih

private theorem perfectRadical_carrier_isPerfect (G : Type) [Group G] :
    IsPerfect (topSubgroup (SubgroupCarrier (perfectRadical G))) := by
  intro x _
  have hx : (derivedSubgroup (perfectRadical G)).mem x.val :=
    perfectRadical_isPerfect G x.val x.property
  have hlift : ∀ {y : G}, (derivedSubgroup (perfectRadical G)).mem y →
      ∀ (hy : (perfectRadical G).mem y),
        (derivedSubgroup (topSubgroup (SubgroupCarrier (perfectRadical G)))).mem ⟨y, hy⟩ := by
    intro y hy
    induction hy with
    | of h =>
      intro _
      rcases h with ⟨a, b, ha, hb, rfl⟩
      exact GenClosure.of ⟨⟨a, ha⟩, ⟨b, hb⟩, trivial, trivial, Subtype.ext rfl⟩
    | one =>
      intro _
      exact GenClosure.one
    | @mul u v hu hv ih1 ih2 =>
      intro _
      have huP : (perfectRadical G).mem u :=
        genClosure_le_subgroup (by
          intro z hz; rcases hz with ⟨a, b, ha, hb, rfl⟩
          exact (perfectRadical G).mul_mem ((perfectRadical G).mul_mem ((perfectRadical G).mul_mem ha hb)
            ((perfectRadical G).inv_mem ha)) ((perfectRadical G).inv_mem hb)) hu
      have hvP : (perfectRadical G).mem v :=
        genClosure_le_subgroup (by
          intro z hz; rcases hz with ⟨a, b, ha, hb, rfl⟩
          exact (perfectRadical G).mul_mem ((perfectRadical G).mul_mem ((perfectRadical G).mul_mem ha hb)
            ((perfectRadical G).inv_mem ha)) ((perfectRadical G).inv_mem hb)) hv
      exact GenClosure.mul (ih1 huP) (ih2 hvP)
    | @inv u hu ih =>
      intro _
      have huP : (perfectRadical G).mem u :=
        genClosure_le_subgroup (by
          intro z hz; rcases hz with ⟨a, b, ha, hb, rfl⟩
          exact (perfectRadical G).mul_mem ((perfectRadical G).mul_mem ((perfectRadical G).mul_mem ha hb)
            ((perfectRadical G).inv_mem ha)) ((perfectRadical G).inv_mem hb)) hu
      exact GenClosure.inv (ih huP)
  exact hlift hx x.property

/-! ### 4. Part 3: Equivalence of `IsNilpotentAction` and `HasCentralFiltration` -/

private theorem modLCS_invariant {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (n : Nat) :
    ∀ (q : Q) (m : M), (modLCS α n).mem m → (modLCS α n).mem (α.act q m) := by
  induction n with
  | zero => intro _ _ _; trivial
  | succ k _ =>
    intro r m hm
    induction hm with
    | of h =>
      rcases h with ⟨q, x, hx, rfl⟩
      have h1 : (modLCS α (k + 1)).mem (α.act (r * q) x - x) :=
        AddGenClosure.of ⟨r * q, x, hx, rfl⟩
      have h2 : (modLCS α (k + 1)).mem (α.act r x - x) :=
        AddGenClosure.of ⟨r, x, hx, rfl⟩
      have h3 := (modLCS α (k + 1)).add_mem h1 ((modLCS α (k + 1)).neg_mem h2)
      have heq : (α.act (r * q) x - x) + -(α.act r x - x) = α.act r (α.act q x - x) := by
        rw [act_sub, α.act_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            neg_add_rev, neg_neg, add_assoc, ← add_assoc (-x) x (-α.act r x),
            neg_add_cancel, zero_add]
      rw [heq] at h3
      exact h3
    | zero => rw [act_zero]; exact (modLCS α (k + 1)).zero_mem
    | add _ _ ih1 ih2 => rw [α.act_add]; exact (modLCS α (k + 1)).add_mem ih1 ih2
    | neg _ ih => rw [act_neg]; exact (modLCS α (k + 1)).neg_mem ih

private theorem modLCS_antitone {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (k : Nat) (m : M) (hm : (modLCS α (k + 1)).mem m) :
    (modLCS α k).mem m := by
  exact addGenClosure_le_subgroup (by
    intro x hx
    rcases hx with ⟨q, y, hy, rfl⟩
    rw [sub_eq_add_neg]
    exact (modLCS α k).add_mem (modLCS_invariant α k q y hy) ((modLCS α k).neg_mem hy)) hm

private theorem part3_nilpotent_iff_filtration {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) : IsNilpotentAction α ↔ HasCentralFiltration α := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i => modLCS α i.val, fun _ => trivial, hc, ?_, ?_, ?_⟩
    · intro k _ m hm; exact modLCS_antitone α k m hm
    · intro i q m hm; exact modLCS_invariant α i.val q m hm
    · intro k _ q m hm; exact AddGenClosure.of ⟨q, m, hm, rfl⟩
  · rintro ⟨c, F, h0, hc, _, _, hcent⟩
    have hle : ∀ (k : Nat) (hk : k ≤ c) (m : M),
        (modLCS α k).mem m → (F ⟨k, Nat.lt_succ_of_le hk⟩).mem m := by
      intro k
      induction k with
      | zero => intro _ m _; exact h0 m
      | succ r ih =>
        intro hr m hm
        exact addGenClosure_le_subgroup (by
          intro x hx
          rcases hx with ⟨q, y, hy, rfl⟩
          exact hcent r hr q y (ih (Nat.le_of_succ_le hr) y hy)) hm
    exact ⟨c, fun m hm => hc m (hle c (Nat.le_refl c) m hm)⟩

/-! ### 5. Part 4 & Part 5: Nilpotent Groups, Perfect Groups, and Inner-Conjugation Condition -/

private theorem perfect_le_lcs {G : Type} [Group G] {H : Subgroup' G} (hH : IsPerfect H) :
    ∀ (n : Nat) (x : G), H.mem x → (lowerCentralSeries G n).mem x := by
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro x hx
    exact genClosure_mono (by
      intro y hy
      rcases hy with ⟨a, b, _, hb, rfl⟩
      exact ⟨a, b, trivial, ih b hb, rfl⟩) (hH x hx)

private theorem quillenPi1_lcs_lift {G : Type} [Group G] (n : Nat) :
    ∀ q : QuillenPi1 G, (lowerCentralSeries (QuillenPi1 G) n).mem q →
      ∃ g : G, (lowerCentralSeries G n).mem g ∧ mkPi1 g = q := by
  induction n with
  | zero =>
    intro q _
    rcases Quotient.exists_rep q with ⟨g, rfl⟩
    exact ⟨g, trivial, rfl⟩
  | succ k ih =>
    intro q hq
    induction hq with
    | of h =>
      rcases h with ⟨qa, qb, _, hqb, rfl⟩
      rcases Quotient.exists_rep qa with ⟨a, rfl⟩
      rcases ih qb hqb with ⟨b, hb, rfl⟩
      exact ⟨a * b * a⁻¹ * b⁻¹, GenClosure.of ⟨a, b, trivial, hb, rfl⟩, rfl⟩
    | one => exact ⟨1, GenClosure.one, rfl⟩
    | mul _ _ ih1 ih2 =>
      rcases ih1 with ⟨g1, hg1, heq1⟩
      rcases ih2 with ⟨g2, hg2, heq2⟩
      exact ⟨g1 * g2, GenClosure.mul hg1 hg2, by rw [← mkPi1_mul, heq1, heq2]⟩
    | inv _ ih1 =>
      rcases ih1 with ⟨g, hg, heq⟩
      exact ⟨g⁻¹, GenClosure.inv hg, by rw [← mkPi1_inv, heq]⟩

private theorem trivial_action_isNilpotent {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (htriv : ∀ (q : Q) (m : M), α.act q m = m) :
    IsNilpotentAction α := by
  refine ⟨1, fun m hm => ?_⟩
  let botM : AddSubgroup' M :=
    { mem := fun x => x = 0
      zero_mem := rfl
      add_mem := fun ha hb => by rw [ha, hb, add_zero]
      neg_mem := fun ha => by rw [ha]; exact neg_zero' }
  exact addGenClosure_le_subgroup (H := botM) (by
    intro x hx
    rcases hx with ⟨q, y, _, rfl⟩
    rw [htriv q y, sub_self]) hm

private theorem part4a_nilpotent_group (G : Type) [Group G] (hG : IsNilpotentGroup G) :
    (∀ x : G, (perfectRadical G).mem x → x = 1) ∧ IsNilpotentBGPlus G := by
  rcases hG with ⟨c, hc⟩
  have hP_triv : ∀ x : G, (perfectRadical G).mem x → x = 1 := fun x hx =>
    hc x (perfect_le_lcs (perfectRadical_isPerfect G) c x hx)
  refine ⟨hP_triv, ⟨c, ?_⟩, ?_⟩
  · intro q hq
    rcases quillenPi1_lcs_lift c q hq with ⟨g, hg, rfl⟩
    rw [hc g hg]
    rfl
  · intro n
    apply trivial_action_isNilpotent
    intro g x
    have hconj_eq : conjOnPerfectRadical g = conjOnPerfectRadical (1 : G) := by
      funext y
      apply Subtype.ext
      have hy1 : y.val = 1 := hP_triv y.val y.property
      show g * y.val * g⁻¹ = 1 * y.val * 1⁻¹
      rw [hy1, mul_one, mul_inv_cancel, one_mul, mul_inv_cancel]
    have hact_eq : (conjHomologyAction G n).act g x = (conjHomologyAction G n).act 1 x := by
      refine Quotient.inductionOn x ?_
      intro c'
      apply Quotient.sound
      refine ⟨0, ?_⟩
      show barBoundary n 0 =
           barChainMap (conjOnPerfectRadical g) n c'.val -
           barChainMap (conjOnPerfectRadical 1) n c'.val
      rw [hconj_eq, sub_self]; rfl
    rw [hact_eq, (conjHomologyAction G n).act_one]

private theorem part4b_perfect_group (G : Type) [Group G] (hG : IsPerfect (topSubgroup G)) :
    (∀ q : QuillenPi1 G, q = 1) ∧ IsNilpotentBGPlus G := by
  have hall : ∀ g : G, (perfectRadical G).mem g := fun g =>
    perfectRadical_maximal (topSubgroup G) hG trivial
  have hq1 : ∀ q : QuillenPi1 G, q = 1 := by
    intro q
    rcases Quotient.exists_rep q with ⟨g, rfl⟩
    exact (mkPi1_eq_one_iff g).mpr (hall g)
  refine ⟨hq1, ⟨0, fun q _ => hq1 q⟩, fun n => ?_⟩
  exact trivial_action_isNilpotent (conjHomologyAction G n)
    (fun g x => inner_conj_homology_id G n g (hall g) x)

private theorem part5_inner_conj_sufficient (G : Type) [Group G]
    (hQ : IsNilpotentGroup (QuillenPi1 G))
    (hinner : ∀ g : G, ∃ p : G, (perfectRadical G).mem p ∧
      ∀ h : G, (perfectRadical G).mem h → g * h * g⁻¹ = p * h * p⁻¹) :
    (∀ (n : Nat) (g : G) (x : GroupHomology (SubgroupCarrier (perfectRadical G)) n),
      (conjHomologyAction G n).act g x = x) ∧
    IsNilpotentBGPlus G := by
  have htriv : ∀ (n : Nat) (g : G) (x : GroupHomology (SubgroupCarrier (perfectRadical G)) n),
      (conjHomologyAction G n).act g x = x := by
    intro n g x
    rcases hinner g with ⟨p, hp, hpeq⟩
    have hconj_eq : conjOnPerfectRadical g = conjOnPerfectRadical p := by
      funext y
      apply Subtype.ext
      exact hpeq y.val y.property
    have hact_eq : (conjHomologyAction G n).act g x = (conjHomologyAction G n).act p x := by
      refine Quotient.inductionOn x ?_
      intro c
      apply Quotient.sound
      refine ⟨0, ?_⟩
      show barBoundary n 0 =
           barChainMap (conjOnPerfectRadical g) n c.val -
           barChainMap (conjOnPerfectRadical p) n c.val
      rw [hconj_eq, sub_self]; rfl
    rw [hact_eq]
    exact inner_conj_homology_id G n p hp x
  exact ⟨htriv, hQ, fun n => trivial_action_isNilpotent (conjHomologyAction G n) (htriv n)⟩

/-! ### 6. Part 6: Berrick's Rigidity Lemma (Kaloujnine Stability Theorem) -/

private def stabSubgroup {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) (k : Nat) : Subgroup' P where
  mem p := ∀ (i : Nat) (m : M), (modLCS α i).mem m → (modLCS α (i + k)).mem (α.act p m - m)
  one_mem := fun i m _ => by rw [α.act_one, sub_self]; exact (modLCS α (i + k)).zero_mem
  mul_mem := fun {p₁ p₂} h1 h2 i m hm => by
    have h2' := h2 i m hm
    have hm2 : (modLCS α i).mem (α.act p₂ m) := modLCS_invariant α i p₂ m hm
    have h1' := h1 i (α.act p₂ m) hm2
    have hsum := (modLCS α (i + k)).add_mem h1' h2'
    have heq : (α.act p₁ (α.act p₂ m) - α.act p₂ m) + (α.act p₂ m - m) =
        α.act (p₁ * p₂) m - m := by
      rw [α.act_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
          ← add_assoc (-α.act p₂ m) (α.act p₂ m) (-m), neg_add_cancel, zero_add]
    rw [heq] at hsum
    exact hsum
  inv_mem := fun {p} hp i m hm => by
    have hm' : (modLCS α i).mem (α.act p⁻¹ m) := modLCS_invariant α i p⁻¹ m hm
    have h1 := (modLCS α (i + k)).neg_mem (hp i (α.act p⁻¹ m) hm')
    have heq : -(α.act p (α.act p⁻¹ m) - α.act p⁻¹ m) = α.act p⁻¹ m - m := by
      rw [← α.act_mul, mul_inv_cancel, α.act_one, sub_eq_add_neg, sub_eq_add_neg,
          neg_add_rev, neg_neg]
    rw [heq] at h1
    exact h1

private theorem lcs_le_stab {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) :
    ∀ (k : Nat) (p : P), (lowerCentralSeries P k).mem p → (stabSubgroup α (k + 1)).mem p := by
  intro k
  induction k with
  | zero =>
    intro p _ i m hm
    exact AddGenClosure.of ⟨p, m, hm, rfl⟩
  | succ r ih =>
    intro p hp
    exact genClosure_le_subgroup (H := stabSubgroup α (r + 2)) (by
      intro x hx
      rcases hx with ⟨a, b, _, hb, rfl⟩
      have hb_stab : (stabSubgroup α (r + 1)).mem b := ih b hb
      intro i m hm
      let m' := α.act (a⁻¹ * b⁻¹) m
      have hm' : (modLCS α i).mem m' := modLCS_invariant α i (a⁻¹ * b⁻¹) m hm
      have hbm' : (modLCS α (i + (r + 1))).mem (α.act b m' - m') := hb_stab i m' hm'
      have hterm1 : (modLCS α (i + (r + 2))).mem
          (α.act a (α.act b m' - m') - (α.act b m' - m')) :=
        AddGenClosure.of ⟨a, α.act b m' - m', hbm', rfl⟩
      have ham' : (modLCS α (i + 1)).mem (α.act a m' - m') :=
        AddGenClosure.of ⟨a, m', hm', rfl⟩
      have hterm2 : (modLCS α (i + (r + 2))).mem
          (α.act b (α.act a m' - m') - (α.act a m' - m')) := by
        have h := hb_stab (i + 1) (α.act a m' - m') ham'
        have hidx : i + 1 + (r + 1) = i + (r + 2) := by omega
        rw [hidx] at h
        exact h
      have hdiff := (modLCS α (i + (r + 2))).add_mem hterm1
        ((modLCS α (i + (r + 2))).neg_mem hterm2)
      have heq : (α.act a (α.act b m' - m') - (α.act b m' - m')) +
          -(α.act b (α.act a m' - m') - (α.act a m' - m')) =
          α.act (a * b * a⁻¹ * b⁻¹) m - m := by
        have hm_eq : α.act b (α.act a m') = m := by
          rw [← α.act_mul, ← α.act_mul, ← mul_assoc, mul_assoc b a a⁻¹,
              mul_inv_cancel, mul_one, mul_inv_cancel, α.act_one]
        have hcomm_eq : α.act a (α.act b m') = α.act (a * b * a⁻¹ * b⁻¹) m := by
          rw [← α.act_mul, ← α.act_mul, ← mul_assoc]
        rw [act_sub, act_sub, hm_eq, hcomm_eq]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
        simp only [neg_add_rev, neg_neg]
        let A := α.act (a * b * a⁻¹ * b⁻¹) m
        let B := α.act a m'
        let C := α.act b m'
        show (A + -B + (m' + -C)) + (B + -m' + (C + -m)) = A + -m
        have h1 : (A + -B + (m' + -C)) + (B + -m' + (C + -m)) =
            (A + (-B + B)) + ((m' + -m') + (-C + C)) + -m := by
          calc (A + -B + (m' + -C)) + (B + -m' + (C + -m))
              = A + -B + (m' + -C) + B + -m' + C + -m := by simp only [add_assoc]
            _ = A + (-B + B) + (m' + -C) + -m' + C + -m := by
                rw [add_assoc (A + -B) (m' + -C) B, add_comm (m' + -C) B,
                    ← add_assoc (A + -B) B (m' + -C), add_assoc A (-B) B]
            _ = A + (-B + B) + (m' + -m') + -C + C + -m := by
                rw [add_assoc (A + (-B + B)) (m' + -C) (-m'), add_assoc m' (-C) (-m'),
                    add_comm (-C) (-m'), ← add_assoc m' (-m') (-C),
                    ← add_assoc (A + (-B + B)) (m' + -m') (-C)]
            _ = (A + (-B + B)) + ((m' + -m') + (-C + C)) + -m := by
                rw [add_assoc (A + (-B + B)) (m' + -m') (-C),
                    add_assoc (A + (-B + B)) ((m' + -m') + -C) C,
                    add_assoc (m' + -m') (-C) C]
        rw [h1, neg_add_cancel, add_zero, add_neg_cancel, neg_add_cancel, add_zero, add_zero]
      rw [heq] at hdiff
      exact hdiff) hp

private theorem part6_berrick_rigidity (P : Type) [Group P] (hP : IsPerfect (topSubgroup P))
    (M : Type) [AddCommGroup M] (α : AddActionGroup P M) :
    IsNilpotentAction α ↔ ∀ (p : P) (m : M), α.act p m = m := by
  constructor
  · rintro ⟨c, hc⟩ p m
    cases c with
    | zero =>
      have h1 : α.act p m = 0 := hc _ trivial
      have h2 : m = 0 := hc m trivial
      rw [h1, h2]
    | succ d =>
      have hpd : (lowerCentralSeries P d).mem p := perfect_le_lcs hP d p trivial
      have hstab : (stabSubgroup α (d + 1)).mem p := lcs_le_stab α d p hpd
      have hsub : α.act p m - m = 0 := hc _ (by
        have h := hstab 0 m trivial
        rw [Nat.zero_add] at h
        exact h)
      have h2 := congrArg (· + m) hsub
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h2
      exact h2
  · exact trivial_action_isNilpotent α

/-! ### 7. Part 7: Sharpness Counterexample (`WreathG = (PSL₂(𝔽₅))³ ⋊ ℤ/3ℤ`) -/

private theorem f5_add_comm (x y : Fin 5) : x + y = y + x := by revert x y; decide
private theorem f5_add_assoc (x y z : Fin 5) : (x + y) + z = x + (y + z) := by revert x y z; decide
private theorem f5_mul_comm (x y : Fin 5) : x * y = y * x := by revert x y; decide
private theorem f5_mul_assoc (x y z : Fin 5) : (x * y) * z = x * (y * z) := by revert x y z; decide
private theorem f5_left_distrib (x y z : Fin 5) : x * (y + z) = x * y + x * z := by revert x y z; decide
private theorem f5_right_distrib (x y z : Fin 5) : (x + y) * z = x * z + y * z := by revert x y z; decide
private theorem f5_sub_eq (x y : Fin 5) : x - y = x + -y := by revert x y; decide
private theorem f5_neg_mul (x y : Fin 5) : (-x) * y = -(x * y) := by revert x y; decide
private theorem f5_mul_neg (x y : Fin 5) : x * (-y) = -(x * y) := by revert x y; decide
private theorem f5_neg_neg (x : Fin 5) : -(-x) = x := by revert x; decide
private theorem f5_add_zero (x : Fin 5) : x + 0 = x := by revert x; decide
private theorem f5_zero_add (x : Fin 5) : 0 + x = x := by revert x; decide
private theorem f5_mul_one (x : Fin 5) : x * 1 = x := by revert x; decide
private theorem f5_one_mul (x : Fin 5) : 1 * x = x := by revert x; decide
private theorem f5_mul_zero (x : Fin 5) : x * 0 = 0 := by revert x; decide
private theorem f5_zero_mul (x : Fin 5) : 0 * x = 0 := by revert x; decide
private theorem f5_add_neg (x : Fin 5) : x + -x = 0 := by revert x; decide
private theorem f5_neg_add (x : Fin 5) : -x + x = 0 := by revert x; decide
private theorem f5_neg_add_distrib (x y : Fin 5) : -(x + y) = -x + -y := by revert x y; decide

private theorem f5_det_mul (a b c d e f g h : Fin 5)
    (h1 : a * d - b * c = 1) (h2 : e * h - f * g = 1) :
    (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = 1 := by
  have hrearr : ∀ p q r s : Fin 5, (p + q) + -(r + s) = (p + -r) + (q + -s) := by
    intro p q r s
    rw [f5_neg_add_distrib, f5_add_assoc, ← f5_add_assoc q (-r) (-s), f5_add_comm q (-r),
        f5_add_assoc (-r) q (-s), ← f5_add_assoc]
  rw [f5_sub_eq, f5_left_distrib, f5_right_distrib, f5_right_distrib,
      f5_left_distrib, f5_right_distrib, f5_right_distrib]
  have t1 : a * e * (c * f) = a * f * (c * e) := by
    rw [f5_mul_assoc, ← f5_mul_assoc e c f, f5_mul_comm e c, f5_mul_assoc c e f,
        f5_mul_comm e f, ← f5_mul_assoc c f e, f5_mul_comm c f, f5_mul_assoc f c e, ← f5_mul_assoc]
  have t2 : b * g * (d * h) = b * h * (d * g) := by
    rw [f5_mul_assoc, ← f5_mul_assoc g d h, f5_mul_comm g d, f5_mul_assoc d g h,
        f5_mul_comm g h, ← f5_mul_assoc d h g, f5_mul_comm d h, f5_mul_assoc h d g, ← f5_mul_assoc]
  have h1' : a * d + -(b * c) = 1 := by rw [← f5_sub_eq]; exact h1
  have h2' : e * h + -(f * g) = 1 := by rw [← f5_sub_eq]; exact h2
  have hprod : (a * d + -(b * c)) * (e * h + -(f * g)) = 1 := by rw [h1', h2', f5_mul_one]
  rw [f5_left_distrib, f5_right_distrib, f5_right_distrib,
      f5_neg_mul, f5_mul_neg, f5_neg_mul, f5_mul_neg, f5_neg_neg] at hprod
  rw [hrearr]
  have p1 : (a * e * (c * f) + b * g * (c * f)) + -(a * f * (c * e) + b * h * (c * e)) =
      b * g * (c * f) + -(b * h * (c * e)) := by
    rw [hrearr, t1, f5_add_neg, f5_zero_add]
  have p2 : (a * e * (d * h) + b * g * (d * h)) + -(a * f * (d * g) + b * h * (d * g)) =
      a * e * (d * h) + -(a * f * (d * g)) := by
    rw [hrearr, t2, f5_add_neg, f5_add_zero]
  rw [p1, p2]
  have e1 : b * g * (c * f) = b * c * (f * g) := by
    rw [f5_mul_assoc, ← f5_mul_assoc g c f, f5_mul_comm g c, f5_mul_assoc c g f,
        f5_mul_comm g f, ← f5_mul_assoc]
  have e2 : b * h * (c * e) = b * c * (e * h) := by
    rw [f5_mul_assoc, ← f5_mul_assoc h c e, f5_mul_comm h c, f5_mul_assoc c h e,
        f5_mul_comm h e, ← f5_mul_assoc]
  have e3 : a * e * (d * h) = a * d * (e * h) := by
    rw [f5_mul_assoc, ← f5_mul_assoc e d h, f5_mul_comm e d, f5_mul_assoc d e h, ← f5_mul_assoc]
  have e4 : a * f * (d * g) = a * d * (f * g) := by
    rw [f5_mul_assoc, ← f5_mul_assoc f d g, f5_mul_comm f d, f5_mul_assoc d f g, ← f5_mul_assoc]
  rw [e1, e2, e3, e4]
  have hswap : ∀ w x y z : Fin 5, (w + x) + (y + z) = (y + x) + (z + w) := by
    intro w x y z; revert w x y z; decide
  rw [hswap]
  exact hprod

private structure SL2F5 where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  det_one : a * d - b * c = 1
deriving DecidableEq

private theorem SL2F5.ext {x y : SL2F5} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha hb hc hd; rfl

private def slOne : SL2F5 := ⟨1, 0, 0, 1, by decide⟩

private def slMul (x y : SL2F5) : SL2F5 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d,
   f5_det_mul x.a x.b x.c x.d y.a y.b y.c y.d x.det_one y.det_one⟩

private def slInv (x : SL2F5) : SL2F5 :=
  ⟨x.d, -x.b, -x.c, x.a, by
    rw [f5_mul_comm x.d x.a, f5_neg_mul, f5_mul_neg, f5_neg_neg]; exact x.det_one⟩

private theorem sl_entry_assoc (a1 a2 b1 b2 c1 c2 d1 d2 : Fin 5) :
    (a1 * b1 + a2 * b2) * c1 + (a1 * d1 + a2 * d2) * c2 =
    a1 * (b1 * c1 + d1 * c2) + a2 * (b2 * c1 + d2 * c2) := by
  rw [f5_right_distrib, f5_right_distrib, f5_left_distrib, f5_left_distrib,
      f5_mul_assoc, f5_mul_assoc, f5_mul_assoc, f5_mul_assoc,
      f5_add_assoc, ← f5_add_assoc (a2 * (b2 * c1)), f5_add_comm (a2 * (b2 * c1)),
      f5_add_assoc (a1 * (d1 * c2)), ← f5_add_assoc]

private instance : Group SL2F5 where
  one := slOne
  mul := slMul
  inv := slInv
  mul_assoc x y z := by
    apply SL2F5.ext
    · exact sl_entry_assoc x.a x.b y.a y.c z.a z.c y.b y.d
    · exact sl_entry_assoc x.a x.b y.a y.c z.b z.d y.b y.d
    · exact sl_entry_assoc x.c x.d y.a y.c z.a z.c y.b y.d
    · exact sl_entry_assoc x.c x.d y.a y.c z.b z.d y.b y.d
  one_mul x := by
    apply SL2F5.ext
    · change 1 * x.a + 0 * x.c = x.a; rw [f5_one_mul, f5_zero_mul, f5_add_zero]
    · change 1 * x.b + 0 * x.d = x.b; rw [f5_one_mul, f5_zero_mul, f5_add_zero]
    · change 0 * x.a + 1 * x.c = x.c; rw [f5_zero_mul, f5_one_mul, f5_zero_add]
    · change 0 * x.b + 1 * x.d = x.d; rw [f5_zero_mul, f5_one_mul, f5_zero_add]
  mul_one x := by
    apply SL2F5.ext
    · change x.a * 1 + x.b * 0 = x.a; rw [f5_mul_one, f5_mul_zero, f5_add_zero]
    · change x.a * 0 + x.b * 1 = x.b; rw [f5_mul_zero, f5_mul_one, f5_zero_add]
    · change x.c * 1 + x.d * 0 = x.c; rw [f5_mul_one, f5_mul_zero, f5_add_zero]
    · change x.c * 0 + x.d * 1 = x.d; rw [f5_mul_zero, f5_mul_one, f5_zero_add]
  inv_mul_cancel x := by
    apply SL2F5.ext
    · change x.d * x.a + (-x.b) * x.c = 1
      rw [f5_mul_comm x.d x.a, f5_neg_mul, ← f5_sub_eq]; exact x.det_one
    · change x.d * x.b + (-x.b) * x.d = 0
      rw [f5_mul_comm x.d x.b, f5_neg_mul, f5_add_neg]
    · change (-x.c) * x.a + x.a * x.c = 0
      rw [f5_neg_mul, f5_mul_comm x.c x.a, f5_neg_add]
    · change (-x.c) * x.b + x.a * x.d = 1
      rw [f5_neg_mul, f5_mul_comm x.c x.b, f5_add_comm, ← f5_sub_eq]; exact x.det_one

private def slU (t : Fin 5) : SL2F5 := ⟨1, t, 0, 1, by revert t; decide⟩
private def slL (t : Fin 5) : SL2F5 := ⟨1, 0, t, 1, by revert t; decide⟩
private def slD : SL2F5 := ⟨2, 0, 0, 3, by decide⟩
private def slS : SL2F5 := ⟨0, 1, 4, 0, by decide⟩

private theorem sl2f5_isPerfect : IsPerfect (topSubgroup SL2F5) := by
  intro x _
  have hU : ∀ t : Fin 5, (derivedSubgroup (topSubgroup SL2F5)).mem (slU t) := by
    intro t
    have heq : slU t = slD * slU (2 * t) * slD⁻¹ * (slU (2 * t))⁻¹ := by
      revert t; decide
    rw [heq]
    exact GenClosure.of ⟨slD, slU (2 * t), trivial, trivial, rfl⟩
  have hL : ∀ t : Fin 5, (derivedSubgroup (topSubgroup SL2F5)).mem (slL t) := by
    intro t
    have heq : slL t = slD⁻¹ * slL (2 * t) * slD * (slL (2 * t))⁻¹ := by
      revert t; decide
    rw [heq]
    exact GenClosure.of ⟨slD⁻¹, slL (2 * t), trivial, trivial, rfl⟩
  have hD : (derivedSubgroup (topSubgroup SL2F5)).mem slD := by
    have heq : slD = slU 1 * slL 1 * (slU 2 * slL 3) := by decide
    rw [heq]
    exact (derivedSubgroup (topSubgroup SL2F5)).mul_mem
      ((derivedSubgroup (topSubgroup SL2F5)).mul_mem (hU 1) (hL 1))
      ((derivedSubgroup (topSubgroup SL2F5)).mul_mem (hU 2) (hL 3))
  have hS : (derivedSubgroup (topSubgroup SL2F5)).mem slS := by
    have heq : slS = slL 4 * slU 1 * slL 4 := by decide
    rw [heq]
    exact (derivedSubgroup (topSubgroup SL2F5)).mul_mem
      ((derivedSubgroup (topSubgroup SL2F5)).mul_mem (hL 4) (hU 1)) (hL 4)
  have hcase_nz : ∀ m : SL2F5, m.a ≠ 0 → (derivedSubgroup (topSubgroup SL2F5)).mem m := by
    intro m hma
    let diagA : Fin 5 → SL2F5 := fun a =>
      if a = 1 then 1 else if a = 2 then slD else if a = 3 then slD⁻¹ else slD * slD
    let invA : Fin 5 → Fin 5 := fun a =>
      if a = 1 then 1 else if a = 2 then 3 else if a = 3 then 2 else 4
    have hdiag_mem : (derivedSubgroup (topSubgroup SL2F5)).mem (diagA m.a) := by
      dsimp only [diagA]
      split
      · exact (derivedSubgroup (topSubgroup SL2F5)).one_mem
      · split
        · exact hD
        · split
          · exact (derivedSubgroup (topSubgroup SL2F5)).inv_mem hD
          · exact (derivedSubgroup (topSubgroup SL2F5)).mul_mem hD hD
    have hfac : m = slL (m.c * invA m.a) * diagA m.a * slU (invA m.a * m.b) := by
      rcases m with ⟨a, b, c, d, hdet⟩
      dsimp only at hma ⊢
      have hall : ∀ (a b c d : Fin 5) (hdet' : a * d - b * c = 1), a ≠ 0 →
          (⟨a, b, c, d, hdet'⟩ : SL2F5) = slL (c * invA a) * diagA a * slU (invA a * b) := by
        intro a b c d hdet' ha'
        apply SL2F5.ext
        · revert a b c d hdet' ha'; decide
        · revert a b c d hdet' ha'; decide
        · revert a b c d hdet' ha'; decide
        · revert a b c d hdet' ha'; decide
      exact hall a b c d hdet hma
    rw [hfac]
    exact (derivedSubgroup (topSubgroup SL2F5)).mul_mem
      ((derivedSubgroup (topSubgroup SL2F5)).mul_mem (hL _) hdiag_mem) (hU _)
  by_cases hxa : x.a ≠ 0
  · exact hcase_nz x hxa
  · have hxa0 : x.a = 0 := Classical.byContradiction hxa
    have hSx_a : (slS * x).a ≠ 0 := by
      rcases x with ⟨a, b, c, d, hdet⟩
      dsimp only at hxa0 ⊢
      subst hxa0
      have h : ∀ b c d : Fin 5, 0 * d - b * c = 1 → (0 : Fin 5) * 0 + 1 * c ≠ 0 := by decide
      exact h b c d hdet
    have hSx_mem : (derivedSubgroup (topSubgroup SL2F5)).mem (slS * x) := hcase_nz (slS * x) hSx_a
    have hx_eq : x = slS⁻¹ * (slS * x) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hx_eq]
    exact (derivedSubgroup (topSubgroup SL2F5)).mul_mem
      ((derivedSubgroup (topSubgroup SL2F5)).inv_mem hS) hSx_mem

private def negSL (x : SL2F5) : SL2F5 :=
  ⟨-x.a, -x.b, -x.c, -x.d, by
    rw [f5_neg_mul, f5_mul_neg, f5_neg_neg, f5_neg_mul, f5_mul_neg, f5_neg_neg]; exact x.det_one⟩

private theorem negSL_negSL (x : SL2F5) : negSL (negSL x) = x := by
  apply SL2F5.ext <;> exact f5_neg_neg _

private theorem negSL_mul_left (x y : SL2F5) : negSL x * y = negSL (x * y) := by
  apply SL2F5.ext <;>
  (change (-_) * _ + (-_) * _ = -(_ * _ + _ * _);
   rw [f5_neg_mul, f5_neg_mul, f5_neg_add_distrib])

private theorem negSL_mul_right (x y : SL2F5) : x * negSL y = negSL (x * y) := by
  apply SL2F5.ext <;>
  (change _ * (-_) + _ * (-_) = -(_ * _ + _ * _);
   rw [f5_mul_neg, f5_mul_neg, f5_neg_add_distrib])

private theorem negSL_inv (x : SL2F5) : (negSL x)⁻¹ = negSL x⁻¹ := by
  apply SL2F5.ext <;> simp only [negSL, Inv.inv, slInv, f5_neg_neg]

private theorem negSL_ne_self (x : SL2F5) : negSL x ≠ x := by
  intro h
  rcases x with ⟨a, b, c, d, hdet⟩
  have ha : -a = a := congrArg SL2F5.a h
  have hb : -b = b := congrArg SL2F5.b h
  have hc : -c = c := congrArg SL2F5.c h
  have hd : -d = d := congrArg SL2F5.d h
  revert a b c d hdet ha hb hc hd; decide

private def isCanonSL (x : SL2F5) : Bool :=
  if x.a ≠ 0 then decide (x.a.val ≤ 2) else decide (x.b.val ≤ 2)

private theorem isCanonSL_negSL (x : SL2F5) : isCanonSL (negSL x) = !isCanonSL x := by
  rcases x with ⟨a, b, c, d, hdet⟩
  revert a b c d hdet; decide

private def canonSL (x : SL2F5) : SL2F5 := if isCanonSL x then x else negSL x

private def signSL (x : SL2F5) : Bool := !isCanonSL x

private theorem canonSL_isCanon (x : SL2F5) : isCanonSL (canonSL x) = true := by
  dsimp only [canonSL]
  cases h : isCanonSL x
  · simp [isCanonSL_negSL, h]
  · simp [h]

private theorem canonSL_eq_of_isCanon {x : SL2F5} (h : isCanonSL x = true) : canonSL x = x := by
  simp [canonSL, h]

private theorem canonSL_negSL (x : SL2F5) : canonSL (negSL x) = canonSL x := by
  dsimp only [canonSL]
  rw [isCanonSL_negSL, negSL_negSL]
  cases isCanonSL x <;> rfl

private theorem eq_sign_canon (x : SL2F5) :
    x = if signSL x then negSL (canonSL x) else canonSL x := by
  by_cases h : isCanonSL x = true <;> simp [canonSL, signSL, h, negSL_negSL]

private def PSL2F5 : Type := { x : SL2F5 // isCanonSL x = true }

private instance : DecidableEq PSL2F5 := fun x y =>
  if h : x.val = y.val then isTrue (Subtype.ext h) else isFalse (fun h' => h (congrArg Subtype.val h'))

private def pslMul (x y : PSL2F5) : PSL2F5 := ⟨canonSL (x.val * y.val), canonSL_isCanon _⟩
private def pslOne : PSL2F5 := ⟨1, by decide⟩
private def pslInv (x : PSL2F5) : PSL2F5 := ⟨canonSL x.val⁻¹, canonSL_isCanon _⟩

private theorem canonSL_mul_left (x y : SL2F5) : canonSL (canonSL x * y) = canonSL (x * y) := by
  dsimp only [canonSL]
  cases isCanonSL x
  · simp only [Bool.false_eq_true, ↓reduceIte, negSL_mul_left]
    exact canonSL_negSL (x * y)
  · rfl

private theorem canonSL_mul_right (x y : SL2F5) : canonSL (x * canonSL y) = canonSL (x * y) := by
  dsimp only [canonSL]
  cases isCanonSL y
  · simp only [Bool.false_eq_true, ↓reduceIte, negSL_mul_right]
    exact canonSL_negSL (x * y)
  · rfl

private instance : Group PSL2F5 where
  one := pslOne
  mul := pslMul
  inv := pslInv
  mul_assoc x y z := by
    apply Subtype.ext
    change canonSL (canonSL (x.val * y.val) * z.val) = canonSL (x.val * canonSL (y.val * z.val))
    rw [canonSL_mul_left, canonSL_mul_right, mul_assoc]
  one_mul x := by
    apply Subtype.ext
    change canonSL (1 * x.val) = x.val
    rw [one_mul, canonSL_eq_of_isCanon x.property]
  mul_one x := by
    apply Subtype.ext
    change canonSL (x.val * 1) = x.val
    rw [mul_one, canonSL_eq_of_isCanon x.property]
  inv_mul_cancel x := by
    apply Subtype.ext
    change canonSL (canonSL x.val⁻¹ * x.val) = 1
    rw [canonSL_mul_left, inv_mul_cancel]
    rfl

private def projSL (x : SL2F5) : PSL2F5 := ⟨canonSL x, canonSL_isCanon x⟩

private theorem projSL_mul (x y : SL2F5) : projSL (x * y) = projSL x * projSL y := by
  apply Subtype.ext
  change canonSL (x * y) = canonSL (canonSL x * canonSL y)
  rw [canonSL_mul_left, canonSL_mul_right]

private theorem projSL_inv (x : SL2F5) : projSL x⁻¹ = (projSL x)⁻¹ := by
  apply Subtype.ext
  change canonSL x⁻¹ = canonSL (canonSL x)⁻¹
  dsimp only [canonSL]
  cases isCanonSL x
  · simp only [Bool.false_eq_true, ↓reduceIte, negSL_inv]
    exact (canonSL_negSL x⁻¹).symm
  · rfl

private theorem psl2f5_isPerfect : IsPerfect (topSubgroup PSL2F5) := by
  intro y _
  have hx : (derivedSubgroup (topSubgroup SL2F5)).mem y.val := sl2f5_isPerfect y.val trivial
  have hpush : ∀ g : SL2F5, (derivedSubgroup (topSubgroup SL2F5)).mem g →
      (derivedSubgroup (topSubgroup PSL2F5)).mem (projSL g) := by
    intro g hg
    induction hg with
    | of h =>
      rcases h with ⟨a, b, _, _, rfl⟩
      rw [projSL_mul, projSL_mul, projSL_mul, projSL_inv, projSL_inv]
      exact GenClosure.of ⟨projSL a, projSL b, trivial, trivial, rfl⟩
    | one =>
      exact (derivedSubgroup (topSubgroup PSL2F5)).one_mem
    | mul _ _ iha ihb =>
      rw [projSL_mul]
      exact (derivedSubgroup (topSubgroup PSL2F5)).mul_mem iha ihb
    | inv _ iha =>
      rw [projSL_inv]
      exact (derivedSubgroup (topSubgroup PSL2F5)).inv_mem iha
  have hy : projSL y.val = y := Subtype.ext (canonSL_eq_of_isCanon y.property)
  rw [← hy]
  exact hpush y.val hx

private def pslCocyc (x y : PSL2F5) : Bool := signSL (x.val * y.val)

private theorem psl_mul_val_sign (x y : PSL2F5) :
    x.val * y.val = if pslCocyc x y then negSL (x * y).val else (x * y).val :=
  eq_sign_canon (x.val * y.val)

private theorem pslCocyc_2cocycle (x y z : PSL2F5) :
    xor (pslCocyc x y) (pslCocyc (x * y) z) = xor (pslCocyc y z) (pslCocyc x (y * z)) := by
  have hl : (x.val * y.val) * z.val =
      if xor (pslCocyc x y) (pslCocyc (x * y) z) then negSL ((x * y) * z).val else ((x * y) * z).val := by
    rw [psl_mul_val_sign x y]
    cases h1 : pslCocyc x y
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      exact psl_mul_val_sign (x * y) z
    · simp only [↓reduceIte, Bool.true_xor, negSL_mul_left]
      rw [psl_mul_val_sign (x * y) z]
      cases pslCocyc (x * y) z <;> simp [negSL_negSL]
  have hr : x.val * (y.val * z.val) =
      if xor (pslCocyc y z) (pslCocyc x (y * z)) then negSL (x * (y * z)).val else (x * (y * z)).val := by
    rw [psl_mul_val_sign y z]
    cases h1 : pslCocyc y z
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      exact psl_mul_val_sign x (y * z)
    · simp only [↓reduceIte, Bool.true_xor, negSL_mul_right]
      rw [psl_mul_val_sign x (y * z)]
      cases pslCocyc x (y * z) <;> simp [negSL_negSL]
  have hass : (x.val * y.val) * z.val = x.val * (y.val * z.val) := mul_assoc _ _ _
  have hass' : (x * y) * z = x * (y * z) := mul_assoc x y z
  rw [hl, hr, hass'] at hass
  cases hL : xor (pslCocyc x y) (pslCocyc (x * y) z) <;>
  cases hR : xor (pslCocyc y z) (pslCocyc x (y * z)) <;>
  simp only [hL, hR, Bool.false_eq_true, ↓reduceIte] at hass ⊢
  · exact absurd hass.symm (negSL_ne_self _)
  · exact absurd hass (negSL_ne_self _)

private def boolToInt (b : Bool) : Int := if b then 1 else 0

private noncomputable def evalUnitInt : FreeAb Unit → Int :=
  Quotient.lift (fun l => evalChain l ()) (fun _ _ h => h ())

private theorem evalUnitInt_add (x y : FreeAb Unit) :
    evalUnitInt (x + y) = evalUnitInt x + evalUnitInt y := by
  refine Quotient.inductionOn₂ x y fun l₁ l₂ => ?_
  exact evalChain_append l₁ l₂ ()

private theorem evalUnitInt_neg (x : FreeAb Unit) :
    evalUnitInt (-x) = -evalUnitInt x := by
  refine Quotient.inductionOn x fun l => ?_
  exact evalChain_neg l ()

private noncomputable def cocycChainInt (c : BarChain PSL2F5 2) : Int :=
  evalUnitInt (freeAbExtend (fun s : Fin 2 → PSL2F5 => [(boolToInt (pslCocyc (s 0) (s 1)), ())]) c)

private theorem cocycChainInt_add (c₁ c₂ : BarChain PSL2F5 2) :
    cocycChainInt (c₁ + c₂) = cocycChainInt c₁ + cocycChainInt c₂ := by
  dsimp only [cocycChainInt]
  rw [freeAbExtend_add, evalUnitInt_add]

private theorem cocycChainInt_neg (c : BarChain PSL2F5 2) :
    cocycChainInt (-c) = -cocycChainInt c := by
  dsimp only [cocycChainInt]
  rw [freeAbExtend_neg, evalUnitInt_neg]

private theorem cocycChainInt_boundary_even (b : BarChain PSL2F5 3) :
    cocycChainInt (barBoundary 2 b) % 2 = 0 := by
  refine Quotient.inductionOn b fun l => ?_
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨m, s⟩
    have hsplit : (mkBar ((m, s) :: xs) : BarChain PSL2F5 3) = mkBar [(m, s)] + mkBar xs := by
      apply Quotient.sound; intro u; rfl
    have hbd_add : barBoundary 2 (mkBar ((m, s) :: xs)) =
        barBoundary 2 (mkBar [(m, s)]) + barBoundary 2 (mkBar xs) := by
      rw [hsplit]; exact freeAbExtend_add _ _ _
    change cocycChainInt (barBoundary 2 (mkBar ((m, s) :: xs))) % 2 = 0
    rw [hbd_add, cocycChainInt_add]
    have hsingle : cocycChainInt (barBoundary 2 (mkBar [(m, s)])) % 2 = 0 := by
      let φ : (Fin 2 → PSL2F5) → List (Int × Unit) :=
        fun t => [(boolToInt (pslCocyc (t 0) (t 1)), ())]
      have hterm : cocycChainInt (barBoundary 2 (mkBar [(m, s)])) =
          m * (boolToInt (pslCocyc (s 1) (s 2)) - boolToInt (pslCocyc (s 0 * s 1) (s 2)) +
               boolToInt (pslCocyc (s 0) (s 1 * s 2)) - boolToInt (pslCocyc (s 0) (s 1))) := by
        change evalChain (listExtend φ (listExtend (barBoundaryList 2) [(m, s)])) () = _
        have hf0 : barFace 2 ⟨0, by omega⟩ s = fun j => if j.val = 0 then s 1 else s 2 := by
          funext j; have hj : j.val = 0 ∨ j.val = 1 := by omega
          rcases hj with h | h <;> simp [barFace, h]
        have hf1 : barFace 2 ⟨1, by omega⟩ s = fun j => if j.val = 0 then s 0 * s 1 else s 2 := by
          funext j; have hj : j.val = 0 ∨ j.val = 1 := by omega
          rcases hj with h | h <;> simp [barFace, h]
        have hf2 : barFace 2 ⟨2, by omega⟩ s = fun j => if j.val = 0 then s 0 else s 1 * s 2 := by
          funext j; have hj : j.val = 0 ∨ j.val = 1 := by omega
          rcases hj with h | h <;> simp [barFace, h]
        have hf3 : barFace 2 ⟨3, by omega⟩ s = fun j => if j.val = 0 then s 0 else s 1 := by
          funext j; have hj : j.val = 0 ∨ j.val = 1 := by omega
          rcases hj with h | h <;> simp [barFace, h]
        simp only [listExtend, List.append_nil, barBoundaryList, barBoundaryList.go,
                   List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                   hf0, hf1, hf2, hf3, φ, evalChain, ↓reduceIte]
        have hs0 : signInt 0 = 1 := rfl
        have hs1 : signInt 1 = -1 := rfl
        have hs2 : signInt 2 = 1 := rfl
        have hs3 : signInt 3 = -1 := rfl
        simp only [hs0, hs1, hs2, hs3, Fin.val_zero, Fin.val_one, ↓reduceIte,
                   show (1 : Nat) ≠ 0 by omega, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.add_zero]
        rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
        omega
      rw [hterm]
      have hcoc := pslCocyc_2cocycle (s 0) (s 1) (s 2)
      have heven : (boolToInt (pslCocyc (s 1) (s 2)) - boolToInt (pslCocyc (s 0 * s 1) (s 2)) +
          boolToInt (pslCocyc (s 0) (s 1 * s 2)) - boolToInt (pslCocyc (s 0) (s 1))) % 2 = 0 := by
        cases h1 : pslCocyc (s 0) (s 1) <;> cases h2 : pslCocyc (s 0 * s 1) (s 2) <;>
        cases h3 : pslCocyc (s 1) (s 2) <;> cases h4 : pslCocyc (s 0) (s 1 * s 2) <;>
        simp [h1, h2, h3, h4, boolToInt] at hcoc ⊢
      rw [Int.mul_emod, heven, Int.mul_zero]
      rfl
    have ih' : cocycChainInt (barBoundary 2 (mkBar xs)) % 2 = 0 := ih
    omega

private noncomputable def cocycMod2 (c : BarChain PSL2F5 2) : Bool := decide (cocycChainInt c % 2 ≠ 0)

private theorem cocycMod2_add (c₁ c₂ : BarChain PSL2F5 2) :
    cocycMod2 (c₁ + c₂) = xor (cocycMod2 c₁) (cocycMod2 c₂) := by
  dsimp only [cocycMod2]
  rw [cocycChainInt_add]
  have h1 : cocycChainInt c₁ % 2 = 0 ∨ cocycChainInt c₁ % 2 = 1 := by omega
  have h2 : cocycChainInt c₂ % 2 = 0 ∨ cocycChainInt c₂ % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have h3 : (cocycChainInt c₁ + cocycChainInt c₂) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (cocycChainInt c₁ + cocycChainInt c₂) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (cocycChainInt c₁ + cocycChainInt c₂) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (cocycChainInt c₁ + cocycChainInt c₂) % 2 = 0 := by omega
    simp [h1, h2, h3]

private theorem cocycMod2_neg (c : BarChain PSL2F5 2) : cocycMod2 (-c) = cocycMod2 c := by
  dsimp only [cocycMod2]
  rw [cocycChainInt_neg]
  have h1 : cocycChainInt c % 2 = 0 ∨ cocycChainInt c % 2 = 1 := by omega
  rcases h1 with h1 | h1
  · have h2 : (-cocycChainInt c) % 2 = 0 := by omega
    simp [h1, h2]
  · have h2 : (-cocycChainInt c) % 2 = 1 := by omega
    simp [h1, h2]

private noncomputable def Φ_psl : GroupHomology PSL2F5 2 → Bool :=
  Quotient.lift (fun z => cocycMod2 z.val) fun z₁ z₂ ⟨b, hb⟩ => by
    have hdiff : cocycMod2 (z₁.val - z₂.val) = false := by
      rw [← hb]
      dsimp only [cocycMod2]
      rw [cocycChainInt_boundary_even b]
      rfl
    rw [sub_eq_add_neg, cocycMod2_add, cocycMod2_neg] at hdiff
    cases h1 : cocycMod2 z₁.val <;> cases h2 : cocycMod2 z₂.val <;> simp [h1, h2] at hdiff ⊢

private theorem Φ_psl_add (x y : GroupHomology PSL2F5 2) :
    Φ_psl (x + y) = xor (Φ_psl x) (Φ_psl y) := by
  refine Quotient.inductionOn₂ x y fun z₁ z₂ => ?_
  exact cocycMod2_add z₁.val z₂.val

private theorem Φ_psl_neg (x : GroupHomology PSL2F5 2) :
    Φ_psl (-x) = Φ_psl x := by
  refine Quotient.inductionOn x fun z => ?_
  exact cocycMod2_neg z.val

private def pslA : PSL2F5 := projSL slS
private def pslB : PSL2F5 := projSL slD

private theorem pslAB_comm : pslA * pslB = pslB * pslA := by decide
private theorem pslAB_cocyc_ne : pslCocyc pslA pslB ≠ pslCocyc pslB pslA := by decide

private def zPSL_chain : BarChain PSL2F5 2 :=
  mkBar [(1, fun i => if i.val = 0 then pslA else pslB),
         (-1, fun i => if i.val = 0 then pslB else pslA)]

private theorem zPSL_isCycle : IsBarCycle 2 zPSL_chain := by
  change barBoundary 1 zPSL_chain = 0
  apply Quotient.sound
  intro u
  change evalChain (listExtend (barBoundaryList 1)
    [(1, fun i => if i.val = 0 then pslA else pslB),
     (-1, fun i => if i.val = 0 then pslB else pslA)]) u = 0
  simp only [listExtend, List.append_nil, barBoundaryList, barBoundaryList.go,
             List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalChain]
  have hs0 : signInt 0 = 1 := rfl
  have hs1 : signInt 1 = -1 := rfl
  have hs2 : signInt 2 = 1 := rfl
  simp only [hs0, hs1, hs2, Int.one_mul, Int.neg_mul, Int.neg_neg]
  have ha0 : barFace 1 ⟨0, by omega⟩ (fun i => if i.val = 0 then pslA else pslB) = fun _ => pslB := by
    funext j; change (if j.val + 1 = 0 then pslA else pslB) = pslB; simp
  have ha1 : barFace 1 ⟨1, by omega⟩ (fun i => if i.val = 0 then pslA else pslB) = fun _ => pslA * pslB := by
    funext j; rcases j with ⟨v, hv⟩; have hv0 : v = 0 := (by omega); subst hv0; rfl
  have ha2 : barFace 1 ⟨2, by omega⟩ (fun i => if i.val = 0 then pslA else pslB) = fun _ => pslA := by
    funext j; rcases j with ⟨v, hv⟩; have hv0 : v = 0 := (by omega); subst hv0; rfl
  have hb0 : barFace 1 ⟨0, by omega⟩ (fun i => if i.val = 0 then pslB else pslA) = fun _ => pslA := by
    funext j; change (if j.val + 1 = 0 then pslB else pslA) = pslA; simp
  have hb1 : barFace 1 ⟨1, by omega⟩ (fun i => if i.val = 0 then pslB else pslA) = fun _ => pslB * pslA := by
    funext j; rcases j with ⟨v, hv⟩; have hv0 : v = 0 := (by omega); subst hv0; rfl
  have hb2 : barFace 1 ⟨2, by omega⟩ (fun i => if i.val = 0 then pslB else pslA) = fun _ => pslB := by
    funext j; rcases j with ⟨v, hv⟩; have hv0 : v = 0 := (by omega); subst hv0; rfl
  rw [ha0, ha1, ha2, hb0, hb1, hb2, pslAB_comm]
  by_cases h1 : u = fun _ => pslB <;> by_cases h2 : u = fun _ => pslB * pslA <;> by_cases h3 : u = fun _ => pslA
  · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2, if_pos h3, if_pos h3]; omega
  · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2, if_neg h3, if_neg h3]; omega
  · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, if_pos h3, if_pos h3]; omega
  · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]; omega
  · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, if_pos h3, if_pos h3]; omega
  · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, if_neg h3, if_neg h3]; omega
  · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_pos h3, if_pos h3]; omega
  · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]; omega

private def zPSL : GroupHomology PSL2F5 2 := Quotient.mk _ ⟨zPSL_chain, zPSL_isCycle⟩

private theorem Φ_psl_zPSL : Φ_psl zPSL = true := by
  change decide (cocycChainInt zPSL_chain % 2 ≠ 0) = true
  have hval : cocycChainInt zPSL_chain = boolToInt (pslCocyc pslA pslB) - boolToInt (pslCocyc pslB pslA) := by
    change evalChain (listExtend (fun s : Fin 2 → PSL2F5 => [(boolToInt (pslCocyc (s 0) (s 1)), ())])
      [(1, fun i => if i.val = 0 then pslA else pslB),
       (-1, fun i => if i.val = 0 then pslB else pslA)]) () = _
    simp only [listExtend, List.append_nil, List.map_cons, List.map_nil, List.cons_append,
               List.nil_append, evalChain, ↓reduceIte, Fin.val_zero, Fin.val_one,
               show (1 : Nat) ≠ 0 by omega, Int.one_mul, Int.neg_mul, Int.add_zero]
    omega
  rw [hval]
  have hne := pslAB_cocyc_ne
  cases h1 : pslCocyc pslA pslB <;> cases h2 : pslCocyc pslB pslA <;> simp [h1, h2, boolToInt] at hne ⊢

/-! #### Wreath Product `WreathG = (PSL2F5)³ ⋊ ℤ/3ℤ` -/

private theorem f3_add_assoc (a b c : Fin 3) : (a + b) + c = a + (b + c) := by revert a b c; decide
private theorem f3_add_zero (a : Fin 3) : a + 0 = a := by revert a; decide
private theorem f3_zero_add (a : Fin 3) : 0 + a = a := by revert a; decide
private theorem f3_sub_eq (a b : Fin 3) : a - b = a + -b := by revert a b; decide
private theorem f3_neg_add (a : Fin 3) : -a + a = 0 := by revert a; decide

private def WreathG : Type := (Fin 3 → PSL2F5) × Fin 3

private instance : Group WreathG where
  one := (fun _ => 1, 0)
  mul x y := (fun i => x.1 i * y.1 (i + x.2), x.2 + y.2)
  inv x := (fun i => (x.1 (i - x.2))⁻¹, -x.2)
  mul_assoc x y z := by
    apply Prod.ext
    · funext i
      change (x.1 i * y.1 (i + x.2)) * z.1 (i + (x.2 + y.2)) =
             x.1 i * (y.1 (i + x.2) * z.1 ((i + x.2) + y.2))
      rw [mul_assoc, f3_add_assoc]
    · exact f3_add_assoc x.2 y.2 z.2
  one_mul x := by
    apply Prod.ext
    · funext i; change 1 * x.1 (i + 0) = x.1 i; rw [one_mul, f3_add_zero]
    · exact f3_zero_add x.2
  mul_one x := by
    apply Prod.ext
    · funext i; change x.1 i * 1 = x.1 i; rw [mul_one]
    · exact f3_add_zero x.2
  inv_mul_cancel x := by
    apply Prod.ext
    · funext i
      change (x.1 (i - x.2))⁻¹ * x.1 (i + -x.2) = 1
      rw [f3_sub_eq, inv_mul_cancel]
    · exact f3_neg_add x.2

private def wreathK : Subgroup' WreathG where
  mem g := g.2 = 0
  one_mem := rfl
  mul_mem {a b} ha hb := by change a.2 + b.2 = 0; rw [ha, hb]; rfl
  inv_mem {a} ha := by change -a.2 = 0; rw [ha]; decide

private def wreathEmbed (j : Fin 3) (p : PSL2F5) : WreathG :=
  (fun i => if i = j then p else 1, 0)

private theorem wreathEmbed_mul (j : Fin 3) (p q : PSL2F5) :
    wreathEmbed j (p * q) = wreathEmbed j p * wreathEmbed j q := by
  apply Prod.ext
  · funext i
    change (if i = j then p * q else 1) = (if i = j then p else 1) * (if i + 0 = j then q else 1)
    rw [f3_add_zero]
    by_cases h : i = j <;> simp [h]
  · rfl

private theorem wreathEmbed_inv (j : Fin 3) (p : PSL2F5) :
    wreathEmbed j p⁻¹ = (wreathEmbed j p)⁻¹ := by
  apply Prod.ext
  · funext i
    change (if i = j then p⁻¹ else 1) = (if i - 0 = j then p else 1)⁻¹
    have h0 : i - (0 : Fin 3) = i := by revert i; decide
    rw [h0]
    by_cases h : i = j <;> simp [h, inv_one']
  · change (0 : Fin 3) = -0; decide

private theorem wreathK_isPerfect : IsPerfect wreathK := by
  intro g hg
  have hpush : ∀ (j : Fin 3) (p : PSL2F5), (derivedSubgroup (topSubgroup PSL2F5)).mem p →
      (derivedSubgroup wreathK).mem (wreathEmbed j p) := by
    intro j p hp
    induction hp with
    | of h =>
      rcases h with ⟨a, b, _, _, rfl⟩
      rw [wreathEmbed_mul, wreathEmbed_mul, wreathEmbed_mul, wreathEmbed_inv, wreathEmbed_inv]
      exact GenClosure.of ⟨wreathEmbed j a, wreathEmbed j b, rfl, rfl, rfl⟩
    | one =>
      have h1 : wreathEmbed j 1 = 1 := by
        apply Prod.ext
        · funext i; change (if i = j then 1 else 1) = 1; split <;> rfl
        · rfl
      rw [h1]
      exact (derivedSubgroup wreathK).one_mem
    | mul _ _ iha ihb =>
      rw [wreathEmbed_mul]
      exact (derivedSubgroup wreathK).mul_mem iha ihb
    | inv _ iha =>
      rw [wreathEmbed_inv]
      exact (derivedSubgroup wreathK).inv_mem iha
  have hfac : g = wreathEmbed 0 (g.1 0) * wreathEmbed 1 (g.1 1) * wreathEmbed 2 (g.1 2) := by
    apply Prod.ext
    · funext i
      change g.1 i = ((if i = 0 then g.1 0 else 1) * (if i + 0 = 1 then g.1 1 else 1)) *
                     (if i + (0 + 0) = 2 then g.1 2 else 1)
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      rcases hi with rfl | rfl | rfl <;>
      simp only [f3_add_zero, ↓reduceIte, one_mul, mul_one,
                 show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
                 show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
                 show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    · exact hg
  rw [hfac]
  have h0 := hpush 0 (g.1 0) (psl2f5_isPerfect (g.1 0) trivial)
  have h1 := hpush 1 (g.1 1) (psl2f5_isPerfect (g.1 1) trivial)
  have h2 := hpush 2 (g.1 2) (psl2f5_isPerfect (g.1 2) trivial)
  exact (derivedSubgroup wreathK).mul_mem ((derivedSubgroup wreathK).mul_mem h0 h1) h2

private theorem wreath_perfectRadical_mem (g : WreathG) :
    (perfectRadical WreathG).mem g ↔ g.2 = 0 := by
  constructor
  · intro hg
    have hcomm_K : ∀ x y : WreathG, wreathK.mem (x * y * x⁻¹ * y⁻¹) := by
      intro x y
      have h : ∀ a b : Fin 3, ((a + b) + -a) + -b = 0 := by decide
      exact h x.2 y.2
    have hP_der : (derivedSubgroup (perfectRadical WreathG)).mem g :=
      (part1_perfectRadical WreathG).1 g hg
    clear hg
    induction hP_der with
    | of h => rcases h with ⟨a, b, _, _, rfl⟩; exact hcomm_K a b
    | one => exact wreathK.one_mem
    | mul _ _ iha ihb => exact wreathK.mul_mem iha ihb
    | inv _ iha => exact wreathK.inv_mem iha
  · intro hg
    exact (part1_perfectRadical WreathG).2.1 wreathK wreathK_isPerfect g hg

private theorem wreath_pi1_abelian : ∀ a b : QuillenPi1 WreathG, a * b = b * a := by
  intro a b
  refine Quotient.inductionOn₂ a b fun x y => ?_
  apply Quotient.sound
  change (perfectRadical WreathG).mem ((x * y)⁻¹ * (y * x))
  rw [wreath_perfectRadical_mem]
  have h : ∀ a b : Fin 3, -(a + b) + (b + a) = 0 := by decide
  exact h x.2 y.2

private theorem wreath_pi1_nilpotent : IsNilpotentGroup (QuillenPi1 WreathG) := by
  refine ⟨1, ?_⟩
  intro q hq
  induction hq with
  | of h =>
    rcases h with ⟨a, b, _, _, rfl⟩
    rw [wreath_pi1_abelian a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  | one => rfl
  | mul _ _ iha ihb => rw [iha, ihb, mul_one]
  | inv _ iha => rw [iha, inv_one']

private theorem barFace_hom {A B : Type} [Group A] [Group B] (f : A → B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (n : Nat) (i : Fin (n + 2)) (s : Fin (n + 1) → A) :
    barFace n i (fun j => f (s j)) = fun j => f (barFace n i s j) := by
  funext j
  dsimp only [barFace]
  split
  · rfl
  · split
    · split
      · rfl
      · split
        · exact (hmul _ _).symm
        · rfl
    · rfl

private theorem barChainMap_boundary_comm_local {A B : Type} [Group A] [Group B] (f : A → B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (n : Nat) (c : BarChain A (n + 1)) :
    barChainMap f n (barBoundary n c) = barBoundary n (barChainMap f (n + 1) c) := by
  refine Quotient.inductionOn c fun l => ?_
  apply Quotient.sound
  intro u
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨m, s⟩
    change evalChain (listExtend (fun t => [(1, fun i => f (t i))])
            ((barBoundaryList n s).map (fun q => (m * q.1, q.2)) ++ listExtend (barBoundaryList n) xs)) u =
           evalChain (listExtend (barBoundaryList n)
            ((m * 1, fun i => f (s i)) :: listExtend (fun t => [(1, fun i => f (t i))]) xs)) u
    have hle_app : ∀ {α β : Type} (φ : α → List (Int × β)) (l₁ l₂ : List (Int × α)),
        listExtend φ (l₁ ++ l₂) = listExtend φ l₁ ++ listExtend φ l₂ := by
      intro α β φ l₁ l₂
      induction l₁ with
      | nil => rfl
      | cons q qs ihq =>
        change (φ q.2).map (fun r => (q.1 * r.1, r.2)) ++ listExtend φ (qs ++ l₂) =
               ((φ q.2).map (fun r => (q.1 * r.1, r.2)) ++ listExtend φ qs) ++ listExtend φ l₂
        rw [ihq, List.append_assoc]
    rw [hle_app, evalChain_append, ih]
    simp only [listExtend, Int.mul_one, evalChain_append]
    have hsingle : ∀ (k : Nat) (hk : k ≤ n + 2),
        evalChain (listExtend (fun t : Fin n → A => [(1, fun i => f (t i))])
          ((barBoundaryList.go n s k hk).map (fun q => (m * q.1, q.2)))) u =
        evalChain ((barBoundaryList.go n (fun i => f (s i)) k hk).map (fun q => (m * q.1, q.2))) u := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ihk =>
        simp only [barBoundaryList.go, List.map_cons, List.map_nil, listExtend, List.cons_append,
                   List.nil_append, evalChain, Int.mul_one, barFace_hom f hmul n ⟨k', by omega⟩ s]
        rw [ihk (by omega)]
    rw [barBoundaryList, barBoundaryList, hsingle (n + 2) (Nat.le_refl _)]

private theorem barChainMap_comp_local {A B C : Type} (g : B → C) (f : A → B) (n : Nat)
    (c : BarChain A n) :
    barChainMap g n (barChainMap f n c) = barChainMap (fun a => g (f a)) n c := by
  refine Quotient.inductionOn c fun l => ?_
  apply Quotient.sound
  intro u
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨m, s⟩
    change evalChain (listExtend (fun t => [(1, fun i => g (t i))])
            ((m * 1, fun i => f (s i)) :: listExtend (fun t => [(1, fun i => f (t i))]) xs)) u =
           evalChain ((m * 1, fun i => g (f (s i))) :: listExtend (fun t => [(1, fun i => g (f (t i)))]) xs) u
    simp only [listExtend, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               Int.mul_one, evalChain]
    rw [ih]

private theorem barChainMap_id_local {A : Type} (n : Nat) (c : BarChain A n) :
    barChainMap (fun a : A => a) n c = c := by
  refine Quotient.inductionOn c fun l => ?_
  apply Quotient.sound
  intro u
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨m, s⟩
    simp only [listExtend, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               Int.mul_one, evalChain]
    rw [ih]

private theorem conjOnPerfectRadical_mul_local {G : Type} [Group G] (g : G)
    (a b : SubgroupCarrier (perfectRadical G)) :
    conjOnPerfectRadical g (a * b) = conjOnPerfectRadical g a * conjOnPerfectRadical g b := by
  apply Subtype.ext
  change g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹)
  simp only [mul_assoc, inv_mul_cancel_left]

private noncomputable def barHomMap {A B : Type} [Group A] [Group B] (f : A → B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (n : Nat) :
    GroupHomology A n → GroupHomology B n :=
  Quotient.lift
    (fun z => Quotient.mk _ ⟨barChainMap f n z.val, by
      cases n with
      | zero => exact trivial
      | succ k =>
        change barBoundary k (barChainMap f (k + 1) z.val) = 0
        rw [← barChainMap_boundary_comm_local f hmul k z.val]
        have hz : barBoundary k z.val = 0 := z.property
        rw [hz]
        rfl⟩)
    (fun z₁ z₂ ⟨b, hb⟩ => by
      apply Quotient.sound
      refine ⟨barChainMap f (n + 1) b, ?_⟩
      change barBoundary n (barChainMap f (n + 1) b) =
             barChainMap f n z₁.val - barChainMap f n z₂.val
      rw [← barChainMap_boundary_comm_local f hmul n b, hb, sub_eq_add_neg, sub_eq_add_neg]
      rw [barChainMap, freeAbExtend_add, freeAbExtend_neg])

private theorem barHomMap_add {A B : Type} [Group A] [Group B] (f : A → B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (n : Nat) (x y : GroupHomology A n) :
    barHomMap f hmul n (x + y) = barHomMap f hmul n x + barHomMap f hmul n y := by
  refine Quotient.inductionOn₂ x y fun z₁ z₂ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change barBoundary n 0 = barChainMap f n (z₁.val + z₂.val) - (barChainMap f n z₁.val + barChainMap f n z₂.val)
  have heq : barChainMap f n (z₁.val + z₂.val) = barChainMap f n z₁.val + barChainMap f n z₂.val :=
    freeAbExtend_add _ _ _
  rw [heq, sub_self]
  rfl

private theorem barHomMap_neg {A B : Type} [Group A] [Group B] (f : A → B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (n : Nat) (x : GroupHomology A n) :
    barHomMap f hmul n (-x) = -barHomMap f hmul n x := by
  refine Quotient.inductionOn x fun z => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change barBoundary n 0 = barChainMap f n (-z.val) - -barChainMap f n z.val
  have heq : barChainMap f n (-z.val) = -barChainMap f n z.val :=
    freeAbExtend_neg _ _
  rw [heq, sub_self]
  rfl

private theorem barHomMap_comp {A B C : Type} [Group A] [Group B] [Group C]
    (f : A → B) (hf : ∀ x y, f (x * y) = f x * f y)
    (g : B → C) (hg : ∀ x y, g (x * y) = g x * g y) (n : Nat)
    (x : GroupHomology A n) :
    barHomMap g hg n (barHomMap f hf n x) =
      barHomMap (fun a => g (f a)) (fun x y => by rw [hf, hg]) n x := by
  refine Quotient.inductionOn x fun z => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change barBoundary n 0 = barChainMap g n (barChainMap f n z.val) - barChainMap (fun a => g (f a)) n z.val
  rw [barChainMap_comp_local g f n z.val, sub_self]
  rfl

private def wreathProj (j : Fin 3) (p : SubgroupCarrier (perfectRadical WreathG)) : PSL2F5 :=
  p.val.1 j

private theorem wreathProj_mul (j : Fin 3) (p q : SubgroupCarrier (perfectRadical WreathG)) :
    wreathProj j (p * q) = wreathProj j p * wreathProj j q := by
  have hp0 : p.val.2 = 0 := (wreath_perfectRadical_mem p.val).mp p.property
  change p.val.1 j * q.val.1 (j + p.val.2) = p.val.1 j * q.val.1 j
  rw [hp0, f3_add_zero]

private def wreathIncl (j : Fin 3) (p : PSL2F5) : SubgroupCarrier (perfectRadical WreathG) :=
  ⟨wreathEmbed j p, (wreath_perfectRadical_mem _).mpr rfl⟩

private theorem wreathIncl_mul (j : Fin 3) (p q : PSL2F5) :
    wreathIncl j (p * q) = wreathIncl j p * wreathIncl j q :=
  Subtype.ext (wreathEmbed_mul j p q)

private noncomputable def Ψ_wreath
    (x : GroupHomology (SubgroupCarrier (perfectRadical WreathG)) 2) (j : Fin 3) : Bool :=
  Φ_psl (barHomMap (wreathProj j) (wreathProj_mul j) 2 x)

private theorem Ψ_wreath_add (x y : GroupHomology (SubgroupCarrier (perfectRadical WreathG)) 2) (j : Fin 3) :
    Ψ_wreath (x + y) j = xor (Ψ_wreath x j) (Ψ_wreath y j) := by
  dsimp only [Ψ_wreath]
  rw [barHomMap_add, Φ_psl_add]

private theorem Ψ_wreath_neg (x : GroupHomology (SubgroupCarrier (perfectRadical WreathG)) 2) (j : Fin 3) :
    Ψ_wreath (-x) j = Ψ_wreath x j := by
  dsimp only [Ψ_wreath]
  rw [barHomMap_neg, Φ_psl_neg]

private theorem Ψ_wreath_zero (j : Fin 3) : Ψ_wreath 0 j = false := rfl

private def σ_el : WreathG := (fun _ => 1, 1)

private theorem wreathProj_conj_σ (j : Fin 3) (p : SubgroupCarrier (perfectRadical WreathG)) :
    wreathProj j (conjOnPerfectRadical σ_el p) = wreathProj (j + 1) p := by
  change (1 * p.val.1 (j + 1)) * 1⁻¹ = p.val.1 (j + 1)
  rw [one_mul, inv_one', mul_one]

private theorem Ψ_wreath_act_σ (x : GroupHomology (SubgroupCarrier (perfectRadical WreathG)) 2) (j : Fin 3) :
    Ψ_wreath ((conjHomologyAction WreathG 2).act σ_el x) j = Ψ_wreath x (j + 1) := by
  dsimp only [Ψ_wreath]
  have hact : (conjHomologyAction WreathG 2).act σ_el x =
      barHomMap (conjOnPerfectRadical σ_el) (conjOnPerfectRadical_mul_local σ_el) 2 x := by
    refine Quotient.inductionOn x fun z => ?_
    rfl
  rw [hact, barHomMap_comp]
  have hfn : (fun p => wreathProj j (conjOnPerfectRadical σ_el p)) = wreathProj (j + 1) := by
    funext p; exact wreathProj_conj_σ j p
  congr 1
  refine Quotient.inductionOn x fun z => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change barBoundary 2 0 =
    barChainMap (fun p => wreathProj j (conjOnPerfectRadical σ_el p)) 2 z.val -
    barChainMap (wreathProj (j + 1)) 2 z.val
  rw [hfn, sub_self]
  rfl

private theorem Φ_psl_const_one (x : GroupHomology PSL2F5 2) :
    Φ_psl (barHomMap (fun _ : PSL2F5 => (1 : PSL2F5)) (fun _ _ => (mul_one 1).symm) 2 x) = false := by
  have h0 : ∀ c : BarChain PSL2F5 2,
      cocycChainInt (barChainMap (fun _ : PSL2F5 => (1 : PSL2F5)) 2 c) = 0 := by
    intro c
    refine Quotient.inductionOn c fun l => ?_
    change evalChain (listExtend (fun s : Fin 2 → PSL2F5 => [(boolToInt (pslCocyc (s 0) (s 1)), ())])
      (listExtend (fun _ : Fin 2 → PSL2F5 => [(1, fun _ => (1 : PSL2F5))]) l)) () = 0
    induction l with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨m, s⟩
      have hc1 : pslCocyc 1 1 = false := by decide
      simp only [listExtend, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                 evalChain, ↓reduceIte, hc1, boolToInt, Bool.false_eq_true, Int.mul_zero, Int.zero_add]
      exact ih
  refine Quotient.inductionOn x fun z => ?_
  change decide (cocycChainInt (barChainMap (fun _ : PSL2F5 => (1 : PSL2F5)) 2 z.val) % 2 ≠ 0) = false
  rw [h0 z.val]
  rfl

private theorem Ψ_wreath_incl (k j : Fin 3) :
    Ψ_wreath (barHomMap (wreathIncl k) (wreathIncl_mul k) 2 zPSL) j = decide (j = k) := by
  dsimp only [Ψ_wreath]
  rw [barHomMap_comp]
  by_cases hjk : j = k
  · subst hjk
    have hid : (fun p : PSL2F5 => wreathProj j (wreathIncl j p)) = fun p => p := by
      funext p; change (if j = j then p else 1) = p; simp
    have hmap : barHomMap (fun p => wreathProj j (wreathIncl j p))
        (fun x y => by rw [wreathIncl_mul, wreathProj_mul]) 2 zPSL = zPSL := by
      apply Quotient.sound
      refine ⟨0, ?_⟩
      change barBoundary 2 0 = barChainMap (fun p => wreathProj j (wreathIncl j p)) 2 zPSL_chain - zPSL_chain
      rw [hid, barChainMap_id_local 2 zPSL_chain, sub_self]
      rfl
    rw [hmap, Φ_psl_zPSL]
    simp
  · have hconst : (fun p : PSL2F5 => wreathProj j (wreathIncl k p)) = fun _ => 1 := by
      funext p; change (if j = k then p else 1) = 1; simp [hjk]
    have hmap : barHomMap (fun p => wreathProj j (wreathIncl k p))
        (fun x y => by rw [wreathIncl_mul, wreathProj_mul]) 2 zPSL =
        barHomMap (fun _ : PSL2F5 => (1 : PSL2F5)) (fun _ _ => (mul_one 1).symm) 2 zPSL := by
      apply Quotient.sound
      refine ⟨0, ?_⟩
      change barBoundary 2 0 =
        barChainMap (fun p => wreathProj j (wreathIncl k p)) 2 zPSL_chain -
        barChainMap (fun _ : PSL2F5 => (1 : PSL2F5)) 2 zPSL_chain
      rw [hconst, sub_self]
      rfl
    rw [hmap, Φ_psl_const_one]
    simp [hjk]

private noncomputable def wreathWitness : GroupHomology (SubgroupCarrier (perfectRadical WreathG)) 2 :=
  barHomMap (wreathIncl 0) (wreathIncl_mul 0) 2 zPSL +
  barHomMap (wreathIncl 1) (wreathIncl_mul 1) 2 zPSL

private noncomputable def iterDiff : Nat → GroupHomology (SubgroupCarrier (perfectRadical WreathG)) 2
  | 0 => wreathWitness
  | k + 1 => (conjHomologyAction WreathG 2).act σ_el (iterDiff k) - iterDiff k

private theorem iterDiff_mem_modLCS (k : Nat) :
    (modLCS (conjHomologyAction WreathG 2) k).mem (iterDiff k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact AddGenClosure.of ⟨σ_el, iterDiff k, ih, rfl⟩

private theorem iterDiff_nonconst (k : Nat) :
    (Ψ_wreath (iterDiff k) 0 = true ∧ Ψ_wreath (iterDiff k) 1 = true ∧ Ψ_wreath (iterDiff k) 2 = false) ∨
    (Ψ_wreath (iterDiff k) 0 = false ∧ Ψ_wreath (iterDiff k) 1 = true ∧ Ψ_wreath (iterDiff k) 2 = true) ∨
    (Ψ_wreath (iterDiff k) 0 = true ∧ Ψ_wreath (iterDiff k) 1 = false ∧ Ψ_wreath (iterDiff k) 2 = true) := by
  induction k with
  | zero =>
    left
    have h0 : Ψ_wreath wreathWitness 0 = true := by
      dsimp only [wreathWitness]; rw [Ψ_wreath_add, Ψ_wreath_incl, Ψ_wreath_incl]; decide
    have h1 : Ψ_wreath wreathWitness 1 = true := by
      dsimp only [wreathWitness]; rw [Ψ_wreath_add, Ψ_wreath_incl, Ψ_wreath_incl]; decide
    have h2 : Ψ_wreath wreathWitness 2 = false := by
      dsimp only [wreathWitness]; rw [Ψ_wreath_add, Ψ_wreath_incl, Ψ_wreath_incl]; decide
    exact ⟨h0, h1, h2⟩
  | succ k ih =>
    have hstep : ∀ j : Fin 3, Ψ_wreath (iterDiff (k + 1)) j =
        xor (Ψ_wreath (iterDiff k) (j + 1)) (Ψ_wreath (iterDiff k) j) := by
      intro j
      change Ψ_wreath ((conjHomologyAction WreathG 2).act σ_el (iterDiff k) - iterDiff k) j = _
      rw [sub_eq_add_neg, Ψ_wreath_add, Ψ_wreath_neg, Ψ_wreath_act_σ]
    have h0 := hstep 0
    have h1 := hstep 1
    have h2 := hstep 2
    have ha0 : (0 : Fin 3) + 1 = 1 := rfl
    have ha1 : (1 : Fin 3) + 1 = 2 := rfl
    have ha2 : (2 : Fin 3) + 1 = 0 := rfl
    rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2
    rcases ih with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
    · right; left
      rw [h0, h1, h2, a0, a1, a2]; exact ⟨rfl, rfl, rfl⟩
    · right; right
      rw [h0, h1, h2, a0, a1, a2]; exact ⟨rfl, rfl, rfl⟩
    · left
      rw [h0, h1, h2, a0, a1, a2]; exact ⟨rfl, rfl, rfl⟩

private theorem part7_counterexample :
    ∃ (G : Type) (_ : Group G),
      (∀ a b : QuillenPi1 G, a * b = b * a) ∧
      IsNilpotentGroup (QuillenPi1 G) ∧
      ¬ IsNilpotentAction (conjHomologyAction G 2) ∧
      ¬ IsNilpotentBGPlus G := by
  refine ⟨WreathG, inferInstance, wreath_pi1_abelian, wreath_pi1_nilpotent, ?_, ?_⟩
  · intro hnil
    rcases hnil with ⟨c, hc⟩
    have hzero : iterDiff c = 0 := hc (iterDiff c) (iterDiff_mem_modLCS c)
    have hnc := iterDiff_nonconst c
    rw [hzero] at hnc
    simp only [Ψ_wreath_zero] at hnc
    rcases hnc with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> exact Bool.false_ne_true h
  · intro hbg
    rcases hbg.2 2 with ⟨c, hc⟩
    have hzero : iterDiff c = 0 := hc (iterDiff c) (iterDiff_mem_modLCS c)
    have hnc := iterDiff_nonconst c
    rw [hzero] at hnc
    simp only [Ψ_wreath_zero] at hnc
    rcases hnc with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> exact Bool.false_ne_true h

/-! ### 8. Main Solution Theorem (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_208045.main := by
  refine ⟨part1_perfectRadical, ?_, ?_, ⟨part4a_nilpotent_group, part4b_perfect_group⟩,
          part5_inner_conj_sufficient, part6_berrick_rigidity, part7_counterexample⟩
  · intro G _
    exact ⟨fun n p hp x => inner_conj_homology_id G n p hp x,
           perfect_H1_eq_zero (perfectRadical_carrier_isPerfect G)⟩
  · intro Q _ M _ α
    exact part3_nilpotent_iff_filtration α
