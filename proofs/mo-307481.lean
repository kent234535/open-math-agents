import OMAStatements.S_mo_307481

/-!
# Proof of `mo-307481`: Cohomology of the Hilbert Square of a Degree 14 K3 Surface

This file proves `OMA.S_mo_307481.main` using only `OMAStatements.S_mo_307481`:
1. **Pfaffian Identity (`pfaffian6 A ^ 2 = Matrix.det A.1`)**:
   Proved by expanding `Matrix.det` along rows/columns using skew-symmetry `A.1 j i = -A.1 i j`
   and `A.1 i i = 0`.
2. **Beauville–Donagi Incidence Geometry**:
   - `skewPair A (wedge2 u v) = skewEval A u v`, so `A ∈ L⊥` vanishes on `P₁` and `P₂`.
   - `incidenceLine L u₁ v₁ u₂ v₂` is the kernel of a linear map `skewPerp L →ₗ[K] (Fin 4 → K)`,
     giving `2 ≤ finrank K (incidenceLine ...)` from rank–nullity.
   - Bilinearity of `skewEval A.1` shows `A.1` vanishes identically on `W = span {u₁, v₁, u₂, v₂}`
     (of `finrank = 4`), so `A.1.mulVecLin` maps `W` into a subspace of `finrank = 2`, yielding a
     nonzero vector `w ∈ W` with `A.1 *ᵥ w = 0`, hence `Matrix.det A.1 = 0` and `pfaffian6 A.1 = 0`.
3. **BBF Lattice Determination `g = 2l - 5δ`**:
   Direct bilinearity computation and quadratic equation `14 * 2^2 - 2 * b^2 = 6` (`b > 0 ⟹ b = 5`).
-/

namespace OMA.P_mo_307481

open OMA.S_mo_307481

/-! ## Section 1: Skew-Symmetric Matrix Helpers and Pfaffian Identity -/

section Pfaffian

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma skew6_diag (A : Skew6 K) (i : Fin 6) : A.1 i i = 0 := by
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) K => M i i) A.2
  change A.1 i i = -A.1 i i at h
  have h2 : (2 : K) * A.1 i i = 0 := by
    calc (2 : K) * A.1 i i = A.1 i i + A.1 i i := two_mul _
      _ = A.1 i i + -A.1 i i := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))

omit [NeZero (2 : K)] in
private lemma skew6_symm (A : Skew6 K) (i j : Fin 6) : A.1 j i = -A.1 i j :=
  congrArg (fun M : Matrix (Fin 6) (Fin 6) K => M i j) A.2

private lemma sa_succ_zero {n : ℕ} (p : Fin (n + 1)) :
    p.succ.succAbove 0 = 0 := by
  simp [Fin.succAbove]

private lemma sa_succ_succ {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    p.succ.succAbove j.succ = (p.succAbove j).succ := by
  by_cases h : j.castSucc < p <;> simp [Fin.succAbove, Fin.succ_lt_succ_iff, h]

omit [NeZero (2 : K)] in
private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) K) :
    Matrix.det M =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero,
    sa_succ_zero, sa_succ_succ, Fin.isValue,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
  simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
    show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
  norm_num [Fin.val_zero]
  ring

omit [NeZero (2 : K)] in
private lemma pfaffian6_minor_eq (a : Fin 6 → Fin 6 → K)
    (h11 : a 1 1 = 0) (h22 : a 2 2 = 0)
    (h33 : a 3 3 = 0) (h44 : a 4 4 = 0) (h55 : a 5 5 = 0)
    (h10 : a 1 0 = -a 0 1) (h20 : a 2 0 = -a 0 2) (h30 : a 3 0 = -a 0 3)
    (h40 : a 4 0 = -a 0 4) (h50 : a 5 0 = -a 0 5)
    (h21 : a 2 1 = -a 1 2) (h31 : a 3 1 = -a 1 3) (h41 : a 4 1 = -a 1 4) (h51 : a 5 1 = -a 1 5)
    (h32 : a 3 2 = -a 2 3) (h42 : a 4 2 = -a 2 4) (h52 : a 5 2 = -a 2 5)
    (h43 : a 4 3 = -a 3 4) (h53 : a 5 3 = -a 3 5)
    (h54 : a 5 4 = -a 4 5) (k : Fin 6) (hk0 : k ≠ 0) :
    let p1 := a 2 3 * a 4 5 - a 2 4 * a 3 5 + a 2 5 * a 3 4
    let p2 := a 1 3 * a 4 5 - a 1 4 * a 3 5 + a 1 5 * a 3 4
    let p3 := a 1 2 * a 4 5 - a 1 4 * a 2 5 + a 1 5 * a 2 4
    let p4 := a 1 2 * a 3 5 - a 1 3 * a 2 5 + a 1 5 * a 2 3
    let p5 := a 1 2 * a 3 4 - a 1 3 * a 2 4 + a 1 4 * a 2 3
    let pf := a 0 1 * p1 - a 0 2 * p2 + a 0 3 * p3 - a 0 4 * p4 + a 0 5 * p5
    Matrix.det ((Matrix.of a).submatrix Fin.succ k.succAbove) =
      -(if k = 1 then p1 else if k = 2 then p2 else if k = 3 then p3
        else if k = 4 then p4 else p5) * pf := by
  fin_cases k
  · exact absurd rfl hk0
  all_goals
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [det_fin_four, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num [Fin.ext_iff]
    simp only [
      show Fin.castSucc (2 : Fin 5) = (2 : Fin 6) from rfl,
      show Fin.castSucc (3 : Fin 5) = (3 : Fin 6) from rfl,
      show Fin.castSucc (4 : Fin 5) = (4 : Fin 6) from rfl,
      show Fin.succ (2 : Fin 5) = (3 : Fin 6) from rfl,
      show Fin.succ (3 : Fin 5) = (4 : Fin 6) from rfl,
      show Fin.succ (4 : Fin 5) = (5 : Fin 6) from rfl,
      show Fin.castSucc (2 : Fin 4) = (2 : Fin 5) from rfl,
      show Fin.castSucc (3 : Fin 4) = (3 : Fin 5) from rfl,
      show Fin.succ (2 : Fin 4) = (3 : Fin 5) from rfl,
      show Fin.succ (3 : Fin 4) = (4 : Fin 5) from rfl]
    simp only [h11, h22, h33, h44, h55, h10, h20, h30, h40, h50,
      h21, h31, h41, h51, h32, h42, h52, h43, h53, h54]
    ring

omit [NeZero (2 : K)] in
private lemma pfaffian6_poly (a : Fin 6 → Fin 6 → K)
    (h00 : a 0 0 = 0) (h11 : a 1 1 = 0) (h22 : a 2 2 = 0)
    (h33 : a 3 3 = 0) (h44 : a 4 4 = 0) (h55 : a 5 5 = 0)
    (h10 : a 1 0 = -a 0 1) (h20 : a 2 0 = -a 0 2) (h30 : a 3 0 = -a 0 3)
    (h40 : a 4 0 = -a 0 4) (h50 : a 5 0 = -a 0 5)
    (h21 : a 2 1 = -a 1 2) (h31 : a 3 1 = -a 1 3) (h41 : a 4 1 = -a 1 4) (h51 : a 5 1 = -a 1 5)
    (h32 : a 3 2 = -a 2 3) (h42 : a 4 2 = -a 2 4) (h52 : a 5 2 = -a 2 5)
    (h43 : a 4 3 = -a 3 4) (h53 : a 5 3 = -a 3 5)
    (h54 : a 5 4 = -a 4 5) :
    (a 0 1 * (a 2 3 * a 4 5 - a 2 4 * a 3 5 + a 2 5 * a 3 4) -
     a 0 2 * (a 1 3 * a 4 5 - a 1 4 * a 3 5 + a 1 5 * a 3 4) +
     a 0 3 * (a 1 2 * a 4 5 - a 1 4 * a 2 5 + a 1 5 * a 2 4) -
     a 0 4 * (a 1 2 * a 3 5 - a 1 3 * a 2 5 + a 1 5 * a 2 3) +
     a 0 5 * (a 1 2 * a 3 4 - a 1 3 * a 2 4 + a 1 4 * a 2 3)) ^ 2 =
      Matrix.det (Matrix.of a) := by
  have hm := pfaffian6_minor_eq a h11 h22 h33 h44 h55 h10 h20 h30 h40 h50
    h21 h31 h41 h51 h32 h42 h52 h43 h53 h54
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have h5 := hm 5 (by decide)
  norm_num [Fin.ext_iff] at h1 h2 h3 h4 h5
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [Matrix.of_apply, Fin.isValue, h00, h1, h2, h3, h4, h5]
  norm_num [Fin.val_zero]
  ring

private lemma pfaffian6_sq_eq_det (A : Skew6 K) : pfaffian6 A ^ 2 = Matrix.det A.1 := by
  have h := pfaffian6_poly (fun i j => A.1 i j)
    (skew6_diag A 0) (skew6_diag A 1) (skew6_diag A 2)
    (skew6_diag A 3) (skew6_diag A 4) (skew6_diag A 5)
    (skew6_symm A 0 1) (skew6_symm A 0 2) (skew6_symm A 0 3)
    (skew6_symm A 0 4) (skew6_symm A 0 5)
    (skew6_symm A 1 2) (skew6_symm A 1 3) (skew6_symm A 1 4) (skew6_symm A 1 5)
    (skew6_symm A 2 3) (skew6_symm A 2 4) (skew6_symm A 2 5)
    (skew6_symm A 3 4) (skew6_symm A 3 5)
    (skew6_symm A 4 5)
  rw [show Matrix.det A.1 = Matrix.det (Matrix.of fun i j => A.1 i j) from rfl, ← h]
  unfold pfaffian6
  ring

end Pfaffian

/-! ## Section 2: Beauville–Donagi Incidence Geometry -/

section Incidence

open scoped Matrix

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma skewPair_wedge2 (A : Skew6 K) (u v : Fin 6 → K) :
    skewPair A (wedge2 u v) = skewEval A u v := by
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  unfold skewPair wedge2 skewEval
  simp only [Matrix.of_apply]
  have hswap : (∑ i : Fin 6, ∑ j : Fin 6, A.1 i j * (v i * u j)) =
      -(∑ i : Fin 6, ∑ j : Fin 6, A.1 i j * (u i * v j)) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [skew6_symm A i j]
    ring
  have hsum : (∑ i : Fin 6, ∑ j : Fin 6, A.1 i j * (u i * v j - v i * u j)) =
      2 * ∑ i : Fin 6, ∑ j : Fin 6, u i * A.1 i j * v j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_neg_eq_add, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ htwo, one_mul]

omit [NeZero (2 : K)] in
private lemma skewEval_add_left (A : Skew6 K) (x₁ x₂ y : Fin 6 → K) :
    skewEval A (x₁ + x₂) y = skewEval A x₁ y + skewEval A x₂ y := by
  simp only [skewEval, Pi.add_apply]
  simp_rw [add_mul, Finset.sum_add_distrib]

omit [NeZero (2 : K)] in
private lemma skewEval_add_right (A : Skew6 K) (x y₁ y₂ : Fin 6 → K) :
    skewEval A x (y₁ + y₂) = skewEval A x y₁ + skewEval A x y₂ := by
  simp only [skewEval, Pi.add_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]

omit [NeZero (2 : K)] in
private lemma skewEval_smul_left (A : Skew6 K) (c : K) (x y : Fin 6 → K) :
    skewEval A (c • x) y = c * skewEval A x y := by
  simp only [skewEval, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc c, ← Finset.mul_sum]

omit [NeZero (2 : K)] in
private lemma skewEval_smul_right (A : Skew6 K) (c : K) (x y : Fin 6 → K) :
    skewEval A x (c • y) = c * skewEval A x y := by
  simp only [skewEval, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]

private lemma skewEval_self (A : Skew6 K) (x : Fin 6 → K) :
    skewEval A x x = 0 := by
  have htwo : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hskew : skewEval A x x = -skewEval A x x := by
    unfold skewEval
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [skew6_symm A i j]
    ring
  have h2 : (2 : K) * skewEval A x x = 0 := by
    calc (2 : K) * skewEval A x x = skewEval A x x + skewEval A x x := two_mul _
      _ = skewEval A x x + -skewEval A x x := by conv_rhs => rw [← hskew]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left htwo

omit [NeZero (2 : K)] in
private lemma skewEval_symm (A : Skew6 K) (x y : Fin 6 → K) :
    skewEval A y x = -skewEval A x y := by
  unfold skewEval
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [skew6_symm A i j]
  ring

private lemma skewEval_vanish_span4 (A : Skew6 K) (u₁ v₁ u₂ v₂ : Fin 6 → K)
    (h11 : skewEval A u₁ v₁ = 0) (h22 : skewEval A u₂ v₂ = 0)
    (h12a : skewEval A u₁ u₂ = 0) (h12b : skewEval A u₁ v₂ = 0)
    (h12c : skewEval A v₁ u₂ = 0) (h12d : skewEval A v₁ v₂ = 0) :
    ∀ x ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
      ∀ y ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
        skewEval A x y = 0 := by
  have hpair : ∀ a ∈ ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
      ∀ b ∈ ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)), skewEval A a b = 0 := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
    · exact skewEval_self A u₁
    · exact h11
    · exact h12a
    · exact h12b
    · rw [skewEval_symm A u₁ v₁, h11, neg_zero]
    · exact skewEval_self A v₁
    · exact h12c
    · exact h12d
    · rw [skewEval_symm A u₁ u₂, h12a, neg_zero]
    · rw [skewEval_symm A v₁ u₂, h12c, neg_zero]
    · exact skewEval_self A u₂
    · exact h22
    · rw [skewEval_symm A u₁ v₂, h12b, neg_zero]
    · rw [skewEval_symm A v₁ v₂, h12d, neg_zero]
    · rw [skewEval_symm A u₂ v₂, h22, neg_zero]
    · exact skewEval_self A v₂
  intro x hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem b hb => exact hpair a ha b hb
    | zero => simp [skewEval]
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [skewEval_add_right, ih₁, ih₂, add_zero]
    | smul c y₁ _ ih => rw [skewEval_smul_right, ih, mul_zero]
  | zero =>
    intro y _
    simp [skewEval]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    intro y hy
    rw [skewEval_add_left, ih₁ y hy, ih₂ y hy, add_zero]
  | smul c x₁ _ ih =>
    intro y hy
    rw [skewEval_smul_left, ih y hy, mul_zero]

omit [NeZero (2 : K)] in
private lemma skewEval_eq_dotProduct (A : Skew6 K) (x y : Fin 6 → K) :
    skewEval A x y = dotProduct x (A.1 *ᵥ y) := by
  simp only [skewEval, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring



omit [NeZero (2 : K)] in
private lemma det_eq_zero_of_vanish_span4 (A : Skew6 K) (u₁ v₁ u₂ v₂ : Fin 6 → K)
    (hli : LinearIndependent K ![u₁, v₁, u₂, v₂])
    (hvan : ∀ x ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
      ∀ y ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
        skewEval A x y = 0) :
    Matrix.det A.1 = 0 := by
  let W : Submodule K (Fin 6 → K) := Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K))
  let evalMap : (Fin 6 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun z => ![dotProduct u₁ z, dotProduct v₁ z, dotProduct u₂ z, dotProduct v₂ z]
      map_add' := fun z₁ z₂ => by
        ext i
        fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c z => by
        ext i
        fin_cases i <;> simp [dotProduct_smul, smul_eq_mul] }
  let mulMap : W →ₗ[K] (Fin 6 → K) :=
    { toFun := fun w => Matrix.mulVec A.1 w.1
      map_add' := fun w₁ w₂ => by simp [Matrix.mulVec_add]
      map_smul' := fun c w => by simp [Matrix.mulVec_smul] }
  have hrange_le : LinearMap.range mulMap ≤ LinearMap.ker evalMap := by
    rintro z ⟨⟨y, hy⟩, rfl⟩
    change evalMap (A.1 *ᵥ y) = 0
    have hu1 : u₁ ∈ W := Submodule.subset_span (by simp)
    have hv1 : v₁ ∈ W := Submodule.subset_span (by simp)
    have hu2 : u₂ ∈ W := Submodule.subset_span (by simp)
    have hv2 : v₂ ∈ W := Submodule.subset_span (by simp)
    ext i
    fin_cases i
    · simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      change u₁ ⬝ᵥ (A.1 *ᵥ y) = 0
      rw [← skewEval_eq_dotProduct]
      exact hvan u₁ hu1 y hy
    · simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      change v₁ ⬝ᵥ (A.1 *ᵥ y) = 0
      rw [← skewEval_eq_dotProduct]
      exact hvan v₁ hv1 y hy
    · simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      change u₂ ⬝ᵥ (A.1 *ᵥ y) = 0
      rw [← skewEval_eq_dotProduct]
      exact hvan u₂ hu2 y hy
    · simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      change v₂ ⬝ᵥ (A.1 *ᵥ y) = 0
      rw [← skewEval_eq_dotProduct]
      exact hvan v₂ hv2 y hy
  have hfin_W : Module.finrank K W = 4 := by
    have hset : Set.range ![u₁, v₁, u₂, v₂] = ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)) := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [show W = Submodule.span K (Set.range ![u₁, v₁, u₂, v₂]) by rw [hset]]
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsurj : Function.Surjective evalMap := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : LinearMap.range evalMap < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range evalMap) hlt
    let c : Fin 4 → K := fun i => f (Pi.single i 1)
    have hc0 : c ≠ 0 := by
      intro hc
      apply hf_ne
      apply LinearMap.ext
      intro x
      have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci : c i = 0 := congrFun hc i
      rw [show f (Pi.single i 1) = c i from rfl, hci, mul_zero]
    have hlin0 : ∑ i : Fin 4, c i • ![u₁, v₁, u₂, v₂] i = 0 := by
      ext j
      have hfz : f (evalMap (Pi.single j 1)) = 0 := by
        have hmem : evalMap (Pi.single j 1) ∈ LinearMap.ker f :=
          hf_ker (LinearMap.mem_range_self evalMap (Pi.single j 1))
        exact hmem
      have hdecomp : evalMap (Pi.single j 1) =
          ∑ i : Fin 4, (evalMap (Pi.single j 1) i) • Pi.single i (1 : K) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hfz
      simp only [map_smul, smul_eq_mul] at hfz
      have heval_i : ∀ i : Fin 4, evalMap (Pi.single j 1) i = ![u₁, v₁, u₂, v₂] i j := by
        intro i
        fin_cases i <;>
          simp [evalMap, dotProduct, Finset.sum_ite_eq', Pi.single_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc ∑ i : Fin 4, c i * ![u₁, v₁, u₂, v₂] i j
          = ∑ i : Fin 4, evalMap (Pi.single j 1) i * f (Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [heval_i i, mul_comm]
        _ = 0 := hfz
    exact hc0 (funext fun x => linearIndependent_iff'.mp hli Finset.univ c hlin0 x (Finset.mem_univ x))
  have hker_eval : Module.finrank K (LinearMap.ker evalMap) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank (R := K) (LinearMap.ker evalMap)
    rw [LinearEquiv.finrank_eq evalMap.quotKerEquivRange] at hsum
    have hr : LinearMap.range evalMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hr, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
    omega
  have hrange_fin : Module.finrank K (LinearMap.range mulMap) ≤ 2 := by
    calc Module.finrank K (LinearMap.range mulMap)
        ≤ Module.finrank K (LinearMap.ker evalMap) := Submodule.finrank_mono hrange_le
      _ = 2 := hker_eval
  have hker_mul : 0 < Module.finrank K (LinearMap.ker mulMap) := by
    have : Module.Free K W := Module.Free.of_divisionRing K W
    have : Module.Finite K W := Module.finite_of_finrank_pos (by rw [hfin_W]; decide)
    have hsum := Submodule.finrank_quotient_add_finrank (R := K) (LinearMap.ker mulMap)
    rw [LinearEquiv.finrank_eq mulMap.quotKerEquivRange, hfin_W] at hsum
    omega
  have hne_bot : LinearMap.ker mulMap ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hker_mul
    exact lt_irrefl 0 hker_mul
  obtain ⟨⟨w, hwW⟩, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hw0 : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
  have hmulw : A.1 *ᵥ w = 0 := hw_ker
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hcols
  have hsum_col : ∑ j : Fin 6, w j • A.1.col j = 0 := by
    ext i
    have hi := congrFun hmulw i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, mul_comm] using hi
  exact hw0 (funext fun j => linearIndependent_iff'.mp hcols Finset.univ w hsum_col j (Finset.mem_univ j))

omit [NeZero (2 : K)] in
private lemma incidence_dim_ge_two (L : Submodule K (Skew6 K))
    (hperp : Module.finrank K (skewPerp L) = 6) (u₁ v₁ u₂ v₂ : Fin 6 → K) :
    2 ≤ Module.finrank K (incidenceLine L u₁ v₁ u₂ v₂) := by
  let Φ : skewPerp L →ₗ[K] (Fin 4 → K) :=
    { toFun := fun A i => match i with
        | 0 => skewEval A.1 u₁ u₂
        | 1 => skewEval A.1 u₁ v₂
        | 2 => skewEval A.1 v₁ u₂
        | 3 => skewEval A.1 v₁ v₂
      map_add' := fun A B => by
        ext i
        fin_cases i <;>
        · simp only [skewEval, AddMemClass.coe_add, Matrix.add_apply, Pi.add_apply]
          simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext i
        fin_cases i <;>
        · simp only [skewEval, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
            RingHom.id_apply]
          simp_rw [mul_left_comm _ c, ← mul_assoc, mul_assoc c, ← Finset.mul_sum] }
  have hker_eq : incidenceLine L u₁ v₁ u₂ v₂ = LinearMap.ker Φ := by
    ext A
    change (skewEval A.1 u₁ u₂ = 0 ∧ skewEval A.1 u₁ v₂ = 0 ∧
      skewEval A.1 v₁ u₂ = 0 ∧ skewEval A.1 v₁ v₂ = 0) ↔ Φ A = 0
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      ext i
      fin_cases i <;> simp [Φ, h1, h2, h3, h4]
    · intro h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact congrFun h0 3
  rw [hker_eq]
  have : Module.Free K (skewPerp L) := Module.Free.of_divisionRing K (skewPerp L)
  have : Module.Finite K (skewPerp L) := Module.finite_of_finrank_pos (by rw [hperp]; decide)
  have hsum := Submodule.finrank_quotient_add_finrank (R := K) (M := skewPerp L) (LinearMap.ker Φ)
  have hr := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (R := K) (M := ↥(skewPerp L)) (M₂ := Fin 4 → K) Φ)
  have hsum' : Module.finrank K (LinearMap.range Φ) + Module.finrank K (LinearMap.ker Φ) =
      Module.finrank K (skewPerp L) := by
    simpa [hr] using hsum
  have hle : Module.finrank K (LinearMap.range Φ) ≤ 4 := by
    calc Module.finrank K (LinearMap.range Φ)
        ≤ Module.finrank K (Fin 4 → K) := Submodule.finrank_le _
      _ = 4 := Module.finrank_fin_fun K
  omega

private lemma part1_incidence :
    ∀ {K : Type} [Field K] [NeZero (2 : K)],
      (∀ A : Skew6 K, pfaffian6 A ^ 2 = Matrix.det A.1) ∧
      (∀ (L : Submodule K (Skew6 K)),
        Module.finrank K (skewPerp L) = 6 →
        ∀ (u₁ v₁ u₂ v₂ : Fin 6 → K),
          LinearIndependent K ![u₁, v₁, u₂, v₂] →
          wedge2 u₁ v₁ ∈ L → wedge2 u₂ v₂ ∈ L →
          2 ≤ Module.finrank K (incidenceLine L u₁ v₁ u₂ v₂) ∧
          (∀ A ∈ skewPerp L, skewEval A u₁ v₁ = 0 ∧ skewEval A u₂ v₂ = 0) ∧
          (∀ A ∈ incidenceLine L u₁ v₁ u₂ v₂,
            (∀ x ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
              ∀ y ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
                skewEval A.1 x y = 0) ∧
            pfaffian6 A.1 = 0 ∧ Matrix.det A.1.1 = 0)) := by
  intro K _ _
  refine ⟨pfaffian6_sq_eq_det, ?_⟩
  intro L hperp u₁ v₁ u₂ v₂ hli hw1 hw2
  have hvan_perp : ∀ A ∈ skewPerp L, skewEval A u₁ v₁ = 0 ∧ skewEval A u₂ v₂ = 0 := by
    intro A hA
    refine ⟨?_, ?_⟩
    · rw [← skewPair_wedge2]
      exact hA (wedge2 u₁ v₁) hw1
    · rw [← skewPair_wedge2]
      exact hA (wedge2 u₂ v₂) hw2
  refine ⟨incidence_dim_ge_two L hperp u₁ v₁ u₂ v₂, hvan_perp, ?_⟩
  intro A hA
  have h1122 := hvan_perp A.1 A.2
  have hvan := skewEval_vanish_span4 A.1 u₁ v₁ u₂ v₂
    h1122.1 h1122.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
  have hdet : Matrix.det A.1.1 = 0 := det_eq_zero_of_vanish_span4 A.1 u₁ v₁ u₂ v₂ hli hvan
  have hpf : pfaffian6 A.1 = 0 := by
    have hsq : pfaffian6 A.1 ^ 2 = 0 := by rw [pfaffian6_sq_eq_det, hdet]
    exact sq_eq_zero_iff.mp hsq
  exact ⟨hvan, hpf, hdet⟩

end Incidence

/-! ## Section 3: BBF Cohomology Lattice & Determination of `g = 2l - 5δ` -/

section BBFLattice

private lemma part2_bbf_lattice {H : Type} [AddCommGroup H] (Λ : K3Degree14Lattice H) :
    let lClass : H × ℤ := (Λ.l, 0)
    let deltaClass : H × ℤ := (0, 1)
    let gClass : H × ℤ := ((2 : ℤ) • Λ.l, -5)
    Nat.gcd 2 5 = 1 ∧
    bbfQuad Λ gClass = 6 ∧
    fujikiQuartic Λ gClass = 108 ∧
    bbfBilinear Λ gClass lClass = 28 ∧
    bbfBilinear Λ gClass deltaClass = 10 ∧
    excCurvePairing Λ gClass = 5 ∧
    (∀ a b : ℤ, a = 2 → 0 < b → bbfQuad Λ (a • Λ.l, -b) = 6 →
      a = 2 ∧ b = 5 ∧ (a • Λ.l, -b) = gClass) := by
  dsimp only
  have hquad : ∀ a b : ℤ, bbfQuad Λ (a • Λ.l, -b) = 14 * a ^ 2 - 2 * b ^ 2 := by
    intro a b
    simp only [bbfQuad, bbfBilinear, Λ.b_smul_left, Λ.b_smul_right, Λ.l_deg14]
    ring
  have hg_q : bbfQuad Λ ((2 : ℤ) • Λ.l, -5) = 6 := by
    rw [hquad 2 5]
    norm_num
  have hg_fuj : fujikiQuartic Λ ((2 : ℤ) • Λ.l, -5) = 108 := by
    simp only [fujikiQuartic, hg_q]
    norm_num
  have hg_l : bbfBilinear Λ ((2 : ℤ) • Λ.l, -5) (Λ.l, 0) = 28 := by
    simp only [bbfBilinear, Λ.b_smul_left, Λ.l_deg14]
    norm_num
  have hg_d : bbfBilinear Λ ((2 : ℤ) • Λ.l, -5) (0, 1) = 10 := by
    have hb0 : Λ.b ((2 : ℤ) • Λ.l) 0 = 0 := by
      have := Λ.b_smul_right (0 : ℤ) ((2 : ℤ) • Λ.l) Λ.l
      simpa using this
    simp only [bbfBilinear, hb0]
    norm_num
  have hg_c : excCurvePairing Λ ((2 : ℤ) • Λ.l, -5) = 5 := by
    simp [excCurvePairing]
  refine ⟨by decide, hg_q, hg_fuj, hg_l, hg_d, hg_c, ?_⟩
  intro a b ha hb hq
  subst ha
  rw [hquad 2 b] at hq
  have hfac : (b - 5) * (b + 5) = 0 := by
    have h1 : 14 * (2 : ℤ) ^ 2 - 2 * b ^ 2 = 6 := hq
    have h2 : (b - 5) * (b + 5) = b ^ 2 - 25 := by ring
    omega
  have hb5 : b = 5 := by
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · omega
    · omega
  subst hb5
  exact ⟨rfl, rfl, rfl⟩

end BBFLattice

end OMA.P_mo_307481

theorem OMA.solution : type_of% @OMA.S_mo_307481.main :=
  ⟨OMA.P_mo_307481.part1_incidence, fun Λ => OMA.P_mo_307481.part2_bbf_lattice Λ⟩
