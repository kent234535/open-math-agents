import OMAStatements.S_mo_201517
import Mathlib

/-!
# Determinantal Formula for `sym⁴_t f`

For any field `K` of characteristic zero and sequence `s` satisfying `s 0 = 1` and the recursion
`s n = (1 / n) * ∑ k ∈ [1, n], t ^ (k - 1) * f k * s (n - k)`, unrolling `n = 1, 2, 3, 4` matches
the Laplace expansion of the `4 × 4` Hessenberg matrix displayed in `OMA.S_mo_201517.main`.
-/

namespace OMA.P_mo_201517

private lemma succ4_0 : Fin.succ (0 : Fin 3) = 1 := rfl
private lemma succ4_1 : Fin.succ (1 : Fin 3) = 2 := rfl
private lemma succ4_2 : Fin.succ (2 : Fin 3) = 3 := rfl

private lemma sa4_vals :
    (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 ∧
    (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 ∧
    (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
    (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by
  decide

private lemma sum_Icc_1 {K : Type*} [AddCommMonoid K] (g : ℕ → K) :
    ∑ k ∈ Finset.Icc 1 1, g k = g 1 := by
  rw [Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_2 {K : Type*} [AddCommMonoid K] (g : ℕ → K) :
    ∑ k ∈ Finset.Icc 1 2, g k = g 1 + g 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]

private lemma sum_Icc_3 {K : Type*} [AddCommMonoid K] (g : ℕ → K) :
    ∑ k ∈ Finset.Icc 1 3, g k = g 1 + g 2 + g 3 := by
  rw [show Finset.Icc 1 3 = insert 1 (Finset.Icc 2 3) from by decide,
    Finset.sum_insert (by decide), show Finset.Icc 2 3 = {2, 3} from by decide,
    Finset.sum_pair (by decide), add_assoc]

private lemma sum_Icc_4 {K : Type*} [AddCommMonoid K] (g : ℕ → K) :
    ∑ k ∈ Finset.Icc 1 4, g k = g 1 + g 2 + g 3 + g 4 := by
  rw [show Finset.Icc 1 4 = insert 1 (Finset.Icc 2 4) from by decide,
    Finset.sum_insert (by decide), show Finset.Icc 2 4 = insert 2 (Finset.Icc 3 4) from by decide,
    Finset.sum_insert (by decide), show Finset.Icc 3 4 = {3, 4} from by decide,
    Finset.sum_pair (by decide), add_assoc, add_assoc]

end OMA.P_mo_201517

/-- Proves `OMA.S_mo_201517.main` by unrolling the recursion for `s 1, s 2, s 3, s 4` and
expanding the `4 × 4` determinant over a characteristic-zero field. -/
theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s hs0 hrec
  have hs1 : s 1 = f 1 := by
    have h := hrec 1 (by omega)
    rw [OMA.P_mo_201517.sum_Icc_1] at h
    simpa [hs0] using h
  have hs2 : s 2 = (1 / (2 : K)) * (f 1 * s 1 + t * f 2) := by
    have h := hrec 2 (by omega)
    rw [OMA.P_mo_201517.sum_Icc_2] at h
    simpa [hs0] using h
  have hs3 : s 3 = (1 / (3 : K)) * (f 1 * s 2 + t * f 2 * s 1 + t ^ 2 * f 3) := by
    have h := hrec 3 (by omega)
    rw [OMA.P_mo_201517.sum_Icc_3] at h
    simpa [hs0] using h
  have hs4 : s 4 = (1 / (4 : K)) * (f 1 * s 3 + t * f 2 * s 2 + t ^ 2 * f 3 * s 1 + t ^ 3 * f 4) := by
    have h := hrec 4 (by omega)
    rw [OMA.P_mo_201517.sum_Icc_4] at h
    simpa [hs0] using h
  let M : Matrix (Fin 4) (Fin 4) K :=
    !![f 1 / 4, f 2 / 4, f 3 / 4, f 4 / 4;
      -t, f 1 / 3, f 2 / 3, f 3 / 3;
      0, -t, f 1 / 2, f 2 / 2;
      0, 0, -t, f 1]
  have e00 : M 0 0 = f 1 / 4 := by simp [M]
  have e01 : M 0 1 = f 2 / 4 := by simp [M]
  have e02 : M 0 2 = f 3 / 4 := by simp [M]
  have e03 : M 0 3 = f 4 / 4 := by simp [M]
  have e10 : M 1 0 = -t := by simp [M]
  have e11 : M 1 1 = f 1 / 3 := by simp [M]
  have e12 : M 1 2 = f 2 / 3 := by simp [M]
  have e13 : M 1 3 = f 3 / 3 := by simp [M]
  have e20 : M 2 0 = 0 := by simp [M]
  have e21 : M 2 1 = -t := by simp [M]
  have e22 : M 2 2 = f 1 / 2 := by simp [M]
  have e23 : M 2 3 = f 2 / 2 := by simp [M]
  have e30 : M 3 0 = 0 := by simp [M]
  have e31 : M 3 1 = 0 := by simp [M]
  have e32 : M 3 2 = -t := by simp [M]
  have e33 : M 3 3 = f 1 := by simp [M]
  change s 4 = M.det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, OMA.P_mo_201517.sa4_vals,
    OMA.P_mo_201517.succ4_0, OMA.P_mo_201517.succ4_1, OMA.P_mo_201517.succ4_2]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl, e00, e01, e02, e03, e10, e11, e12, e13,
    e20, e21, e22, e23, e30, e31, e32, e33]
  rw [hs4, hs3, hs2, hs1]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  field_simp
  try ring
