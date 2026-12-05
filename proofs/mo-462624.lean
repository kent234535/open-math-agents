import OMAStatements.S_mo_462624
import Mathlib

/-!
# Pre-symplectic preservation criterion for block matrix M (Proof)

We prove `OMA.S_mo_462624.main`. Expanding `(M n a B)^T * (Omega n) * (M n a B)` blockwise
gives top-right block `-a^T` in the `(Unit, inr)` slot and lower-right bottom-right block
`B - B^T`, which equals `Omega n` if and only if `a = 0` and `B^T = B`.
-/

namespace OMA.P_mo_462624

open Matrix

private lemma prod_eq_iff (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (OMA.S_mo_462624.M n a B).transpose * OMA.S_mo_462624.Ω n * OMA.S_mo_462624.M n a B =
      OMA.S_mo_462624.Ω n ↔ a = 0 ∧ B.transpose = B := by
  let col : Matrix (Fin n ⊕ Fin n) Unit ℝ := Matrix.of fun i _ => Sum.elim a 0 i
  have hM : OMA.S_mo_462624.M n a B =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 col (Matrix.fromBlocks 1 B 0 1) := rfl
  have hΩ : OMA.S_mo_462624.Ω n =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (Matrix.fromBlocks 0 (-1) 1 0) := rfl
  rw [hM, hΩ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_neg]
  constructor
  · intro h
    constructor
    · ext j
      have hj := congr_arg (fun X => X (Sum.inl ()) (Sum.inr (Sum.inr j))) h
      simp only [col, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
        Matrix.one_apply, Matrix.neg_apply, Pi.zero_apply] at hj
      simp [Finset.sum_ite_eq'] at hj
      linarith [hj, show (0 : Fin n → ℝ) j = 0 from rfl]
    · ext i j
      have hij := congr_arg (fun X => X (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))) h
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij
      linarith
  · rintro ⟨rfl, hB⟩
    have hcol0 : col = 0 := by
      ext i _
      rcases i with i | i <;> simp [col]
    rw [hcol0]
    simp [hB]

end OMA.P_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main :=
  OMA.P_mo_462624.prod_eq_iff
