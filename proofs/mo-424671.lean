import OMAStatements.S_mo_424671
import Mathlib

/-!
# Conjugation action of reflection on O(2)/SO(2) matrices

Proves all four conjuncts of `OMA.S_mo_424671.main`:
- `J * J = 1`, `J * L * J = -L`, and `J * R t * J = R (-t)` for all `t : ℝ`
  by `2 × 2` matrix entrywise calculation (`Real.cos_neg`, `Real.sin_neg`).
- `(-1 : ZMod 2) = 1` in characteristic `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
