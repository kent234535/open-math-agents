import OMAStatements.S_mo_272185

/-!
# Unitary conjugation preserves Frobenius norm squared (Proof)

We prove `OMA.S_mo_272185.main`. Expanding `(U^H * Y * U)^H * (U^H * Y * U)` using
`U * U^H = 1` and applying `Matrix.trace_mul_comm` yields `Matrix.trace (Y^H * Y)`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  calc
    Matrix.trace ((Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U))
      = Matrix.trace ((Uᴴ * (Yᴴ * (U * Uᴴ)) * Y) * U) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Matrix.trace (Uᴴ * (Yᴴ * Y * U)) := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Yᴴ * Y * U) * Uᴴ) := Matrix.trace_mul_comm Uᴴ (Yᴴ * Y * U)
    _ = Matrix.trace (Yᴴ * Y * (U * Uᴴ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Yᴴ * Y) := by rw [hU, Matrix.mul_one]
