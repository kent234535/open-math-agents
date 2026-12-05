import OMAStatements.S_mo_201438
import Mathlib

/-!
# Trace Formula for Idempotent Deviations

For any idempotent `n × n` real matrix `P` (`P * P = P`) and real scalar `t`, expanding
`(P - t • I) * (P - t • I)` via `P * P = P` yields `(1 - 2 * t) • P + t ^ 2 • I`, whose
trace is `(1 - 2 * t) * trace P + t ^ 2 * n`.
-/

namespace OMA.P_mo_201438

end OMA.P_mo_201438

/-- Proves `OMA.S_mo_201438.main` by expanding `(P - t • 1) * (P - t • 1)` with `P * P = P`
and applying linearity of `Matrix.trace`. -/
theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  have hexp :
      (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (1 - 2 * t) • P + (t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_mul, mul_sub, mul_sub, hP]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one]
    rw [sub_smul, one_smul, two_mul, add_smul, pow_two]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  simp only [smul_eq_mul]
