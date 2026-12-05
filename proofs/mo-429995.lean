import OMAStatements.S_mo_429995

/-!
# Proof of MathOverflow 429995

Given `Q * P = 1`, cyclicity of matrix trace (`Matrix.trace_mul_comm`) gives
`trace (P * A^k * Q) = trace (Q * (P * A^k)) = trace ((Q * P) * A^k) = trace (A^k)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q hQP k
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
