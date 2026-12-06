import OMAStatements.S_mo_204275
import Mathlib

/-!
# Proof for MathOverflow 204275: Stereographic projection on the unit sphere

We prove `OMA.S_mo_204275.main`: for all `s t : ℝ`, the rational stereographic parameterization
`(u s t, v s t, w s t)` satisfies `u² + v² + w² = 1`, `u / (1 + w) = s`, and `v / (1 + w) = t`.
-/

namespace OMA.P_mo_204275

open OMA.S_mo_204275

private lemma main_body : ∀ s t : ℝ,
    u s t ^ 2 + v s t ^ 2 + w s t ^ 2 = 1 ∧
    u s t / (1 + w s t) = s ∧ v s t / (1 + w s t) = t := by
  intro s t
  have hden : 1 + s ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hw : 1 + w s t ≠ 0 := by
    rw [w]
    have hpos : (0 : ℝ) < (2 : ℝ) / (1 + s ^ 2 + t ^ 2) := by positivity
    have heq : 1 + (1 - s ^ 2 - t ^ 2) / (1 + s ^ 2 + t ^ 2) = 2 / (1 + s ^ 2 + t ^ 2) := by
      field_simp
      ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [u, v, w]
    field_simp
    ring
  · dsimp [u, w]
    have hw' : 1 + (1 - s ^ 2 - t ^ 2) / (1 + s ^ 2 + t ^ 2) ≠ 0 := hw
    field_simp
    ring
  · dsimp [v, w]
    have hw' : 1 + (1 - s ^ 2 - t ^ 2) / (1 + s ^ 2 + t ^ 2) ≠ 0 := hw
    field_simp
    ring

end OMA.P_mo_204275

theorem OMA.solution : type_of% @OMA.S_mo_204275.main :=
  OMA.P_mo_204275.main_body
