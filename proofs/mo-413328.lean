import OMAStatements.S_mo_413328
import Mathlib

/-!
# Proof of nontrivial circle flow with identity time-one map (`mo-413328`)

Rotation by `2πt` preserves `x^2 + y^2`, equals the identity at `t = 0` and `t = 1`,
and satisfies `(flow t 1 0).2 = sin(2πt)`, whose derivative at `t = 0` is `2π ≠ 0`.
-/

namespace OMA.P_mo_413328

open OMA.S_mo_413328

private lemma solve_main :
    (∀ t x y, (flow t x y).1 ^ 2 + (flow t x y).2 ^ 2 = x ^ 2 + y ^ 2) ∧
    (∀ x y, flow 0 x y = (x, y) ∧ flow 1 x y = (x, y)) ∧
    HasDerivAt (fun t => (flow t 1 0).2) (2 * Real.pi) 0 ∧
    2 * Real.pi ≠ 0 := by
  refine ⟨?_, ?_, ?_, mul_ne_zero two_ne_zero Real.pi_ne_zero⟩
  · intro t x y
    dsimp [flow]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  · intro x y
    dsimp [flow]
    simp
  · have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have hsin := hlin.sin
    have hfn : (fun t => (flow t 1 0).2) = fun t => Real.sin (2 * Real.pi * t) := by
      ext t
      simp [flow]
    rw [hfn]
    simpa using hsin

end OMA.P_mo_413328

theorem OMA.solution : type_of% @OMA.S_mo_413328.main :=
  OMA.P_mo_413328.solve_main
