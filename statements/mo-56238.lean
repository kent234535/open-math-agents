import Mathlib

/-!
# Certified Picard approximations for the driven Mathieu equation

Source: https://mathoverflow.net/questions/56238

Use displacement and velocity as the two coordinates of the state. Starting with
the constant initial state, repeatedly integrate the original first-order system.
This requires no homogeneous Mathieu solutions, expansion in the modulation
parameter, or division by a Wronskian. The result holds on every finite forward
interval for continuous forcing, and the damping coefficient may be any real number.

The factorial estimate certifies truncation of the iteration. The independent
residual estimate also checks other approximations: for a trial displacement and
its velocity, the first residual component is zero and the second is precisely
the residual in the driven Mathieu equation.
-/

open Set
open scoped NNReal

namespace OMA.S_mo_56238

/-- First-order form of the driven and damped Mathieu equation. -/
noncomputable def field (a q ω β : ℝ) (f : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, f t - β * z.2 - (a - 2 * q * Real.cos (ω * t)) * (ω ^ 2 / 4) * z.1)

/-- A uniform Lipschitz constant in the state variables, in the maximum norm. -/
noncomputable def rate (a q ω β : ℝ) : ℝ≥0 :=
  ⟨1 + |β| + (|a| + 2 * |q|) * (ω ^ 2 / 4), by positivity⟩

/-- The zeroth iterate is the constant initial state, not a homogeneous solution. -/
noncomputable def approx (F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (l : ℝ) (z₀ : ℝ × ℝ) (n : ℕ) :
    ℝ → (ℝ × ℝ) :=
  (ODE.picard F l z₀)^[n] (fun _ => z₀)

theorem main : ∀ (a q ω β l r : ℝ) (f : ℝ → ℝ) (z₀ : ℝ × ℝ),
    l < r → Continuous f →
    let F := field a q ω β f
    let K := rate a q ω β
    ∃ z : ℝ → (ℝ × ℝ), z l = z₀ ∧
      (∀ t ∈ Icc l r, HasDerivAt z (F t (z t)) t) ∧
      (∀ M : ℝ, (∀ t ∈ Ico l r, ‖F t z₀‖ ≤ M) →
        ∀ (n : ℕ) (t : ℝ), t ∈ Icc l r →
          dist (approx F l z₀ n t) (z t) ≤
            ((K : ℝ) * (t - l)) ^ n / (n.factorial : ℝ) * gronwallBound 0 K M (r - l)) ∧
      (∀ (u u' : ℝ → (ℝ × ℝ)) (δ ε : ℝ), ContinuousOn u (Icc l r) →
        (∀ t ∈ Ico l r, HasDerivAt u (u' t) t) →
        (∀ t ∈ Ico l r, ‖u' t - F t (u t)‖ ≤ ε) → dist (u l) z₀ ≤ δ →
        ∀ t ∈ Icc l r, dist (u t) (z t) ≤ gronwallBound δ K ε (t - l)) := by
  sorry

end OMA.S_mo_56238
