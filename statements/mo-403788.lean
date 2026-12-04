import Mathlib

/-!
# Sobolev norm estimate for a difference of compositions

Source: https://mathoverflow.net/questions/403788/sobolev-triebel-lizorkin-norm-estimate-for-f-circ-u-f-circ-v
Credit: @kent234535

The revised estimate (2) fails for the energy-critical wave exponent
(a=3/2) in dimension ten, with (s=1/2) and (p=2). Both inputs
can be smooth and nonzero. The squared Bessel-potential norm uses the
multiplier weight corresponding to Mathlib's (2π) Fourier convention.
-/

namespace OMA.S_mo_403788

open MeasureTheory
open scoped FourierTransform

abbrev Space := EuclideanSpace ℝ (Fin 10)

noncomputable def powerMap (x : ℝ) : ℝ := |x| ^ (1 / 2 : ℝ) * x

noncomputable def energyDensity (u : Space → ℝ) (ξ : Space) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 (fun x ↦ (u x : ℂ)) ξ‖ ^ 2

/-- Membership in the integrable part of the Bessel-potential space used here. -/
def HasBesselNorm (u : Space → ℝ) : Prop :=
  Integrable u ∧ MemLp u 2 ∧ Integrable (energyDensity u)

noncomputable def besselNorm (u : Space → ℝ) : ℝ :=
  Real.sqrt (∫ ξ, energyDensity u ξ)

/-- The same-space estimate (2) fails for every proposed positive constant. -/
theorem main : ∀ C : ℝ, 0 < C → ∃ u v : Space → ℝ,
    ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ v ∧ 0 < u 0 ∧ v 0 < 0 ∧
    HasBesselNorm u ∧ HasBesselNorm v ∧ HasBesselNorm (powerMap ∘ u) ∧
    HasBesselNorm (powerMap ∘ v) ∧ HasBesselNorm (fun x ↦ u x - v x) ∧
    HasBesselNorm (fun x ↦ powerMap (u x) - powerMap (v x)) ∧
    C * (besselNorm u + besselNorm v) ^ (1 / 2 : ℝ) * besselNorm (fun x ↦ u x - v x) <
      besselNorm (fun x ↦ powerMap (u x) - powerMap (v x)) := by
  sorry

end OMA.S_mo_403788
