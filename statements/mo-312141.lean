import Mathlib

/-!
# Bessel decay for a screened Poisson equation on the upper half-plane

Source: https://mathoverflow.net/questions/312141
Asked on MathOverflow (2018), no answers.

Setup of the source. Given `k > 0` and a smooth positive function `g` on the upper half-plane
`H² = {z ∈ ℂ | Im(z) > 0}` satisfying `g(z) = O(exp(-k |z|) / sqrt |z|)` as `|z| → ∞`, consider
a solution `u` to `(Δ - k²) u = -g` on `H²` with smooth integrable Dirichlet boundary condition on
`ℝ = ∂H²` (and decaying at infinity, e.g., the Green-function integral `I(z) = ∫_{H²} G(w, z) g(w) dw`
for homogeneous Dirichlet boundary data). The question asks whether `u` must also satisfy
`u(z) = O(exp(-k |z|) / sqrt |z|)` as `|z| → ∞`.

Translation notes.
* The upper half-plane is `{z : ℂ | 0 < z.im}`, with Euclidean radius `‖z‖ = Real.sqrt (z.re^2 + z.im^2)`.
* Smoothness on the closed upper half-plane is modeled by `ContDiff ℝ (⊤ : ℕ∞)` on `ℂ`, which also
  ensures the boundary trace `x ↦ u (x : ℂ)` is smooth (`ContDiff ℝ ⊤`).
* We include the physical decay condition `Tendsto u (Filter.comap norm Filter.atTop) (nhds 0)` to
  rule out non-decaying homogeneous solutions such as `exp (k * z.im)`.
-/

namespace OMA.S_mo_312141

/-- The Euclidean Laplacian `∂²u/∂x² + ∂²u/∂y²` of `u : ℂ → ℝ` at `z`. -/
noncomputable def laplacian (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ => deriv (fun x' : ℝ => u ((x' : ℂ) + (z.im : ℂ) * Complex.I)) x) z.re +
    deriv (fun y : ℝ => deriv (fun y' : ℝ => u ((z.re : ℂ) + (y' : ℂ) * Complex.I)) y) z.im

/-- Asymptotic decay `f(z) = O(exp(-k * ‖z‖) / sqrt ‖z‖)` on the upper half-plane as `‖z‖ → ∞`. -/
def HasBesselDecay (k : ℝ) (f : ℂ → ℝ) : Prop :=
  ∃ C R : ℝ, 0 < R ∧
    ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ →
      |f z| ≤ C * (Real.exp (-k * ‖z‖) / Real.sqrt ‖z‖)

theorem main :
    ∀ k : ℝ, 0 < k →
    ∀ u g : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u →
      ContDiff ℝ (⊤ : ℕ∞) g →
      MeasureTheory.Integrable (fun x : ℝ => u (x : ℂ)) →
      Filter.Tendsto u (Filter.comap norm Filter.atTop) (nhds 0) →
      (∀ z : ℂ, 0 < z.im → 0 < g z) →
      (∀ z : ℂ, 0 < z.im → laplacian u z - k ^ 2 * u z = -g z) →
      HasBesselDecay k g →
      HasBesselDecay k u := by
  sorry

end OMA.S_mo_312141
