import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Source: https://mathoverflow.net/questions/344266/equivalent-definition-of-real-interpolation-space

Given two real Banach spaces `(E₀, ‖·‖₀)` and `(E₁, ‖·‖₁)` with a continuous linear
embedding `ι : E₁ →L[ℝ] E₀`, a strictly increasing sequence `θ : ℕ → ℝ` with `θ 0 = 1`,
`θ j → ∞`, and bounded ratios `θ (j + 1) ≤ R * θ j`, and `α ∈ (0, 1)`, Lars Hörmander
(1985, *On the Nash-Moser implicit function theorem*) defines `E'_α` as the space of
elements `u ∈ E₀` admitting a decomposition `u = ∑' j, (θ (j + 1) - θ j) • ι (u_j)` in `E₀`
with `‖ι (u_j)‖ ≤ M * θ_j^(-α - 1)` and `‖u_j‖ ≤ M * θ_j^(-α)` for all `j`, equipped with
the infimum norm `‖u‖'_α`.

We prove that `E'_α` coincides with the real interpolation space `(E₀, E₁)_{α, ∞}` defined
via Peetre's K-functional `K(t, u) = inf_{u = a + ι b} (‖a‖₀ + t ‖b‖₁)` and norm
`‖u‖_{(E₀, E₁)_{α, ∞}} = sup_{t > 0} t^(-α) K(t, u)`, and that the two norms are equivalent
(with constants depending only on `α`, `R`, and `‖ι‖`).
-/

namespace OMA.S_mo_344266

/-- Peetre's `K`-functional `K(t, u) = inf { ‖a‖ + t ‖b‖ | u = a + ι b }` in `ENNReal`. -/
noncomputable def peetreK {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (ι : E₁ →L[ℝ] E₀) (t : ℝ) (u : E₀) : ENNReal :=
  ⨅ (b : E₁), ENNReal.ofReal (‖u - ι b‖ + t * ‖b‖)

/-- The real interpolation norm `‖u‖_{(E₀, E₁)_{α, ∞}} = sup_{t > 0} t^(-α) K(t, u)` in `ENNReal`. -/
noncomputable def interpNorm {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (ι : E₁ →L[ℝ] E₀) (α : ℝ) (u : E₀) : ENNReal :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (t ^ (-α)) * peetreK ι t u

/-- A Hörmander decomposition of `u ∈ E₀` with bound `M ≥ 0` relative to `θ` and `α`. -/
def HasHormanderDecomp {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (ι : E₁ →L[ℝ] E₀) (θ : ℕ → ℝ) (α : ℝ) (u : E₀) (M : ℝ) : Prop :=
  0 ≤ M ∧
    ∃ seq : ℕ → E₁,
      HasSum (fun j : ℕ => (θ (j + 1) - θ j) • ι (seq j)) u ∧
      ∀ j : ℕ,
        ‖ι (seq j)‖ ≤ M * (θ j) ^ (-α - 1) ∧
        ‖seq j‖ ≤ M * (θ j) ^ (-α)

/-- Hörmander's norm `‖u‖'_α = inf { M ≥ 0 | HasHormanderDecomp ι θ α u M }` in `ENNReal`. -/
noncomputable def hormanderNorm {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (ι : E₁ →L[ℝ] E₀) (θ : ℕ → ℝ) (α : ℝ) (u : E₀) : ENNReal :=
  ⨅ (M : ℝ) (_ : HasHormanderDecomp ι θ α u M), ENNReal.ofReal M

/-- Equivalence of Hörmander's space `E'_α` and the real interpolation space `(E₀, E₁)_{α, ∞}`:
there exist positive constants `C₁, C₂` such that `interpNorm` and `hormanderNorm` are
mutually bounded for every `u ∈ E₀` (in particular, `interpNorm < ⊤ ↔ hormanderNorm < ⊤`). -/
theorem main :
    ∀ {E₀ E₁ : Type*}
      [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
      (ι : E₁ →L[ℝ] E₀) (θ : ℕ → ℝ) (R α : ℝ),
      θ 0 = 1 →
      StrictMono θ →
      Filter.Tendsto θ Filter.atTop Filter.atTop →
      (∀ j : ℕ, θ (j + 1) ≤ R * θ j) →
      0 < α → α < 1 →
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ u : E₀,
          interpNorm ι α u ≤ ENNReal.ofReal C₁ * hormanderNorm ι θ α u ∧
          hormanderNorm ι θ α u ≤ ENNReal.ofReal C₂ * interpNorm ι α u := by
  sorry

end OMA.S_mo_344266
