import Mathlib

/-!
# Khintchine theorem - necessity of monotonicity in divergence condition

Source: https://mathoverflow.net/questions/134498
Credit: @kent234535

Formalization of the Duffin-Schaeffer counterexample showing the necessity of the
monotonicity hypothesis in Khintchine's divergence theorem: there exists a
nonnegative function `φ : ℕ → ℝ` such that `ψ(q) = q * φ(q)` is not monotonically
decreasing on `q ≥ 1`, `∑_{q=1}^∞ q * φ(q)` diverges, and the set of real numbers `θ`
admitting infinitely many rational approximations `|θ - p / q| < φ(q)` (with `q > 0`)
has Lebesgue measure zero.
-/

namespace OMA.S_mo_134498

open MeasureTheory

/-- The set of real numbers `θ` that admit infinitely many pairs `(p, q) ∈ ℤ × ℕ` with `q > 0`
satisfying `|θ - p / q| < φ q`. -/
def approxSet (φ : ℕ → ℝ) : Set ℝ :=
  {θ : ℝ | Set.Infinite {pq : ℤ × ℕ | 0 < pq.2 ∧ |θ - (pq.1 : ℝ) / (pq.2 : ℝ)| < φ pq.2}}

/-- Necessity of monotonicity in Khintchine's divergence theorem: there exists `φ : ℕ → ℝ`
with `φ ≥ 0` such that `q ↦ q * φ q` is not antitone on `{q | 1 ≤ q}`,
`∑ q, q * φ q` diverges, yet `approxSet φ` has Lebesgue measure zero. -/
theorem main :
    ∃ φ : ℕ → ℝ,
      (∀ q : ℕ, 0 ≤ φ q) ∧
      ¬ AntitoneOn (fun q : ℕ => (q : ℝ) * φ q) (Set.Ici 1) ∧
      ¬ Summable (fun q : ℕ => (q : ℝ) * φ q) ∧
      volume (approxSet φ) = 0 := by
  sorry

end OMA.S_mo_134498
