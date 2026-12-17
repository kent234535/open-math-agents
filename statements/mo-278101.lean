import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
A counterexample for embedded cobordisms as defined in the question
(no compactness or properness hypothesis). Use two copies of the
countable discrete smooth zero-manifold in the real line. The open
interval test below says exactly that the parametrization is injective
and every point is isolated. Smoothness of the homotopy on the product
with the discrete manifold is smoothness separately on each copy of R.
In the real line a boundary chart for an embedded one-manifold cuts out
a half-interval on one side or the other. We rule out even an arbitrary
subset with this local property at the prescribed boundary points.
-/
namespace OMA.S_mo_278101

def embedded (a : ℕ → ℝ) : Prop :=
  ∀ n, ∃ l r : ℝ, l < a n ∧ a n < r ∧ ∀ m, l < a m → a m < r → m = n

def endpoint (C : Set ℝ) (x : ℝ) : Prop :=
  ∃ l r : ℝ, l < x ∧ x < r ∧
    ((∀ y : ℝ, l < y → y < r → (y ∈ C ↔ x ≤ y)) ∨
     (∀ y : ℝ, l < y → y < r → (y ∈ C ↔ y ≤ x)))

theorem main :
    ∃ (a b : ℕ → ℝ) (F : ℕ → ℝ → ℝ),
    embedded a ∧ embedded b ∧ (∀ m n, a m ≠ b n) ∧
    (∀ n, ContDiff ℝ 1 (F n) ∧ F n 0 = a n ∧ F n 1 = b n) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → embedded (fun n => F n t)) ∧
    ¬ ∃ C : Set ℝ, ∀ x ∈ Set.range a ∪ Set.range b, endpoint C x := by
  sorry

end OMA.S_mo_278101
