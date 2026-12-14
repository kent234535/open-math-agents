import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Statement of `mo-220910`: Simpler Proofs of Certain Ramsey Numbers

Reference: https://mathoverflow.net/questions/220910

We formalize the classical two-color graph Ramsey property `HasRamseyProperty p q n`
(every simple graph on `Fin n` contains either a `p`-clique or a `q`-independent set)
and the exact Ramsey number predicate `IsRamseyNumber p q r` (meaning `r` is the least
natural number with `HasRamseyProperty p q r`).

Our main theorem establishes:
1. Symmetry of Ramsey numbers: `R(p, q) = R(q, p)`.
2. The classical Erdős–Szekeres upper bound `R(p + 1, q + 1) ≤ R(p, q + 1) + R(p + 1, q)`
   and its strict parity refinement `R(p + 1, q + 1) ≤ R(p, q + 1) + R(p + 1, q) - 1`
   when both summands are positive even integers.
3. The five classical exact non-trivial Ramsey numbers discussed in `mo-220910`:
   `R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14`, `R(4, 4) = 18`, and `R(3, 6) = 18`
   (the last strictly improving upon both the trivial recurrence `6 + 14 = 20` and
   its parity refinement `19`).
-/

namespace OMA.S_mo_220910

/-- `HasRamseyProperty p q n` holds if every simple graph on `Fin n` contains either
a clique of size `p` or an independent set of size `q`. -/
def HasRamseyProperty (p q n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique p s) ∨ (∃ t, G.IsNIndepSet q t)

/-- `IsRamseyNumber p q r` asserts that `r` is the classical Ramsey number `R(p, q)`,
i.e., the least `n : ℕ` satisfying `HasRamseyProperty p q n`. -/
def IsRamseyNumber (p q r : ℕ) : Prop :=
  IsLeast {n : ℕ | HasRamseyProperty p q n} r

/-- Symmetry, the classical recurrence and parity upper bounds, and the exact values
`R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14`, `R(4, 4) = 18`, and `R(3, 6) = 18`. -/
theorem main :
    (∀ p q r : ℕ, IsRamseyNumber p q r → IsRamseyNumber q p r) ∧
    (∀ p q r₁ r₂ : ℕ, 1 ≤ p → 1 ≤ q →
      HasRamseyProperty p (q + 1) r₁ →
      HasRamseyProperty (p + 1) q r₂ →
      HasRamseyProperty (p + 1) (q + 1) (r₁ + r₂)) ∧
    (∀ p q r₁ r₂ : ℕ, 1 ≤ p → 1 ≤ q → Even r₁ → Even r₂ → 0 < r₁ → 0 < r₂ →
      HasRamseyProperty p (q + 1) r₁ →
      HasRamseyProperty (p + 1) q r₂ →
      HasRamseyProperty (p + 1) (q + 1) (r₁ + r₂ - 1)) ∧
    IsRamseyNumber 3 3 6 ∧
    IsRamseyNumber 3 4 9 ∧
    IsRamseyNumber 3 5 14 ∧
    IsRamseyNumber 4 4 18 ∧
    IsRamseyNumber 3 6 18 := by
  sorry

end OMA.S_mo_220910
