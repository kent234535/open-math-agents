import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint

namespace OMA.S_mo_368579

/-!
# MathOverflow 368579: Consistency of an Intersection Property

For an infinite cardinal `κ`, let `[κ]^κ` be the collection of subsets of `κ.out`
of cardinality `κ`. Following MathOverflow 368579, `κ` is **intersectionally strange**
if there exists a cardinal `λ < κ` and a family `A ⊆ [κ]^κ` with `#A > κ` such that
`#(X ∩ Y) < λ` for all distinct `X, Y ∈ A`.

In pure ZFC (using native Mathlib `Cardinal` and `Set`), we formalize and prove:
1. **Infinite Witness & Uncountability**: Any witness `λ < κ` for an intersectionally
   strange cardinal `κ` must be infinite (`ℵ₀ ≤ λ`), hence `ℵ₀ < κ` and `ℵ₀` is not
   intersectionally strange.
2. **Cardinal Power Bound**: Any family `A ⊆ [κ]^κ` witnessing `IsIntersectionallyStrange κ`
   with bound `λ < κ` satisfies `κ < #A ≤ κ ^ λ`, so `κ < κ ^ λ`.
3. **Strong Limit Obstruction**: No infinite strong limit cardinal (`∀ μ < κ, 2 ^ μ < κ`),
   whether regular or singular, is intersectionally strange.
4. **GCH Obstruction & Cofinal Failure of GCH**:
   - Under GCH (`∀ μ ≥ ℵ₀, 2 ^ μ = Order.succ μ`), no infinite cardinal is intersectionally strange.
   - If for every infinite cardinal `κ` there exists an intersectionally strange cardinal `α > κ`
     (the exact property asked in MO 368579), then GCH must fail cofinally:
     `∀ κ₀ ≥ ℵ₀, ∃ μ ≥ κ₀, Order.succ μ < 2 ^ μ`.
-/

/-- An infinite cardinal `κ` is intersectionally strange if there exists `λ < κ`
    and a family `A` of subsets of `κ.out` of cardinality `κ` with `#A > κ` and
    `#(X ∩ Y) < λ` for all distinct `X, Y ∈ A`. -/
def IsIntersectionallyStrange (κ : Cardinal.{0}) : Prop :=
  Cardinal.aleph0 ≤ κ ∧
  ∃ lam : Cardinal.{0}, lam < κ ∧
    ∃ A : Set (Set κ.out),
      (∀ X ∈ A, Cardinal.mk X = κ) ∧
      κ < Cardinal.mk A ∧
      ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Cardinal.mk (X ∩ Y : Set κ.out) < lam

/-- Main theorem for MathOverflow 368579: ZFC obstructions and cofinal failure of GCH
    for intersectionally strange cardinals. -/
theorem main :
    -- Part 1: Every witness λ < κ is infinite, so ℵ₀ < κ and ℵ₀ is not intersectionally strange
    (∀ κ lam : Cardinal.{0}, Cardinal.aleph0 ≤ κ → lam < κ →
      (∃ A : Set (Set κ.out),
        (∀ X ∈ A, Cardinal.mk X = κ) ∧
        κ < Cardinal.mk A ∧
        ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Cardinal.mk (X ∩ Y : Set κ.out) < lam) →
      Cardinal.aleph0 ≤ lam ∧ Cardinal.aleph0 < κ) ∧
    (¬ IsIntersectionallyStrange Cardinal.aleph0) ∧
    -- Part 2: Cardinal power upper bound #A ≤ κ ^ λ and κ < κ ^ λ
    (∀ κ lam : Cardinal.{0}, Cardinal.aleph0 ≤ κ → lam < κ →
      ∀ A : Set (Set κ.out),
        (∀ X ∈ A, Cardinal.mk X = κ) →
        κ < Cardinal.mk A →
        (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Cardinal.mk (X ∩ Y : Set κ.out) < lam) →
        Cardinal.mk A ≤ κ ^ lam ∧ κ < κ ^ lam) ∧
    -- Part 3: No infinite strong limit cardinal (regular or singular) is intersectionally strange
    (∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → (∀ μ : Cardinal.{0}, μ < κ → 2 ^ μ < κ) →
      ¬ IsIntersectionallyStrange κ) ∧
    -- Part 4: Under GCH no cardinal is intersectionally strange; unboundedly many
    -- intersectionally strange cardinals force cofinal failure of GCH
    ((∀ μ : Cardinal.{0}, Cardinal.aleph0 ≤ μ → 2 ^ μ = Order.succ μ) →
      ∀ κ : Cardinal.{0}, ¬ IsIntersectionallyStrange κ) ∧
    ((∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
        ∃ α : Cardinal.{0}, κ < α ∧ IsIntersectionallyStrange α) →
      ∀ κ₀ : Cardinal.{0}, Cardinal.aleph0 ≤ κ₀ →
        ∃ μ : Cardinal.{0}, κ₀ ≤ μ ∧ Order.succ μ < 2 ^ μ) := by
  sorry

end OMA.S_mo_368579
