import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# MathOverflow 321543: Model for "κ limit cardinal iff 2^κ limit cardinal"

Problem statement: Is there a model of ZFC in which an infinite cardinal `κ` is a limit cardinal
if and only if `2 ^ κ` is a limit cardinal?

Using only native Mathlib cardinals (`Cardinal.{0}`), ordinals (`Ordinal.ToType`), and cofinality
(`Order.cof`), we formalize the exact property `ContinuumPreservesLimit` and establish four ZFC
structural theorems on its consequences:
1. Iterated successor gap & tail-GCH obstruction: under `ContinuumPreservesLimit`, every limit
   cardinal `κ` satisfies `iterSucc n κ < 2 ^ κ` for all `n : Nat` (in particular GCH fails at
   every limit cardinal), and any tail GCH hypothesis refutes `ContinuumPreservesLimit`.
2. Non-constancy below every singular limit cardinal (Bukovský-type cardinal sum-to-product
   obstruction): under `ContinuumPreservesLimit`, the continuum function `μ ↦ 2 ^ μ` cannot be
   eventually constant below any singular limit cardinal `lam`.
3. König cofinality lower bound & weakly-inaccessible / high-cofinality dichotomy: for every
   infinite `κ`, `κ < Order.cof ((2 : Cardinal.{0}) ^ κ).ord.ToType`; hence under `ContinuumPreservesLimit`, for
   every limit cardinal `κ`, `2 ^ κ` is either weakly inaccessible (regular limit) or a singular
   limit cardinal of cofinality strictly greater than `κ`.
4. Existence of unboundedly many singular strong limit cardinals of countable cofinality, the
   exact power identity `2 ^ lam = lam ^ Order.cof lam.ord.ToType` for singular strong limits,
   and cofinal failure of the Singular Cardinal Hypothesis (SCH) under `ContinuumPreservesLimit`.
-/

namespace OMA.S_mo_321543

/-- An infinite cardinal `κ` is a limit cardinal if `Order.succ μ < κ` for every `μ < κ`. -/
def IsLimitCardinal (κ : Cardinal.{0}) : Prop :=
  Cardinal.aleph0 ≤ κ ∧ ∀ μ : Cardinal.{0}, μ < κ → Order.succ μ < κ

/-- The continuum property of `mo-321543`: for every infinite cardinal `κ`, `κ` is a limit
cardinal if and only if `2 ^ κ` is a limit cardinal. -/
def ContinuumPreservesLimit : Prop :=
  ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → (IsLimitCardinal κ ↔ IsLimitCardinal (2 ^ κ))

/-- The `n`-th iterated cardinal successor `κ⁺ⁿ` of `κ`. -/
noncomputable def iterSucc : Nat → Cardinal.{0} → Cardinal.{0}
  | 0, κ => κ
  | n + 1, κ => Order.succ (iterSucc n κ)

/-- Main structural theorem for `mo-321543`. -/
theorem main :
    -- Part 1: Iterated successor gap at every limit cardinal and tail-GCH obstruction
    (ContinuumPreservesLimit →
      ∀ κ : Cardinal.{0}, IsLimitCardinal κ → ∀ n : Nat, iterSucc n κ < 2 ^ κ) ∧
    ((∃ κ₀ : Cardinal.{0}, Cardinal.aleph0 ≤ κ₀ ∧
        ∀ μ : Cardinal.{0}, κ₀ ≤ μ → 2 ^ μ = Order.succ μ) →
      ¬ ContinuumPreservesLimit) ∧
    -- Part 2: Non-constancy of `μ ↦ 2 ^ μ` below every singular limit cardinal
    (ContinuumPreservesLimit →
      ∀ lam : Cardinal.{0}, IsLimitCardinal lam → Order.cof lam.ord.ToType < lam →
        ∀ α : Cardinal.{0}, α < lam →
          ∃ μ : Cardinal.{0}, α ≤ μ ∧ μ < lam ∧ (2 : Cardinal.{0}) ^ α < (2 : Cardinal.{0}) ^ μ) ∧
    -- Part 3: König cofinality lower bound and dichotomy for `2 ^ κ`
    (∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → κ < Order.cof ((2 : Cardinal.{0}) ^ κ).ord.ToType) ∧
    (ContinuumPreservesLimit →
      ∀ κ : Cardinal.{0}, IsLimitCardinal κ →
        IsLimitCardinal (2 ^ κ) ∧
        (Order.cof ((2 : Cardinal.{0}) ^ κ).ord.ToType = 2 ^ κ ∨
          (κ < Order.cof ((2 : Cardinal.{0}) ^ κ).ord.ToType ∧ Order.cof ((2 : Cardinal.{0}) ^ κ).ord.ToType < 2 ^ κ))) ∧
    -- Part 4: Unbounded singular strong limits, `2 ^ lam = lam ^ cof(lam)`, and cofinal SCH failure
    (∀ κ₀ : Cardinal.{0}, Cardinal.aleph0 ≤ κ₀ →
      ∃ lam : Cardinal.{0}, κ₀ < lam ∧ IsLimitCardinal lam ∧
        (∀ μ : Cardinal.{0}, μ < lam → 2 ^ μ < lam) ∧
        Order.cof lam.ord.ToType = Cardinal.aleph0 ∧ Order.cof lam.ord.ToType < lam) ∧
    (∀ lam : Cardinal.{0}, Cardinal.aleph0 ≤ lam →
      (∀ μ : Cardinal.{0}, μ < lam → 2 ^ μ < lam) →
      Order.cof lam.ord.ToType < lam →
      2 ^ lam = lam ^ Order.cof lam.ord.ToType) ∧
    (ContinuumPreservesLimit →
      ∀ κ₀ : Cardinal.{0}, Cardinal.aleph0 ≤ κ₀ →
        ∃ lam : Cardinal.{0}, κ₀ < lam ∧ IsLimitCardinal lam ∧
          (∀ μ : Cardinal.{0}, μ < lam → 2 ^ μ < lam) ∧
          Order.cof lam.ord.ToType < lam ∧
          Order.succ lam < lam ^ Order.cof lam.ord.ToType) := by
  sorry

end OMA.S_mo_321543
