import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Non-Standard Models of Arithmetic and Number-Theoretic Transfer Equivalences (mo-418731)

We formalize the ultrapower non-standard model of arithmetic
`NonstdNat U := Filter.Germ (U : Filter ℕ) ℕ` for any nonprincipal ultrafilter
`U : Ultrafilter ℕ` with `(U : Filter ℕ) ≤ Filter.atTop`, together with:
1. Existence of such a nonprincipal ultrafilter `U` and non-standardness of
   `NonstdNat U` (strictly order-preserving injective semiring embedding
   `Filter.Germ.const : ℕ → NonstdNat U`, total order on `NonstdNat U`, and
   a non-standard infinite element `ω > const n` for all `n : ℕ`).
2. Intrinsic algebraic primality in the semiring `NonstdNat U`:
   `IsModelPrime U x` (`1 < x` and `a * b = x → a = 1 ∨ b = 1`) coincides
   with the Łoś-lifted predicate `Filter.Germ.LiftPred Nat.Prime x`.
3. General transfer / overspill equivalence (explaining the conservativity of
   non-standard reformulations): for any arithmetic predicate `P : ℕ → Prop`,
   `P` holds for infinitely many `n : ℕ` if and only if `P` holds at some
   non-standard element `x ∈ NonstdNat U`.
4. Exact non-standard reformulations of the Twin Prime Conjecture and the
   infinitude of Mersenne primes as stated in `mo-418731`, plus the existence
   of a non-standard prime in every nonprincipal ultrapower `NonstdNat U`.
-/

namespace OMA.S_mo_418731

/-- The ultrapower model of arithmetic `ℕ^ℕ / U` for an ultrafilter `U` on `ℕ`. -/
abbrev NonstdNat (U : Ultrafilter ℕ) : Type :=
  Filter.Germ (U : Filter ℕ) ℕ

/-- An element of `NonstdNat U` is non-standard if it strictly exceeds every
standard natural number `Filter.Germ.const n`. -/
def IsNonstandard (U : Ultrafilter ℕ) (x : NonstdNat U) : Prop :=
  ∀ n : ℕ, Filter.Germ.const n < x

/-- Intrinsic algebraic primality in the ordered commutative semiring `NonstdNat U`. -/
def IsModelPrime (U : Ultrafilter ℕ) (x : NonstdNat U) : Prop :=
  (1 : NonstdNat U) < x ∧ ∀ a b : NonstdNat U, a * b = x → a = 1 ∨ b = 1

/-- The Mersenne map `x ↦ 2^x - 1` on the ultrapower `NonstdNat U`. -/
def pow2SubOne (U : Ultrafilter ℕ) (x : NonstdNat U) : NonstdNat U :=
  Filter.Germ.map (fun n : ℕ => 2 ^ n - 1) x

/-- Main theorem resolving `mo-418731`:
1. Existence of a nonprincipal ultrafilter `U : Ultrafilter ℕ` with
   `(U : Filter ℕ) ≤ Filter.atTop`.
2. For every such `U`, `NonstdNat U` is a totally ordered non-standard extension
   of `ℕ` with an infinite element `ω`.
3. Intrinsic algebraic primality `IsModelPrime U x` in `NonstdNat U` is
   equivalent to Łoś-lifted primality `Filter.Germ.LiftPred Nat.Prime x`.
4. General transfer / overspill equivalence for arbitrary `P : ℕ → Prop`:
   infinitely many standard witnesses iff a non-standard witness exists.
5. Exact non-standard reformulations of the Twin Prime Conjecture and the
   infinitude of Mersenne primes, plus existence of a non-standard prime. -/
theorem main :
    (∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop →
      (∀ m n : ℕ, Filter.Germ.const (l := (U : Filter ℕ)) m < Filter.Germ.const n ↔ m < n) ∧
      (∀ x y : NonstdNat U, x ≤ y ∨ y ≤ x) ∧
      (∃ ω : NonstdNat U, IsNonstandard U ω)) ∧
    (∀ U : Ultrafilter ℕ, ∀ x : NonstdNat U,
      IsModelPrime U x ↔ Filter.Germ.LiftPred Nat.Prime x) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop → ∀ P : ℕ → Prop,
      ((∀ N : ℕ, ∃ n ≥ N, P n) ↔
        ∃ x : NonstdNat U, IsNonstandard U x ∧ Filter.Germ.LiftPred P x)) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop →
      ((∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ Nat.Prime (p + 2)) ↔
        ∃ x : NonstdNat U, IsNonstandard U x ∧ IsModelPrime U x ∧ IsModelPrime U (x + 2))) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop →
      ((∀ N : ℕ, ∃ p ≥ N, Nat.Prime (2 ^ p - 1)) ↔
        ∃ x : NonstdNat U, IsNonstandard U x ∧ IsModelPrime U (pow2SubOne U x))) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop →
      ∃ x : NonstdNat U, IsNonstandard U x ∧ IsModelPrime U x) := by
  sorry

end OMA.S_mo_418731
