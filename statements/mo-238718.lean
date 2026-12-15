import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Unbounded Towers and Combinatorial Cardinal Characteristics of the Continuum (MO 238718)

We formalize the combinatorial theory of unbounded towers in `[ℕ]^∞` and the axiom `BT`
(existence of an unbounded tower of height `b`) from Mathlib's `Cardinal` and `Ordinal`
foundations:

1. Standard cardinal characteristic chain `ℵ₁ ≤ t ≤ b ≤ d ≤ c`.
2. Every `≤*`-unbounded family in `[ℕ]^∞` has no pseudointersection, so the no-pseudointersection
   clause is redundant for unbounded `⊂*`-decreasing sequences.
3. Exact cofinality sandwich `b ≤ cf(θ) ≤ d` for any unbounded tower of ordinal height `θ`.
4. Sufficient cardinal conditions `(t = b ∨ b < d) → BT` and `CH → BT`.
5. Universality of height `b`: an unbounded tower of any cardinal height exists iff `BT` holds.
-/

namespace OMA.S_mo_238718

open Cardinal

/-- An infinite subset of `ℕ`, identified with its strictly increasing enumeration `ℕ → ℕ`. -/
abbrev InfNat := { f : ℕ → ℕ // StrictMono f }

/-- Almost inclusion `a ⊆* b` on `[ℕ]^∞`: all sufficiently large elements of `a` lie in the
range of `b`. -/
def almostSubset (a b : InfNat) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, ∃ j : ℕ, b.1 j = a.1 i

/-- Strict almost inclusion `a ⊂* b`: `a ⊆* b` and not `b ⊆* a`. -/
def strictAlmostSubset (a b : InfNat) : Prop :=
  almostSubset a b ∧ ¬ almostSubset b a

/-- Eventual dominance `f ≤* g` on `ℕ → ℕ`. -/
def eventuallyLe (f g : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, f n ≤ g n

/-- `s` is a pseudointersection of `X ⊆ [ℕ]^∞` if `s ⊆* a` for every `a ∈ X`. -/
def IsPseudointersection (s : InfNat) (X : Set InfNat) : Prop :=
  ∀ a ∈ X, almostSubset s a

/-- `X ⊆ [ℕ]^∞` is bounded if there is `g : ℕ → ℕ` dominating every element of `X` under `≤*`. -/
def IsBounded (X : Set InfNat) : Prop :=
  ∃ g : ℕ → ℕ, ∀ a ∈ X, eventuallyLe a.1 g

/-- `X ⊆ [ℕ]^∞` is dominating if every `f : ℕ → ℕ` is `≤*`-dominated by some `a ∈ X`. -/
def IsDominating (X : Set InfNat) : Prop :=
  ∀ f : ℕ → ℕ, ∃ a ∈ X, eventuallyLe f a.1

/-- A `θ`-sequence `s` in `[ℕ]^∞` is strictly `⊂*`-decreasing. -/
def IsDecreasingSeq {θ : Ordinal.{0}} (s : θ.ToType → InfNat) : Prop :=
  ∀ α β : θ.ToType, α < β → strictAlmostSubset (s β) (s α)

/-- A tower of ordinal height `θ` is a strictly `⊂*`-decreasing `θ`-sequence in `[ℕ]^∞`
with no pseudointersection. -/
def IsTower (θ : Ordinal.{0}) (s : θ.ToType → InfNat) : Prop :=
  IsDecreasingSeq s ∧ ¬ ∃ p : InfNat, IsPseudointersection p (Set.range s)

/-- An unbounded tower of ordinal height `θ` is a tower whose range is `≤*`-unbounded. -/
def IsUnboundedTower (θ : Ordinal.{0}) (s : θ.ToType → InfNat) : Prop :=
  IsTower θ s ∧ ¬ IsBounded (Set.range s)

/-- The tower number `t`: least cardinal height of a tower in `[ℕ]^∞`. -/
noncomputable def towerNum : Cardinal.{0} :=
  sInf { κ : Cardinal.{0} | ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s }

/-- The unbounding number `b`: least cardinality of an unbounded family in `[ℕ]^∞`. -/
noncomputable def boundingNum : Cardinal.{0} :=
  sInf { κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ ¬ IsBounded X }

/-- The dominating number `d`: least cardinality of a dominating family in `[ℕ]^∞`. -/
noncomputable def dominatingNum : Cardinal.{0} :=
  sInf { κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ IsDominating X }

/-- Axiom `BT`: there exists an unbounded tower of height `b`. -/
def AxiomBT : Prop :=
  ∃ s : boundingNum.ord.ToType → InfNat, IsUnboundedTower boundingNum.ord s

/-- Foundational characterization of unbounded towers and `AxiomBT` (MO 238718). -/
theorem main :
    (Cardinal.aleph 1 ≤ towerNum ∧
      towerNum ≤ boundingNum ∧
      boundingNum ≤ dominatingNum ∧
      dominatingNum ≤ Cardinal.continuum) ∧
    (∀ X : Set InfNat, ¬ IsBounded X → ¬ ∃ p : InfNat, IsPseudointersection p X) ∧
    (∀ (θ : Ordinal.{0}) (s : θ.ToType → InfNat),
      IsUnboundedTower θ s ↔ IsDecreasingSeq s ∧ ¬ IsBounded (Set.range s)) ∧
    (∀ (θ : Ordinal.{0}) (s : θ.ToType → InfNat),
      IsUnboundedTower θ s → boundingNum ≤ θ.cof ∧ θ.cof ≤ dominatingNum) ∧
    ((towerNum = boundingNum ∨ boundingNum < dominatingNum) → AxiomBT) ∧
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 → AxiomBT) ∧
    ((∃ (κ : Cardinal.{0}) (s : κ.ord.ToType → InfNat), IsUnboundedTower κ.ord s) ↔ AxiomBT) := by
  sorry

end OMA.S_mo_238718
