import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Analysis.Real.Cardinality

namespace OMA.S_mo_439440

/-- A subspace `X ⊆ ℝ` satisfies the disjoint-closed-family property from MO-439440:
there exists an uncountable pairwise disjoint family of closed subsets of `X`
(with the subspace topology), each of cardinality equal to `X`. -/
def HasUncountableDisjointClosed (X : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : ¬ Countable ι) (F : ι → Set X),
    (∀ i, IsClosed (F i)) ∧
    (∀ i, Cardinal.mk (F i) = Cardinal.mk X) ∧
    Pairwise (fun i j => Disjoint (F i) (F j))

/-- `X ⊆ ℝ` is a Q-set: every subset of `X` is an `F_σ` subset of `X`,
that is, a countable union of closed subsets of `X`. -/
def IsQSet (X : Set ℝ) : Prop :=
  ∀ A : Set X, ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ A = ⋃ n, C n

/-- `X ⊆ ℝ` is concentrated on a countable subset `D ⊆ X`: for every open set `U ⊆ ℝ`
containing `D`, the complement `X \ U` is countable. -/
def IsConcentratedOnCountable (X : Set ℝ) : Prop :=
  ∃ D : Set ℝ, D ⊆ X ∧ D.Countable ∧
    ∀ U : Set ℝ, IsOpen U → D ⊆ U → (X \ U).Countable

/-- ZFC analysis of the critical cardinal in MathOverflow 439440:
1. Lower bound via Q-sets: every uncountable Q-set `X ⊆ ℝ` whose cardinality has uncountable
   cofinality admits an uncountable pairwise disjoint family of closed subsets of `X` of
   cardinality `#X`.
2. Sharp ZFC upper bound at singular cardinals of countable cofinality: for every uncountable
   cardinal `κ ≤ 𝔠` with `cof(κ) = ℵ₀` (in particular `κ = ℵ_ω` whenever `ℵ_ω ≤ 𝔠`), there
   exists `X ⊆ ℝ` of cardinality `κ` failing the property—indeed, any two closed subsets of `X`
   of cardinality `κ` must intersect.
3. Concentrated-set obstruction: every uncountable `X ⊆ ℝ` concentrated on a countable subset
   `D ⊆ X` fails the property.
4. Full real line: `ℝ` itself satisfies the property via a Cantor-pairing family of pairwise
   disjoint closed copies of Cantor space of cardinality `𝔠`. -/
theorem main :
    (∀ (X : Set ℝ),
      Cardinal.aleph0 < Cardinal.mk X →
      Cardinal.aleph0 < (Cardinal.mk X).ord.cof →
      IsQSet X →
      HasUncountableDisjointClosed X) ∧
    (∀ (κ : Cardinal.{0}),
      Cardinal.aleph0 < κ →
      κ ≤ Cardinal.continuum →
      κ.ord.cof = Cardinal.aleph0 →
      ∃ X : Set ℝ,
        Cardinal.mk X = κ ∧
        ¬ HasUncountableDisjointClosed X ∧
        (∀ A B : Set X, IsClosed A → IsClosed B →
          Cardinal.mk A = κ → Cardinal.mk B = κ → (A ∩ B).Nonempty)) ∧
    (∀ (X : Set ℝ),
      Cardinal.aleph0 < Cardinal.mk X →
      IsConcentratedOnCountable X →
      ¬ HasUncountableDisjointClosed X) ∧
    HasUncountableDisjointClosed (Set.univ : Set ℝ) := by
  sorry

end OMA.S_mo_439440
