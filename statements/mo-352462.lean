import Mathlib.Topology.Algebra.MulAction

namespace OMA.S_mo_352462

/-- Fixed-point set `X^K` of a subset `K ⊆ G` acting on `X`. -/
def fixedBySet {G X : Type*} [SMul G X] (K : Set G) : Set X :=
  {x : X | ∀ k ∈ K, k • x = x}

/-- Subconjugacy preorder on subgroups of `G`: `H ≤_conj H'` iff `g H g⁻¹ ≤ H'`
for some `g : G`. -/
def subconj {G : Type*} [Group G] (H H' : Subgroup G) : Prop :=
  ∃ g : G, ∀ h ∈ H, g * h * g⁻¹ ∈ H'

/-- Upper orbit-type stratum `X^K_{≥ (H)}`: points of `X^K` whose stabilizer
contains a conjugate of `H`. -/
def upperStratum {G X : Type*} [Group G] [MulAction G X]
    (K : Set G) (H : Subgroup G) : Set X :=
  {x ∈ fixedBySet K | ∃ g : G, ∀ h ∈ H, (g * h * g⁻¹) • x = x}

/-- Exact orbit-type stratum `X^K_{(H)}`: points of `X^K` whose stabilizer
is conjugate to `H`. -/
def exactStratum {G X : Type*} [Group G] [MulAction G X]
    (K : Set G) (H : Subgroup G) : Set X :=
  {x ∈ fixedBySet K | ∃ g : G, ∀ a : G, a • x = x ↔ ∃ h ∈ H, a = g * h * g⁻¹}

/--
Compact `G`-ENR orbit-type stratification and Euler characteristic additivity
(`mo-352462`, tom Dieck *Transformation Groups* Prop. IV.1.12):

1. **Closedness of stabilizers and closure invariance of `X^K`**:
   For a continuous action of a topological group `G` on a `T2Space X`, every
   stabilizer `{g | g • x = x}` is closed in `G` (so `exactStratum K H` is
   empty unless `H` is closed), and for any `K : Set G`, `fixedBySet K` is
   closed in `X` and equals `fixedBySet (closure K)`.
2. **Normalizer `NK` invariance**:
   For `n ∈ G` normalizing `K` (`∀ k ∈ K, n * k * n⁻¹ ∈ K`), `n • ·` preserves
   `fixedBySet K`, `upperStratum K H`, and `exactStratum K H`.
3. **Explicit closed pair `(X_i, Y_i)` with `X_i \ Y_i = X^K_{(H)} / NK`**:
   When `G` is compact and `O : Finset (Subgroup G)` lists the realized
   stabilizer classes on `fixedBySet K` (with conjugacy antisymmetry on
   closed subgroups, as holds for compact Lie groups), for any `H : Subgroup G`:
   - `upperStratum K H` is closed in `X`,
   - `strictUpper := ⋃ H' ∈ O, ⋃ (_ : subconj H H' ∧ ¬ subconj H' H), upperStratum K H'`
     is closed in `X`,
   - `upperStratum K H \ strictUpper = exactStratum K H`, and under any
     `NK`-invariant closed quotient map `π : X → Q` whose fibers are `NK`-orbits,
     the closed pair `(π '' upperStratum K H, π '' strictUpper)` satisfies
     `(π '' upperStratum K H) \ (π '' strictUpper) = π '' exactStratum K H`.
4. **Telescoping additivity of `χ_c`**:
   For any `ℤ`-valued invariant `χ_c : Set Q → ℤ` satisfying `χ_c ∅ = 0` and
   `χ_c A = χ_c (A \ B) + χ_c B` for `B ⊆ A` closed, any finite ascending
   filtration `∅ = F 0 ⊆ F 1 ⊆ ... ⊆ F m = Z` of closed subsets satisfies
   `χ_c Z = ∑ i : Fin m, χ_c (F i.succ \ F i.castSucc)`.
-/
theorem main :
    (∀ {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
        (K : Set G) (H : Subgroup G),
        (∀ x : X, IsClosed {g : G | g • x = x}) ∧
        (¬ IsClosed (H : Set G) → (exactStratum (X := X) K H) = ∅) ∧
        IsClosed (fixedBySet K : Set X) ∧
        fixedBySet (closure K) = (fixedBySet K : Set X)) ∧
    (∀ {G X : Type*} [Group G] [MulAction G X]
        (K : Set G) (H : Subgroup G) (n : G),
        (∀ k, k ∈ K ↔ n⁻¹ * k * n ∈ K) →
        (∀ x : X, x ∈ fixedBySet K → n • x ∈ fixedBySet K) ∧
        (∀ x : X, x ∈ upperStratum K H → n • x ∈ upperStratum K H) ∧
        (∀ x : X, x ∈ exactStratum K H → n • x ∈ exactStratum K H)) ∧
    (∀ {G X Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X]
        [ContinuousSMul G X] [TopologicalSpace Q]
        (K : Set G) (O : Finset (Subgroup G))
        (hO : ∀ x ∈ (fixedBySet K : Set X), ∃ H' ∈ O, x ∈ exactStratum K H')
        (hanti : ∀ H₁ H₂ : Subgroup G, IsClosed (H₁ : Set G) → IsClosed (H₂ : Set G) →
          subconj H₁ H₂ → subconj H₂ H₁ → ∃ g : G, ∀ a : G, a ∈ H₁ ↔ g * a * g⁻¹ ∈ H₂)
        (π : X → Q) (hπ_closed : IsClosedMap π)
        (hπ_eq : ∀ x y : X, π x = π y ↔ ∃ n : G, (∀ k, k ∈ K ↔ n⁻¹ * k * n ∈ K) ∧ n • x = y)
        (H : Subgroup G),
        IsClosed (H : Set G) →
        let Y : Set X := ⋃ H' ∈ O, ⋃ (_ : subconj H H' ∧ ¬ subconj H' H), upperStratum K H'
        IsClosed (upperStratum (X := X) K H) ∧
        IsClosed Y ∧
        upperStratum K H \ Y = exactStratum K H ∧
        IsClosed (π '' upperStratum K H) ∧
        IsClosed (π '' Y) ∧
        (π '' upperStratum K H) \ (π '' Y) = π '' exactStratum K H) ∧
    (∀ {Q : Type*} [TopologicalSpace Q]
        (χc : Set Q → ℤ)
        (h0 : χc ∅ = 0)
        (hadd : ∀ A B : Set Q, IsClosed A → IsClosed B → B ⊆ A → χc A = χc (A \ B) + χc B)
        (m : ℕ) (F : Fin (m + 1) → Set Q),
        (∀ i, IsClosed (F i)) →
        F 0 = ∅ →
        Monotone F →
        χc (F (Fin.last m)) = ∑ i : Fin m, χc (F i.succ \ F i.castSucc)) := by
  sorry

end OMA.S_mo_352462
