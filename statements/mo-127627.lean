import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Tropicalization of the Grassmannian (`mo-127627`)

For integers `m, n`, consider the dissimilarity-to-`m`-dissimilarity map
`φ^m : ℝ^(n choose 2) → ℝ^(n choose m)` sending a symmetric pairwise vector `d` on `Fin n` to
`X(I) = min_σ (1/2) ∑_{k=0}^{m-1} d(σ^k(i₀), σ^{k+1}(i₀))`, where the minimum runs over all
cyclic orderings of the `m`-element subset `I ⊆ Fin n`.

In the max-tropical Plücker convention matching Pachter–Speyer's subtree-weight formula:
- `IsTropGr2 n d` states that `d` is symmetric and satisfies the four-point condition
  (the tropical Grassmannian `Trop(Gr(2, n))`).
- `IsTropPlucker n m X` states that `X` satisfies all three-term tropical Plücker relations
  (the Dressian `Dr(m, n)`, which coincides with `Trop(Gr(m, n))` for `m ∈ {n - 2, n - 1, n}`).

We formalize the complete answer for boundary cases and the first nontrivial Grassmannian
`(m, n) = (4, 6)`:
1. For every `n ≥ 4` and `m ∈ {n - 1, n}`, `φ^m(Trop(Gr(2, n))) = Trop(Gr(m, n)) ∩ φ^m(ℝ^(n choose 2)) = ℝ^(n choose m)`.
2. For `(m, n) = (4, 6)`, exact equality holds:
   `φ^4(Trop(Gr(2, 6))) = Trop(Gr(4, 6)) ∩ φ^4(ℝ^(6 choose 2))`.
3. For `(m, n) = (4, 6)`, `φ^4(Trop(Gr(2, 6)))` is a strict subset of `Trop(Gr(4, 6))`
   (witnessed by a `3|3`-split ray outside `φ^4(ℝ^(6 choose 2))`), and there exists a non-tree
   symmetric vector `d ∉ Trop(Gr(2, 6))` whose image `φ^4(d)` lies in `Trop(Gr(4, 6))` and
   coincides with `φ^4(d')` for some `d' ∈ Trop(Gr(2, 6))`.
-/

namespace OMA.S_mo_127627

/-- A symmetric pairwise vector `d : Fin n → Fin n → ℝ` lies in `Trop(Gr(2, n))`
(the space of phylogenetic tree metrics up to lineality) if for every four distinct indices
`a, b, c, e`, the maximum of `d a b + d c e`, `d a c + d b e`, `d a e + d b c` is attained
at least twice. -/
def IsTropGr2 (n : ℕ) (d : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, d i j = d j i) ∧
  ∀ a b c e : Fin n,
    a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c) ∧
    d a c + d b e ≤ max (d a b + d c e) (d a e + d b c) ∧
    d a e + d b c ≤ max (d a b + d c e) (d a c + d b e)

/-- A vector `X : Finset (Fin n) → ℝ` satisfies all three-term tropical Plücker relations for
`(m, n)`: for every `(m - 2)`-element subset `S` and four distinct elements `a, b, c, e ∉ S`,
the maximum of the three Plücker sums is attained at least twice. -/
def IsTropPlucker (n m : ℕ) (X : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m - 2 →
  ∀ a b c e : Fin n,
    a ∉ S → b ∉ S → c ∉ S → e ∉ S →
    a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    X (insert a (insert b S)) + X (insert c (insert e S)) ≤
      max (X (insert a (insert c S)) + X (insert b (insert e S)))
          (X (insert a (insert e S)) + X (insert b (insert c S))) ∧
    X (insert a (insert c S)) + X (insert b (insert e S)) ≤
      max (X (insert a (insert b S)) + X (insert c (insert e S)))
          (X (insert a (insert e S)) + X (insert b (insert c S))) ∧
    X (insert a (insert e S)) + X (insert b (insert c S)) ≤
      max (X (insert a (insert b S)) + X (insert c (insert e S)))
          (X (insert a (insert c S)) + X (insert b (insert e S)))

/-- `IsPhiImage n m hm d X` holds when `X = φ^m(d)` on all `m`-element subsets `I ⊆ Fin n`,
where `φ^m(d)(I)` is the minimum over all cyclic orderings `f : Fin m → Fin n` of `I` of
`(1/2) ∑_{k : Fin m} d (f k) (f ((k + 1) mod m))`. -/
def IsPhiImage (n m : ℕ) (hm : 0 < m) (d : Fin n → Fin n → ℝ) (X : Finset (Fin n) → ℝ) : Prop :=
  ∀ I : Finset (Fin n), I.card = m →
    (∀ f : Fin m → Fin n, Finset.univ.image f = I →
      X I ≤ (1 / 2 : ℝ) * ∑ k : Fin m, d (f k) (f ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩)) ∧
    (∃ f : Fin m → Fin n, Finset.univ.image f = I ∧
      X I = (1 / 2 : ℝ) * ∑ k : Fin m, d (f k) (f ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩))

theorem main :
    -- Part 1: Boundary equality for all m > 3 with m = n or m = n - 1
    (∀ n m : ℕ, (hm : 0 < m) → 4 ≤ m → (m = n ∨ m + 1 = n) →
      ∀ X : Finset (Fin n) → ℝ,
        IsTropPlucker n m X ∧ ∃ d : Fin n → Fin n → ℝ, IsTropGr2 n d ∧ IsPhiImage n m hm d X) ∧
    -- Part 2: Exact equality for the first nontrivial case (m, n) = (4, 6)
    (∀ X : Finset (Fin 6) → ℝ,
      (∃ d : Fin 6 → Fin 6 → ℝ, IsTropGr2 6 d ∧ IsPhiImage 6 4 (by decide) d X) ↔
      (IsTropPlucker 6 4 X ∧
        ∃ d : Fin 6 → Fin 6 → ℝ, (∀ i j, d i j = d j i) ∧ IsPhiImage 6 4 (by decide) d X)) ∧
    -- Part 3: Strict containment in Trop(Gr(4, 6)) and non-tree collapse
    (∃ X : Finset (Fin 6) → ℝ,
      IsTropPlucker 6 4 X ∧
      ¬ ∃ d : Fin 6 → Fin 6 → ℝ, (∀ i j, d i j = d j i) ∧ IsPhiImage 6 4 (by decide) d X) ∧
    (∃ d : Fin 6 → Fin 6 → ℝ, ∃ X : Finset (Fin 6) → ℝ,
      (∀ i j, d i j = d j i) ∧ ¬ IsTropGr2 6 d ∧ IsPhiImage 6 4 (by decide) d X ∧
      IsTropPlucker 6 4 X ∧
      ∃ d' : Fin 6 → Fin 6 → ℝ, IsTropGr2 6 d' ∧ IsPhiImage 6 4 (by decide) d' X) := by
  sorry

end OMA.S_mo_127627
