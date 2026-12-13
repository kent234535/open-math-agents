import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Maximal Commutative Subalgebras of sl(5) (MO 486843)

Formalization of maximal commutative (abelian Lie) subalgebras of `sl(n, k)` and the
non-self-duality under transpose in `sl(5, k)` underlying the missing transposes in
Suprunenko--Tyshkevich (1968):
1. **Centralizer Characterization**: A commutative subalgebra `S ⊆ sl(n, k)` is maximal
   commutative if and only if it equals its own centralizer in `sl(n, k)`.
2. **Transpose Involution**: Transpose maps any maximal commutative (resp. nilpotent)
   subalgebra `S ⊆ sl(n, k)` to a maximal commutative (resp. nilpotent) subalgebra `Sᵀ`.
3. **Non-Self-Dual Maximal Commutative Nilpotent Subalgebras in `sl(5, k)`**:
   Over any field `k` with `5 ≠ 0` in `k`, both the 4-dimensional `1 × 4` block nilpotent
   subalgebra `blockNilp14 k` and the 6-dimensional `2 × 3` block nilpotent subalgebra
   `blockNilp23 k` are maximal commutative nilpotent subalgebras of `sl(5, k)` whose
   transposes are also maximal commutative nilpotent subalgebras of `sl(5, k)` yet are
   not `GL(5, k)`-conjugate to the originals (distinguished by common-kernel dimension).
4. **Self-Dual Cartan Subalgebra**: Over any field `k` with `2 ≠ 0` in `k`, the traceless
   diagonal subalgebra `diagTraceless5 k` is maximal commutative in `sl(5, k)` and
   self-transpose.
-/

namespace OMA.S_mo_486843

/-- A square matrix belongs to `sl(n, k)` when its trace is zero. -/
def IsTraceless {n : ℕ} {k : Type} [Field k] (A : Matrix (Fin n) (Fin n) k) : Prop :=
  Matrix.trace A = 0

/-- An abelian Lie subalgebra of `sl(n, k)`: a `k`-linear subspace of traceless
`n × n` matrices whose elements pairwise commute. -/
def IsCommSubalg (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  (∀ A ∈ S, IsTraceless A) ∧
  (0 ∈ S) ∧
  (∀ A ∈ S, ∀ B ∈ S, A + B ∈ S) ∧
  (∀ (c : k) A, A ∈ S → c • A ∈ S) ∧
  (∀ A ∈ S, ∀ B ∈ S, A * B = B * A)

/-- Maximality of a commutative subalgebra in `sl(n, k)`. -/
def IsMaxCommSubalg (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  IsCommSubalg n k S ∧ ∀ T, IsCommSubalg n k T → S ⊆ T → T = S

/-- A subalgebra is nilpotent (elementwise nilpotent) if every element has a vanishing power. -/
def IsNilpotentSubalg (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  ∀ A ∈ S, ∃ m : ℕ, A ^ m = 0

/-- The transpose image `{Aᵀ | A ∈ S}` of a set of matrices. -/
def transposeSubalg {n : ℕ} {k : Type} (S : Set (Matrix (Fin n) (Fin n) k)) :
    Set (Matrix (Fin n) (Fin n) k) :=
  {B | B.transpose ∈ S}

/-- `GL(n, k)`-conjugacy of two matrix subalgebras. -/
def AreConjugate (n : ℕ) (k : Type) [Field k]
    (S T : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) k)ˣ, ∀ B, B ∈ T ↔ ∃ A ∈ S, B = P.1 * A * (P⁻¹).1

/-- The 4-dimensional `1 × 4` upper-right block nilpotent subalgebra of `sl(5, k)`. -/
def blockNilp14 (k : Type) [Field k] : Set (Matrix (Fin 5) (Fin 5) k) :=
  {A | ∀ i j : Fin 5, ¬ (i.1 = 0 ∧ 1 ≤ j.1) → A i j = 0}

/-- The 6-dimensional `2 × 3` upper-right block nilpotent subalgebra of `sl(5, k)`. -/
def blockNilp23 (k : Type) [Field k] : Set (Matrix (Fin 5) (Fin 5) k) :=
  {A | ∀ i j : Fin 5, ¬ (i.1 ≤ 1 ∧ 2 ≤ j.1) → A i j = 0}

/-- The 4-dimensional traceless diagonal (Cartan) subalgebra of `sl(5, k)`. -/
def diagTraceless5 (k : Type) [Field k] : Set (Matrix (Fin 5) (Fin 5) k) :=
  {A | (∀ i j : Fin 5, i ≠ j → A i j = 0) ∧ Matrix.trace A = 0}

theorem main :
    (∀ (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k)),
      IsCommSubalg n k S →
      (IsMaxCommSubalg n k S ↔
        ∀ X : Matrix (Fin n) (Fin n) k, IsTraceless X → (∀ A ∈ S, X * A = A * X) → X ∈ S)) ∧
    (∀ (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k)),
      IsMaxCommSubalg n k S → IsMaxCommSubalg n k (transposeSubalg S)) ∧
    (∀ (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k)),
      IsNilpotentSubalg n k S → IsNilpotentSubalg n k (transposeSubalg S)) ∧
    (∀ (k : Type) [Field k], (5 : k) ≠ 0 →
      IsMaxCommSubalg 5 k (blockNilp14 k) ∧
      IsNilpotentSubalg 5 k (blockNilp14 k) ∧
      IsMaxCommSubalg 5 k (transposeSubalg (blockNilp14 k)) ∧
      IsNilpotentSubalg 5 k (transposeSubalg (blockNilp14 k)) ∧
      ¬ AreConjugate 5 k (blockNilp14 k) (transposeSubalg (blockNilp14 k))) ∧
    (∀ (k : Type) [Field k], (5 : k) ≠ 0 →
      IsMaxCommSubalg 5 k (blockNilp23 k) ∧
      IsNilpotentSubalg 5 k (blockNilp23 k) ∧
      IsMaxCommSubalg 5 k (transposeSubalg (blockNilp23 k)) ∧
      IsNilpotentSubalg 5 k (transposeSubalg (blockNilp23 k)) ∧
      ¬ AreConjugate 5 k (blockNilp23 k) (transposeSubalg (blockNilp23 k))) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      IsMaxCommSubalg 5 k (diagTraceless5 k) ∧
      transposeSubalg (diagTraceless5 k) = diagTraceless5 k) := by
  sorry

end OMA.S_mo_486843
