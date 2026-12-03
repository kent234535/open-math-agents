import Mathlib

/-!
# Finite groups of Lie type

Source: https://mathoverflow.net/questions/483183

For the split A₃ isogeny types over F₅, let K be an algebraic closure of F₅
and K₀ the prime field inside K. For the middle type, points are the
Frobenius-fixed classes of SL₄(K)/{I,-I}, whereas the simply connected
type uses no central quotient. We give explicit constructions for the two
groups asked for in the post.

Choose t² = 2 in K, so t belongs to F₂₅. In the middle type we describe
the whole inverse image of the rational point group in SL₄(K). It is the
union of the determinant-one matrices over K₀ and the matrices tB with
B over K₀ and det B = -1. The group is obtained from this explicit matrix
subgroup by identifying A and -A, as in the central quotient. Describing
the whole inverse image determines the multiplication of the quotient as
well. The simply connected rational points are SL₄(K₀).
-/

namespace OMA.S_mo_483183

abbrev Mat (K : Type) := Matrix (Fin 4) (Fin 4) K

def Base {K : Type} [Field K] (x : K) : Prop :=
  x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2

def BaseMatrix {K : Type} [Field K] (A : Mat K) : Prop := ∀ i j, Base (A i j)

def frob {K : Type} [Field K] (A : Mat K) : Mat K := fun i j => (A i j) ^ 5

/-- Concrete representatives of the simply connected rational point group. -/
def simplyConnected {K : Type} [Field K] (A : Mat K) : Prop :=
  A.det = 1 ∧ BaseMatrix A

/-- Concrete representatives of the middle group, with multiplication of
matrices and with opposite matrices representing the same element. -/
def middle {K : Type} [Field K] (t : K) (A : Mat K) : Prop :=
  simplyConnected A ∨ ∃ B : Mat K, BaseMatrix B ∧ B.det = -1 ∧ A = t • B

theorem main : ∀ (K : Type) [Field K] [CharP K 5] [IsAlgClosed K],
    (∀ A : Mat K, (A.det = 1 ∧ frob A = A) ↔ simplyConnected A) ∧
    ∃ t : K, t ^ 2 = 2 ∧ ∀ A : Mat K,
      (A.det = 1 ∧ (frob A = A ∨ frob A = -A)) ↔ middle t A := by
  sorry

end OMA.S_mo_483183
