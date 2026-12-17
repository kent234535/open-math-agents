import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
Counterexample to the Galois-invariance alternative over an arbitrary
field, with kernel understood scheme-theoretically. Work over F₂(t).
On y² + xy = x³ + t take the REDUCED geometric subgroup consisting of
the origin and (0,√t). Its points are fixed individually.

A kernel of a morphism over the base is cut out over the base, also
after restricting to an affine chart and imposing x=0. Here that slice
of the reduced subgroup is just the point y=√t, since the origin is at
infinity. We show its ideal in the affine y-line is not the extension
of ANY ideal over F₂(t). Thus it cannot even descend as a closed
subscheme, much less as the kernel of an isogeny.

This distinction matters: imposing only equality of geometric point
sets would ignore nilpotents, and the argument does not rule out a
nonreduced kernel. It also does not dispute existence of the quotient
when the finite subgroup scheme is itself defined over the base.
-/
namespace OMA.S_mo_121765
open Polynomial WeierstrassCurve

abbrev K := RatFunc (ZMod 2)

def E {F : Type} [Field F] (t : F) : Affine F := ⟨1,0,0,0,t⟩

theorem main :
    let t := (RatFunc.X : K)
    (E t).Δ ≠ 0 ∧
    ∀ (L : Type) [Field L] [DecidableEq L] [Algebra K L] [IsAlgClosed L],
    let a := algebraMap K L
    (E (a t)).Δ ≠ 0 ∧
    ∃ (y : L) (h : (E (a t)).Nonsingular 0 y),
      let P := Affine.Point.some 0 y h
      y^2 = a t ∧ P ≠ 0 ∧ P + P = 0 ∧
      (∃ N : AddSubgroup (E (a t)).Point, ∀ Q, Q ∈ N ↔ Q = 0 ∨ Q = P) ∧
      (∀ σ : L ≃ₐ[K] L, σ y = y) ∧
      (∀ I : Ideal K[X], Ideal.map (mapRingHom a) I ≠ Ideal.span {(Polynomial.X : Polynomial L) - Polynomial.C y}) := by
  sorry

end OMA.S_mo_121765
