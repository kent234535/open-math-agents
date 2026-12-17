import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Data.Finsupp.Basic

/-!
Counterexample to existence of an additive extension. Start with any
absolute cohomology theory nonzero on a point (for example, ordinary
integral cohomology). Take countably many copies, with *direct sum* at
each space, then restrict to countable finite-dimensional CW complexes.

The construction works for every chosen collection T of Mayer–Vietoris
squares, so one can use excisive triads, in particular CW decompositions
by two subcomplexes. We verify homotopy invariance, naturality and all
three positions of the long exact sequence, including the connecting map.
We work on all spaces before restriction. The obstruction involves only
the point, the discrete countable zero-complex and its point inclusions.
Even after arbitrary changes of coordinates by isomorphisms on those two
objects the canonical map to the product cannot be onto. This also rules
out a general equivariant extension theorem by taking the trivial group.
-/

namespace OMA.S_mo_150123

open CategoryTheory

structure Square where
  X : TopCat.{0}
  A : TopCat.{0}
  B : TopCat.{0}
  I : TopCat.{0}
  a : A ⟶ X
  b : B ⟶ X
  i : I ⟶ A
  j : I ⟶ B
  comm : i ≫ a = j ≫ b

structure Data (T : Set Square) where
  H : ℤ → TopCat.{0} → AddCommGrpCat.{0}
  pull : ∀ n {X Y : TopCat.{0}}, (X ⟶ Y) → (H n Y →+ H n X)
  bd : ∀ n (t : T), H n t.val.I →+ H (n+1) t.val.X

variable {T : Set Square}

structure Laws (D : Data T) : Prop where
  ident : ∀ n X x, D.pull n (𝟙 X) x = x
  comp : ∀ n {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) x,
    D.pull n (f ≫ g) x = D.pull n f (D.pull n g x)
  homotopy : ∀ n {X Y : TopCat.{0}} (f g : X ⟶ Y),
    ContinuousMap.Homotopic f.hom g.hom → ∀ x, D.pull n f x = D.pull n g x
  empty : ∀ n (X : TopCat.{0}), IsEmpty X → ∀ x : D.H n X, x = 0
  natural : ∀ n (t u : T) (f : t.val.X ⟶ u.val.X) (g : t.val.A ⟶ u.val.A)
    (h : t.val.B ⟶ u.val.B) (k : t.val.I ⟶ u.val.I),
    t.val.a ≫ f = g ≫ u.val.a → t.val.b ≫ f = h ≫ u.val.b →
    t.val.i ≫ g = k ≫ u.val.i → t.val.j ≫ h = k ≫ u.val.j →
    ∀ x, D.pull (n+1) f (D.bd n u x) = D.bd n t (D.pull n k x)
  glue : ∀ n (t : T) x y, D.pull n t.val.i x = D.pull n t.val.j y ↔
    ∃ z, D.pull n t.val.a z = x ∧ D.pull n t.val.b z = y
  overlap : ∀ n (t : T) z, D.bd n t z = 0 ↔
    ∃ x y, D.pull n t.val.i x - D.pull n t.val.j y = z
  whole : ∀ n (t : T) z,
    D.pull (n+1) t.val.a z = 0 ∧ D.pull (n+1) t.val.b z = 0 ↔
    ∃ w, D.bd n t w = z

noncomputable def copies (D : Data T) : Data T where
  H n X := AddCommGrpCat.of (ℕ →₀ D.H n X)
  pull n {_X _Y} f := Finsupp.mapRange.addMonoidHom (D.pull n f)
  bd n t := Finsupp.mapRange.addMonoidHom (D.bd n t)

abbrev point := TopCat.of Unit
abbrev points := TopCat.of ℕ
def inc (i : ℕ) : point ⟶ points := TopCat.ofHom (ContinuousMap.const Unit i)

theorem main :
    ∀ (T : Set Square) (D : Data T), Laws D →
      Laws (copies D) ∧
      ∀ n, Nontrivial (D.H n point) →
      ∀ (A B : Type) (e : A ≃ (copies D).H n points) (d : B ≃ (copies D).H n point)
        (r : ℕ → A → B), (∀ i x, d (r i x) = (copies D).pull n (inc i) (e x)) →
        ¬ Function.Surjective (fun x => fun i => r i x) := by
  sorry

end OMA.S_mo_150123
