import Mathlib.CategoryTheory.Sites.Point.Conservative

/-!
MO 145821, question about reconstructing covering sieves from the points.
One has to lift the specified element of A(U), not just find another
nonempty set. This criterion works on every small site with enough
points. We pass from arbitrary sieves to their families of arrows and
use joint reflection of epimorphisms by a conservative family.
-/

open CategoryTheory

namespace OMA.S_mo_145821

theorem main : ∀ (C : Type) [Category.{0} C] (J : GrothendieckTopology C)
    [GrothendieckTopology.HasEnoughPoints.{0} J]
    [HasSheafify J Type] [J.WEqualsLocallyBijective Type]
    (U : C) (S : Sieve U),
    S ∈ J U ↔ ∀ (A : GrothendieckTopology.Point.{0} J) (x : A.fiber.obj U),
      ∃ (V : C) (f : V ⟶ U), S f ∧ ∃ y : A.fiber.obj V, A.fiber.map f y = x := by
  sorry

end OMA.S_mo_145821
