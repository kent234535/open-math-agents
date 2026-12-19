import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Data.Real.Basic

/-!
# Local sides without local flatness (MO 219080, Question 1)

In fact one can choose the requested neighbourhood inside *any* prescribed
neighbourhood. We use local Alexander duality over the two-element field.
The point is that duality controls the transition between two balls; the
complement in either ball separately may have many components.

Here are exactly the topological background facts used. E is the ambient
space (in the question real (n+1)-space), M the closed submanifold.
Balls are a basis. Given an ambient neighbourhood, the manifold chart
basis on M gives an open D inside it whose trace on M is an open n-disc.
There is no requirement on the shape of D off M.

For an open set V use H(V) = Hⁿ_c(V ∩ M; F₂), with extension by zero
along inclusions. For a disc trace this group is F₂. For each ambient
ball V Alexander duality identifies reduced H₀(V ∖ M; F₂) with H(V),
naturally for inclusions of balls. Write pair V a b for the image of
[a]+[b] on this domain (extend arbitrarily e.g. by zero elsewhere).
For a fixed a, equality of the classes for b and c is exactly equality
of their path components, by the description of singular H₀ as free
on path components. The intermediate neighbourhood D is *not* assumed
to be a ball, so duality imposes no such condition on its complement.

The conclusion uses paths, hence also implies the claimed bound for
connected components. No global separation assertion is used.
-/

namespace OMA.S_mo_219080

theorem main : ∀ (E : Type) [TopologicalSpace E] [LocallyPathConnectedSpace E]
    (M : Set E) (p : E) (ball : Set E → Prop)
    (H : Set E → Type) (ext : ∀ {A B : Set E}, A ⊆ B → H A → H B)
    (pair : ∀ V : Set E, E → E → H V),
    IsClosed M → p ∈ M →
    (∀ U, IsOpen U → p ∈ U → ∃ V, ball V ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ U) →
    (∀ V, IsOpen V → p ∈ V → ∃ D, IsOpen D ∧ p ∈ D ∧ D ⊆ V ∧ Nonempty (H D ≃ Bool)) →
    (∀ {A B C : Set E} (i : A ⊆ B) (j : B ⊆ C) (z : H A),
      ext (Set.Subset.trans i j) z = ext j (ext i z)) →
    (∀ {A B : Set E}, ball A → ball B → ∀ (i : A ⊆ B) (x y : E),
      x ∈ A \ M → y ∈ A \ M → ext i (pair A x y) = pair B x y) →
    (∀ V, ball V → ∀ a b c, a ∈ V \ M → b ∈ V \ M → c ∈ V \ M →
      (pair V a b = pair V a c ↔ JoinedIn (V \ M) b c)) →
    ∀ U, IsOpen U → p ∈ U → ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      ∀ x ∈ O \ M, ∀ y ∈ O \ M, ∀ z ∈ O \ M,
        JoinedIn (O \ M) x y ∨ JoinedIn (O \ M) x z ∨ JoinedIn (O \ M) y z := by
  sorry

end OMA.S_mo_219080
