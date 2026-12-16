import Mathlib.Analysis.Complex.Basic

namespace OMA.S_mo_424095
open scoped ComplexConjugate

/-!
# MO 424095. The three-dimensional surgery

We answer the first question. Use the standard unknot in the boundary
of the complex bidisc. Its tubular neighbourhood D × S¹ and exterior
S¹ × D use the same two complex coordinates. In meridian-longitude
coordinates on the torus, modular S takes (z,w) to (w⁻¹,z), followed
by the specified positive twist (u,v) ↦ (uv,v). Thus we identify
(z,w) with (z conj(w), z) on the other side.

The result is the three-sphere, modelled as the unit sphere of ℂ² for
the maximum norm, i.e. the boundary of the bidisc. As usual the norm
does not matter: radial normalization in each norm gives mutually
inverse homeomorphisms between the two unit spheres.

We give the quotient presentation with its topology. The quotient
map is injective on each solid torus and the displayed cross-fibres
are precisely the gluing pairs. This characterizes the glued space
up to homeomorphism by the universal property of the quotient topology.
-/

abbrev D := Metric.closedBall (0 : ℂ) 1
abbrev U := Metric.sphere (0 : ℂ) 1
abbrev S3 := Metric.sphere (0 : ℂ × ℂ) 1

theorem main :
    ∃ f : (D × U) ⊕ (U × D) → S3, Topology.IsQuotientMap f ∧
      Function.Injective (fun x => f (.inl x)) ∧
      Function.Injective (fun y => f (.inr y)) ∧
      ∀ (x : D × U) (y : U × D),
        f (.inl x) = f (.inr y) ↔
          ‖x.1.val‖ = 1 ∧ y.1.val = x.1.val * conj x.2.val ∧ y.2.val = x.1.val := by
  sorry

end OMA.S_mo_424095
