import Mathlib

/-!
# Testing the pointwise second-order condition for a tensegrity

Source: https://mathoverflow.net/questions/191050 (CC BY-SA 4.0).

The input is the self-stress space, a basis of that space, the mechanism
space, the set of rigid motions, and the linear generalized Laplacian map.
The form below is the coordinate expansion of the quadratic form of
the Laplacian tensored with the identity on spatial coordinates.

The criterion uses the vector space W from the stated quantifier. Test
whether every common zero of the basis-stress quadratic forms in the
mechanism space is rigid. For algebraic input coordinates and a rigid-motion
subspace, this is a finite real polynomial feasibility test.
-/

namespace OMA.S_mo_191050

def stressForm {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ c, v i c * A i j * v j c

theorem main :
    ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (s n d : ℕ), 1 < s →
      ∀ (b : Module.Basis (Fin s) ℝ W)
        (V : Submodule ℝ (Fin n → Fin d → ℝ))
        (rigid : Set (Fin n → Fin d → ℝ))
        (L : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        (∀ v : V, ∃ w : W, 0 ≤ stressForm (L w) v.val ∧
          (stressForm (L w) v.val = 0 → v.val ∈ rigid)) ↔
        (∀ v : V, (∀ i : Fin s, stressForm (L (b i)) v.val = 0) → v.val ∈ rigid) := by
  sorry

end OMA.S_mo_191050
