import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_298494

/-!
# MO 298494. Descent through the affine quotient in the Torelli map

Answer to the question about the individual functions as stated:
no scalar function on the target has the indicated pullback, even
set-theoretically. We work with the exact configuration space and
affine quotient of the question. The target and the map out of the
quotient are arbitrary, so this applies to A₂[2] and the Torelli map.
No choice of theta characteristic can change a scalar pullback's
invariance under a change of affine coordinate.

We also evaluate the proposed logarithmic form on the infinitesimal
dilation vector z, which is vertical. Finally, we construct the
descended ratios for a chosen reference pair. The statement does not
exclude formulas in a chosen trivialization of a line bundle, or
expressions involving periods on a cover.
-/

abbrev Config := {z : Fin 5 → ℂ // Function.Injective z}

def affine (z w : Config) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, w.val i = a * z.val i + b

noncomputable def diff (z : Config) (i j : Fin 5) : ℂ :=
  z.val i - z.val j

noncomputable def omegaForm (z : Config) (i j : Fin 5) (v : Fin 5 → ℂ) : ℂ :=
  (v i - v j) / diff z i j

theorem main :
    ∀ (i j : Fin 5), i ≠ j →
      (∀ (Y : Type) (T : Quot affine → Y),
        ¬ ∃ f : Y → ℂ, ∀ z : Config, f (T (Quot.mk affine z)) = diff z i j) ∧
      (∀ z : Config, omegaForm z i j z.val = 1) ∧
      (∀ k l : Fin 5, k ≠ l → ∃ r : Quot affine → ℂ,
        ∀ z : Config, r (Quot.mk affine z) = diff z i j / diff z k l) := by
  sorry

end OMA.S_mo_298494
