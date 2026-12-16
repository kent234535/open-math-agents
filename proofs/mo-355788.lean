import OMAStatements.S_mo_355788
import Mathlib.GroupTheory.GroupAction.ConjAct

private def abAction (K : Type) [Group K] :
    MulAut K →* MulAut (Abelianization K) where
  toFun e := e.abelianizationCongr
  map_one' := abelianizationCongr_refl
  map_mul' e f := (abelianizationCongr_trans f e).symm

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  intro F π _ _ φ hφ
  let ψ := (abAction φ.ker).comp (MulAut.conjNormal (H := φ.ker))
  have hk : φ.ker ≤ ψ.ker := by
    intro x hx
    let a : φ.ker := ⟨x, hx⟩
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    rintro ⟨k⟩
    change Abelianization.of (a * k * a⁻¹) = Abelianization.of k
    rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of a),
      mul_assoc, mul_inv_cancel, mul_one]
  let ρ := φ.liftOfSurjective hφ ⟨ψ, hk⟩
  have hρ (x : F) : ρ (φ x) = ψ x :=
    φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hφ) ⟨ψ, hk⟩ x
  refine ⟨ρ, ?_, ?_⟩
  · intro x k
    rw [hρ]
    rfl
  · intro σ hσ
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    rw [hρ]
    apply MulEquiv.ext
    rintro ⟨k⟩
    exact hσ x k
