import OMAStatements.S_mo_112224
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

open CategoryTheory OMA.S_mo_112224

noncomputable section

variable {H : Type} [Group H] (G : Subgroup H)

-- With a representative chosen for each left coset, right translation
-- acts by multiplication on just the G coordinate.
private def orbitCoords : (H ⧸ G) × G ≃ H where
  toFun p := p.1.out * p.2.val
  invFun h := ((h : H ⧸ G), ⟨(h : H ⧸ G).out⁻¹ * h,
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (h : H ⧸ G))⟩)
  left_inv := by
    rintro ⟨q, g⟩
    apply Prod.ext
    · exact (QuotientGroup.mk_mul_of_mem q.out g.property).trans (QuotientGroup.out_eq' q)
    · apply Subtype.ext
      change (↑(q.out * g.val) : H ⧸ G).out⁻¹ * (q.out * g.val) = g.val
      rw [(QuotientGroup.mk_mul_of_mem q.out g.property).trans (QuotientGroup.out_eq' q),
        inv_mul_cancel_left]
  right_inv h := mul_inv_cancel_left _ _

private abbrev coeff : Rep ℤ (⊥ : Subgroup G) :=
  Rep.trivial ℤ (⊥ : Subgroup G) ((H ⧸ G) → ℤ)

private def functionsIso :
    (H → ℤ) ≃ₗ[ℤ] Representation.coindV (⊥ : Subgroup G).subtype (coeff G).ρ where
  toFun f := ⟨fun g q => f (orbitCoords G (q, g)), by
    intro s g
    rw [Subsingleton.elim s 1, map_one, one_mul, map_one]
    rfl⟩
  invFun f h := f.val ((orbitCoords G).symm h).2 ((orbitCoords G).symm h).1
  left_inv f := by
    funext h
    change f (orbitCoords G ((orbitCoords G).symm h)) = f h
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    apply Subtype.ext
    funext g q
    change f.val ((orbitCoords G).symm (orbitCoords G (q, g))).2
      ((orbitCoords G).symm (orbitCoords G (q, g))).1 = f.val g q
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coinduced :
    prodIntRep G ≅ Rep.coind (⊥ : Subgroup G).subtype (coeff G) := by
  refine Rep.mkIso (Representation.Equiv.mk (functionsIso G) ?_)
  intro g
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext t q
  change f ((q.out * t.val) * g.val) = f (q.out * (t.val * g.val))
  rw [mul_assoc]

private def shapiro (n : ℕ) :
    groupCohomology (prodIntRep G) n ≅ groupCohomology (coeff G) n :=
  groupCohomologyIsoExt (prodIntRep G) n ≪≫
    ((Ext ℤ (Rep ℤ G) n).obj (Opposite.op (Rep.trivial ℤ G ℤ))).mapIso (coinduced G) ≪≫
    (groupCohomologyIsoExt _ n).symm ≪≫ groupCohomology.coindIso (coeff G) n

theorem OMA.solution : type_of% @OMA.S_mo_112224.main := by
  intro H _ G
  constructor
  · exact ⟨(shapiro G 0 ≪≫ groupCohomology.H0IsoOfIsTrivial (coeff G)).toLinearEquiv⟩
  · intro n
    exact ModuleCat.subsingleton_of_isZero
      ((isZero_groupCohomology_succ_of_subsingleton (coeff G) n).of_iso (shapiro G (n + 1)))

end
