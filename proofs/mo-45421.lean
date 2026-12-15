import OMAStatements.S_mo_45421

/-!
# Proof of `mo-45421`: Non-Locally-Free Quasi-Coherent Module on a Non-Scheme Ringed Space

We construct the ringed space `X = (PUnit, 𝒪_X)` where `𝒪_X(U) = PLift (PUnit.unit ∈ U) → ℤ`:
1. `X` is not isomorphic to any scheme `S : Scheme`, because its stalk at `PUnit.unit` is
   isomorphic to `ℤ`, which is not a local ring (`3 + (-2) = 1` with neither `3` nor `-2`
   a unit), whereas every stalk of a scheme is a local ring.
2. On `X`, `M = cokernel (𝟙 (free PUnit) + 𝟙 (free PUnit))` is globally presented as the
   cokernel of a morphism between free `𝒪_X`-modules (hence `M.IsQuasicoherent`), surjects
   onto the `ℤ / 2ℤ`-module sheaf (hence `¬ IsZero M`), and satisfies `𝟙 M + 𝟙 M = 0`,
   which prevents `M` from being locally free (`¬ M.IsLocallyFree`).
-/

namespace OMA.S_mo_45421

open CategoryTheory Limits TopologicalSpace Opposite

private abbrev punitTop : TopCat.{0} := TopCat.of PUnit.{1}

private def intPresheaf : TopCat.Presheaf CommRingCat.{0} punitTop where
  obj U := CommRingCat.of (PLift (PUnit.unit ∈ U.unop) → ℤ)
  map f := CommRingCat.ofHom
    { toFun := fun s hv ↦ s ⟨f.unop.le hv.down⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma intPresheaf_isSheaf : intPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have hex : ∃ i : ι, PUnit.unit ∈ U i := Opens.mem_iSup.mp h.down
    exact sf hex.choose ⟨hex.choose_spec⟩
  · intro i
    funext hi
    have hex : ∃ j : ι, PUnit.unit ∈ U j := Opens.mem_iSup.mp (le_iSup U i hi.down)
    exact congrFun (hsf hex.choose i) ⟨⟨hex.choose_spec, hi.down⟩⟩
  · intro s hs
    funext h
    have hex : ∃ i : ι, PUnit.unit ∈ U i := Opens.mem_iSup.mp h.down
    exact congrFun (hs hex.choose) ⟨hex.choose_spec⟩

private def nonSchemeSpace : AlgebraicGeometry.SheafedSpace.{1, 0, 0} CommRingCat.{0} where
  carrier := punitTop
  presheaf := intPresheaf
  IsSheaf := intPresheaf_isSheaf

private lemma int_not_isLocalRing : ¬ IsLocalRing ℤ := by
  intro hloc
  have h1 : IsUnit ((3 : ℤ) + (-2 : ℤ)) := by
    norm_num
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h1 with h3 | h2
  · rw [Int.isUnit_iff] at h3
    omega
  · rw [Int.isUnit_iff] at h2
    omega

private lemma nonSchemeSpace_not_scheme (S : AlgebraicGeometry.Scheme.{0}) :
    IsEmpty (nonSchemeSpace ≅ S.toSheafedSpace) := by
  refine ⟨fun e ↦ ?_⟩
  let x : nonSchemeSpace := PUnit.unit
  let ePre : nonSchemeSpace.toPresheafedSpace ≅ S.toPresheafedSpace :=
    (AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace).mapIso e
  let y : S := ePre.hom.base x
  have hlocS : IsLocalRing (S.presheaf.stalk y) := S.isLocalRing y
  let eStalk : S.presheaf.stalk y ≅ nonSchemeSpace.presheaf.stalk x :=
    asIso (ePre.hom.stalkMap x)
  let D : (OpenNhds x)ᵒᵖ ⥤ CommRingCat.{0} :=
    ((Functor.whiskeringLeft (OpenNhds x)ᵒᵖ (Opens nonSchemeSpace)ᵒᵖ CommRingCat.{0}).obj
      (OpenNhds.inclusion x).op).obj nonSchemeSpace.presheaf
  let cToZ : Cocone D :=
    { pt := CommRingCat.of ℤ
      ι :=
        { app := fun U ↦ CommRingCat.ofHom
            { toFun := fun (s : PLift (PUnit.unit ∈ U.unop.1) → ℤ) ↦ s ⟨U.unop.2⟩
              map_one' := rfl
              map_mul' := fun _ _ ↦ rfl
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          naturality := fun _ _ _ ↦ rfl } }
  let toZ : Limits.colimit D ⟶ CommRingCat.of ℤ :=
    Limits.colimit.desc D cToZ
  let topNhds : OpenNhds x := ⟨⊤, Opens.mem_top x⟩
  let constZ : CommRingCat.of ℤ ⟶ D.obj (op topNhds) :=
    CommRingCat.ofHom
      { toFun := fun n ↦ fun _ ↦ n
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
  let fromZ : CommRingCat.of ℤ ⟶ Limits.colimit D :=
    constZ ≫ Limits.colimit.ι D (op topNhds)
  have hto_from : fromZ ≫ toZ = 𝟙 (CommRingCat.of ℤ) := by
    dsimp only [fromZ, toZ]
    rw [Category.assoc, Limits.colimit.ι_desc]
    ext n
    rfl
  have hfrom_to : toZ ≫ fromZ = 𝟙 (Limits.colimit D) := by
    apply Limits.colimit.hom_ext
    intro U
    rw [← Category.assoc, Category.comp_id]
    have hι : Limits.colimit.ι D U ≫ toZ = cToZ.ι.app U := Limits.colimit.ι_desc cToZ U
    rw [hι]
    rcases U with ⟨⟨Uopen, hUmem⟩⟩
    have htop : Uopen = ⊤ := by
      ext ⟨⟩
      exact ⟨fun _ ↦ trivial, fun _ ↦ hUmem⟩
    subst htop
    ext (s : D.obj (op topNhds))
    have hs : (constZ (cToZ.ι.app (op topNhds) s)) = s := by
      funext ⟨_⟩
      rfl
    exact congrArg (Limits.colimit.ι D (op topNhds)) hs
  let eZ : S.presheaf.stalk y ≅ CommRingCat.of ℤ :=
    eStalk ≪≫ { hom := toZ, inv := fromZ, hom_inv_id := hfrom_to, inv_hom_id := hto_from }
  let ringEquiv : S.presheaf.stalk y ≃+* ℤ :=
    { toFun := eZ.hom.hom
      invFun := eZ.inv.hom
      left_inv := fun a ↦ ConcreteCategory.congr_hom eZ.hom_inv_id a
      right_inv := fun a ↦ ConcreteCategory.congr_hom eZ.inv_hom_id a
      map_mul' := eZ.hom.hom.map_mul'
      map_add' := eZ.hom.hom.map_add' }
  exact int_not_isLocalRing ringEquiv.isLocalRing

private abbrev R : TopCat.Sheaf RingCat.{0} nonSchemeSpace := ringCatSheaf nonSchemeSpace

private abbrev Z2Ring : Type 0 := ℤ ⧸ Ideal.span {(2 : ℤ)}

private lemma z2_two_smul (a : Z2Ring) : a + a = 0 := by
  induction a using Submodule.Quotient.induction_on with
  | H n =>
    change Submodule.Quotient.mk (n + n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have h : n + n = 2 * n := by ring
    rw [h]
    exact Ideal.mul_mem_right n _ (Ideal.subset_span rfl)

private lemma z2_one_ne_zero : (1 : Z2Ring) ≠ 0 := by
  intro h
  have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨k, hk⟩
  omega

private local instance z2Module (U : (Opens nonSchemeSpace)ᵒᵖ) :
    Module (R.obj.obj U) (PLift (PUnit.unit ∈ U.unop) → Z2Ring) where
  smul f v h := (f h : ℤ) • v h
  one_smul v := by funext h; exact one_zsmul (v h)
  mul_smul f g v := by funext h; exact mul_zsmul (v h) (f h) (g h)
  smul_zero f := by funext h; exact zsmul_zero (f h)
  smul_add f v w := by funext h; exact smul_add (f h) (v h) (w h)
  add_smul f g v := by funext h; exact add_zsmul (v h) (f h) (g h)
  zero_smul v := by funext h; exact zero_zsmul (v h)

private noncomputable def z2PresheafOfModules : PresheafOfModules.{0} R.obj where
  obj U := ModuleCat.of (R.obj.obj U) (PLift (PUnit.unit ∈ U.unop) → Z2Ring)
  map {X Y} f :=
    ModuleCat.ofHom
      (X := ModuleCat.of (R.obj.obj X) (PLift (PUnit.unit ∈ X.unop) → Z2Ring))
      (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
        (ModuleCat.of (R.obj.obj Y) (PLift (PUnit.unit ∈ Y.unop) → Z2Ring)))
      { toFun := fun v hv ↦ v ⟨f.unop.le hv.down⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def z2SheafOfModules : SheafOfModules.{0} R where
  val := z2PresheafOfModules
  isSheaf := by
    change TopCat.Presheaf.IsSheaf z2PresheafOfModules.presheaf
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    refine ⟨fun h ↦ ?_, ?_, ?_⟩
    · have hex : ∃ i : ι, PUnit.unit ∈ U i := Opens.mem_iSup.mp h.down
      exact sf hex.choose ⟨hex.choose_spec⟩
    · intro i
      funext hi
      have hex : ∃ j : ι, PUnit.unit ∈ U j := Opens.mem_iSup.mp (le_iSup U i hi.down)
      exact congrFun (hsf hex.choose i) ⟨⟨hex.choose_spec, hi.down⟩⟩
    · intro s hs
      funext h
      have hex : ∃ i : ι, PUnit.unit ∈ U i := Opens.mem_iSup.mp h.down
      exact congrFun (hs hex.choose) ⟨hex.choose_spec⟩

private noncomputable abbrev freeOne : SheafOfModules.{0} R :=
  SheafOfModules.free (R := R) PUnit.{1}

private noncomputable def twoMul : freeOne ⟶ freeOne :=
  𝟙 freeOne + 𝟙 freeOne

private noncomputable abbrev modZ2 : SheafOfModules.{0} R :=
  Limits.cokernel twoMul

private lemma modZ2_isQuasicoherent : modZ2.IsQuasicoherent :=
  (SheafOfModules.presentationOfIsCokernelFree twoMul (Limits.cokernel.π twoMul)
    (Limits.cokernel.condition twoMul) (Limits.cokernelIsCokernel twoMul)).isQuasicoherent

private noncomputable def z2OneSection : z2SheafOfModules.sections :=
  { val := fun _ _ ↦ (1 : Z2Ring)
    property := fun _ ↦ rfl }

private noncomputable def freeToZ2 : freeOne ⟶ z2SheafOfModules :=
  z2SheafOfModules.freeHomEquiv.symm (fun _ ↦ z2OneSection)

private lemma freeToZ2_add_self : freeToZ2 + freeToZ2 = 0 := by
  ext U x
  change (freeToZ2.val.app U x + freeToZ2.val.app U x :
    PLift (PUnit.unit ∈ U.unop) → Z2Ring) = 0
  funext h
  exact z2_two_smul ((freeToZ2.val.app U x) h)

private noncomputable def modZ2ToZ2 : modZ2 ⟶ z2SheafOfModules :=
  Limits.cokernel.desc twoMul freeToZ2 (by
    rw [twoMul, Preadditive.add_comp, Category.id_comp, freeToZ2_add_self])

private lemma freeToZ2_ne_zero : freeToZ2 ≠ 0 := by
  intro h0
  have h1 : SheafOfModules.sectionsMap freeToZ2
      (SheafOfModules.freeSection (R := R) PUnit.unit) = z2OneSection :=
    SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (M := z2SheafOfModules) (fun _ ↦ z2OneSection) PUnit.unit
  rw [h0] at h1
  have h2 : ((0 : PLift (PUnit.unit ∈ (⊤ : Opens nonSchemeSpace)) → Z2Ring) ⟨trivial⟩) =
      (1 : Z2Ring) :=
    congrFun (congrArg (fun s ↦ s.val (op ⊤)) h1) ⟨trivial⟩
  exact z2_one_ne_zero h2.symm

private lemma modZ2_not_isZero : ¬ Limits.IsZero modZ2 := by
  intro hz
  have hdesc : modZ2ToZ2 = 0 := hz.eq_of_src _ _
  have hq : freeToZ2 = 0 := by
    have hfac : Limits.cokernel.π twoMul ≫ modZ2ToZ2 = freeToZ2 := Limits.cokernel.π_desc _ _ _
    rw [← hfac, hdesc, Limits.comp_zero]
  exact freeToZ2_ne_zero hq

private lemma modZ2_two_id : 𝟙 modZ2 + 𝟙 modZ2 = 0 := by
  rw [← cancel_epi (Limits.cokernel.π twoMul)]
  rw [Preadditive.comp_add, Category.comp_id, Limits.comp_zero]
  have h : Limits.cokernel.π twoMul + Limits.cokernel.π twoMul =
      twoMul ≫ Limits.cokernel.π twoMul := by
    rw [twoMul, Preadditive.add_comp, Category.id_comp]
  rw [h, Limits.cokernel.condition]

private lemma modZ2_not_isLocallyFree : ¬ modZ2.IsLocallyFree := by
  intro hlf
  obtain ⟨q, hq⟩ := hlf.exists_isLocallyFreeData
  have hcov := q.coversTop ⊤
  rw [Opens.mem_grothendieckTopology] at hcov
  obtain ⟨V, _, ⟨i, ⟨hi⟩⟩, hxV⟩ := hcov PUnit.unit trivial
  have hXi_mem : PUnit.unit ∈ q.X i := hi.le hxV
  have hXi_top : q.X i = ⊤ := by
    ext ⟨⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hXi_mem⟩
  let U : Opens nonSchemeSpace := q.X i
  let I : Type 0 := (q.generators i).I
  have hiso : IsIso (q.generators i).π := hq.isIso i
  let e : SheafOfModules.free (R := R.over U) I ≅ modZ2.over U := asIso (q.generators i).π
  have hM_two : 𝟙 (modZ2.over U) + 𝟙 (modZ2.over U) = 0 := by
    ext W x
    exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.val.app (op W.unop.left)) modZ2_two_id) x
  have hF_two : 𝟙 (SheafOfModules.free (R := R.over U) I) +
      𝟙 (SheafOfModules.free (R := R.over U) I) = 0 := by
    have h1 : (𝟙 (SheafOfModules.free (R := R.over U) I) +
        𝟙 (SheafOfModules.free (R := R.over U) I)) ≫ e.hom = 0 := by
      rw [Preadditive.add_comp, Category.id_comp, ← Category.comp_id e.hom,
        ← Preadditive.comp_add, hM_two, Limits.comp_zero]
    rw [← cancel_mono e.hom, Limits.zero_comp]
    exact h1
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let unitU : SheafOfModules.{0} (R.over U) := SheafOfModules.unit (R.over U)
    let oneSec : unitU.sections :=
      { val := fun W ↦ (1 : (R.over U).obj.obj W)
        property := fun f ↦ by
          change (R.obj.map f.unop.left.op) 1 = 1
          exact map_one _ }
    let proj : SheafOfModules.free (R := R.over U) I ⟶ unitU :=
      unitU.freeHomEquiv.symm (fun _ ↦ oneSec)
    have hproj_two : proj + proj = 0 := by
      calc proj + proj
          = (𝟙 _ + 𝟙 _) ≫ proj := by rw [Preadditive.add_comp, Category.id_comp]
        _ = 0 := by rw [hF_two, Limits.zero_comp]
    have hsec : SheafOfModules.sectionsMap proj
        (SheafOfModules.freeSection (R := R.over U) i₀) = oneSec :=
      SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (M := unitU) (fun _ ↦ oneSec) i₀
    have hval : (oneSec.val (op (Over.mk (𝟙 U)))) + (oneSec.val (op (Over.mk (𝟙 U)))) = 0 := by
      have h1 := congrArg
        (fun φ : SheafOfModules.free (R := R.over U) I ⟶ unitU ↦
          (φ.val.app (op (Over.mk (𝟙 U))))
            ((SheafOfModules.freeSection (R := R.over U) i₀).val (op (Over.mk (𝟙 U)))))
        hproj_two
      have h2 := congrArg (fun s ↦ s.val (op (Over.mk (𝟙 U)))) hsec
      change proj.val.app (op (Over.mk (𝟙 U)))
          ((SheafOfModules.freeSection (R := R.over U) i₀).val (op (Over.mk (𝟙 U)))) +
        proj.val.app (op (Over.mk (𝟙 U)))
          ((SheafOfModules.freeSection (R := R.over U) i₀).val (op (Over.mk (𝟙 U)))) = 0 at h1
      change proj.val.app (op (Over.mk (𝟙 U)))
          ((SheafOfModules.freeSection (R := R.over U) i₀).val (op (Over.mk (𝟙 U)))) =
        oneSec.val (op (Over.mk (𝟙 U))) at h2
      rw [h2] at h1
      exact h1
    have h2z : (1 : ℤ) + (1 : ℤ) = 0 := congrFun hval ⟨hXi_mem⟩
    omega
  · have hEmpty : IsEmpty I := not_nonempty_iff.mp hI
    have hF_zero : 𝟙 (SheafOfModules.free (R := R.over U) I) = 0 := by
      apply (SheafOfModules.freeHomEquiv (SheafOfModules.free (R := R.over U) I)).injective
      funext j
      exact hEmpty.elim j
    have hM_over_zero : 𝟙 (modZ2.over U) = 0 := by
      calc 𝟙 (modZ2.over U)
          = e.inv ≫ 𝟙 _ ≫ e.hom := by simp
        _ = 0 := by rw [hF_zero, Limits.zero_comp, Limits.comp_zero]
    have hM_U_zero : ∀ x : modZ2.val.obj (op U), x = 0 := fun x ↦
      ConcreteCategory.congr_hom
        (congrArg (fun φ ↦ φ.val.app (op (Over.mk (𝟙 U)))) hM_over_zero) x
    have hM_top_zero : ∀ x : modZ2.val.obj (op ⊤), x = 0 := hXi_top ▸ hM_U_zero
    have hq0 : freeToZ2 = 0 := by
      have hfac : Limits.cokernel.π twoMul ≫ modZ2ToZ2 = freeToZ2 := Limits.cokernel.π_desc _ _ _
      rw [← hfac]
      ext W x
      by_cases hW : PUnit.unit ∈ W.unop
      · have hWtop : W = op ⊤ := by
          apply Opposite.unop_injective
          ext ⟨⟩
          exact ⟨fun _ ↦ trivial, fun _ ↦ hW⟩
        subst hWtop
        have hx0 : (Limits.cokernel.π twoMul).val.app (op ⊤) x = 0 := hM_top_zero _
        change modZ2ToZ2.val.app (op ⊤) ((Limits.cokernel.π twoMul).val.app (op ⊤) x) = 0
        rw [hx0, map_zero]
      · change ((Limits.cokernel.π twoMul ≫ modZ2ToZ2).val.app W x :
            PLift (PUnit.unit ∈ W.unop) → Z2Ring) = 0
        funext ⟨h⟩
        exact absurd h hW
    exact freeToZ2_ne_zero hq0

end OMA.S_mo_45421

theorem OMA.solution : type_of% @OMA.S_mo_45421.main :=
  ⟨OMA.S_mo_45421.nonSchemeSpace, OMA.S_mo_45421.nonSchemeSpace_not_scheme,
    OMA.S_mo_45421.modZ2, OMA.S_mo_45421.modZ2_isQuasicoherent,
    OMA.S_mo_45421.modZ2_not_isZero, OMA.S_mo_45421.modZ2_not_isLocallyFree⟩
