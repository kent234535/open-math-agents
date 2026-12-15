import OMAStatements.S_mo_477612

open CategoryTheory OMA.S_mo_477612

private lemma rqc_adjunction
    {DX DqcX DY DqcY : Type*}
    [Category DX] [Category DqcX] [Category DY] [Category DqcY]
    (iX : DqcX ⥤ DX) (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY)
    [iX.Full] [iX.Faithful] (adjY : iY ⊣ QY)
    (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (adjΔ : Lstar ⊣ Rpush)
    (Lqc : DqcY ⥤ DqcX) (commL : iY ⋙ Lstar ≅ Lqc ⋙ iX) :
    Nonempty (Lqc ⊣ iX ⋙ Rpush ⋙ QY) := by
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun G F =>
        { toFun := fun φ =>
            adjY.homEquiv G (Rpush.obj (iX.obj F))
              (adjΔ.homEquiv (iY.obj G) (iX.obj F) (commL.hom.app G ≫ iX.map φ))
          invFun := fun ψ =>
            iX.preimage
              (commL.inv.app G ≫
                (adjΔ.homEquiv (iY.obj G) (iX.obj F)).symm
                  ((adjY.homEquiv G (Rpush.obj (iX.obj F))).symm ψ))
          left_inv := fun φ => by
            apply iX.map_injective
            simp
          right_inv := fun ψ => by
            simp }
      homEquiv_naturality_left_symm := fun {G' G F} g ψ => by
        apply iX.map_injective
        simp only [Equiv.coe_fn_symm_mk, Functor.map_comp, iX.map_preimage]
        rw [Adjunction.homEquiv_naturality_left_symm,
          Adjunction.homEquiv_naturality_left_symm]
        have hnat := commL.inv.naturality g
        simp only [Functor.comp_obj, Functor.comp_map] at hnat
        rw [← Category.assoc, ← hnat, Category.assoc]
      homEquiv_naturality_right := fun {G F F'} φ h => by
        simp only [Equiv.coe_fn_mk, Functor.comp_obj, Functor.comp_map, Functor.map_comp]
        rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
          Adjunction.homEquiv_naturality_right] }⟩

private lemma coreflection_map_counit_eq_counit
    {DY DqcY : Type*} [Category DY] [Category DqcY]
    {iY : DqcY ⥤ DY} {QY : DY ⥤ DqcY} [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
    (M : DY) :
    iY.map (QY.map (adjY.counit.app M)) = adjY.counit.app (iY.obj (QY.obj M)) := by
  have : IsIso (iY.map (adjY.unit.app (QY.obj M))) := inferInstance
  apply (cancel_epi (iY.map (adjY.unit.app (QY.obj M)))).mp
  rw [← Functor.map_comp, adjY.right_triangle_components M]
  simp [adjY.left_triangle_components]

private lemma coherator_commutation_iso
    {DX DqcX DY DqcY : Type*}
    [Category DX] [Category DqcX] [Category DY] [Category DqcY]
    (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) [iX.Full] [iX.Faithful] (adjX : iX ⊣ QX)
    (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
    (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY)
    (Lqc : DqcY ⥤ DqcX) (commL : iY ⋙ Lstar ≅ Lqc ⋙ iX)
    (θ : Lstar ⋙ QX ⟶ QY ⋙ Lqc)
    (hθ : ∀ M : DY,
      iX.map (θ.app M) ≫ commL.inv.app (QY.obj M) ≫ Lstar.map (adjY.counit.app M) =
        adjX.counit.app (Lstar.obj M))
    (F : DqcX)
    (hF : iX.essImage (Lstar.obj (Rpush.obj (iX.obj F)))) :
    IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F)))) := by
  set M : DY := Rpush.obj (iX.obj F)
  set N : DY := iY.obj (QY.obj M)
  have : IsIso (adjX.counit.app (Lstar.obj M)) :=
    adjX.isIso_counit_app_iff_mem_essImage.mpr hF
  have : IsIso (adjX.counit.app (Lstar.obj N)) :=
    adjX.isIso_counit_app_of_iso (commL.app (QY.obj M))
  let invC : Lstar.obj M ⟶ Lstar.obj N :=
    inv (adjX.counit.app (Lstar.obj M)) ≫ iX.map (θ.app M) ≫ commL.inv.app (QY.obj M)
  refine ⟨⟨invC, ?_, ?_⟩⟩
  · apply (cancel_epi (adjX.counit.app (Lstar.obj N))).mp
    have hrhs : adjX.counit.app (Lstar.obj N) ≫ 𝟙 (Lstar.obj N) = adjX.counit.app (Lstar.obj N) :=
      Category.comp_id _
    change adjX.counit.app (Lstar.obj N) ≫ Lstar.map (adjY.counit.app M) ≫ invC =
      adjX.counit.app (Lstar.obj N) ≫ 𝟙 (Lstar.obj N)
    rw [hrhs, ← Category.assoc]
    have hnatX := adjX.counit.naturality (Lstar.map (adjY.counit.app M))
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnatX
    rw [← hnatX, Category.assoc]
    dsimp only [invC]
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp]
    have hnatθ := θ.naturality (adjY.counit.app M)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnatθ
    rw [hnatθ, Functor.map_comp, Category.assoc]
    have hnatC := commL.inv.naturality (QY.map (adjY.counit.app M))
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnatC
    rw [hnatC, coreflection_map_counit_eq_counit adjY M]
    exact hθ N
  · dsimp only [invC]
    rw [Category.assoc, Category.assoc, hθ M, IsIso.inv_hom_id]

private lemma counterexample_general :
    ∃ (DX DqcX DY DqcY : Type 1)
      (_ : Category.{0} DX) (_ : Category.{0} DqcX)
      (_ : Category.{0} DY) (_ : Category.{0} DqcY)
      (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) (_ : iX.Full) (_ : iX.Faithful) (_ : iX ⊣ QX)
      (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) (_ : iY.Full) (_ : iY.Faithful) (adjY : iY ⊣ QY)
      (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (_ : Lstar ⊣ Rpush)
      (Lqc : DqcY ⥤ DqcX) (_ : iY ⋙ Lstar ≅ Lqc ⋙ iX)
      (F : DqcX),
      iX.essImage (Lstar.obj (Rpush.obj (iX.obj F))) ∧
        ¬ IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F)))) := by
  let instProdCat : Category.{0} (Type × Type) :=
    { Hom := fun A B => (A.1 ⟶ B.1) × (A.2 ⟶ B.2)
      id := fun _ => (𝟙 _, 𝟙 _)
      comp := fun f g => (f.1 ≫ g.1, f.2 ≫ g.2)
      id_comp := fun f => Prod.ext (Category.id_comp f.1) (Category.id_comp f.2)
      comp_id := fun f => Prod.ext (Category.comp_id f.1) (Category.comp_id f.2)
      assoc := fun f g h => Prod.ext (Category.assoc f.1 g.1 h.1) (Category.assoc f.2 g.2 h.2) }
  let iY : @Functor Type _ (Type × Type) instProdCat :=
    { obj := fun A => (A, PEmpty)
      map := fun f => (f, 𝟙 PEmpty)
      map_id := fun _ => rfl
      map_comp := fun _ _ => Prod.ext rfl (Category.comp_id (𝟙 PEmpty)).symm }
  let QY : @Functor (Type × Type) instProdCat Type _ :=
    { obj := fun A => A.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hFullY : @Functor.Full Type _ (Type × Type) instProdCat iY :=
    { map_surjective := fun {A B} f =>
        ⟨f.1, Prod.ext rfl (by ext x; exact PEmpty.elim x)⟩ }
  have hFaithY : @Functor.Faithful Type _ (Type × Type) instProdCat iY :=
    { map_injective := fun h => congrArg Prod.fst h }
  let adjY : @Adjunction Type _ (Type × Type) instProdCat iY QY :=
    @Adjunction.mkOfHomEquiv Type _ (Type × Type) instProdCat iY QY
      { homEquiv := fun A B =>
          { toFun := fun f => f.1
            invFun := fun g => (g, TypeCat.ofHom PEmpty.elim)
            left_inv := fun f => Prod.ext rfl (by ext x; exact PEmpty.elim x)
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := fun _ _ =>
          Prod.ext rfl (by ext x; exact PEmpty.elim x)
        homEquiv_naturality_right := fun _ _ => rfl }
  let Lstar : @Functor (Type × Type) instProdCat Type _ :=
    { obj := fun A => A.1 ⊕ A.2
      map := fun f => TypeCat.ofHom (Sum.map f.1 f.2)
      map_id := fun _ => by ext s; cases s <;> rfl
      map_comp := fun _ _ => by ext s; cases s <;> rfl }
  let Rpush : @Functor Type _ (Type × Type) instProdCat :=
    { obj := fun X => (X, X)
      map := fun f => (f, f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let adjΔ : @Adjunction (Type × Type) instProdCat Type _ Lstar Rpush :=
    @Adjunction.mkOfHomEquiv (Type × Type) instProdCat Type _ Lstar Rpush
      { homEquiv := fun A X =>
          { toFun := fun h =>
              (TypeCat.ofHom (fun a => h (Sum.inl a)), TypeCat.ofHom (fun b => h (Sum.inr b)))
            invFun := fun p => TypeCat.ofHom (Sum.elim p.1 p.2)
            left_inv := fun h => by ext s; cases s <;> rfl
            right_inv := fun p => Prod.ext (by ext _; rfl) (by ext _; rfl) }
        homEquiv_naturality_left_symm := fun _ _ => by ext s; cases s <;> rfl
        homEquiv_naturality_right := fun _ _ => Prod.ext (by ext _; rfl) (by ext _; rfl) }
  let commL : @Iso (Type ⥤ Type) _ (iY ⋙ Lstar) (𝟭 Type ⋙ 𝟭 Type) :=
    NatIso.ofComponents
      (fun A =>
        { hom := TypeCat.ofHom (Sum.elim id PEmpty.elim)
          inv := TypeCat.ofHom Sum.inl
          hom_inv_id := by
            ext s
            cases s with
            | inl _ => rfl
            | inr e => exact PEmpty.elim e
          inv_hom_id := by ext _; rfl })
      (fun _ => by
        ext s
        cases s with
        | inl _ => rfl
        | inr e => exact PEmpty.elim e)
  refine ⟨Type, Type, Type × Type, Type,
    inferInstance, inferInstance, instProdCat, inferInstance,
    𝟭 Type, 𝟭 Type, inferInstance, inferInstance, Adjunction.id,
    iY, QY, hFullY, hFaithY, adjY,
    Lstar, Rpush, adjΔ, 𝟭 Type, commL, PUnit, ?_, ?_⟩
  · exact ⟨PUnit ⊕ PUnit, ⟨Iso.refl _⟩⟩
  · intro hIso
    have hsurj := congrArg
      (fun k : (PUnit ⊕ PUnit ⟶ PUnit ⊕ PUnit) => k (Sum.inr PUnit.unit))
      hIso.inv_hom_id
    change Lstar.map (adjY.counit.app (PUnit, PUnit))
      (inv (Lstar.map (adjY.counit.app (PUnit, PUnit))) (Sum.inr PUnit.unit)) =
      Sum.inr PUnit.unit at hsurj
    cases h : inv (Lstar.map (adjY.counit.app (PUnit, PUnit))) (Sum.inr PUnit.unit) with
    | inl u =>
        rw [h] at hsurj
        have hEq : Sum.inl u = (Sum.inr PUnit.unit : PUnit ⊕ PUnit) := hsurj
        cases hEq
    | inr e =>
        exact PEmpty.elim e

private lemma diagonal_base_change_and_qcqs
    {C : Type*} [Category C]
    {X Y S XXS YYS XXY : C}
    (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⟶ Y)
    (πX₁ πX₂ : XXS ⟶ X) (πY₁ πY₂ : YYS ⟶ Y) (ρ₁ ρ₂ : XXY ⟶ X)
    (fxf : XXS ⟶ YYS) (ι : XXY ⟶ XXS) (q : XXY ⟶ Y)
    (ΔXS : X ⟶ XXS) (ΔYS : Y ⟶ YYS) (ΔXY : X ⟶ XXY)
    (qc qs : MorphismProperty C)
    (hXXS : IsPullbackSquare πX₁ πX₂ pX pX)
    (hYYS : IsPullbackSquare πY₁ πY₂ pY pY)
    (hXXY : IsPullbackSquare ρ₁ ρ₂ f f)
    (hfxf₁ : fxf ≫ πY₁ = πX₁ ≫ f)
    (hfxf₂ : fxf ≫ πY₂ = πX₂ ≫ f)
    (hι₁ : ι ≫ πX₁ = ρ₁)
    (hι₂ : ι ≫ πX₂ = ρ₂)
    (hq : q = ρ₁ ≫ f)
    (hΔXS₁ : ΔXS ≫ πX₁ = 𝟙 X)
    (hΔXS₂ : ΔXS ≫ πX₂ = 𝟙 X)
    (hΔYS₁ : ΔYS ≫ πY₁ = 𝟙 Y)
    (hΔYS₂ : ΔYS ≫ πY₂ = 𝟙 Y)
    (hΔXY₁ : ΔXY ≫ ρ₁ = 𝟙 X)
    (hΔXY₂ : ΔXY ≫ ρ₂ = 𝟙 X)
    (hqs_pb : ∀ {P A B Z : C} {top : P ⟶ A} {left : P ⟶ B} {right : A ⟶ Z} {bot : B ⟶ Z},
      IsPullbackSquare top left right bot → qs right → qs left)
    (hcancel : ∀ {A B D : C} (u : A ⟶ B) (v : B ⟶ D), qc (u ≫ v) → qs v → qc u)
    (hΔYS_qs : qs ΔYS) (hΔXS_qc : qc ΔXS) (hΔXY_qs : qs ΔXY) :
    IsPullbackSquare q ι ΔYS fxf ∧ ΔXY ≫ ι = ΔXS ∧ qc ΔXY ∧ qs ΔXY := by
  have hpb : IsPullbackSquare q ι ΔYS fxf := by
    refine ⟨?_, ?_⟩
    · have hcompat : (ρ₁ ≫ f) ≫ pY = (ρ₁ ≫ f) ≫ pY := rfl
      rcases hYYS.2 (ρ₁ ≫ f) (ρ₁ ≫ f) hcompat with ⟨w, _, hw_uniq⟩
      have h1 : q ≫ ΔYS = w := hw_uniq (q ≫ ΔYS)
        ⟨by rw [Category.assoc, hΔYS₁, Category.comp_id, hq],
         by rw [Category.assoc, hΔYS₂, Category.comp_id, hq]⟩
      have h2 : ι ≫ fxf = w := hw_uniq (ι ≫ fxf)
        ⟨by rw [Category.assoc, hfxf₁, ← Category.assoc, hι₁],
         by rw [Category.assoc, hfxf₂, ← Category.assoc, hι₂, ← hXXY.1]⟩
      exact h1.trans h2.symm
    · intro W u v huv
      have hv₁ : (v ≫ πX₁) ≫ f = u := by
        rw [Category.assoc, ← hfxf₁, ← Category.assoc, ← huv, Category.assoc, hΔYS₁, Category.comp_id]
      have hv₂ : (v ≫ πX₂) ≫ f = u := by
        rw [Category.assoc, ← hfxf₂, ← Category.assoc, ← huv, Category.assoc, hΔYS₂, Category.comp_id]
      rcases hXXY.2 (v ≫ πX₁) (v ≫ πX₂) (hv₁.trans hv₂.symm) with ⟨w, ⟨hw₁, hw₂⟩, hw_uniq⟩
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · rw [hq, ← Category.assoc, hw₁, hv₁]
      · have hv_compat : (v ≫ πX₁) ≫ pX = (v ≫ πX₂) ≫ pX := by
          rw [Category.assoc, hXXS.1, ← Category.assoc]
        rcases hXXS.2 (v ≫ πX₁) (v ≫ πX₂) hv_compat with ⟨z, _, hz_uniq⟩
        have h1 : w ≫ ι = z := hz_uniq (w ≫ ι)
          ⟨by rw [Category.assoc, hι₁, hw₁], by rw [Category.assoc, hι₂, hw₂]⟩
        have h2 : v = z := hz_uniq v ⟨rfl, rfl⟩
        exact h1.trans h2.symm
      · intro w' ⟨_, hw'ι⟩
        apply hw_uniq w'
        exact ⟨by rw [← hι₁, ← Category.assoc, hw'ι], by rw [← hι₂, ← Category.assoc, hw'ι]⟩
  have hfac : ΔXY ≫ ι = ΔXS := by
    rcases hXXS.2 (𝟙 X) (𝟙 X) rfl with ⟨z, _, hz_uniq⟩
    have h1 : ΔXY ≫ ι = z := hz_uniq (ΔXY ≫ ι)
      ⟨by rw [Category.assoc, hι₁, hΔXY₁], by rw [Category.assoc, hι₂, hΔXY₂]⟩
    have h2 : ΔXS = z := hz_uniq ΔXS ⟨hΔXS₁, hΔXS₂⟩
    exact h1.trans h2.symm
  have hι_qs : qs ι := hqs_pb hpb hΔYS_qs
  have hΔXY_qc : qc ΔXY := hcancel ΔXY ι (hfac.symm ▸ hΔXS_qc) hι_qs
  exact ⟨hpb, hfac, hΔXY_qc, hΔXY_qs⟩

theorem OMA.solution : type_of% @OMA.S_mo_477612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro DX DqcX DY DqcY _ _ _ _ iX iY QY _ _ adjY Lstar Rpush adjΔ Lqc commL
    exact rqc_adjunction iX iY QY adjY Lstar Rpush adjΔ Lqc commL
  · intro DX DqcX DY DqcY _ _ _ _ iX QX _ _ adjX iY QY _ _ adjY Lstar Rpush Lqc commL θ hθ F hF
    exact coherator_commutation_iso iX QX adjX iY QY adjY Lstar Rpush Lqc commL θ hθ F hF
  · intro DX DqcX DY DqcY _ _ _ _ iX iY QY _ _ adjY Lstar Rpush F hF
    have : IsIso (adjY.counit.app (Rpush.obj (iX.obj F))) :=
      adjY.isIso_counit_app_iff_mem_essImage.mpr hF
    exact ⟨inferInstance, inferInstance⟩
  · exact counterexample_general
  · intro C _ X Y S XXS YYS XXY pX pY f πX₁ πX₂ πY₁ πY₂ ρ₁ ρ₂ fxf ι q ΔXS ΔYS ΔXY qc qs
      hXXS hYYS hXXY hfxf₁ hfxf₂ hι₁ hι₂ hq hΔXS₁ hΔXS₂ hΔYS₁ hΔYS₂ hΔXY₁ hΔXY₂
      hqs_pb hcancel hΔYS_qs hΔXS_qc hΔXY_qs
    exact diagonal_base_change_and_qcqs pX pY f πX₁ πX₂ πY₁ πY₂ ρ₁ ρ₂ fxf ι q ΔXS ΔYS ΔXY qc qs
      hXXS hYYS hXXY hfxf₁ hfxf₂ hι₁ hι₂ hq hΔXS₁ hΔXS₂ hΔYS₁ hΔYS₂ hΔXY₁ hΔXY₂
      hqs_pb hcancel hΔYS_qs hΔXS_qc hΔXY_qs
