import OMAStatements.S_mo_417789

/-!
# Proof of MathOverflow 417789: Relative completion of a cocomplete category

Complete proof of `OMA.S_mo_417789.main`:
1. Bicompleteness of `(C ⥤ Type 0)ᵒᵖ`.
2. Full faithfulness, cocontinuity (`PreservesColimits`), and colimit reflection
   (`ReflectsColimits`) of `j = coyoneda.rightOp : C ⥤ (C ⥤ Type 0)ᵒᵖ`.
3. Canonical small-limit density of `j`: every `X : (C ⥤ Type 0)ᵒᵖ` is the limit of
   `CategoryOfElements.π X.unop ⋙ j`.
4. Existence of an extension `F' : (C ⥤ Type 0)ᵒᵖ ⥤ D` with `j ⋙ F' ≅ F` for any complete
   category `D`, and uniqueness up to natural isomorphism `G₁ ≅ G₂` for any two limit-preserving
   extensions of `F` along `j`.
-/

namespace MO417789Proof

open OMA.S_mo_417789 CategoryTheory CategoryTheory.Limits Opposite

/-!
## Section 1: Bicompleteness, Full Faithfulness, and Cocontinuity
-/

section BasicProperties

private theorem bicomplete (C : Type 0) [SmallCategory C] :
    HasLimits (C ⥤ Type 0)ᵒᵖ ∧ HasColimits (C ⥤ Type 0)ᵒᵖ :=
  ⟨inferInstance, inferInstance⟩

private theorem embedding_properties (C : Type 0) [SmallCategory C] :
    Nonempty (relativeCompletionEmbedding C).FullyFaithful ∧
    PreservesColimits (relativeCompletionEmbedding C) ∧
    ReflectsColimits (relativeCompletionEmbedding C) := by
  have hff : (relativeCompletionEmbedding C).FullyFaithful := Coyoneda.fullyFaithful.rightOp
  have hpres : PreservesColimits (relativeCompletionEmbedding C) :=
    preservesColimitsOfSize_rightOp coyoneda
  have hrefl : ReflectsColimits (relativeCompletionEmbedding C) :=
    { reflectsColimitsOfShape := fun {J} _ =>
        { reflectsColimit := fun {K} =>
            { reflects := fun {c} hc =>
                ⟨{ desc := fun s => hff.preimage (hc.desc ((relativeCompletionEmbedding C).mapCocone s))
                   fac := fun s j => hff.map_injective (by
                     simp only [Functor.map_comp, hff.map_preimage]
                     exact hc.fac ((relativeCompletionEmbedding C).mapCocone s) j)
                   uniq := fun s m hm => hff.map_injective (by
                     rw [hff.map_preimage]
                     exact hc.uniq ((relativeCompletionEmbedding C).mapCocone s)
                       ((relativeCompletionEmbedding C).map m) fun j => by
                         dsimp only [Functor.mapCocone_ι_app]
                         rw [← Functor.map_comp, hm j]) }⟩ } } }
  exact ⟨⟨hff⟩, hpres, hrefl⟩

end BasicProperties

/-!
## Section 2: Canonical Small-Limit Density of `j = coyoneda.rightOp`
-/

section Density

private def mapElements {C : Type 0} [SmallCategory C] {P Q : C ⥤ Type 0} (η : P ⟶ Q) :
    P.Elements ⥤ Q.Elements where
  obj p := ⟨p.1, η.app p.1 p.2⟩
  map {p q} f := ⟨f.1, by
    change Q.map f.1 (η.app p.1 p.2) = η.app q.1 q.2
    rw [← NatTrans.naturality_apply η f.1 p.2, f.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def densityCone {C : Type 0} [SmallCategory C] (X : (C ⥤ Type 0)ᵒᵖ) :
    Cone (CategoryOfElements.π X.unop ⋙ relativeCompletionEmbedding C) where
  pt := X
  π :=
    { app := fun p => (coyonedaEquiv.symm p.2).op
      naturality := fun {p q} f => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Functor.comp_obj, Functor.comp_map, relativeCompletionEmbedding, Functor.rightOp_map]
        apply Quiver.Hom.unop_inj
        ext d g
        change X.unop.map g q.2 = X.unop.map (f.1 ≫ g) p.2
        have hcomp : X.unop.map (f.1 ≫ g) p.2 = X.unop.map g (X.unop.map f.1 p.2) :=
          Functor.map_comp_apply X.unop f.1 g p.2
        have hf : X.unop.map f.1 p.2 = q.2 := f.2
        exact (hcomp.trans (congrArg (X.unop.map g) hf)).symm }

private def densityIsLimit {C : Type 0} [SmallCategory C] (X : (C ⥤ Type 0)ᵒᵖ) :
    IsLimit (densityCone X) where
  lift s :=
    (show X.unop ⟶ s.pt.unop from
      { app := fun c => TypeCat.ofHom fun x => coyonedaEquiv (s.π.app ⟨c, x⟩).unop
        naturality := fun {c d} f => by
          ext x
          let p : X.unop.Elements := ⟨c, x⟩
          let q : X.unop.Elements := ⟨d, X.unop.map f x⟩
          let fel : p ⟶ q := ⟨f, rfl⟩
          have hw := congrArg Quiver.Hom.unop (s.w fel)
          have hwd := congrArg (fun (α : coyoneda.obj (op d) ⟶ s.pt.unop) => α.app d (𝟙 d)) hw
          have hnat := NatTrans.naturality_apply (s.π.app p).unop f (𝟙 c)
          change ((s.π.app q).unop.app d) (𝟙 d) =
            s.pt.unop.map f (((s.π.app p).unop.app c) (𝟙 c))
          have hwd' : ((s.π.app p).unop.app d) (f ≫ 𝟙 d) = ((s.π.app q).unop.app d) (𝟙 d) := hwd
          erw [Category.comp_id] at hwd'
          have hnat' : ((s.π.app p).unop.app d) (𝟙 c ≫ f) =
              s.pt.unop.map f (((s.π.app p).unop.app c) (𝟙 c)) := hnat
          erw [Category.id_comp] at hnat'
          rw [← hwd', hnat'] }).op
  fac s p := by
    apply Quiver.Hom.unop_inj
    ext d g
    let q : X.unop.Elements := ⟨d, X.unop.map g p.2⟩
    let gel : p ⟶ q := ⟨g, rfl⟩
    have hw := congrArg Quiver.Hom.unop (s.w gel)
    have hwd := congrArg (fun (α : coyoneda.obj (op d) ⟶ s.pt.unop) => α.app d (𝟙 d)) hw
    have hwd' : ((s.π.app p).unop.app d) (g ≫ 𝟙 d) = ((s.π.app q).unop.app d) (𝟙 d) := hwd
    erw [Category.comp_id] at hwd'
    change ((s.π.app q).unop.app d) (𝟙 d) = ((s.π.app p).unop.app d) g
    exact hwd'.symm
  uniq s m hm := by
    apply Quiver.Hom.unop_inj
    ext c x
    let x' : X.unop.obj c := x
    let p : X.unop.Elements := ⟨c, x'⟩
    have hmx := congrArg Quiver.Hom.unop (hm p)
    have hmc := congrArg (fun (α : coyoneda.obj (op c) ⟶ s.pt.unop) => α.app c (𝟙 c)) hmx
    have hmc' : m.unop.app c (X.unop.map (𝟙 c) x') = ((s.π.app p).unop.app c) (𝟙 c) := hmc
    rw [Functor.map_id_apply] at hmc'
    exact hmc'

private theorem density_theorem (C : Type 0) [SmallCategory C] (X : (C ⥤ Type 0)ᵒᵖ) :
    ∃ c : Cone (CategoryOfElements.π X.unop ⋙ relativeCompletionEmbedding C),
      c.pt = X ∧ Nonempty (IsLimit c) :=
  ⟨densityCone X, rfl, ⟨densityIsLimit X⟩⟩

private theorem densityCone_comp_map {C : Type 0} [SmallCategory C]
    {X Y : (C ⥤ Type 0)ᵒᵖ} (f : X ⟶ Y) (q : Y.unop.Elements) :
    f ≫ (densityCone Y).π.app q = (densityCone X).π.app ((mapElements f.unop).obj q) := by
  apply Quiver.Hom.unop_inj
  ext d g
  change f.unop.app d (Y.unop.map g q.2) = X.unop.map g (f.unop.app q.1 q.2)
  exact NatTrans.naturality_apply f.unop g q.2

end Density

/-!
## Section 3: Universal Extension and Uniqueness along `j`
-/

section UniversalProperty

private noncomputable def extendFunctor {C : Type 0} [SmallCategory C]
    {D : Type 0} [Category.{0} D] [HasLimits D] (F : C ⥤ D) :
    (C ⥤ Type 0)ᵒᵖ ⥤ D where
  obj X := limit (CategoryOfElements.π X.unop ⋙ F)
  map {X Y} f :=
    limit.lift (CategoryOfElements.π Y.unop ⋙ F)
      { pt := limit (CategoryOfElements.π X.unop ⋙ F)
        π :=
          { app := fun q => limit.π (CategoryOfElements.π X.unop ⋙ F) ((mapElements f.unop).obj q)
            naturality := fun {q₁ q₂} g => by
              dsimp only [Functor.const_obj_map]
              erw [Category.id_comp]
              exact (limit.w (CategoryOfElements.π X.unop ⋙ F) ((mapElements f.unop).map g)).symm } }
  map_id X := by
    apply limit.hom_ext
    intro q
    simp only [limit.lift_π, Category.id_comp]
    rfl
  map_comp {X Y Z} f g := by
    apply limit.hom_ext
    intro q
    simp only [Category.assoc, limit.lift_π]
    erw [limit.lift_π]
    rfl

private noncomputable def extendIso {C : Type 0} [SmallCategory C]
    {D : Type 0} [Category.{0} D] [HasLimits D] (F : C ⥤ D) :
    relativeCompletionEmbedding C ⋙ extendFunctor F ≅ F :=
  NatIso.ofComponents
    (fun c =>
      { hom := limit.π (CategoryOfElements.π (coyoneda.obj (op c)) ⋙ F) ⟨c, 𝟙 c⟩
        inv := limit.lift (CategoryOfElements.π (coyoneda.obj (op c)) ⋙ F)
          { pt := F.obj c
            π :=
              { app := fun p => F.map p.2
                naturality := fun {p₁ p₂} g => by
                  dsimp only [Functor.const_obj_map]
                  erw [Category.id_comp]
                  change F.map p₂.2 = F.map p₁.2 ≫ F.map g.1
                  have hcomp : F.map p₁.2 ≫ F.map g.1 = F.map (p₁.2 ≫ g.1) := (F.map_comp _ _).symm
                  have hg : p₁.2 ≫ g.1 = p₂.2 := g.2
                  exact (hcomp.trans (congrArg F.map hg)).symm } }
        hom_inv_id := by
          apply limit.hom_ext
          intro p
          erw [Category.assoc, limit.lift_π, Category.id_comp]
          let p0 : (coyoneda.obj (op c)).Elements := ⟨c, 𝟙 c⟩
          let pel : p0 ⟶ p :=
            ⟨p.2, by
              change 𝟙 c ≫ p.2 = p.2
              exact Category.id_comp p.2⟩
          exact limit.w (CategoryOfElements.π (coyoneda.obj (op c)) ⋙ F) pel
        inv_hom_id := by
          erw [limit.lift_π]
          exact F.map_id c })
    (fun {c d} f => by
      dsimp only [Functor.comp_obj, Functor.comp_map, extendFunctor, relativeCompletionEmbedding,
        Functor.rightOp_obj, Functor.rightOp_map]
      erw [limit.lift_π]
      let p0 : (coyoneda.obj (op c)).Elements := ⟨c, 𝟙 c⟩
      let fel : p0 ⟶ ((mapElements (coyoneda.map f.op)).obj ⟨d, 𝟙 d⟩) :=
        ⟨f, by
          change 𝟙 c ≫ f = f ≫ 𝟙 d
          rw [Category.id_comp, Category.comp_id]⟩
      exact (limit.w (CategoryOfElements.π (coyoneda.obj (op c)) ⋙ F) fel).symm)

private noncomputable def uniqueContinuousExtension {C : Type 0} [SmallCategory C]
    {D : Type 0} [Category.{0} D] (F : C ⥤ D)
    (G₁ G₂ : (C ⥤ Type 0)ᵒᵖ ⥤ D) [PreservesLimits G₁] [PreservesLimits G₂]
    (α : relativeCompletionEmbedding C ⋙ G₁ ≅ F)
    (β : relativeCompletionEmbedding C ⋙ G₂ ≅ F) :
    G₁ ≅ G₂ := by
  let e : relativeCompletionEmbedding C ⋙ G₁ ≅ relativeCompletionEmbedding C ⋙ G₂ := α ≪≫ β.symm
  let h1 (X : (C ⥤ Type 0)ᵒᵖ) : IsLimit (G₁.mapCone (densityCone X)) :=
    isLimitOfPreserves G₁ (densityIsLimit X)
  let h2 (X : (C ⥤ Type 0)ᵒᵖ) : IsLimit (G₂.mapCone (densityCone X)) :=
    isLimitOfPreserves G₂ (densityIsLimit X)
  let cone12 (X : (C ⥤ Type 0)ᵒᵖ) :
      Cone ((CategoryOfElements.π X.unop ⋙ relativeCompletionEmbedding C) ⋙ G₂) :=
    { pt := G₁.obj X
      π :=
        { app := fun p =>
            G₁.map ((densityCone X).π.app p) ≫ e.hom.app ((CategoryOfElements.π X.unop).obj p)
          naturality := fun {p q} g => by
            dsimp only [Functor.const_obj_map]
            erw [Category.id_comp]
            have hnat : e.hom.app ((CategoryOfElements.π X.unop).obj p) ≫
                G₂.map ((relativeCompletionEmbedding C).map ((CategoryOfElements.π X.unop).map g)) =
                G₁.map ((relativeCompletionEmbedding C).map ((CategoryOfElements.π X.unop).map g)) ≫
                e.hom.app ((CategoryOfElements.π X.unop).obj q) :=
              (e.hom.naturality ((CategoryOfElements.π X.unop).map g)).symm
            change G₁.map ((densityCone X).π.app q) ≫ e.hom.app ((CategoryOfElements.π X.unop).obj q) =
              (G₁.map ((densityCone X).π.app p) ≫ e.hom.app ((CategoryOfElements.π X.unop).obj p)) ≫
                G₂.map ((relativeCompletionEmbedding C).map ((CategoryOfElements.π X.unop).map g))
            rw [Category.assoc, hnat, ← Category.assoc, ← G₁.map_comp]
            erw [(densityCone X).w g] } }
  let cone21 (X : (C ⥤ Type 0)ᵒᵖ) :
      Cone ((CategoryOfElements.π X.unop ⋙ relativeCompletionEmbedding C) ⋙ G₁) :=
    { pt := G₂.obj X
      π :=
        { app := fun p =>
            G₂.map ((densityCone X).π.app p) ≫ e.inv.app ((CategoryOfElements.π X.unop).obj p)
          naturality := fun {p q} g => by
            dsimp only [Functor.const_obj_map]
            erw [Category.id_comp]
            have hnat : e.inv.app ((CategoryOfElements.π X.unop).obj p) ≫
                G₁.map ((relativeCompletionEmbedding C).map ((CategoryOfElements.π X.unop).map g)) =
                G₂.map ((relativeCompletionEmbedding C).map ((CategoryOfElements.π X.unop).map g)) ≫
                e.inv.app ((CategoryOfElements.π X.unop).obj q) :=
              (e.inv.naturality ((CategoryOfElements.π X.unop).map g)).symm
            change G₂.map ((densityCone X).π.app q) ≫ e.inv.app ((CategoryOfElements.π X.unop).obj q) =
              (G₂.map ((densityCone X).π.app p) ≫ e.inv.app ((CategoryOfElements.π X.unop).obj p)) ≫
                G₁.map ((relativeCompletionEmbedding C).map ((CategoryOfElements.π X.unop).map g))
            rw [Category.assoc, hnat, ← Category.assoc, ← G₂.map_comp]
            erw [(densityCone X).w g] } }
  let φ12 (X : (C ⥤ Type 0)ᵒᵖ) : G₁.obj X ⟶ G₂.obj X := (h2 X).lift (cone12 X)
  let φ21 (X : (C ⥤ Type 0)ᵒᵖ) : G₂.obj X ⟶ G₁.obj X := (h1 X).lift (cone21 X)
  have hfac1 (X : (C ⥤ Type 0)ᵒᵖ) (p : X.unop.Elements) :
      φ21 X ≫ G₁.map ((densityCone X).π.app p) =
      G₂.map ((densityCone X).π.app p) ≫ e.inv.app ((CategoryOfElements.π X.unop).obj p) :=
    (h1 X).fac (cone21 X) p
  have hfac2 (X : (C ⥤ Type 0)ᵒᵖ) (p : X.unop.Elements) :
      φ12 X ≫ G₂.map ((densityCone X).π.app p) =
      G₁.map ((densityCone X).π.app p) ≫ e.hom.app ((CategoryOfElements.π X.unop).obj p) :=
    (h2 X).fac (cone12 X) p
  refine NatIso.ofComponents
    (fun X =>
      { hom := φ12 X
        inv := φ21 X
        hom_inv_id := by
          apply (h1 X).hom_ext
          intro p
          change (φ12 X ≫ φ21 X) ≫ G₁.map ((densityCone X).π.app p) =
            𝟙 (G₁.obj X) ≫ G₁.map ((densityCone X).π.app p)
          erw [Category.id_comp, Category.assoc, hfac1 X p, ← Category.assoc, hfac2 X p,
            Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
          rfl
        inv_hom_id := by
          apply (h2 X).hom_ext
          intro p
          change (φ21 X ≫ φ12 X) ≫ G₂.map ((densityCone X).π.app p) =
            𝟙 (G₂.obj X) ≫ G₂.map ((densityCone X).π.app p)
          erw [Category.id_comp, Category.assoc, hfac2 X p, ← Category.assoc, hfac1 X p,
            Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
          rfl })
    (fun {X Y} f => by
      apply (h2 Y).hom_ext
      intro q
      change (G₁.map f ≫ φ12 Y) ≫ G₂.map ((densityCone Y).π.app q) =
        (φ12 X ≫ G₂.map f) ≫ G₂.map ((densityCone Y).π.app q)
      erw [Category.assoc, hfac2 Y q, ← Category.assoc, ← G₁.map_comp, densityCone_comp_map f q,
        Category.assoc, ← G₂.map_comp, densityCone_comp_map f q, hfac2 X ((mapElements f.unop).obj q)]
      rfl)

private theorem universal_property (C : Type 0) [SmallCategory C]
    (D : Type 0) [Category.{0} D] [HasLimits D] (F : C ⥤ D) :
    (∃ F' : (C ⥤ Type 0)ᵒᵖ ⥤ D, Nonempty (relativeCompletionEmbedding C ⋙ F' ≅ F)) ∧
    (∀ (G₁ G₂ : (C ⥤ Type 0)ᵒᵖ ⥤ D) [PreservesLimits G₁] [PreservesLimits G₂],
      Nonempty (relativeCompletionEmbedding C ⋙ G₁ ≅ F) →
      Nonempty (relativeCompletionEmbedding C ⋙ G₂ ≅ F) →
      Nonempty (G₁ ≅ G₂)) :=
  ⟨⟨extendFunctor F, ⟨extendIso F⟩⟩,
   fun G₁ G₂ _ _ ⟨α⟩ ⟨β⟩ => ⟨uniqueContinuousExtension F G₁ G₂ α β⟩⟩

end UniversalProperty

end MO417789Proof

/-- Complete proof of `OMA.S_mo_417789.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_417789.main :=
  ⟨fun C _ => MO417789Proof.bicomplete C,
   fun C _ => MO417789Proof.embedding_properties C,
   fun C _ X => MO417789Proof.density_theorem C X,
   fun C _ D _ _ F => MO417789Proof.universal_property C D F⟩
