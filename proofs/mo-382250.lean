import OMAStatements.S_mo_382250
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Elements

/-!
# Proof for MO 382250 (QCoh commutes with colimits of prestacks)
-/

namespace OMA.P_mo_382250

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_382250

universe u v u'

private noncomputable def equivPrestackNatTrans
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
    [HasLimitsOfSize.{v, max u v} D] (QCoh : Cᵒᵖ ⥤ D)
    (Z : D) (X : Cᵒᵖ ⥤ Type v) :
    (Z ⟶ qcohPrestack QCoh X) ≃ (X ⟶ (QCoh ⋙ coyoneda.obj (op Z))) where
  toFun f :=
    { app := fun S => TypeCat.ofHom (fun x => f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) ⟨S, x⟩)
      naturality := fun S₁ S₂ g => by
        ext x
        dsimp
        have hw := limit.w (CategoryOfElements.π X ⋙ QCoh)
          (CategoryOfElements.homMk ⟨S₁, x⟩ ⟨S₂, X.map g x⟩ g rfl)
        erw [Category.assoc]
        exact (congrArg (f ≫ ·) hw).symm }
  invFun α :=
    limit.lift (CategoryOfElements.π X ⋙ QCoh)
      { pt := Z
        π :=
          { app := fun e => α.app e.1 e.2
            naturality := fun e₁ e₂ m => by
              dsimp
              erw [Category.id_comp]
              have hnat := congrArg (fun η : X.obj e₁.1 ⟶ (Z ⟶ QCoh.obj e₂.1) => η e₁.2)
                (α.naturality m.1)
              dsimp at hnat
              rw [← m.2]
              erw [← hnat] } }
  left_inv f := by
    apply limit.hom_ext
    intro e
    dsimp
    rw [limit.lift_π]
    rfl
  right_inv α := by
    ext S x
    dsimp
    exact limit.lift_π _ _

private noncomputable def coconeOfCone
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
    [HasLimitsOfSize.{v, max u v} D] (QCoh : Cᵒᵖ ⥤ D)
    {I : Type u} [Category.{v} I] (F : I ⥤ (Cᵒᵖ ⥤ Type v))
    (s : Cone (qcohDiagram QCoh F)) :
    Cocone F where
  pt := QCoh ⋙ coyoneda.obj (op s.pt)
  ι :=
    { app := fun i => equivPrestackNatTrans QCoh s.pt (F.obj i) (s.π.app (op i))
      naturality := fun i j u => by
        ext S x
        dsimp [equivPrestackNatTrans]
        have hw := s.w u.op
        dsimp [qcohDiagram] at hw
        have hπ := congrArg (fun g : s.pt ⟶ qcohPrestack QCoh (F.obj i) =>
          g ≫ limit.π (CategoryOfElements.π (F.obj i) ⋙ QCoh) ⟨S, x⟩) hw
        dsimp [qcohPullback] at hπ
        rw [Category.assoc] at hπ
        erw [limit.lift_π] at hπ
        exact hπ }

private noncomputable def isLimitQcohCoconeCone
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
    [HasLimitsOfSize.{v, max u v} D] (QCoh : Cᵒᵖ ⥤ D)
    {I : Type u} [Category.{v} I] (F : I ⥤ (Cᵒᵖ ⥤ Type v))
    (c : Cocone F) (hc : IsColimit c) :
    IsLimit (qcohCoconeCone QCoh c) where
  lift s := (equivPrestackNatTrans QCoh s.pt c.pt).symm (hc.desc (coconeOfCone QCoh F s))
  fac s i := by
    rcases i with ⟨i⟩
    apply limit.hom_ext
    intro e
    dsimp [qcohCoconeCone, qcohPullback]
    erw [Category.assoc, limit.lift_π]
    dsimp
    rcases e with ⟨S, x⟩
    have h1 : ((equivPrestackNatTrans QCoh s.pt c.pt).symm (hc.desc (coconeOfCone QCoh F s))) ≫
        limit.π (CategoryOfElements.π c.pt ⋙ QCoh) ⟨S, (c.ι.app i).app S x⟩ =
        (hc.desc (coconeOfCone QCoh F s)).app S ((c.ι.app i).app S x) := by
      dsimp [equivPrestackNatTrans]
      exact limit.lift_π _ _
    erw [h1]
    exact congrArg (fun η : F.obj i ⟶ (QCoh ⋙ coyoneda.obj (op s.pt)) => η.app S x)
      (hc.fac (coconeOfCone QCoh F s) i)
  uniq s m hm := by
    dsimp [qcohCoconeCone] at m hm
    apply (equivPrestackNatTrans QCoh s.pt c.pt).injective
    erw [Equiv.apply_symm_apply]
    apply hc.uniq (coconeOfCone QCoh F s)
    intro i
    ext S x
    dsimp [equivPrestackNatTrans, coconeOfCone]
    have hmi := congrArg (fun g : s.pt ⟶ qcohPrestack QCoh (F.obj i) =>
      g ≫ limit.π (CategoryOfElements.π (F.obj i) ⋙ QCoh) (Functor.elementsMk (F.obj i) S x)) (hm (op i))
    dsimp [qcohPullback] at hmi
    erw [Category.assoc] at hmi
    erw [limit.lift_π] at hmi
    exact hmi

end OMA.P_mo_382250

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_382250 OMA.P_mo_382250 in
theorem OMA.solution : type_of% @OMA.S_mo_382250.main := by
  intro C _ D _ _ _ QCoh
  refine ⟨?_, ?_⟩
  · intro Z X
    exact ⟨equivPrestackNatTrans QCoh Z X, fun _ _ _ => rfl⟩
  · intro I _ F c hc
    have hl : IsLimit (qcohCoconeCone QCoh c) := isLimitQcohCoconeCone QCoh F c hc
    refine ⟨⟨hl⟩, hl.conePointUniqueUpToIso (limit.isLimit (qcohDiagram QCoh F)), ?_⟩
    intro i
    exact IsLimit.conePointUniqueUpToIso_hom_comp hl (limit.isLimit (qcohDiagram QCoh F)) (op i)
