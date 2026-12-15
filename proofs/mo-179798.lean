import OMAStatements.S_mo_179798

/-!
# Disproof of mo-179798

Not every internal category in an endofunctor category `Endo C` is a Frobenius monad.
Take `C` to be the two-object thin category `false ≤ true`, and let `T` be the constant
endofunctor `const true`. Since `T` is a monad on `C`, taking the trivial comonad `Id`
as the object of objects and `T` as the object of morphisms yields a genuine internal
category in `Endo C`. However, `T` admits no comonad structure (and hence no Frobenius
monad structure), because any counit `ε : T ⇒ Id` would require a morphism
`true → false` in `C`, which does not exist.
-/

open OMA.S_mo_179798

namespace Mo179798Proof

private def twoHom : Bool → Bool → Type
  | false, false => PUnit
  | false, true  => PUnit
  | true,  true  => PUnit
  | true,  false => PEmpty

private theorem twoHom_eq : {x y : Bool} → (f g : twoHom x y) → f = g
  | false, false, PUnit.unit, PUnit.unit => rfl
  | false, true,  PUnit.unit, PUnit.unit => rfl
  | true,  true,  PUnit.unit, PUnit.unit => rfl
  | true,  false, f, _ => f.elim

private def twoId : (x : Bool) → twoHom x x
  | false => PUnit.unit
  | true  => PUnit.unit

private def twoComp : {x y z : Bool} → twoHom x y → twoHom y z → twoHom x z
  | false, false, false, _, _ => PUnit.unit
  | false, false, true,  _, _ => PUnit.unit
  | false, true,  false, _, _ => PUnit.unit
  | false, true,  true,  _, _ => PUnit.unit
  | true,  false, false, f, _ => f.elim
  | true,  false, true,  f, _ => f.elim
  | true,  true,  false, _, g => g.elim
  | true,  true,  true,  _, _ => PUnit.unit

private def twoCat : SmallCat where
  Obj := Bool
  Hom := twoHom
  id := twoId
  comp := twoComp
  id_comp _ := twoHom_eq _ _
  comp_id _ := twoHom_eq _ _
  comp_assoc _ _ _ := twoHom_eq _ _

private theorem twoCat_hom_eq {x y : twoCat.Obj} (f g : twoCat.Hom x y) : f = g :=
  twoHom_eq f g

private def constTrue : Endo twoCat where
  obj _ := true
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private def idComonad : ComonadOn twoCat (Endo.id twoCat) where
  counit := NatTrans.id twoCat (Endo.id twoCat)
  comul := NatTrans.id twoCat (Endo.id twoCat)
  left_counit _ := twoCat_hom_eq _ _
  right_counit _ := twoCat_hom_eq _ _
  coassoc _ := twoCat_hom_eq _ _

private def constTrueBicom : Bicomodule twoCat (Endo.id twoCat) idComonad constTrue where
  coactL := NatTrans.id twoCat constTrue
  coactR := NatTrans.id twoCat constTrue
  counitL _ := twoCat_hom_eq _ _
  counitR _ := twoCat_hom_eq _ _
  coassocL _ := twoCat_hom_eq _ _
  coassocR _ := twoCat_hom_eq _ _
  compat _ := twoCat_hom_eq _ _

private def constTrueCotensor :
    Equalizer twoCat
      (NatTrans.whiskerRight constTrueBicom.coactR constTrue)
      (NatTrans.whiskerLeft constTrue constTrueBicom.coactL) where
  obj := Endo.comp twoCat constTrue constTrue
  incl := NatTrans.id twoCat (Endo.comp twoCat constTrue constTrue)
  cond _ := twoCat_hom_eq _ _
  lift _ h _ := h
  lift_fac _ _ _ _ := twoCat_hom_eq _ _
  lift_uniq _ _ _ _ _ := twoCat_hom_eq _ _

private def constTrueUnit : NatTrans twoCat (Endo.id twoCat) constTrue where
  app
    | false => PUnit.unit
    | true  => PUnit.unit
  naturality _ := twoCat_hom_eq _ _

private def constTrueMul : NatTrans twoCat constTrueCotensor.obj constTrue where
  app _ := PUnit.unit
  naturality _ := twoCat_hom_eq _ _

private def constTrueInternalCat : InternalCategory twoCat where
  ob := Endo.id twoCat
  obComonad := idComonad
  arr := constTrue
  arrBicom := constTrueBicom
  cotensor := constTrueCotensor
  idArr := constTrueUnit
  idArr_coactL _ := twoCat_hom_eq _ _
  idArr_coactR _ := twoCat_hom_eq _ _
  compArr := constTrueMul
  left_id _ _ _ := twoCat_hom_eq _ _
  right_id _ _ _ := twoCat_hom_eq _ _
  assoc _ _ _ _ _ _ _ _ _ _ _ := twoCat_hom_eq _ _

end Mo179798Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) :=
  fun h =>
    match h Mo179798Proof.twoCat Mo179798Proof.constTrueInternalCat with
    | ⟨F⟩ => (F.toComonad.counit.app false).elim
