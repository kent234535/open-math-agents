import OMAStatements.S_mo_245484

/-!
# Proof of MathOverflow 245484: 2-Sheafification in Non-`Cat` 2-Categories

This file provides a complete, first-principles proof of `OMA.S_mo_245484.main` in six parts:
- Part 1: General 2-monadic lifting of a 2-sheafification reflection `R` to `AlgTwoCat M`.
- Part 2a: Creation of `MonCat2`-sheaves by the forgetful 2-functor `MonCat2 → Cat2`
  (using free strict monoidal categories on one object and one arrow).
- Part 2b: Canonical lifting of any finite-product-preserving `Cat2`-sheafification reflection
  to `PshvTwoCat S.base MonCat2`.
- Part 3a: Explicit binary-product-preserving 2-sheafification reflection on `TwoPointCat`
  for an arbitrary target 2-category `A` with binary products.
- Part 3b: Fixed-point property and exactness-driven binary product preservation for a
  general `PlusSystem`.
- Part 4: Constructive `LinOrd2` obstruction counterexample on `TwoPointCat`.
-/

namespace OMA.P_mo_245484

open OMA.S_mo_245484

/-! ### Shared Extensionality & Transport Helpers -/

private theorem heq_whiskerL {K : TwoCat} {A B C : K.Obj} (g : K.Hom B C)
    {u1 u2 v1 v2 : K.Hom A B} (hu : u1 = u2) (hv : v1 = v2)
    (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2) (hxy : HEq x y) :
    HEq (K.whiskerL g x) (K.whiskerL g y) := by
  cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl

private theorem heq_whiskerR {K : TwoCat} {A B C : K.Obj}
    {u1 u2 v1 v2 : K.Hom B C} (hu : u1 = u2) (hv : v1 = v2)
    (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2) (f : K.Hom A B) (hxy : HEq x y) :
    HEq (K.whiskerR x f) (K.whiskerR y f) := by
  cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl

private theorem heq_whiskerR_hom {K : TwoCat} {A B C : K.Obj} {g1 g2 : K.Hom B C}
    (β : K.TwoCell g1 g2) {f1 f2 : K.Hom A B} (hf : f1 = f2) :
    HEq (K.whiskerR β f1) (K.whiskerR β f2) := by
  cases hf; exact HEq.rfl

private theorem heq_map2 {K L : TwoCat} (F : TwoFunctor K L) {A B : K.Obj}
    {u1 u2 v1 v2 : K.Hom A B} (hu : u1 = u2) (hv : v1 = v2)
    (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2) (hxy : HEq x y) :
    HEq (F.map2 x) (F.map2 y) := by
  cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl

private theorem algHom_ext {K : TwoCat} {M : TwoMonad K} {A B : AlgObj M}
    {f g : AlgHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private theorem algTwoCell_ext {K : TwoCat} {M : TwoMonad K} {A B : AlgObj M}
    {f g : AlgHom A B} {α β : AlgTwoCell f g} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; cases h; rfl

private theorem algTwoCell_heq {K : TwoCat} {M : TwoMonad K} {A B : AlgObj M}
    {f1 f2 g1 g2 : AlgHom A B} (hf : f1 = f2) (hg : g1 = g2)
    (α : AlgTwoCell f1 g1) (β : AlgTwoCell f2 g2) (h : HEq α.cell β.cell) :
    HEq α β := by
  cases hf; cases hg; cases α; cases β; cases eq_of_heq h; exact HEq.rfl

private theorem pshv2Hom_ext {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A}
    {η θ : Pshv2Hom F G} (h : ∀ U, η.app U = θ.app U) : η = θ := by
  cases η; cases θ
  have hf := funext h
  cases hf; rfl

private theorem pshv2Cell_ext {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A}
    {η θ : Pshv2Hom F G} {m1 m2 : Pshv2Cell η θ} (h : ∀ U, m1.app U = m2.app U) : m1 = m2 := by
  cases m1; cases m2
  have hf := funext h
  cases hf; rfl

private theorem catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (ho : F.obj = G.obj)
    (hm : ∀ (X Y : C.Obj) (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk o1 m1 _ _ =>
  cases G with | mk o2 m2 _ _ =>
  dsimp only at ho hm
  cases ho
  have hm' : @m1 = @m2 := funext (fun X => funext (fun Y => funext (fun f => eq_of_heq (hm X Y f))))
  cases hm'; rfl

private theorem strictMonFunctor_ext {C D : StrictMonCat} {F G : StrictMonFunctor C D}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; cases h; rfl

private theorem strictMonNatTrans_ext {C D : StrictMonCat} {F G : StrictMonFunctor C D}
    {α β : StrictMonNatTrans F G} (h : α.toNatTrans = β.toNatTrans) : α = β := by
  cases α; cases β; cases h; rfl

private theorem catNatTrans_ext {C D : SmallCat} {F G : CatFunctor C D}
    {α β : CatNatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β
  have hf := funext h
  cases hf; rfl

private theorem heq_cancel_right_iso {K : TwoCat} {A B C : K.Obj}
    {f : K.Hom A B} {finv : K.Hom B A} (hinv : K.comp1 f finv = K.id1 B)
    {g₁ g₂ : K.Hom B C} {α β : K.TwoCell g₁ g₂}
    (h : K.whiskerR α f = K.whiskerR β f) : α = β := by
  have h1 : HEq (K.whiskerR (K.whiskerR α f) finv) (K.whiskerR α (K.comp1 f finv)) :=
    (K.whiskerR_comp1 α f finv).symm
  have h2 : HEq (K.whiskerR α (K.comp1 f finv)) (K.whiskerR α (K.id1 B)) :=
    heq_whiskerR_hom α hinv
  have h3 : HEq (K.whiskerR α (K.id1 B)) α := K.whiskerR_id1 α
  have h4 : HEq (K.whiskerR (K.whiskerR β f) finv) (K.whiskerR β (K.comp1 f finv)) :=
    (K.whiskerR_comp1 β f finv).symm
  have h5 : HEq (K.whiskerR β (K.comp1 f finv)) (K.whiskerR β (K.id1 B)) :=
    heq_whiskerR_hom β hinv
  have h6 : HEq (K.whiskerR β (K.id1 B)) β := K.whiskerR_id1 β
  have hmid : HEq (K.whiskerR (K.whiskerR α f) finv) (K.whiskerR (K.whiskerR β f) finv) :=
    heq_of_eq (congrArg (fun k => K.whiskerR k finv) h)
  exact eq_of_heq (h3.symm.trans (h2.symm.trans (h1.symm.trans (hmid.trans (h4.trans (h5.trans h6))))))

private theorem heq_of_whiskerR_eq {K : TwoCat} {A B C : K.Obj}
    {f : K.Hom A B} {finv : K.Hom B A} (hinv : K.comp1 f finv = K.id1 B)
    {u1 u2 v1 v2 : K.Hom B C} (hu : u1 = u2) (hv : v1 = v2)
    (α : K.TwoCell u1 v1) (β : K.TwoCell u2 v2)
    (h : HEq (K.whiskerR α f) (K.whiskerR β f)) : HEq α β := by
  cases hu; cases hv
  exact heq_of_eq (heq_cancel_right_iso hinv (eq_of_heq h))

/-! ### Part 1: General 2-Monadic Lifting of 2-Sheafification Reflections -/

private abbrev liftedAlgObj {K : TwoCat} {R : ReflectiveSubTwoCat K} {M : TwoMonad K}
    (L : MonadReflectionLift R M) (A : AlgObj M) : AlgObj M where
  carrier := R.L.obj A.carrier
  act := K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier)
  act_unit :=
    (K.assoc1 (R.L.map1 A.act) (L.lift.app A.carrier) (M.unit.app (R.L.obj A.carrier))).trans
      ((congrArg (K.comp1 (R.L.map1 A.act)) (L.lift_unit A.carrier)).trans
        ((R.L.map1_comp A.act (M.unit.app A.carrier)).symm.trans
          ((congrArg R.L.map1 A.act_unit).trans (R.L.map1_id A.carrier))))
  act_mult :=
    (K.assoc1 (R.L.map1 A.act) (L.lift.app A.carrier) (M.mult.app (R.L.obj A.carrier))).trans
      ((congrArg (K.comp1 (R.L.map1 A.act)) (L.lift_mult A.carrier)).trans
        ((K.assoc1 _ _ _).symm.trans
          ((congrArg (fun k => K.comp1 k _) (R.L.map1_comp A.act (M.mult.app A.carrier)).symm).trans
            ((congrArg (fun k => K.comp1 (R.L.map1 k) _) A.act_mult).trans
              ((congrArg (fun k => K.comp1 k _) (R.L.map1_comp A.act (M.T.map1 A.act))).trans
                ((K.assoc1 _ _ _).trans
                  ((congrArg (K.comp1 (R.L.map1 A.act)) (K.assoc1 _ _ _).symm).trans
                    ((congrArg (fun k => K.comp1 (R.L.map1 A.act) (K.comp1 k _)) (L.lift.nat1 A.act)).trans
                      ((congrArg (K.comp1 (R.L.map1 A.act)) (K.assoc1 _ _ _)).trans
                        ((K.assoc1 _ _ _).symm.trans
                          (congrArg (K.comp1 _) (M.T.map1_comp (R.L.map1 A.act) (L.lift.app A.carrier)).symm)))))))))))

private abbrev liftedAlgMap1 {K : TwoCat} {R : ReflectiveSubTwoCat K} {M : TwoMonad K}
    (L : MonadReflectionLift R M) {A B : AlgObj M} (f : AlgHom A B) :
    AlgHom (liftedAlgObj L A) (liftedAlgObj L B) where
  hom := R.L.map1 f.hom
  comm :=
    (K.assoc1 (R.L.map1 f.hom) (R.L.map1 A.act) (L.lift.app A.carrier)).symm.trans
      ((congrArg (fun k => K.comp1 k (L.lift.app A.carrier)) (R.L.map1_comp f.hom A.act).symm).trans
        ((congrArg (fun k => K.comp1 (R.L.map1 k) (L.lift.app A.carrier)) f.comm).trans
          ((congrArg (fun k => K.comp1 k (L.lift.app A.carrier)) (R.L.map1_comp B.act (M.T.map1 f.hom))).trans
            ((K.assoc1 (R.L.map1 B.act) (R.L.map1 (M.T.map1 f.hom)) (L.lift.app A.carrier)).trans
              ((congrArg (K.comp1 (R.L.map1 B.act)) (L.lift.nat1 f.hom)).trans
                (K.assoc1 (R.L.map1 B.act) (L.lift.app B.carrier) (M.T.map1 (R.L.map1 f.hom))).symm)))))

private abbrev liftedAlgMap2 {K : TwoCat} {R : ReflectiveSubTwoCat K} {M : TwoMonad K}
    (L : MonadReflectionLift R M) {A B : AlgObj M} {f g : AlgHom A B} (α : AlgTwoCell f g) :
    AlgTwoCell (liftedAlgMap1 L f) (liftedAlgMap1 L g) where
  cell := R.L.map2 α.cell
  comm := by
    have h1 : HEq (K.whiskerR (R.L.map2 α.cell) (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier)))
        (K.whiskerR (K.whiskerR (R.L.map2 α.cell) (R.L.map1 A.act)) (L.lift.app A.carrier)) :=
      K.whiskerR_comp1 (R.L.map2 α.cell) (R.L.map1 A.act) (L.lift.app A.carrier)
    have h2 : HEq (K.whiskerR (K.whiskerR (R.L.map2 α.cell) (R.L.map1 A.act)) (L.lift.app A.carrier))
        (K.whiskerR (R.L.map2 (K.whiskerR α.cell A.act)) (L.lift.app A.carrier)) :=
      heq_whiskerR (R.L.map1_comp f.hom A.act).symm (R.L.map1_comp g.hom A.act).symm _ _ _
        (R.L.map2_whiskerR α.cell A.act).symm
    have h3 : HEq (K.whiskerR (R.L.map2 (K.whiskerR α.cell A.act)) (L.lift.app A.carrier))
        (K.whiskerR (R.L.map2 (K.whiskerL B.act (M.T.map2 α.cell))) (L.lift.app A.carrier)) :=
      heq_whiskerR (congrArg R.L.map1 f.comm) (congrArg R.L.map1 g.comm) _ _ _
        (heq_map2 R.L f.comm g.comm _ _ α.comm)
    have h4 : HEq (K.whiskerR (R.L.map2 (K.whiskerL B.act (M.T.map2 α.cell))) (L.lift.app A.carrier))
        (K.whiskerR (K.whiskerL (R.L.map1 B.act) (R.L.map2 (M.T.map2 α.cell))) (L.lift.app A.carrier)) :=
      heq_whiskerR (R.L.map1_comp B.act (M.T.map1 f.hom)) (R.L.map1_comp B.act (M.T.map1 g.hom)) _ _ _
        (R.L.map2_whiskerL B.act (M.T.map2 α.cell))
    have h5 : HEq (K.whiskerR (K.whiskerL (R.L.map1 B.act) (R.L.map2 (M.T.map2 α.cell))) (L.lift.app A.carrier))
        (K.whiskerL (R.L.map1 B.act) (K.whiskerR (R.L.map2 (M.T.map2 α.cell)) (L.lift.app A.carrier))) :=
      K.whisker_assoc (R.L.map1 B.act) (R.L.map2 (M.T.map2 α.cell)) (L.lift.app A.carrier)
    have h6 : HEq (K.whiskerL (R.L.map1 B.act) (K.whiskerR (R.L.map2 (M.T.map2 α.cell)) (L.lift.app A.carrier)))
        (K.whiskerL (R.L.map1 B.act) (K.whiskerL (L.lift.app B.carrier) (M.T.map2 (R.L.map2 α.cell)))) :=
      heq_whiskerL (R.L.map1 B.act) (L.lift.nat1 f.hom) (L.lift.nat1 g.hom) _ _ (L.lift.nat2 α.cell)
    have h7 : HEq (K.whiskerL (R.L.map1 B.act) (K.whiskerL (L.lift.app B.carrier) (M.T.map2 (R.L.map2 α.cell))))
        (K.whiskerL (K.comp1 (R.L.map1 B.act) (L.lift.app B.carrier)) (M.T.map2 (R.L.map2 α.cell))) :=
      (K.whiskerL_comp1 (R.L.map1 B.act) (L.lift.app B.carrier) (M.T.map2 (R.L.map2 α.cell))).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

private abbrev liftedAlgFunctor {K : TwoCat} {R : ReflectiveSubTwoCat K} {M : TwoMonad K}
    (L : MonadReflectionLift R M) : TwoFunctor (AlgTwoCat M) (AlgTwoCat M) where
  obj := liftedAlgObj L
  map1 := liftedAlgMap1 L
  map2 := liftedAlgMap2 L
  map1_id := fun A => algHom_ext (R.L.map1_id A.carrier)
  map1_comp := fun g f => algHom_ext (R.L.map1_comp g.hom f.hom)
  map2_id := fun f => algTwoCell_ext (R.L.map2_id f.hom)
  map2_vcomp := fun β α => algTwoCell_ext (R.L.map2_vcomp β.cell α.cell)
  map2_whiskerL := fun {_ _ _} g {_ _} α =>
    algTwoCell_heq (algHom_ext (R.L.map1_comp g.hom _)) (algHom_ext (R.L.map1_comp g.hom _))
      _ _ (R.L.map2_whiskerL g.hom α.cell)
  map2_whiskerR := fun {_ _ _} {_ _} β f =>
    algTwoCell_heq (algHom_ext (R.L.map1_comp _ f.hom)) (algHom_ext (R.L.map1_comp _ f.hom))
      _ _ (R.L.map2_whiskerR β.cell f.hom)

private abbrev liftedAlgUnit {K : TwoCat} {R : ReflectiveSubTwoCat K} {M : TwoMonad K}
    (L : MonadReflectionLift R M) :
    TwoNatTrans (idTwoFunctor (AlgTwoCat M)) (liftedAlgFunctor L) where
  app := fun A =>
    { hom := R.η.app A.carrier
      comm :=
        (R.η.nat1 A.act).symm.trans
          ((congrArg (K.comp1 (R.L.map1 A.act)) (L.lift_η A.carrier).symm).trans
            (K.assoc1 (R.L.map1 A.act) (L.lift.app A.carrier) (M.T.map1 (R.η.app A.carrier))).symm) }
  nat1 := fun f => algHom_ext (R.η.nat1 f.hom)
  nat2 := fun α =>
    algTwoCell_heq (algHom_ext (R.η.nat1 _)) (algHom_ext (R.η.nat1 _)) _ _ (R.η.nat2 α.cell)

private theorem part1_monad_lifting (K : TwoCat) (R : ReflectiveSubTwoCat K) (M : TwoMonad K)
    (L : MonadReflectionLift R M) :
    ∃ R_alg : ReflectiveSubTwoCat (AlgTwoCat M),
      (∀ A : AlgObj M, R_alg.IsSheaf A ↔ R.IsSheaf A.carrier) ∧
      (∀ A : AlgObj M, (R_alg.L.obj A).carrier = R.L.obj A.carrier) ∧
      (∀ A : AlgObj M, HEq (R_alg.η.app A).hom (R.η.app A.carrier)) := by
  have hinv_η : ∀ X : K.Obj,
      K.comp1 (L.liftInv X) (R.η.app (M.T.obj X)) = M.T.map1 (R.η.app X) := fun X =>
    (congrArg (K.comp1 (L.liftInv X)) (L.lift_η X).symm).trans
      ((K.assoc1 (L.liftInv X) (L.lift.app X) (M.T.map1 (R.η.app X))).symm.trans
        ((congrArg (fun k => K.comp1 k (M.T.map1 (R.η.app X))) (L.lift_inv_hom X)).trans
          (K.id1_comp1 (M.T.map1 (R.η.app X)))))
  refine ⟨{
    IsSheaf := fun A => R.IsSheaf A.carrier
    L := liftedAlgFunctor L
    η := liftedAlgUnit L
    L_is_sheaf := fun A => R.L_is_sheaf A.carrier
    extend1 := fun {A B} hB f =>
      { hom := R.extend1 hB f.hom
        comm := by
          have hpre : K.comp1 (K.comp1 (R.extend1 hB f.hom) (R.L.map1 A.act)) (R.η.app (M.T.obj A.carrier)) =
              K.comp1 (K.comp1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom))) (L.liftInv A.carrier))
                (R.η.app (M.T.obj A.carrier)) :=
            (K.assoc1 (R.extend1 hB f.hom) (R.L.map1 A.act) (R.η.app (M.T.obj A.carrier))).trans
              ((congrArg (K.comp1 (R.extend1 hB f.hom)) (R.η.nat1 A.act)).trans
                ((K.assoc1 (R.extend1 hB f.hom) (R.η.app A.carrier) A.act).symm.trans
                  ((congrArg (fun k => K.comp1 k A.act) (R.extend1_comp hB f.hom)).trans
                    (f.comm.trans
                      ((congrArg (fun k => K.comp1 B.act (M.T.map1 k)) (R.extend1_comp hB f.hom).symm).trans
                        ((congrArg (K.comp1 B.act) (M.T.map1_comp (R.extend1 hB f.hom) (R.η.app A.carrier))).trans
                          ((K.assoc1 B.act (M.T.map1 (R.extend1 hB f.hom)) (M.T.map1 (R.η.app A.carrier))).symm.trans
                            ((congrArg (K.comp1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom)))) (hinv_η A.carrier).symm).trans
                              (K.assoc1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom))) (L.liftInv A.carrier) (R.η.app (M.T.obj A.carrier))).symm))))))))
          have hmid := R.extend1_uniq hB _ _ hpre
          exact (K.assoc1 (R.extend1 hB f.hom) (R.L.map1 A.act) (L.lift.app A.carrier)).symm.trans
            ((congrArg (fun k => K.comp1 k (L.lift.app A.carrier)) hmid).trans
              ((K.assoc1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom))) (L.liftInv A.carrier) (L.lift.app A.carrier)).trans
                ((congrArg (K.comp1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom)))) (L.lift_inv_hom A.carrier)).trans
                  (K.comp1_id1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom))))))) }
    extend1_comp := fun hB f => algHom_ext (R.extend1_comp hB f.hom)
    extend1_uniq := fun hB g₁ g₂ h =>
      algHom_ext (R.extend1_uniq hB g₁.hom g₂.hom (congrArg AlgHom.hom h))
    extend2 := fun {A B} hB {g₁ g₂} α =>
      { cell := R.extend2 hB α.cell
        comm := by
          let β := R.extend2 hB α.cell
          have hβ : K.whiskerR β (R.η.app A.carrier) = α.cell := R.extend2_whisker hB α.cell
          -- Show whiskerR β (L_act) ≍ whiskerL B.act (T.map2 β) by precomposing with liftInv then η(T A)
          have h_l : HEq (K.whiskerR (K.whiskerR β (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier))) (L.liftInv A.carrier))
              (K.whiskerR β (R.L.map1 A.act)) := by
            have s1 := (K.whiskerR_comp1 β (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier)) (L.liftInv A.carrier)).symm
            have hcomp : K.comp1 (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier)) (L.liftInv A.carrier) =
                R.L.map1 A.act :=
              (K.assoc1 _ _ _).trans ((congrArg (K.comp1 _) (L.lift_hom_inv A.carrier)).trans (K.comp1_id1 _))
            exact s1.trans (heq_whiskerR_hom β hcomp)
          have h_eq : HEq (K.whiskerR β (R.L.map1 A.act))
              (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (L.liftInv A.carrier)) := by
            have h1 : K.comp1 g₁.hom (R.L.map1 A.act) =
                K.comp1 (K.comp1 B.act (M.T.map1 g₁.hom)) (L.liftInv A.carrier) := by
              calc K.comp1 g₁.hom (R.L.map1 A.act)
                  = K.comp1 g₁.hom (K.comp1 (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier)) (L.liftInv A.carrier)) :=
                    congrArg (K.comp1 _) ((K.assoc1 _ _ _).trans ((congrArg (K.comp1 _) (L.lift_hom_inv A.carrier)).trans (K.comp1_id1 _))).symm
                _ = K.comp1 (K.comp1 g₁.hom (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier))) (L.liftInv A.carrier) :=
                    (K.assoc1 _ _ _).symm
                _ = K.comp1 (K.comp1 B.act (M.T.map1 g₁.hom)) (L.liftInv A.carrier) :=
                    congrArg (fun k => K.comp1 k _) g₁.comm
            have h2 : K.comp1 g₂.hom (R.L.map1 A.act) =
                K.comp1 (K.comp1 B.act (M.T.map1 g₂.hom)) (L.liftInv A.carrier) := by
              calc K.comp1 g₂.hom (R.L.map1 A.act)
                  = K.comp1 g₂.hom (K.comp1 (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier)) (L.liftInv A.carrier)) :=
                    congrArg (K.comp1 _) ((K.assoc1 _ _ _).trans ((congrArg (K.comp1 _) (L.lift_hom_inv A.carrier)).trans (K.comp1_id1 _))).symm
                _ = K.comp1 (K.comp1 g₂.hom (K.comp1 (R.L.map1 A.act) (L.lift.app A.carrier))) (L.liftInv A.carrier) :=
                    (K.assoc1 _ _ _).symm
                _ = K.comp1 (K.comp1 B.act (M.T.map1 g₂.hom)) (L.liftInv A.carrier) :=
                    congrArg (fun k => K.comp1 k _) g₂.comm
            -- Both sides have domain R.L.obj (M.T.obj A.carrier) and codomain B.carrier (a sheaf!)
            -- Precompose both sides with R.η.app (M.T.obj A.carrier) and use R.extend2_uniq hB
            have h_η_eq : HEq (K.whiskerR (K.whiskerR β (R.L.map1 A.act)) (R.η.app (M.T.obj A.carrier)))
                (K.whiskerR (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (L.liftInv A.carrier)) (R.η.app (M.T.obj A.carrier))) := by
              have lhs1 : HEq (K.whiskerR (K.whiskerR β (R.L.map1 A.act)) (R.η.app (M.T.obj A.carrier)))
                  (K.whiskerR β (K.comp1 (R.L.map1 A.act) (R.η.app (M.T.obj A.carrier)))) :=
                (K.whiskerR_comp1 β (R.L.map1 A.act) (R.η.app (M.T.obj A.carrier))).symm
              have lhs2 : HEq (K.whiskerR β (K.comp1 (R.L.map1 A.act) (R.η.app (M.T.obj A.carrier))))
                  (K.whiskerR β (K.comp1 (R.η.app A.carrier) A.act)) :=
                heq_whiskerR_hom β (R.η.nat1 A.act)
              have lhs3 : HEq (K.whiskerR β (K.comp1 (R.η.app A.carrier) A.act))
                  (K.whiskerR (K.whiskerR β (R.η.app A.carrier)) A.act) :=
                K.whiskerR_comp1 β (R.η.app A.carrier) A.act
              have lhs4 : HEq (K.whiskerR (K.whiskerR β (R.η.app A.carrier)) A.act)
                  (K.whiskerR α.cell A.act) :=
                heq_of_eq (congrArg (fun k => K.whiskerR k A.act) hβ)
              have mid : HEq (K.whiskerR α.cell A.act) (K.whiskerL B.act (M.T.map2 α.cell)) := α.comm
              have rhs4 : HEq (K.whiskerL B.act (M.T.map2 α.cell))
                  (K.whiskerL B.act (M.T.map2 (K.whiskerR β (R.η.app A.carrier)))) :=
                heq_of_eq (congrArg (fun k => K.whiskerL B.act (M.T.map2 k)) hβ.symm)
              have rhs3 : HEq (K.whiskerL B.act (M.T.map2 (K.whiskerR β (R.η.app A.carrier))))
                  (K.whiskerL B.act (K.whiskerR (M.T.map2 β) (M.T.map1 (R.η.app A.carrier)))) :=
                heq_whiskerL B.act (M.T.map1_comp g₁.hom (R.η.app A.carrier))
                  (M.T.map1_comp g₂.hom (R.η.app A.carrier)) _ _ (M.T.map2_whiskerR β (R.η.app A.carrier))
              have rhs2 : HEq (K.whiskerL B.act (K.whiskerR (M.T.map2 β) (M.T.map1 (R.η.app A.carrier))))
                  (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (M.T.map1 (R.η.app A.carrier))) :=
                (K.whisker_assoc B.act (M.T.map2 β) (M.T.map1 (R.η.app A.carrier))).symm
              have rhs1 : HEq (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (M.T.map1 (R.η.app A.carrier)))
                  (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (K.comp1 (L.liftInv A.carrier) (R.η.app (M.T.obj A.carrier)))) :=
                heq_whiskerR_hom (K.whiskerL B.act (M.T.map2 β)) (hinv_η A.carrier).symm
              have rhs0 : HEq (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (K.comp1 (L.liftInv A.carrier) (R.η.app (M.T.obj A.carrier))))
                  (K.whiskerR (K.whiskerR (K.whiskerL B.act (M.T.map2 β)) (L.liftInv A.carrier)) (R.η.app (M.T.obj A.carrier))) :=
                K.whiskerR_comp1 (K.whiskerL B.act (M.T.map2 β)) (L.liftInv A.carrier) (R.η.app (M.T.obj A.carrier))
              exact lhs1.trans (lhs2.trans (lhs3.trans (lhs4.trans (mid.trans (rhs4.trans (rhs3.trans (rhs2.trans (rhs1.trans rhs0))))))))
            have hcast : ∀ {u1 u2 v1 v2 : K.Hom (R.L.obj (M.T.obj A.carrier)) B.carrier}
                (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
                HEq (K.whiskerR x (R.η.app (M.T.obj A.carrier))) (K.whiskerR y (R.η.app (M.T.obj A.carrier))) →
                HEq x y := by
              intro u1 u2 v1 v2 hu hv x y hxy
              cases hu; cases hv
              exact heq_of_eq (R.extend2_uniq hB x y (eq_of_heq hxy))
            exact hcast h1 h2 _ _ h_η_eq
          exact heq_of_whiskerR_eq (L.lift_inv_hom A.carrier) g₁.comm g₂.comm _ _ (h_l.trans h_eq) }
    extend2_whisker := fun {_ _} hB {_ _} α => algTwoCell_ext (R.extend2_whisker hB α.cell)
    extend2_uniq := fun {_ _} hB {_ _} β₁ β₂ h =>
      algTwoCell_ext (R.extend2_uniq hB β₁.cell β₂.cell (congrArg AlgTwoCell.cell h))
  }, fun _ => Iff.rfl, fun _ => rfl, fun _ => HEq.rfl⟩

/-! ### Part 2a: Creation of `MonCat2`-Sheaves by `MonCat2 → Cat2` -/

private inductive NatEq : Nat → Nat → Type
  | refl (n : Nat) : NatEq n n

private abbrev freeMonObjCat : SmallCat where
  Obj := Nat
  Hom := NatEq
  id := NatEq.refl
  comp := fun g f => by cases f; exact g
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  assoc := fun h g f => by cases f; cases g; cases h; rfl

private abbrev freeMonObj : StrictMonCat where
  cat := freeMonObjCat
  tensorObj := Nat.add
  tensorHom := fun f₁ f₂ => by cases f₁; cases f₂; exact NatEq.refl _
  unit := 0
  tensor_id := fun _ _ => rfl
  tensor_comp := fun g₁ f₁ g₂ f₂ => by cases f₁; cases g₁; cases f₂; cases g₂; rfl
  tensor_assoc_obj := Nat.add_assoc
  tensor_assoc_hom := fun {x₁ _ x₂ _ x₃ _} f₁ f₂ f₃ => by
    cases f₁; cases f₂; cases f₃
    have haux : ∀ {a b : Nat}, a = b → HEq (NatEq.refl a) (NatEq.refl b) := by
      intro a b hab; cases hab; exact HEq.rfl
    exact haux (Nat.add_assoc x₁ x₂ x₃)
  tensor_unit_left_obj := Nat.zero_add
  tensor_unit_left_hom := fun f => by
    cases f
    have haux : ∀ {a b : Nat}, a = b → HEq (NatEq.refl a) (NatEq.refl b) := by
      intro a b hab; cases hab; exact HEq.rfl
    exact haux (Nat.zero_add _)
  tensor_unit_right_obj := Nat.add_zero
  tensor_unit_right_hom := fun f => by cases f; exact HEq.rfl

private def monPow (C : StrictMonCat) (x : C.cat.Obj) : Nat → C.cat.Obj
  | 0 => C.unit
  | n + 1 => C.tensorObj (monPow C x n) x

private theorem monPow_add (C : StrictMonCat) (x : C.cat.Obj) (m n : Nat) :
    monPow C x (m + n) = C.tensorObj (monPow C x m) (monPow C x n) := by
  induction n with
  | zero => exact (C.tensor_unit_right_obj (monPow C x m)).symm
  | succ k ih =>
    calc monPow C x (m + (k + 1))
        = C.tensorObj (monPow C x (m + k)) x := rfl
      _ = C.tensorObj (C.tensorObj (monPow C x m) (monPow C x k)) x := congrArg (fun a => C.tensorObj a x) ih
      _ = C.tensorObj (monPow C x m) (C.tensorObj (monPow C x k) x) := C.tensor_assoc_obj _ _ _

private def freeMonObjEval (C : StrictMonCat) (x : C.cat.Obj) : StrictMonFunctor freeMonObj C where
  toFunctor :=
    { obj := monPow C x
      map := fun f => by cases f; exact C.cat.id (monPow C x _)
      map_id := fun _ => rfl
      map_comp := fun g f => by cases f; cases g; exact (C.cat.id_comp _).symm }
  preserves_unit := rfl
  preserves_tensor_obj := monPow_add C x
  preserves_tensor_hom := fun {m _ n _} f₁ f₂ => by
    cases f₁; cases f₂
    have haux : ∀ {a b : C.cat.Obj}, a = b → HEq (C.cat.id a) (C.cat.id b) := by
      intro a b hab; cases hab; exact HEq.rfl
    exact (haux (monPow_add C x m n)).trans (heq_of_eq (C.tensor_id _ _).symm)

private theorem strictMonFunctor_freeMonObj_comp {C D : StrictMonCat}
    (G : StrictMonFunctor C D) (x : C.cat.Obj) :
    MonCat2.comp1 G (freeMonObjEval C x) = freeMonObjEval D (G.toFunctor.obj x) := by
  apply strictMonFunctor_ext
  have ho : (fun n => G.toFunctor.obj (monPow C x n)) = monPow D (G.toFunctor.obj x) := by
    funext n
    induction n with
    | zero => exact G.preserves_unit
    | succ k ih => exact (G.preserves_tensor_obj (monPow C x k) x).trans (congrArg (fun a => D.tensorObj a _) ih)
  apply catFunctor_ext ho
  intro a b f
  cases f
  have hm : G.toFunctor.map (C.cat.id (monPow C x a)) = D.cat.id (G.toFunctor.obj (monPow C x a)) :=
    G.toFunctor.map_id _
  have haux : ∀ {u v : D.cat.Obj}, u = v → HEq (D.cat.id u) (D.cat.id v) := by
    intro u v huv; cases huv; exact HEq.rfl
  exact (heq_of_eq hm).trans (haux (congrFun ho a))

private inductive ArrowListHom : List Bool → List Bool → Type
  | nil : ArrowListHom [] []
  | cons {a b : Bool} {xs ys : List Bool} : arrowCat.Hom a b → ArrowListHom xs ys → ArrowListHom (a :: xs) (b :: ys)

private def arrowListId : ∀ xs : List Bool, ArrowListHom xs xs
  | [] => ArrowListHom.nil
  | a :: xs => ArrowListHom.cons (arrowCat.id a) (arrowListId xs)

private def arrowListComp : ∀ {xs ys zs : List Bool},
    ArrowListHom ys zs → ArrowListHom xs ys → ArrowListHom xs zs
  | [], [], [], ArrowListHom.nil, ArrowListHom.nil => ArrowListHom.nil
  | _ :: _, _ :: _, _ :: _, ArrowListHom.cons g gs, ArrowListHom.cons f fs =>
    ArrowListHom.cons (arrowCat.comp g f) (arrowListComp gs fs)

private def arrowListAppend : ∀ {xs₁ ys₁ xs₂ ys₂ : List Bool},
    ArrowListHom xs₁ ys₁ → ArrowListHom xs₂ ys₂ → ArrowListHom (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, ArrowListHom.nil, h => h
  | _ :: _, _ :: _, _, _, ArrowListHom.cons f fs, h => ArrowListHom.cons f (arrowListAppend fs h)

private theorem arrowListId_comp {xs ys : List Bool} (f : ArrowListHom xs ys) :
    arrowListComp (arrowListId ys) f = f := by
  induction f with
  | nil => rfl
  | cons u us ih => exact congr (congrArg ArrowListHom.cons (arrowCat.id_comp u)) ih

private theorem arrowListComp_id {xs ys : List Bool} (f : ArrowListHom xs ys) :
    arrowListComp f (arrowListId xs) = f := by
  induction f with
  | nil => rfl
  | cons u us ih => exact congr (congrArg ArrowListHom.cons (arrowCat.comp_id u)) ih

private theorem arrowListComp_assoc {ws xs ys zs : List Bool}
    (h : ArrowListHom ys zs) (g : ArrowListHom xs ys) (f : ArrowListHom ws xs) :
    arrowListComp (arrowListComp h g) f = arrowListComp h (arrowListComp g f) := by
  induction f generalizing ys zs with
  | nil => cases g; cases h; rfl
  | cons u us ih =>
    cases g with | cons v vs =>
    cases h with | cons w ws =>
    exact congr (congrArg ArrowListHom.cons (arrowCat.assoc w v u)) (ih ws vs)

private theorem arrowListAppend_id (xs ys : List Bool) :
    arrowListAppend (arrowListId xs) (arrowListId ys) = arrowListId (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (ArrowListHom.cons (arrowCat.id a)) ih

private theorem arrowListAppend_comp {xs₁ ys₁ zs₁ xs₂ ys₂ zs₂ : List Bool}
    (g₁ : ArrowListHom ys₁ zs₁) (f₁ : ArrowListHom xs₁ ys₁)
    (g₂ : ArrowListHom ys₂ zs₂) (f₂ : ArrowListHom xs₂ ys₂) :
    arrowListAppend (arrowListComp g₁ f₁) (arrowListComp g₂ f₂) =
      arrowListComp (arrowListAppend g₁ g₂) (arrowListAppend f₁ f₂) := by
  induction f₁ generalizing zs₁ with
  | nil => cases g₁; rfl
  | cons u us ih =>
    cases g₁ with | cons v vs =>
    exact congrArg (ArrowListHom.cons (arrowCat.comp v u)) (ih vs)

private theorem arrowListAppend_assoc {x₁ y₁ x₂ y₂ x₃ y₃ : List Bool}
    (f₁ : ArrowListHom x₁ y₁) (f₂ : ArrowListHom x₂ y₂) (f₃ : ArrowListHom x₃ y₃) :
    HEq (arrowListAppend (arrowListAppend f₁ f₂) f₃) (arrowListAppend f₁ (arrowListAppend f₂ f₃)) := by
  induction f₁ with
  | nil => exact HEq.rfl
  | cons u us ih =>
    have haux : ∀ {a b : Bool} {p1 p2 q1 q2 : List Bool} (hp : p1 = p2) (hq : q1 = q2)
        (k : arrowCat.Hom a b) (s : ArrowListHom p1 q1) (t : ArrowListHom p2 q2),
        HEq s t → HEq (ArrowListHom.cons k s) (ArrowListHom.cons k t) := by
      intro a b p1 p2 q1 q2 hp hq k s t hst
      cases hp; cases hq; cases eq_of_heq hst; exact HEq.rfl
    exact haux (List.append_assoc _ _ _) (List.append_assoc _ _ _) u _ _ ih

private theorem arrowListAppend_nil_right {xs ys : List Bool} (f : ArrowListHom xs ys) :
    HEq (arrowListAppend f ArrowListHom.nil) f := by
  induction f with
  | nil => exact HEq.rfl
  | cons u us ih =>
    have haux : ∀ {a b : Bool} {p1 p2 q1 q2 : List Bool} (hp : p1 = p2) (hq : q1 = q2)
        (k : arrowCat.Hom a b) (s : ArrowListHom p1 q1) (t : ArrowListHom p2 q2),
        HEq s t → HEq (ArrowListHom.cons k s) (ArrowListHom.cons k t) := by
      intro a b p1 p2 q1 q2 hp hq k s t hst
      cases hp; cases hq; cases eq_of_heq hst; exact HEq.rfl
    exact haux (List.append_nil _) (List.append_nil _) u _ _ ih

private def freeMonArrowCat : SmallCat where
  Obj := List Bool
  Hom := ArrowListHom
  id := arrowListId
  comp := arrowListComp
  id_comp := arrowListId_comp
  comp_id := arrowListComp_id
  assoc := arrowListComp_assoc

private def freeMonArrow : StrictMonCat where
  cat := freeMonArrowCat
  tensorObj := List.append
  tensorHom := arrowListAppend
  unit := []
  tensor_id := arrowListAppend_id
  tensor_comp := arrowListAppend_comp
  tensor_assoc_obj := List.append_assoc
  tensor_assoc_hom := arrowListAppend_assoc
  tensor_unit_left_obj := List.nil_append
  tensor_unit_left_hom := fun _ => HEq.rfl
  tensor_unit_right_obj := List.append_nil
  tensor_unit_right_hom := arrowListAppend_nil_right

private def evalArrowObj (C : StrictMonCat) (x y : C.cat.Obj) : List Bool → C.cat.Obj
  | [] => C.unit
  | false :: xs => C.tensorObj x (evalArrowObj C x y xs)
  | true :: xs => C.tensorObj y (evalArrowObj C x y xs)

private def evalArrowHom (C : StrictMonCat) {x y : C.cat.Obj} (f : C.cat.Hom x y) :
    ∀ {xs ys : List Bool}, ArrowListHom xs ys → C.cat.Hom (evalArrowObj C x y xs) (evalArrowObj C x y ys)
  | [], [], ArrowListHom.nil => C.cat.id C.unit
  | false :: _, false :: _, ArrowListHom.cons () us => C.tensorHom (C.cat.id x) (evalArrowHom C f us)
  | false :: _, true :: _, ArrowListHom.cons () us => C.tensorHom f (evalArrowHom C f us)
  | true :: _, true :: _, ArrowListHom.cons () us => C.tensorHom (C.cat.id y) (evalArrowHom C f us)
  | true :: _, false :: _, ArrowListHom.cons e _ => Empty.elim e

private theorem evalArrowObj_append (C : StrictMonCat) (x y : C.cat.Obj) (xs ys : List Bool) :
    evalArrowObj C x y (xs ++ ys) = C.tensorObj (evalArrowObj C x y xs) (evalArrowObj C x y ys) := by
  induction xs with
  | nil => exact (C.tensor_unit_left_obj _).symm
  | cons b xs ih =>
    cases b with
    | false => exact (congrArg (C.tensorObj x) ih).trans (C.tensor_assoc_obj x _ _).symm
    | true => exact (congrArg (C.tensorObj y) ih).trans (C.tensor_assoc_obj y _ _).symm

private theorem evalArrowHom_id (C : StrictMonCat) {x y : C.cat.Obj} (f : C.cat.Hom x y) (xs : List Bool) :
    evalArrowHom C f (arrowListId xs) = C.cat.id (evalArrowObj C x y xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => exact (congrArg (C.tensorHom (C.cat.id x)) ih).trans (C.tensor_id x _)
    | true => exact (congrArg (C.tensorHom (C.cat.id y)) ih).trans (C.tensor_id y _)

private theorem evalArrowHom_comp (C : StrictMonCat) {x y : C.cat.Obj} (f : C.cat.Hom x y)
    {xs ys zs : List Bool} (g : ArrowListHom ys zs) (h : ArrowListHom xs ys) :
    evalArrowHom C f (arrowListComp g h) = C.cat.comp (evalArrowHom C f g) (evalArrowHom C f h) := by
  induction h generalizing zs with
  | nil => cases g; exact (C.cat.id_comp _).symm
  | cons u us ih =>
    cases g with | cons v vs =>
    rename_i a b _ _ c _
    cases a <;> cases b <;> cases c <;> cases u <;> cases v
    · exact (congrArg (C.tensorHom (C.cat.id x)) (ih vs)).trans
        ((congrArg (fun k => C.tensorHom k _) (C.cat.id_comp _).symm).trans (C.tensor_comp _ _ _ _))
    · exact (congrArg (C.tensorHom f) (ih vs)).trans
        ((congrArg (fun k => C.tensorHom k _) (C.cat.comp_id f).symm).trans (C.tensor_comp _ _ _ _))
    · exact (congrArg (C.tensorHom f) (ih vs)).trans
        ((congrArg (fun k => C.tensorHom k _) (C.cat.id_comp f).symm).trans (C.tensor_comp _ _ _ _))
    · exact (congrArg (C.tensorHom (C.cat.id y)) (ih vs)).trans
        ((congrArg (fun k => C.tensorHom k _) (C.cat.id_comp _).symm).trans (C.tensor_comp _ _ _ _))

private theorem evalArrowHom_append (C : StrictMonCat) {x y : C.cat.Obj} (f : C.cat.Hom x y)
    {xs₁ ys₁ xs₂ ys₂ : List Bool} (u : ArrowListHom xs₁ ys₁) (v : ArrowListHom xs₂ ys₂) :
    HEq (evalArrowHom C f (arrowListAppend u v))
        (C.tensorHom (evalArrowHom C f u) (evalArrowHom C f v)) := by
  induction u with
  | nil => exact (C.tensor_unit_left_hom (evalArrowHom C f v)).symm
  | cons a us ih =>
    rename_i b1 b2 _ _
    have haux : ∀ {P Q A1 A2 B1 B2 : C.cat.Obj} (hA : A1 = A2) (hB : B1 = B2)
        (k : C.cat.Hom P Q) (s : C.cat.Hom A1 B1) (t : C.cat.Hom A2 B2),
        HEq s t → HEq (C.tensorHom k s) (C.tensorHom k t) := by
      intro P Q A1 A2 B1 B2 hA hB k s t hst
      cases hA; cases hB; cases eq_of_heq hst; exact HEq.rfl
    cases b1 <;> cases b2 <;> cases a
    · exact (haux (evalArrowObj_append C x y _ _) (evalArrowObj_append C x y _ _) (C.cat.id x) _ _ ih).trans
        (C.tensor_assoc_hom (C.cat.id x) _ _).symm
    · exact (haux (evalArrowObj_append C x y _ _) (evalArrowObj_append C x y _ _) f _ _ ih).trans
        (C.tensor_assoc_hom f _ _).symm
    · exact (haux (evalArrowObj_append C x y _ _) (evalArrowObj_append C x y _ _) (C.cat.id y) _ _ ih).trans
        (C.tensor_assoc_hom (C.cat.id y) _ _).symm

private def freeMonArrowEval (C : StrictMonCat) {x y : C.cat.Obj} (f : C.cat.Hom x y) :
    StrictMonFunctor freeMonArrow C where
  toFunctor :=
    { obj := evalArrowObj C x y
      map := evalArrowHom C f
      map_id := evalArrowHom_id C f
      map_comp := evalArrowHom_comp C f }
  preserves_unit := rfl
  preserves_tensor_obj := evalArrowObj_append C x y
  preserves_tensor_hom := evalArrowHom_append C f

private theorem strictMonFunctor_freeMonArrow_comp {C D : StrictMonCat}
    (G : StrictMonFunctor C D) {x y : C.cat.Obj} (f : C.cat.Hom x y) :
    MonCat2.comp1 G (freeMonArrowEval C f) = freeMonArrowEval D (G.toFunctor.map f) := by
  apply strictMonFunctor_ext
  have ho : (fun xs => G.toFunctor.obj (evalArrowObj C x y xs)) =
      evalArrowObj D (G.toFunctor.obj x) (G.toFunctor.obj y) := by
    funext xs
    induction xs with
    | nil => exact G.preserves_unit
    | cons b xs ih =>
      cases b with
      | false => exact (G.preserves_tensor_obj x _).trans (congrArg (D.tensorObj _) ih)
      | true => exact (G.preserves_tensor_obj y _).trans (congrArg (D.tensorObj _) ih)
  apply catFunctor_ext ho
  intro xs ys u
  induction u with
  | nil =>
    have hm : G.toFunctor.map (C.cat.id C.unit) = D.cat.id (G.toFunctor.obj C.unit) := G.toFunctor.map_id _
    have haux : ∀ {a b : D.cat.Obj}, a = b → HEq (D.cat.id a) (D.cat.id b) := by
      intro a b hab; cases hab; exact HEq.rfl
    exact (heq_of_eq hm).trans (haux G.preserves_unit)
  | cons a us ih =>
    rename_i b1 b2 _ _
    have haux : ∀ {P Q A1 A2 B1 B2 : D.cat.Obj} (hA : A1 = A2) (hB : B1 = B2)
        (k : D.cat.Hom P Q) (s : D.cat.Hom A1 B1) (t : D.cat.Hom A2 B2),
        HEq s t → HEq (D.tensorHom k s) (D.tensorHom k t) := by
      intro P Q A1 A2 B1 B2 hA hB k s t hst
      cases hA; cases hB; cases eq_of_heq hst; exact HEq.rfl
    cases b1 <;> cases b2 <;> cases a
    · exact (G.preserves_tensor_hom (C.cat.id x) (evalArrowHom C f us)).trans
        ((heq_of_eq (congrArg (fun k => D.tensorHom k _) (G.toFunctor.map_id x))).trans
          (haux (congrFun ho _) (congrFun ho _) (D.cat.id _) _ _ ih))
    · exact (G.preserves_tensor_hom f (evalArrowHom C f us)).trans
        (haux (congrFun ho _) (congrFun ho _) (G.toFunctor.map f) _ _ ih)
    · exact (G.preserves_tensor_hom (C.cat.id y) (evalArrowHom C f us)).trans
        ((heq_of_eq (congrArg (fun k => D.tensorHom k _) (G.toFunctor.map_id y))).trans
          (haux (congrFun ho _) (congrFun ho _) (D.cat.id _) _ _ ih))

private theorem cast_hom_heq {C : SmallCat} {a1 a2 b1 b2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2) (f : C.Hom a1 b1) :
    HEq (ha ▸ hb ▸ f) f := by
  cases ha; cases hb; exact HEq.rfl

private theorem part2a_creation (S : GrothendieckSite) (F : Pshv2Obj S.base MonCat2) :
    IsMonTwoSheaf S F ↔ IsCatTwoSheaf S (forgetMonPshv S.base F) := by
  constructor
  · intro hMon U c
    have hObj : ∀ m : CatMatchingObj (forgetMonPshv S.base F) (S.family c),
        ∃ x : (F.obj U).cat.Obj,
          (∀ i, ((F.map ((S.family c).mor i)).toFunctor).obj x = m.sec i) ∧
          (∀ y : (F.obj U).cat.Obj,
            (∀ i, ((F.map ((S.family c).mor i)).toFunctor).obj y = m.sec i) → y = x) := by
      intro m
      let k : ∀ i : (S.family c).Idx, StrictMonFunctor freeMonObj (F.obj ((S.family c).dom i)) :=
        fun i => freeMonObjEval (F.obj ((S.family c).dom i)) (m.sec i)
      have hcompat : ∀ (i j : (S.family c).Idx) (W : S.base.Obj)
          (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
          S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
          MonCat2.comp1 (F.map p₁) (k i) = MonCat2.comp1 (F.map p₂) (k j) := by
        intro i j W p₁ p₂ hp
        exact (strictMonFunctor_freeMonObj_comp (F.map p₁) (m.sec i)).trans
          ((congrArg (freeMonObjEval (F.obj W)) (m.compat i j W p₁ p₂ hp)).trans
            (strictMonFunctor_freeMonObj_comp (F.map p₂) (m.sec j)).symm)
      rcases (hMon U c freeMonObj).1 k hcompat with ⟨h, hcomm, huniq⟩
      refine ⟨h.toFunctor.obj 1, ?_, ?_⟩
      · intro i
        have hi := congrArg (fun (q : StrictMonFunctor freeMonObj _) => q.toFunctor.obj 1) (hcomm i)
        exact hi.trans ((F.obj ((S.family c).dom i)).tensor_unit_left_obj (m.sec i))
      · intro y hy
        have h' : freeMonObjEval (F.obj U) y = h := huniq (freeMonObjEval (F.obj U) y) (fun i =>
          (strictMonFunctor_freeMonObj_comp (F.map ((S.family c).mor i)) y).trans (congrArg (freeMonObjEval _) (hy i)))
        have h1 := congrArg (fun (q : StrictMonFunctor freeMonObj _) => q.toFunctor.obj 1) h'
        exact ((F.obj U).tensor_unit_left_obj y).symm.trans h1
    refine ⟨hObj, ?_⟩
    intro x y m
    let k : ∀ i : (S.family c).Idx, StrictMonFunctor freeMonArrow (F.obj ((S.family c).dom i)) :=
      fun i => freeMonArrowEval (F.obj ((S.family c).dom i)) (m.sec i)
    have hcompat : ∀ (i j : (S.family c).Idx) (W : S.base.Obj)
        (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
        S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
        MonCat2.comp1 (F.map p₁) (k i) = MonCat2.comp1 (F.map p₂) (k j) := by
      intro i j W p₁ p₂ hp
      refine (strictMonFunctor_freeMonArrow_comp (F.map p₁) (m.sec i)).trans (Eq.trans ?_ (strictMonFunctor_freeMonArrow_comp (F.map p₂) (m.sec j)).symm)
      have hx : ((F.map p₁).toFunctor).obj (((F.map ((S.family c).mor i)).toFunctor).obj x) =
          ((F.map p₂).toFunctor).obj (((F.map ((S.family c).mor j)).toFunctor).obj x) := by
        have h1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj x) (F.map_comp ((S.family c).mor i) p₁).symm
        have h2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj x) (F.map_comp ((S.family c).mor j) p₂).symm
        exact h1.trans ((congrArg (fun q => (F.map q).toFunctor.obj x) hp).trans h2.symm)
      have hy : ((F.map p₁).toFunctor).obj (((F.map ((S.family c).mor i)).toFunctor).obj y) =
          ((F.map p₂).toFunctor).obj (((F.map ((S.family c).mor j)).toFunctor).obj y) := by
        have h1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj y) (F.map_comp ((S.family c).mor i) p₁).symm
        have h2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj y) (F.map_comp ((S.family c).mor j) p₂).symm
        exact h1.trans ((congrArg (fun q => (F.map q).toFunctor.obj y) hp).trans h2.symm)
      have hf := m.compat i j W p₁ p₂ hp
      have haux : ∀ {a1 a2 b1 b2 : (F.obj W).cat.Obj} (ha : a1 = a2) (hb : b1 = b2)
          (u : (F.obj W).cat.Hom a1 b1) (v : (F.obj W).cat.Hom a2 b2),
          HEq u v → freeMonArrowEval (F.obj W) u = freeMonArrowEval (F.obj W) v := by
        intro a1 a2 b1 b2 ha hb u v huv
        cases ha; cases hb; cases eq_of_heq huv; rfl
      exact haux hx hy _ _ hf
    rcases (hMon U c freeMonArrow).1 k hcompat with ⟨h, hcomm, huniq⟩
    have hx_eq : h.toFunctor.obj [false] = x := by
      rcases hObj { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj x
                    compat := fun i j W p₁ p₂ hp => by
                      have h1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj x) (F.map_comp ((S.family c).mor i) p₁).symm
                      have h2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj x) (F.map_comp ((S.family c).mor j) p₂).symm
                      exact h1.trans ((congrArg (fun q => (F.map q).toFunctor.obj x) hp).trans h2.symm) } with ⟨x0, _, hx0_uniq⟩
      have h1 : h.toFunctor.obj [false] = x0 := hx0_uniq (h.toFunctor.obj [false]) (fun i => by
        have hi := congrArg (fun (q : StrictMonFunctor freeMonArrow _) => q.toFunctor.obj [false]) (hcomm i)
        exact hi.trans ((F.obj ((S.family c).dom i)).tensor_unit_right_obj _))
      have h2 : x = x0 := hx0_uniq x (fun _ => rfl)
      exact h1.trans h2.symm
    have hy_eq : h.toFunctor.obj [true] = y := by
      rcases hObj { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj y
                    compat := fun i j W p₁ p₂ hp => by
                      have h1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj y) (F.map_comp ((S.family c).mor i) p₁).symm
                      have h2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj y) (F.map_comp ((S.family c).mor j) p₂).symm
                      exact h1.trans ((congrArg (fun q => (F.map q).toFunctor.obj y) hp).trans h2.symm) } with ⟨y0, _, hy0_uniq⟩
      have h1 : h.toFunctor.obj [true] = y0 := hy0_uniq (h.toFunctor.obj [true]) (fun i => by
        have hi := congrArg (fun (q : StrictMonFunctor freeMonArrow _) => q.toFunctor.obj [true]) (hcomm i)
        exact hi.trans ((F.obj ((S.family c).dom i)).tensor_unit_right_obj _))
      have h2 : y = y0 := hy0_uniq y (fun _ => rfl)
      exact h1.trans h2.symm
    let arr1 : ArrowListHom [false] [true] := ArrowListHom.cons () ArrowListHom.nil
    let f_raw : (F.obj U).cat.Hom (h.toFunctor.obj [false]) (h.toFunctor.obj [true]) :=
      h.toFunctor.map arr1
    let f : (F.obj U).cat.Hom x y := hx_eq ▸ hy_eq ▸ f_raw
    have hf_heq : HEq f f_raw := by
      dsimp only [f]; cases hx_eq; cases hy_eq; exact HEq.rfl
    refine ⟨f, ?_, ?_⟩
    · intro i
      have h1 : HEq (((F.map ((S.family c).mor i)).toFunctor).map f)
          (((F.map ((S.family c).mor i)).toFunctor).map f_raw) := by
        have haux : ∀ {a1 a2 b1 b2 : (F.obj U).cat.Obj} (ha : a1 = a2) (hb : b1 = b2)
            (u : (F.obj U).cat.Hom a1 b1) (v : (F.obj U).cat.Hom a2 b2),
            HEq u v → HEq (((F.map ((S.family c).mor i)).toFunctor).map u)
                          (((F.map ((S.family c).mor i)).toFunctor).map v) := by
          intro a1 a2 b1 b2 ha hb u v huv
          cases ha; cases hb; cases eq_of_heq huv; exact HEq.rfl
        exact haux hx_eq.symm hy_eq.symm _ _ hf_heq
      have h2 : HEq (((F.map ((S.family c).mor i)).toFunctor).map f_raw)
          ((k i).toFunctor.map arr1) := by
        have hi := hcomm i
        have haux : ∀ {p q : StrictMonFunctor freeMonArrow (F.obj ((S.family c).dom i))},
            p = q → HEq (p.toFunctor.map arr1) (q.toFunctor.map arr1) := by
          intro p q hpq; cases hpq; exact HEq.rfl
        exact haux hi
      have h3 : HEq ((k i).toFunctor.map arr1) (m.sec i) :=
        (F.obj ((S.family c).dom i)).tensor_unit_right_hom (m.sec i)
      exact eq_of_heq (h1.trans (h2.trans h3))
    · intro g hg
      have hg_eval : freeMonArrowEval (F.obj U) g = h := huniq (freeMonArrowEval (F.obj U) g) (fun i =>
        (strictMonFunctor_freeMonArrow_comp (F.map ((S.family c).mor i)) g).trans (congrArg (freeMonArrowEval _) (hg i)))
      have h1 : HEq g ((freeMonArrowEval (F.obj U) g).toFunctor.map arr1) :=
        ((F.obj U).tensor_unit_right_hom g).symm
      have h2 : HEq ((freeMonArrowEval (F.obj U) g).toFunctor.map arr1) f_raw := by
        have haux : ∀ {p q : StrictMonFunctor freeMonArrow (F.obj U)},
            p = q → HEq (p.toFunctor.map arr1) (q.toFunctor.map arr1) := by
          intro p q hpq; cases hpq; exact HEq.rfl
        exact haux hg_eval
      exact eq_of_heq (h1.trans (h2.trans hf_heq.symm))
  · intro hCat U c T
    constructor
    · intro k hcompat
      let objMatch : T.cat.Obj → CatMatchingObj (forgetMonPshv S.base F) (S.family c) := fun t =>
        { sec := fun i => (k i).toFunctor.obj t
          compat := fun i j W p₁ p₂ hp =>
            congrArg (fun (q : StrictMonFunctor T (F.obj W)) => q.toFunctor.obj t) (hcompat i j W p₁ p₂ hp) }
      let hObj : T.cat.Obj → (F.obj U).cat.Obj := fun t =>
        Classical.choose ((hCat U c).1 (objMatch t))
      have hObj_spec : ∀ (t : T.cat.Obj) (i : (S.family c).Idx),
          ((F.map ((S.family c).mor i)).toFunctor).obj (hObj t) = (k i).toFunctor.obj t :=
        fun t => (Classical.choose_spec ((hCat U c).1 (objMatch t))).1
      have hObj_uniq : ∀ (t : T.cat.Obj) (y : (F.obj U).cat.Obj),
          (∀ i, ((F.map ((S.family c).mor i)).toFunctor).obj y = (k i).toFunctor.obj t) → y = hObj t :=
        fun t => (Classical.choose_spec ((hCat U c).1 (objMatch t))).2
      let homMatch : ∀ {t₁ t₂ : T.cat.Obj}, T.cat.Hom t₁ t₂ →
          CatMatchingHom (F := forgetMonPshv S.base F) (cov := S.family c)
            { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj (hObj t₁)
              compat := fun i j W p₁ p₂ hp => by
                have h1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (hObj t₁)) (F.map_comp ((S.family c).mor i) p₁).symm
                have h2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (hObj t₁)) (F.map_comp ((S.family c).mor j) p₂).symm
                exact h1.trans ((congrArg (fun q => (F.map q).toFunctor.obj (hObj t₁)) hp).trans h2.symm) }
            { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj (hObj t₂)
              compat := fun i j W p₁ p₂ hp => by
                have h1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (hObj t₂)) (F.map_comp ((S.family c).mor i) p₁).symm
                have h2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (hObj t₂)) (F.map_comp ((S.family c).mor j) p₂).symm
                exact h1.trans ((congrArg (fun q => (F.map q).toFunctor.obj (hObj t₂)) hp).trans h2.symm) } :=
        fun {t₁ t₂} u =>
          { sec := fun i => show (F.obj ((S.family c).dom i)).cat.Hom (((F.map ((S.family c).mor i)).toFunctor).obj (hObj t₁)) (((F.map ((S.family c).mor i)).toFunctor).obj (hObj t₂)) from (hObj_spec t₁ i).symm ▸ (hObj_spec t₂ i).symm ▸ (k i).toFunctor.map u
            compat := fun i j W p₁ p₂ hp => by
              have hc : ∀ {a1 a2 b1 b2 : (F.obj ((S.family c).dom i)).cat.Obj}
                  (ha : a1 = a2) (hb : b1 = b2)
                  (v : (F.obj ((S.family c).dom i)).cat.Hom a1 b1),
                  HEq ((F.map p₁).toFunctor.map (ha ▸ hb ▸ v)) ((F.map p₁).toFunctor.map v) := by
                intro a1 a2 b1 b2 ha hb v; cases ha; cases hb; exact HEq.rfl
              have hc2 : ∀ {a1 a2 b1 b2 : (F.obj ((S.family c).dom j)).cat.Obj}
                  (ha : a1 = a2) (hb : b1 = b2)
                  (v : (F.obj ((S.family c).dom j)).cat.Hom a1 b1),
                  HEq ((F.map p₂).toFunctor.map (ha ▸ hb ▸ v)) ((F.map p₂).toFunctor.map v) := by
                intro a1 a2 b1 b2 ha hb v; cases ha; cases hb; exact HEq.rfl
              have hmid : HEq ((F.map p₁).toFunctor.map ((k i).toFunctor.map u))
                  ((F.map p₂).toFunctor.map ((k j).toFunctor.map u)) := by
                have haux : ∀ {q₁ q₂ : StrictMonFunctor T (F.obj W)},
                    q₁ = q₂ → HEq (q₁.toFunctor.map u) (q₂.toFunctor.map u) := by
                  intro q₁ q₂ hq; cases hq; exact HEq.rfl
                exact haux (hcompat i j W p₁ p₂ hp)
              exact (hc _ _ _).trans (hmid.trans (hc2 _ _ _).symm) }
      let hMap : ∀ {t₁ t₂ : T.cat.Obj}, T.cat.Hom t₁ t₂ → (F.obj U).cat.Hom (hObj t₁) (hObj t₂) :=
        fun u => Classical.choose ((hCat U c).2 _ _ (homMatch u))
      have hMap_spec : ∀ {t₁ t₂ : T.cat.Obj} (u : T.cat.Hom t₁ t₂) (i : (S.family c).Idx),
          HEq (((F.map ((S.family c).mor i)).toFunctor).map (hMap u)) ((k i).toFunctor.map u) := fun {t₁ t₂} u i => by
        have hs := (Classical.choose_spec ((hCat U c).2 _ _ (homMatch u))).1 i
        exact (heq_of_eq hs).trans (cast_hom_heq (hObj_spec t₁ i).symm (hObj_spec t₂ i).symm ((k i).toFunctor.map u))
      have hMap_uniq : ∀ {t₁ t₂ : T.cat.Obj} (u : T.cat.Hom t₁ t₂)
          (g : (F.obj U).cat.Hom (hObj t₁) (hObj t₂)),
          (∀ i, HEq (((F.map ((S.family c).mor i)).toFunctor).map g) ((k i).toFunctor.map u)) →
          g = hMap u := fun {t₁ t₂} u g hg =>
        (Classical.choose_spec ((hCat U c).2 _ _ (homMatch u))).2 g (fun i =>
          eq_of_heq ((hg i).trans (cast_hom_heq (hObj_spec t₁ i).symm (hObj_spec t₂ i).symm ((k i).toFunctor.map u)).symm))
      have h_id : ∀ t : T.cat.Obj, hMap (T.cat.id t) = (F.obj U).cat.id (hObj t) := fun t =>
        (hMap_uniq (T.cat.id t) ((F.obj U).cat.id (hObj t)) (fun i => by
          have h1 : ((F.map ((S.family c).mor i)).toFunctor).map ((F.obj U).cat.id (hObj t)) =
              (F.obj ((S.family c).dom i)).cat.id (((F.map ((S.family c).mor i)).toFunctor).obj (hObj t)) :=
            ((F.map ((S.family c).mor i)).toFunctor).map_id (hObj t)
          have h2 : (k i).toFunctor.map (T.cat.id t) = (F.obj ((S.family c).dom i)).cat.id ((k i).toFunctor.obj t) :=
            (k i).toFunctor.map_id t
          have haux : ∀ {a b : (F.obj ((S.family c).dom i)).cat.Obj}, a = b →
              HEq ((F.obj ((S.family c).dom i)).cat.id a) ((F.obj ((S.family c).dom i)).cat.id b) := by
            intro a b hab; cases hab; exact HEq.rfl
          exact (heq_of_eq h1).trans ((haux (hObj_spec t i)).trans (heq_of_eq h2).symm))).symm
      have h_comp : ∀ {t₁ t₂ t₃ : T.cat.Obj} (v : T.cat.Hom t₂ t₃) (u : T.cat.Hom t₁ t₂),
          hMap (T.cat.comp v u) = (F.obj U).cat.comp (hMap v) (hMap u) := fun v u =>
        (hMap_uniq (T.cat.comp v u) ((F.obj U).cat.comp (hMap v) (hMap u)) (fun i => by
          have h1 := ((F.map ((S.family c).mor i)).toFunctor).map_comp (hMap v) (hMap u)
          have h2 := (k i).toFunctor.map_comp v u
          have haux : ∀ {a1 a2 b1 b2 c1 c2 : (F.obj ((S.family c).dom i)).cat.Obj}
              (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
              (p1 : (F.obj ((S.family c).dom i)).cat.Hom b1 c1)
              (p2 : (F.obj ((S.family c).dom i)).cat.Hom b2 c2)
              (q1 : (F.obj ((S.family c).dom i)).cat.Hom a1 b1)
              (q2 : (F.obj ((S.family c).dom i)).cat.Hom a2 b2),
              HEq p1 p2 → HEq q1 q2 →
              HEq ((F.obj ((S.family c).dom i)).cat.comp p1 q1) ((F.obj ((S.family c).dom i)).cat.comp p2 q2) := by
            intro a1 a2 b1 b2 c1 c2 ha hb hc p1 p2 q1 q2 hp hq
            cases ha; cases hb; cases hc; cases eq_of_heq hp; cases eq_of_heq hq; exact HEq.rfl
          exact (heq_of_eq h1).trans ((haux (hObj_spec _ i) (hObj_spec _ i) (hObj_spec _ i) _ _ _ _
            (hMap_spec v i) (hMap_spec u i)).trans (heq_of_eq h2).symm))).symm
      have h_unit : hObj T.unit = (F.obj U).unit :=
        (hObj_uniq T.unit (F.obj U).unit (fun i =>
          (F.map ((S.family c).mor i)).preserves_unit.trans (k i).preserves_unit.symm)).symm
      have h_tens_obj : ∀ x y : T.cat.Obj, hObj (T.tensorObj x y) = (F.obj U).tensorObj (hObj x) (hObj y) :=
        fun x y => (hObj_uniq (T.tensorObj x y) ((F.obj U).tensorObj (hObj x) (hObj y)) (fun i =>
          ((F.map ((S.family c).mor i)).preserves_tensor_obj (hObj x) (hObj y)).trans
            ((congr (congrArg (F.obj ((S.family c).dom i)).tensorObj (hObj_spec x i)) (hObj_spec y i)).trans
              ((k i).preserves_tensor_obj x y).symm))).symm
      have h_tens_hom : ∀ {x₁ y₁ x₂ y₂ : T.cat.Obj} (u₁ : T.cat.Hom x₁ y₁) (u₂ : T.cat.Hom x₂ y₂),
          HEq (hMap (T.tensorHom u₁ u₂)) ((F.obj U).tensorHom (hMap u₁) (hMap u₂)) := fun {x₁ y₁ x₂ y₂} u₁ u₂ => by
        let rhs_raw := (F.obj U).tensorHom (hMap u₁) (hMap u₂)
        let rhs : (F.obj U).cat.Hom (hObj (T.tensorObj x₁ x₂)) (hObj (T.tensorObj y₁ y₂)) :=
          (h_tens_obj x₁ x₂).symm ▸ (h_tens_obj y₁ y₂).symm ▸ rhs_raw
        have hrhs_heq : HEq rhs rhs_raw := cast_hom_heq (h_tens_obj x₁ x₂).symm (h_tens_obj y₁ y₂).symm rhs_raw
        have heq_rhs : rhs = hMap (T.tensorHom u₁ u₂) := hMap_uniq (T.tensorHom u₁ u₂) rhs (fun i => by
          have h1 : HEq (((F.map ((S.family c).mor i)).toFunctor).map rhs)
              (((F.map ((S.family c).mor i)).toFunctor).map rhs_raw) := by
            have haux : ∀ {a1 a2 b1 b2 : (F.obj U).cat.Obj} (ha : a1 = a2) (hb : b1 = b2)
                (p : (F.obj U).cat.Hom a1 b1) (q : (F.obj U).cat.Hom a2 b2),
                HEq p q → HEq (((F.map ((S.family c).mor i)).toFunctor).map p)
                              (((F.map ((S.family c).mor i)).toFunctor).map q) := by
              intro a1 a2 b1 b2 ha hb p q hpq; cases ha; cases hb; cases eq_of_heq hpq; exact HEq.rfl
            exact haux (h_tens_obj x₁ x₂) (h_tens_obj y₁ y₂) _ _ hrhs_heq
          have h2 : HEq (((F.map ((S.family c).mor i)).toFunctor).map rhs_raw)
              ((F.obj ((S.family c).dom i)).tensorHom
                (((F.map ((S.family c).mor i)).toFunctor).map (hMap u₁))
                (((F.map ((S.family c).mor i)).toFunctor).map (hMap u₂))) :=
            (F.map ((S.family c).mor i)).preserves_tensor_hom (hMap u₁) (hMap u₂)
          have h3 : HEq ((F.obj ((S.family c).dom i)).tensorHom
                (((F.map ((S.family c).mor i)).toFunctor).map (hMap u₁))
                (((F.map ((S.family c).mor i)).toFunctor).map (hMap u₂)))
              ((F.obj ((S.family c).dom i)).tensorHom ((k i).toFunctor.map u₁) ((k i).toFunctor.map u₂)) := by
            have haux : ∀ {a1 a2 b1 b2 c1 c2 d1 d2 : (F.obj ((S.family c).dom i)).cat.Obj}
                (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2)
                (p1 : (F.obj ((S.family c).dom i)).cat.Hom a1 b1)
                (p2 : (F.obj ((S.family c).dom i)).cat.Hom a2 b2)
                (q1 : (F.obj ((S.family c).dom i)).cat.Hom c1 d1)
                (q2 : (F.obj ((S.family c).dom i)).cat.Hom c2 d2),
                HEq p1 p2 → HEq q1 q2 →
                HEq ((F.obj ((S.family c).dom i)).tensorHom p1 q1)
                    ((F.obj ((S.family c).dom i)).tensorHom p2 q2) := by
              intro a1 a2 b1 b2 c1 c2 d1 d2 ha hb hc hd p1 p2 q1 q2 hp hq
              cases ha; cases hb; cases hc; cases hd; cases eq_of_heq hp; cases eq_of_heq hq; exact HEq.rfl
            exact haux (hObj_spec x₁ i) (hObj_spec y₁ i) (hObj_spec x₂ i) (hObj_spec y₂ i)
              _ _ _ _ (hMap_spec u₁ i) (hMap_spec u₂ i)
          exact h1.trans (h2.trans (h3.trans ((k i).preserves_tensor_hom u₁ u₂).symm)))
        exact (heq_of_eq heq_rhs.symm).trans hrhs_heq
      let h : StrictMonFunctor T (F.obj U) :=
        { toFunctor := { obj := hObj, map := hMap, map_id := h_id, map_comp := h_comp }
          preserves_unit := h_unit
          preserves_tensor_obj := h_tens_obj
          preserves_tensor_hom := h_tens_hom }
      refine ⟨h, ?_, ?_⟩
      · intro i
        apply strictMonFunctor_ext
        apply catFunctor_ext (funext (fun t => hObj_spec t i))
        intro t₁ t₂ u
        exact hMap_spec u i
      · intro h' hh'
        apply strictMonFunctor_ext
        have ho : h'.toFunctor.obj = hObj := funext (fun t =>
          hObj_uniq t (h'.toFunctor.obj t) (fun i =>
            congrArg (fun (q : StrictMonFunctor T _) => q.toFunctor.obj t) (hh' i)))
        apply catFunctor_ext ho
        intro t₁ t₂ u
        have htr : HEq (h'.toFunctor.map u) (hMap u) := by
          let u_cast : (F.obj U).cat.Hom (hObj t₁) (hObj t₂) :=
            (congrFun ho t₁) ▸ (congrFun ho t₂) ▸ h'.toFunctor.map u
          have huc : HEq u_cast (h'.toFunctor.map u) := cast_hom_heq (congrFun ho t₁) (congrFun ho t₂) (h'.toFunctor.map u)
          have hu_eq : u_cast = hMap u := hMap_uniq u u_cast (fun i => by
            have h1 : HEq (((F.map ((S.family c).mor i)).toFunctor).map u_cast)
                (((F.map ((S.family c).mor i)).toFunctor).map (h'.toFunctor.map u)) := by
              have haux : ∀ {a1 a2 b1 b2 : (F.obj U).cat.Obj} (ha : a1 = a2) (hb : b1 = b2)
                  (p : (F.obj U).cat.Hom a1 b1) (q : (F.obj U).cat.Hom a2 b2),
                  HEq p q → HEq (((F.map ((S.family c).mor i)).toFunctor).map p)
                                (((F.map ((S.family c).mor i)).toFunctor).map q) := by
                intro a1 a2 b1 b2 ha hb p q hpq; cases ha; cases hb; cases eq_of_heq hpq; exact HEq.rfl
              exact haux (congrFun ho t₁).symm (congrFun ho t₂).symm _ _ huc
            have h2 : HEq (((F.map ((S.family c).mor i)).toFunctor).map (h'.toFunctor.map u))
                ((k i).toFunctor.map u) := by
              have haux : ∀ {q₁ q₂ : StrictMonFunctor T (F.obj ((S.family c).dom i))},
                  q₁ = q₂ → HEq (q₁.toFunctor.map u) (q₂.toFunctor.map u) := by
                intro q₁ q₂ hq; cases hq; exact HEq.rfl
              exact haux (hh' i)
            exact h1.trans h2)
          exact huc.symm.trans (heq_of_eq hu_eq)
        exact htr
    · intro h₁ h₂ α hcompat
      let appMatch : ∀ t : T.cat.Obj,
          CatMatchingHom (F := forgetMonPshv S.base F) (cov := S.family c)
            { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj (h₁.toFunctor.obj t)
              compat := fun i j W p₁ p₂ hp => by
                have e1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (h₁.toFunctor.obj t)) (F.map_comp ((S.family c).mor i) p₁).symm
                have e2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (h₁.toFunctor.obj t)) (F.map_comp ((S.family c).mor j) p₂).symm
                exact e1.trans ((congrArg (fun q => (F.map q).toFunctor.obj (h₁.toFunctor.obj t)) hp).trans e2.symm) }
            { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj (h₂.toFunctor.obj t)
              compat := fun i j W p₁ p₂ hp => by
                have e1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (h₂.toFunctor.obj t)) (F.map_comp ((S.family c).mor i) p₁).symm
                have e2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj (h₂.toFunctor.obj t)) (F.map_comp ((S.family c).mor j) p₂).symm
                exact e1.trans ((congrArg (fun q => (F.map q).toFunctor.obj (h₂.toFunctor.obj t)) hp).trans e2.symm) } :=
        fun t =>
          { sec := fun i => (α i).toNatTrans.app t
            compat := fun i j W p₁ p₂ hp => by
              have haux : ∀ {p1 p2 q1 q2 : StrictMonFunctor T (F.obj W)}
                  (hp1 : p1 = p2) (hq1 : q1 = q2)
                  (u : StrictMonNatTrans p1 q1) (v : StrictMonNatTrans p2 q2),
                  HEq u v → HEq (u.toNatTrans.app t) (v.toNatTrans.app t) := by
                intro p1 p2 q1 q2 hp1 hq1 u v huv
                cases hp1; cases hq1; cases eq_of_heq huv; exact HEq.rfl
              have h1 : MonCat2.comp1 (F.map p₁) (MonCat2.comp1 (F.map ((S.family c).mor i)) h₁) =
                  MonCat2.comp1 (F.map p₂) (MonCat2.comp1 (F.map ((S.family c).mor j)) h₁) := by
                have e1 := congrArg (fun q => MonCat2.comp1 q h₁) (F.map_comp ((S.family c).mor i) p₁).symm
                have e2 := congrArg (fun q => MonCat2.comp1 q h₁) (F.map_comp ((S.family c).mor j) p₂).symm
                exact e1.trans ((congrArg (fun q => MonCat2.comp1 (F.map q) h₁) hp).trans e2.symm)
              have h2 : MonCat2.comp1 (F.map p₁) (MonCat2.comp1 (F.map ((S.family c).mor i)) h₂) =
                  MonCat2.comp1 (F.map p₂) (MonCat2.comp1 (F.map ((S.family c).mor j)) h₂) := by
                have e1 := congrArg (fun q => MonCat2.comp1 q h₂) (F.map_comp ((S.family c).mor i) p₁).symm
                have e2 := congrArg (fun q => MonCat2.comp1 q h₂) (F.map_comp ((S.family c).mor j) p₂).symm
                exact e1.trans ((congrArg (fun q => MonCat2.comp1 (F.map q) h₂) hp).trans e2.symm)
              exact haux h1 h2 _ _ (hcompat i j W p₁ p₂ hp) }
      let βApp : ∀ t : T.cat.Obj, (F.obj U).cat.Hom (h₁.toFunctor.obj t) (h₂.toFunctor.obj t) :=
        fun t => Classical.choose ((hCat U c).2 _ _ (appMatch t))
      have βApp_spec : ∀ (t : T.cat.Obj) (i : (S.family c).Idx),
          ((F.map ((S.family c).mor i)).toFunctor).map (βApp t) = (α i).toNatTrans.app t :=
        fun t => (Classical.choose_spec ((hCat U c).2 _ _ (appMatch t))).1
      have βApp_uniq : ∀ (t : T.cat.Obj) (g : (F.obj U).cat.Hom (h₁.toFunctor.obj t) (h₂.toFunctor.obj t)),
          (∀ i, ((F.map ((S.family c).mor i)).toFunctor).map g = (α i).toNatTrans.app t) → g = βApp t :=
        fun t => (Classical.choose_spec ((hCat U c).2 _ _ (appMatch t))).2
      have h_hom_uniq : ∀ {a b : (F.obj U).cat.Obj} (f₁ f₂ : (F.obj U).cat.Hom a b),
          (∀ i, ((F.map ((S.family c).mor i)).toFunctor).map f₁ = ((F.map ((S.family c).mor i)).toFunctor).map f₂) →
          f₁ = f₂ := fun {a b} f₁ f₂ hf => by
        let mm : CatMatchingHom (F := forgetMonPshv S.base F) (cov := S.family c)
            { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj a
              compat := fun i j W p₁ p₂ hp => by
                have e1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj a) (F.map_comp ((S.family c).mor i) p₁).symm
                have e2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj a) (F.map_comp ((S.family c).mor j) p₂).symm
                exact e1.trans ((congrArg (fun q => (F.map q).toFunctor.obj a) hp).trans e2.symm) }
            { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).obj b
              compat := fun i j W p₁ p₂ hp => by
                have e1 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj b) (F.map_comp ((S.family c).mor i) p₁).symm
                have e2 := congrArg (fun (q : StrictMonFunctor _ _) => q.toFunctor.obj b) (F.map_comp ((S.family c).mor j) p₂).symm
                exact e1.trans ((congrArg (fun q => (F.map q).toFunctor.obj b) hp).trans e2.symm) } :=
          { sec := fun i => ((F.map ((S.family c).mor i)).toFunctor).map f₂
            compat := fun i j W p₁ p₂ hp => by
              have e1 : HEq ((F.map p₁).toFunctor.map (((F.map ((S.family c).mor i)).toFunctor).map f₂))
                  ((F.map (S.base.comp ((S.family c).mor i) p₁)).toFunctor.map f₂) := by
                have haux : ∀ {q₁ q₂ : StrictMonFunctor (F.obj U) (F.obj W)}, q₁ = q₂ →
                    HEq (q₁.toFunctor.map f₂) (q₂.toFunctor.map f₂) := by intro q₁ q₂ hq; cases hq; exact HEq.rfl
                exact haux (F.map_comp ((S.family c).mor i) p₁).symm
              have e2 : HEq ((F.map p₂).toFunctor.map (((F.map ((S.family c).mor j)).toFunctor).map f₂))
                  ((F.map (S.base.comp ((S.family c).mor j) p₂)).toFunctor.map f₂) := by
                have haux : ∀ {q₁ q₂ : StrictMonFunctor (F.obj U) (F.obj W)}, q₁ = q₂ →
                    HEq (q₁.toFunctor.map f₂) (q₂.toFunctor.map f₂) := by intro q₁ q₂ hq; cases hq; exact HEq.rfl
                exact haux (F.map_comp ((S.family c).mor j) p₂).symm
              have e3 : HEq ((F.map (S.base.comp ((S.family c).mor i) p₁)).toFunctor.map f₂)
                  ((F.map (S.base.comp ((S.family c).mor j) p₂)).toFunctor.map f₂) := by
                have haux : ∀ {q₁ q₂ : S.base.Hom W U}, q₁ = q₂ →
                    HEq ((F.map q₁).toFunctor.map f₂) ((F.map q₂).toFunctor.map f₂) := by intro q₁ q₂ hq; cases hq; exact HEq.rfl
                exact haux hp
              exact e1.trans (e3.trans e2.symm) }
        rcases (hCat U c).2 a b mm with ⟨f0, _, hf0_uniq⟩
        exact (hf0_uniq f₁ hf).trans (hf0_uniq f₂ (fun _ => rfl)).symm
      let β : StrictMonNatTrans h₁ h₂ :=
        { toNatTrans :=
            { app := βApp
              naturality := fun {t₁ t₂} u => h_hom_uniq _ _ (fun i => by
                rw [((F.map ((S.family c).mor i)).toFunctor).map_comp,
                    ((F.map ((S.family c).mor i)).toFunctor).map_comp,
                    βApp_spec t₁ i, βApp_spec t₂ i]
                exact (α i).toNatTrans.naturality u) }
          unit_app := by
            let id_cast : (F.obj U).cat.Hom (h₁.toFunctor.obj T.unit) (h₂.toFunctor.obj T.unit) :=
              h₁.preserves_unit.symm ▸ h₂.preserves_unit.symm ▸ (F.obj U).cat.id (F.obj U).unit
            have hic : HEq id_cast ((F.obj U).cat.id (F.obj U).unit) := cast_hom_heq h₁.preserves_unit.symm h₂.preserves_unit.symm ((F.obj U).cat.id (F.obj U).unit)
            have heq : βApp T.unit = id_cast := h_hom_uniq _ _ (fun i => by
              rw [βApp_spec T.unit i]
              have h1 : HEq (((F.map ((S.family c).mor i)).toFunctor).map id_cast)
                  (((F.map ((S.family c).mor i)).toFunctor).map ((F.obj U).cat.id (F.obj U).unit)) := by
                have haux : ∀ {a1 a2 b1 b2 : (F.obj U).cat.Obj} (ha : a1 = a2) (hb : b1 = b2)
                    (p : (F.obj U).cat.Hom a1 b1) (q : (F.obj U).cat.Hom a2 b2),
                    HEq p q → HEq (((F.map ((S.family c).mor i)).toFunctor).map p)
                                  (((F.map ((S.family c).mor i)).toFunctor).map q) := by
                  intro a1 a2 b1 b2 ha hb p q hpq; cases ha; cases hb; cases eq_of_heq hpq; exact HEq.rfl
                exact haux h₁.preserves_unit h₂.preserves_unit _ _ hic
              have h2 : HEq (((F.map ((S.family c).mor i)).toFunctor).map ((F.obj U).cat.id (F.obj U).unit))
                  ((F.obj ((S.family c).dom i)).cat.id (F.obj ((S.family c).dom i)).unit) := by
                have hm := ((F.map ((S.family c).mor i)).toFunctor).map_id (F.obj U).unit
                have haux : ∀ {a b : (F.obj ((S.family c).dom i)).cat.Obj}, a = b →
                    HEq ((F.obj ((S.family c).dom i)).cat.id a) ((F.obj ((S.family c).dom i)).cat.id b) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact (heq_of_eq hm).trans (haux (F.map ((S.family c).mor i)).preserves_unit)
              exact eq_of_heq ((α i).unit_app.trans (h2.symm.trans h1.symm)))
            exact (heq_of_eq heq).trans hic
          tensor_app := fun x y => by
            let t_raw := (F.obj U).tensorHom (βApp x) (βApp y)
            let t_cast : (F.obj U).cat.Hom (h₁.toFunctor.obj (T.tensorObj x y)) (h₂.toFunctor.obj (T.tensorObj x y)) :=
              (h₁.preserves_tensor_obj x y).symm ▸ (h₂.preserves_tensor_obj x y).symm ▸ t_raw
            have htc : HEq t_cast t_raw := cast_hom_heq (h₁.preserves_tensor_obj x y).symm (h₂.preserves_tensor_obj x y).symm t_raw
            have heq : βApp (T.tensorObj x y) = t_cast := h_hom_uniq _ _ (fun i => by
              rw [βApp_spec (T.tensorObj x y) i]
              have h1 : HEq (((F.map ((S.family c).mor i)).toFunctor).map t_cast)
                  (((F.map ((S.family c).mor i)).toFunctor).map t_raw) := by
                have haux : ∀ {a1 a2 b1 b2 : (F.obj U).cat.Obj} (ha : a1 = a2) (hb : b1 = b2)
                    (p : (F.obj U).cat.Hom a1 b1) (q : (F.obj U).cat.Hom a2 b2),
                    HEq p q → HEq (((F.map ((S.family c).mor i)).toFunctor).map p)
                                  (((F.map ((S.family c).mor i)).toFunctor).map q) := by
                  intro a1 a2 b1 b2 ha hb p q hpq; cases ha; cases hb; cases eq_of_heq hpq; exact HEq.rfl
                exact haux (h₁.preserves_tensor_obj x y) (h₂.preserves_tensor_obj x y) _ _ htc
              have h2 : HEq (((F.map ((S.family c).mor i)).toFunctor).map t_raw)
                  ((F.obj ((S.family c).dom i)).tensorHom ((α i).toNatTrans.app x) ((α i).toNatTrans.app y)) := by
                rw [← βApp_spec x i, ← βApp_spec y i]
                exact (F.map ((S.family c).mor i)).preserves_tensor_hom (βApp x) (βApp y)
              exact eq_of_heq (((α i).tensor_app x y).trans (h2.symm.trans h1.symm)))
            exact (heq_of_eq heq).trans htc }
      refine ⟨β, ?_, ?_⟩
      · intro i
        exact strictMonNatTrans_ext (catNatTrans_ext (fun t => βApp_spec t i))
      · intro β' hβ'
        exact strictMonNatTrans_ext (catNatTrans_ext (fun t =>
          βApp_uniq t (β'.toNatTrans.app t) (fun i =>
            congrArg (fun (q : StrictMonNatTrans _ _) => q.toNatTrans.app t) (hβ' i))))

/-! ### Part 2b: Lifting Finite-Product-Preserving `Cat2`-Sheafification to `MonCat2` -/

private def forgetMonHom {X : SmallCat} {F G : Pshv2Obj X MonCat2} (η : Pshv2Hom F G) :
    Pshv2Hom (forgetMonPshv X F) (forgetMonPshv X G) where
  app := fun U => (η.app U).toFunctor
  nat := fun f => congrArg StrictMonFunctor.toFunctor (η.nat f)

private def forgetMonCell {X : SmallCat} {F G : Pshv2Obj X MonCat2} {η θ : Pshv2Hom F G}
    (m : Pshv2Cell η θ) : Pshv2Cell (forgetMonHom η) (forgetMonHom θ) where
  app := fun U => (m.app U).toNatTrans
  nat := fun {U V} f => by
    have haux : ∀ {u1 u2 v1 v2 : StrictMonFunctor (F.obj U) (G.obj V)}
        (hu : u1 = u2) (hv : v1 = v2)
        (a : StrictMonNatTrans u1 v1) (b : StrictMonNatTrans u2 v2),
        HEq a b → HEq a.toNatTrans b.toNatTrans := by
      intro u1 u2 v1 v2 hu hv a b hab; cases hu; cases hv; cases eq_of_heq hab; exact HEq.rfl
    exact haux (η.nat f) (θ.nat f) _ _ (m.nat f)

private def monTensorPshvHom {X : SmallCat} (F : Pshv2Obj X MonCat2) :
    Pshv2Hom ((pshvBinProd X Cat2 cat2BinProd).prod (forgetMonPshv X F) (forgetMonPshv X F))
      (forgetMonPshv X F) where
  app := fun U =>
    { obj := fun p => (F.obj U).tensorObj p.1 p.2
      map := fun u => (F.obj U).tensorHom u.1 u.2
      map_id := fun p => (F.obj U).tensor_id p.1 p.2
      map_comp := fun g f => (F.obj U).tensor_comp g.1 f.1 g.2 f.2 }
  nat := fun {U V} f => by
    apply catFunctor_ext (funext (fun (p : (F.obj U).cat.Obj × (F.obj U).cat.Obj) => (F.map f).preserves_tensor_obj p.1 p.2))
    intro (p : (F.obj U).cat.Obj × (F.obj U).cat.Obj) (q : (F.obj U).cat.Obj × (F.obj U).cat.Obj) u
    exact (F.map f).preserves_tensor_hom u.1 u.2

private def monUnitPshvHom {X : SmallCat} (F : Pshv2Obj X MonCat2) :
    Pshv2Hom (pshvTerm X Cat2 cat2Terminal).term (forgetMonPshv X F) where
  app := fun U =>
    { obj := fun _ => (F.obj U).unit
      map := fun _ => (F.obj U).cat.id (F.obj U).unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => ((F.obj U).cat.id_comp _).symm }
  nat := fun {U V} f => by
    apply catFunctor_ext (funext (fun _ => (F.map f).preserves_unit))
    intro _ _ _
    have hm := ((F.map f).toFunctor).map_id (F.obj U).unit
    have haux : ∀ {a b : (F.obj V).cat.Obj}, a = b →
        HEq ((F.obj V).cat.id a) ((F.obj V).cat.id b) := by
      intro a b hab; cases hab; exact HEq.rfl
    exact (heq_of_eq hm).trans (haux (F.map f).preserves_unit)

private theorem prod_map_nat {K : TwoCat} (P : HasBinaryProducts2 K) (F : TwoFunctor K K)
    {A B C D : K.Obj} (f : K.Hom A C) (g : K.Hom B D)
    (invAB : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj (P.prod A B)))
    (hAB_r : K.comp1 (P.pair1 (F.map1 (P.fst A B)) (F.map1 (P.snd A B))) invAB = K.id1 _)
    (invCD : K.Hom (P.prod (F.obj C) (F.obj D)) (F.obj (P.prod C D)))
    (hCD_l : K.comp1 invCD (P.pair1 (F.map1 (P.fst C D)) (F.map1 (P.snd C D))) = K.id1 _) :
    K.comp1 (F.map1 (P.pair1 (K.comp1 f (P.fst A B)) (K.comp1 g (P.snd A B)))) invAB =
      K.comp1 invCD (P.pair1 (K.comp1 (F.map1 f) (P.fst _ _)) (K.comp1 (F.map1 g) (P.snd _ _))) := by
  let cmpAB := P.pair1 (F.map1 (P.fst A B)) (F.map1 (P.snd A B))
  let cmpCD := P.pair1 (F.map1 (P.fst C D)) (F.map1 (P.snd C D))
  let fg := P.pair1 (K.comp1 f (P.fst A B)) (K.comp1 g (P.snd A B))
  let Ffg := P.pair1 (K.comp1 (F.map1 f) (P.fst (F.obj A) (F.obj B)))
                     (K.comp1 (F.map1 g) (P.snd (F.obj A) (F.obj B)))
  have h1 : K.comp1 cmpCD (F.map1 fg) = K.comp1 Ffg cmpAB := by
    apply P.pair1_uniq
    · calc K.comp1 (P.fst _ _) (K.comp1 cmpCD (F.map1 fg))
          = K.comp1 (K.comp1 (P.fst _ _) cmpCD) (F.map1 fg) := (K.assoc1 _ _ _).symm
        _ = K.comp1 (F.map1 (P.fst C D)) (F.map1 fg) := congrArg (fun k => K.comp1 k _) (P.fst_pair1 _ _)
        _ = F.map1 (K.comp1 (P.fst C D) fg) := (F.map1_comp _ _).symm
        _ = F.map1 (K.comp1 f (P.fst A B)) := congrArg F.map1 (P.fst_pair1 _ _)
        _ = K.comp1 (F.map1 f) (F.map1 (P.fst A B)) := F.map1_comp _ _
        _ = K.comp1 (F.map1 f) (K.comp1 (P.fst _ _) cmpAB) := congrArg (K.comp1 _) (P.fst_pair1 _ _).symm
        _ = K.comp1 (K.comp1 (F.map1 f) (P.fst _ _)) cmpAB := (K.assoc1 _ _ _).symm
        _ = K.comp1 (K.comp1 (P.fst _ _) Ffg) cmpAB := congrArg (fun k => K.comp1 k _) (P.fst_pair1 _ _).symm
        _ = K.comp1 (P.fst _ _) (K.comp1 Ffg cmpAB) := K.assoc1 _ _ _
    · calc K.comp1 (P.snd _ _) (K.comp1 cmpCD (F.map1 fg))
          = K.comp1 (K.comp1 (P.snd _ _) cmpCD) (F.map1 fg) := (K.assoc1 _ _ _).symm
        _ = K.comp1 (F.map1 (P.snd C D)) (F.map1 fg) := congrArg (fun k => K.comp1 k _) (P.snd_pair1 _ _)
        _ = F.map1 (K.comp1 (P.snd C D) fg) := (F.map1_comp _ _).symm
        _ = F.map1 (K.comp1 g (P.snd A B)) := congrArg F.map1 (P.snd_pair1 _ _)
        _ = K.comp1 (F.map1 g) (F.map1 (P.snd A B)) := F.map1_comp _ _
        _ = K.comp1 (F.map1 g) (K.comp1 (P.snd _ _) cmpAB) := congrArg (K.comp1 _) (P.snd_pair1 _ _).symm
        _ = K.comp1 (K.comp1 (F.map1 g) (P.snd _ _)) cmpAB := (K.assoc1 _ _ _).symm
        _ = K.comp1 (K.comp1 (P.snd _ _) Ffg) cmpAB := congrArg (fun k => K.comp1 k _) (P.snd_pair1 _ _).symm
        _ = K.comp1 (P.snd _ _) (K.comp1 Ffg cmpAB) := K.assoc1 _ _ _
  calc K.comp1 (F.map1 fg) invAB
      = K.comp1 (K.comp1 (K.id1 _) (F.map1 fg)) invAB := congrArg (fun k => K.comp1 k invAB) (K.id1_comp1 _).symm
    _ = K.comp1 (K.comp1 (K.comp1 invCD cmpCD) (F.map1 fg)) invAB := congrArg (fun k => K.comp1 (K.comp1 k _) invAB) hCD_l.symm
    _ = K.comp1 (K.comp1 invCD (K.comp1 cmpCD (F.map1 fg))) invAB := congrArg (fun k => K.comp1 k invAB) (K.assoc1 _ _ _)
    _ = K.comp1 (K.comp1 invCD (K.comp1 Ffg cmpAB)) invAB := congrArg (fun k => K.comp1 (K.comp1 invCD k) invAB) h1
    _ = K.comp1 invCD (K.comp1 (K.comp1 Ffg cmpAB) invAB) := K.assoc1 _ _ _
    _ = K.comp1 invCD (K.comp1 Ffg (K.comp1 cmpAB invAB)) := congrArg (K.comp1 invCD) (K.assoc1 _ _ _)
    _ = K.comp1 invCD (K.comp1 Ffg (K.id1 _)) := congrArg (fun k => K.comp1 invCD (K.comp1 Ffg k)) hAB_r
    _ = K.comp1 invCD Ffg := congrArg (K.comp1 invCD) (K.comp1_id1 _)

private theorem prod_map_cell_nat {K : TwoCat} (P : HasBinaryProducts2 K) (F : TwoFunctor K K)
    {A B C D : K.Obj} {f₁ f₂ : K.Hom A C} {g₁ g₂ : K.Hom B D}
    (α : K.TwoCell f₁ f₂) (β : K.TwoCell g₁ g₂)
    (invAB : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj (P.prod A B)))
    (hAB_r : K.comp1 (P.pair1 (F.map1 (P.fst A B)) (F.map1 (P.snd A B))) invAB = K.id1 _)
    (invCD : K.Hom (P.prod (F.obj C) (F.obj D)) (F.obj (P.prod C D)))
    (hCD_l : K.comp1 invCD (P.pair1 (F.map1 (P.fst C D)) (F.map1 (P.snd C D))) = K.id1 _) :
    HEq (K.whiskerR (F.map2 (P.pair2
          (show K.TwoCell (K.comp1 (P.fst C D) (P.pair1 (K.comp1 f₁ (P.fst A B)) (K.comp1 g₁ (P.snd A B))))
                          (K.comp1 (P.fst C D) (P.pair1 (K.comp1 f₂ (P.fst A B)) (K.comp1 g₂ (P.snd A B)))) from
            (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ K.whiskerR α (P.fst A B))
          (show K.TwoCell (K.comp1 (P.snd C D) (P.pair1 (K.comp1 f₁ (P.fst A B)) (K.comp1 g₁ (P.snd A B))))
                          (K.comp1 (P.snd C D) (P.pair1 (K.comp1 f₂ (P.fst A B)) (K.comp1 g₂ (P.snd A B)))) from
            (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ K.whiskerR β (P.snd A B)))) invAB)
        (K.whiskerL invCD (P.pair2
          (show K.TwoCell (K.comp1 (P.fst _ _) (P.pair1 (K.comp1 (F.map1 f₁) (P.fst _ _)) (K.comp1 (F.map1 g₁) (P.snd _ _))))
                          (K.comp1 (P.fst _ _) (P.pair1 (K.comp1 (F.map1 f₂) (P.fst _ _)) (K.comp1 (F.map1 g₂) (P.snd _ _)))) from
            (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ K.whiskerR (F.map2 α) (P.fst _ _))
          (show K.TwoCell (K.comp1 (P.snd _ _) (P.pair1 (K.comp1 (F.map1 f₁) (P.fst _ _)) (K.comp1 (F.map1 g₁) (P.snd _ _))))
                          (K.comp1 (P.snd _ _) (P.pair1 (K.comp1 (F.map1 f₂) (P.fst _ _)) (K.comp1 (F.map1 g₂) (P.snd _ _)))) from
            (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ K.whiskerR (F.map2 β) (P.snd _ _)))) := by
  let cmpAB := P.pair1 (F.map1 (P.fst A B)) (F.map1 (P.snd A B))
  let cmpCD := P.pair1 (F.map1 (P.fst C D)) (F.map1 (P.snd C D))
  let m1 : K.TwoCell (K.comp1 (P.fst C D) (P.pair1 (K.comp1 f₁ (P.fst A B)) (K.comp1 g₁ (P.snd A B))))
                     (K.comp1 (P.fst C D) (P.pair1 (K.comp1 f₂ (P.fst A B)) (K.comp1 g₂ (P.snd A B)))) :=
    (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ K.whiskerR α (P.fst A B)
  let m2 : K.TwoCell (K.comp1 (P.snd C D) (P.pair1 (K.comp1 f₁ (P.fst A B)) (K.comp1 g₁ (P.snd A B))))
                     (K.comp1 (P.snd C D) (P.pair1 (K.comp1 f₂ (P.fst A B)) (K.comp1 g₂ (P.snd A B)))) :=
    (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ K.whiskerR β (P.snd A B)
  let m := P.pair2 m1 m2
  let Fm1 : K.TwoCell (K.comp1 (P.fst _ _) (P.pair1 (K.comp1 (F.map1 f₁) (P.fst _ _)) (K.comp1 (F.map1 g₁) (P.snd _ _))))
                      (K.comp1 (P.fst _ _) (P.pair1 (K.comp1 (F.map1 f₂) (P.fst _ _)) (K.comp1 (F.map1 g₂) (P.snd _ _)))) :=
    (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ K.whiskerR (F.map2 α) (P.fst _ _)
  let Fm2 : K.TwoCell (K.comp1 (P.snd _ _) (P.pair1 (K.comp1 (F.map1 f₁) (P.fst _ _)) (K.comp1 (F.map1 g₁) (P.snd _ _))))
                      (K.comp1 (P.snd _ _) (P.pair1 (K.comp1 (F.map1 f₂) (P.fst _ _)) (K.comp1 (F.map1 g₂) (P.snd _ _)))) :=
    (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ K.whiskerR (F.map2 β) (P.snd _ _)
  let Fm := P.pair2 Fm1 Fm2
  have hm_fst : HEq (K.whiskerL (P.fst C D) m) (K.whiskerR α (P.fst A B)) := by
    have h1 := heq_of_eq (P.fst_pair2 m1 m2)
    have htr : ∀ {u1 u2 v1 v2 : K.Hom (P.prod A B) C} (hu : u1 = u2) (hv : v1 = v2)
        (x : K.TwoCell u1 v1), HEq (hu ▸ hv ▸ x) x := by
      intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
    exact h1.trans (htr (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (K.whiskerR α (P.fst A B)))
  have hm_snd : HEq (K.whiskerL (P.snd C D) m) (K.whiskerR β (P.snd A B)) := by
    have h1 := heq_of_eq (P.snd_pair2 m1 m2)
    have htr : ∀ {u1 u2 v1 v2 : K.Hom (P.prod A B) D} (hu : u1 = u2) (hv : v1 = v2)
        (x : K.TwoCell u1 v1), HEq (hu ▸ hv ▸ x) x := by
      intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
    exact h1.trans (htr (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (K.whiskerR β (P.snd A B)))
  have hFm_fst : HEq (K.whiskerL (P.fst (F.obj C) (F.obj D)) Fm) (K.whiskerR (F.map2 α) (P.fst (F.obj A) (F.obj B))) := by
    have h1 := heq_of_eq (P.fst_pair2 Fm1 Fm2)
    have htr : ∀ {u1 u2 v1 v2 : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj C)} (hu : u1 = u2) (hv : v1 = v2)
        (x : K.TwoCell u1 v1), HEq (hu ▸ hv ▸ x) x := by
      intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
    exact h1.trans (htr (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (K.whiskerR (F.map2 α) (P.fst (F.obj A) (F.obj B))))
  have hFm_snd : HEq (K.whiskerL (P.snd (F.obj C) (F.obj D)) Fm) (K.whiskerR (F.map2 β) (P.snd (F.obj A) (F.obj B))) := by
    have h1 := heq_of_eq (P.snd_pair2 Fm1 Fm2)
    have htr : ∀ {u1 u2 v1 v2 : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj D)} (hu : u1 = u2) (hv : v1 = v2)
        (x : K.TwoCell u1 v1), HEq (hu ▸ hv ▸ x) x := by
      intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
    exact h1.trans (htr (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (K.whiskerR (F.map2 β) (P.snd (F.obj A) (F.obj B))))
  have hmid : HEq (K.whiskerL cmpCD (F.map2 m)) (K.whiskerR Fm cmpAB) := by
    have hproj : ∀ {u1 u2 v1 v2 : K.Hom (F.obj (P.prod A B)) (P.prod (F.obj C) (F.obj D))}
        (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
        HEq (K.whiskerL (P.fst _ _) x) (K.whiskerL (P.fst _ _) y) →
        HEq (K.whiskerL (P.snd _ _) x) (K.whiskerL (P.snd _ _) y) →
        HEq x y := by
      intro u1 u2 v1 v2 hu hv x y hx hy
      cases hu; cases hv; exact heq_of_eq (P.pair2_uniq x y (eq_of_heq hx) (eq_of_heq hy))
    have h1 : K.comp1 cmpCD (F.map1 (P.pair1 (K.comp1 f₁ (P.fst A B)) (K.comp1 g₁ (P.snd A B)))) =
        K.comp1 (P.pair1 (K.comp1 (F.map1 f₁) (P.fst _ _)) (K.comp1 (F.map1 g₁) (P.snd _ _))) cmpAB := by
      apply P.pair1_uniq
      · rw [← K.assoc1, P.fst_pair1, ← F.map1_comp, P.fst_pair1, F.map1_comp,
            ← K.assoc1, P.fst_pair1, K.assoc1, P.fst_pair1]
      · rw [← K.assoc1, P.snd_pair1, ← F.map1_comp, P.snd_pair1, F.map1_comp,
            ← K.assoc1, P.snd_pair1, K.assoc1, P.snd_pair1]
    have h2 : K.comp1 cmpCD (F.map1 (P.pair1 (K.comp1 f₂ (P.fst A B)) (K.comp1 g₂ (P.snd A B)))) =
        K.comp1 (P.pair1 (K.comp1 (F.map1 f₂) (P.fst _ _)) (K.comp1 (F.map1 g₂) (P.snd _ _))) cmpAB := by
      apply P.pair1_uniq
      · rw [← K.assoc1, P.fst_pair1, ← F.map1_comp, P.fst_pair1, F.map1_comp,
            ← K.assoc1, P.fst_pair1, K.assoc1, P.fst_pair1]
      · rw [← K.assoc1, P.snd_pair1, ← F.map1_comp, P.snd_pair1, F.map1_comp,
            ← K.assoc1, P.snd_pair1, K.assoc1, P.snd_pair1]
    apply hproj h1 h2
    · have l1 : HEq (K.whiskerL (P.fst _ _) (K.whiskerL cmpCD (F.map2 m)))
          (K.whiskerL (F.map1 (P.fst C D)) (F.map2 m)) :=
        (K.whiskerL_comp1 (P.fst _ _) cmpCD (F.map2 m)).symm.trans (by
          have haux : ∀ {u v : K.Hom (F.obj (P.prod C D)) (F.obj C)}, u = v →
              HEq (K.whiskerL u (F.map2 m)) (K.whiskerL v (F.map2 m)) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux (P.fst_pair1 _ _))
      have l2 : HEq (K.whiskerL (F.map1 (P.fst C D)) (F.map2 m))
          (F.map2 (K.whiskerL (P.fst C D) m)) := (F.map2_whiskerL (P.fst C D) m).symm
      have l3 : HEq (F.map2 (K.whiskerL (P.fst C D) m))
          (F.map2 (K.whiskerR α (P.fst A B))) := by
        have haux : ∀ {u1 u2 v1 v2 : K.Hom (P.prod A B) C} (hu : u1 = u2) (hv : v1 = v2)
            (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2), HEq x y → HEq (F.map2 x) (F.map2 y) := by
          intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
        exact haux (P.fst_pair1 _ _) (P.fst_pair1 _ _) _ _ hm_fst
      have l4 : HEq (F.map2 (K.whiskerR α (P.fst A B)))
          (K.whiskerR (F.map2 α) (F.map1 (P.fst A B))) := F.map2_whiskerR α (P.fst A B)
      have r1 : HEq (K.whiskerL (P.fst _ _) (K.whiskerR Fm cmpAB))
          (K.whiskerR (K.whiskerL (P.fst _ _) Fm) cmpAB) :=
        (K.whisker_assoc (P.fst _ _) Fm cmpAB).symm
      have r2 : HEq (K.whiskerR (K.whiskerL (P.fst _ _) Fm) cmpAB)
          (K.whiskerR (K.whiskerR (F.map2 α) (P.fst _ _)) cmpAB) := by
        have haux : ∀ {u1 u2 v1 v2 : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj C)}
            (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
            HEq x y → HEq (K.whiskerR x cmpAB) (K.whiskerR y cmpAB) := by
          intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
        exact haux (P.fst_pair1 _ _) (P.fst_pair1 _ _) _ _ hFm_fst
      have r3 : HEq (K.whiskerR (K.whiskerR (F.map2 α) (P.fst _ _)) cmpAB)
          (K.whiskerR (F.map2 α) (F.map1 (P.fst A B))) :=
        (K.whiskerR_comp1 (F.map2 α) (P.fst _ _) cmpAB).symm.trans (by
          have haux : ∀ {u v : K.Hom (F.obj (P.prod A B)) (F.obj A)}, u = v →
              HEq (K.whiskerR (F.map2 α) u) (K.whiskerR (F.map2 α) v) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux (P.fst_pair1 _ _))
      exact l1.trans (l2.trans (l3.trans (l4.trans (r3.symm.trans (r2.symm.trans r1.symm)))))
    · have l1 : HEq (K.whiskerL (P.snd _ _) (K.whiskerL cmpCD (F.map2 m)))
          (K.whiskerL (F.map1 (P.snd C D)) (F.map2 m)) :=
        (K.whiskerL_comp1 (P.snd _ _) cmpCD (F.map2 m)).symm.trans (by
          have haux : ∀ {u v : K.Hom (F.obj (P.prod C D)) (F.obj D)}, u = v →
              HEq (K.whiskerL u (F.map2 m)) (K.whiskerL v (F.map2 m)) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux (P.snd_pair1 _ _))
      have l2 : HEq (K.whiskerL (F.map1 (P.snd C D)) (F.map2 m))
          (F.map2 (K.whiskerL (P.snd C D) m)) := (F.map2_whiskerL (P.snd C D) m).symm
      have l3 : HEq (F.map2 (K.whiskerL (P.snd C D) m))
          (F.map2 (K.whiskerR β (P.snd A B))) := by
        have haux : ∀ {u1 u2 v1 v2 : K.Hom (P.prod A B) D} (hu : u1 = u2) (hv : v1 = v2)
            (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2), HEq x y → HEq (F.map2 x) (F.map2 y) := by
          intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
        exact haux (P.snd_pair1 _ _) (P.snd_pair1 _ _) _ _ hm_snd
      have l4 : HEq (F.map2 (K.whiskerR β (P.snd A B)))
          (K.whiskerR (F.map2 β) (F.map1 (P.snd A B))) := F.map2_whiskerR β (P.snd A B)
      have r1 : HEq (K.whiskerL (P.snd _ _) (K.whiskerR Fm cmpAB))
          (K.whiskerR (K.whiskerL (P.snd _ _) Fm) cmpAB) :=
        (K.whisker_assoc (P.snd _ _) Fm cmpAB).symm
      have r2 : HEq (K.whiskerR (K.whiskerL (P.snd _ _) Fm) cmpAB)
          (K.whiskerR (K.whiskerR (F.map2 β) (P.snd _ _)) cmpAB) := by
        have haux : ∀ {u1 u2 v1 v2 : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj D)}
            (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
            HEq x y → HEq (K.whiskerR x cmpAB) (K.whiskerR y cmpAB) := by
          intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
        exact haux (P.snd_pair1 _ _) (P.snd_pair1 _ _) _ _ hFm_snd
      have r3 : HEq (K.whiskerR (K.whiskerR (F.map2 β) (P.snd _ _)) cmpAB)
          (K.whiskerR (F.map2 β) (F.map1 (P.snd A B))) :=
        (K.whiskerR_comp1 (F.map2 β) (P.snd _ _) cmpAB).symm.trans (by
          have haux : ∀ {u v : K.Hom (F.obj (P.prod A B)) (F.obj B)}, u = v →
              HEq (K.whiskerR (F.map2 β) u) (K.whiskerR (F.map2 β) v) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux (P.snd_pair1 _ _))
      exact l1.trans (l2.trans (l3.trans (l4.trans (r3.symm.trans (r2.symm.trans r1.symm)))))
  have s1 : HEq (K.whiskerR (F.map2 m) invAB)
      (K.whiskerR (K.whiskerL (K.comp1 invCD cmpCD) (F.map2 m)) invAB) := by
    have h1 := (K.whiskerL_id1 (F.map2 m)).symm
    have h2 : HEq (K.whiskerL (K.id1 _) (F.map2 m)) (K.whiskerL (K.comp1 invCD cmpCD) (F.map2 m)) := by
      have haux : ∀ {u v : K.Hom (F.obj (P.prod C D)) (F.obj (P.prod C D))}, u = v →
          HEq (K.whiskerL u (F.map2 m)) (K.whiskerL v (F.map2 m)) := by
        intro u v huv; cases huv; exact HEq.rfl
      exact haux hCD_l.symm
    have haux : ∀ {u1 u2 v1 v2 : K.Hom (F.obj (P.prod A B)) (F.obj (P.prod C D))}
        (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
        HEq x y → HEq (K.whiskerR x invAB) (K.whiskerR y invAB) := by
      intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact haux ((K.id1_comp1 _).symm.trans (congrArg (fun k => K.comp1 k _) hCD_l.symm))
               ((K.id1_comp1 _).symm.trans (congrArg (fun k => K.comp1 k _) hCD_l.symm))
               _ _ (h1.trans h2)
  have s2 : HEq (K.whiskerR (K.whiskerL (K.comp1 invCD cmpCD) (F.map2 m)) invAB)
      (K.whiskerR (K.whiskerL invCD (K.whiskerL cmpCD (F.map2 m))) invAB) := by
    have haux : ∀ {u1 u2 v1 v2 : K.Hom (F.obj (P.prod A B)) (F.obj (P.prod C D))}
        (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
        HEq x y → HEq (K.whiskerR x invAB) (K.whiskerR y invAB) := by
      intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact haux (K.assoc1 _ _ _) (K.assoc1 _ _ _) _ _ (K.whiskerL_comp1 invCD cmpCD (F.map2 m))
  have s3 : HEq (K.whiskerR (K.whiskerL invCD (K.whiskerL cmpCD (F.map2 m))) invAB)
      (K.whiskerR (K.whiskerL invCD (K.whiskerR Fm cmpAB)) invAB) := by
    have h1 : K.comp1 cmpCD (F.map1 (P.pair1 (K.comp1 f₁ (P.fst A B)) (K.comp1 g₁ (P.snd A B)))) =
        K.comp1 (P.pair1 (K.comp1 (F.map1 f₁) (P.fst _ _)) (K.comp1 (F.map1 g₁) (P.snd _ _))) cmpAB := by
      apply P.pair1_uniq
      · rw [← K.assoc1, P.fst_pair1, ← F.map1_comp, P.fst_pair1, F.map1_comp, ← K.assoc1, P.fst_pair1, K.assoc1, P.fst_pair1]
      · rw [← K.assoc1, P.snd_pair1, ← F.map1_comp, P.snd_pair1, F.map1_comp, ← K.assoc1, P.snd_pair1, K.assoc1, P.snd_pair1]
    have h2 : K.comp1 cmpCD (F.map1 (P.pair1 (K.comp1 f₂ (P.fst A B)) (K.comp1 g₂ (P.snd A B)))) =
        K.comp1 (P.pair1 (K.comp1 (F.map1 f₂) (P.fst _ _)) (K.comp1 (F.map1 g₂) (P.snd _ _))) cmpAB := by
      apply P.pair1_uniq
      · rw [← K.assoc1, P.fst_pair1, ← F.map1_comp, P.fst_pair1, F.map1_comp, ← K.assoc1, P.fst_pair1, K.assoc1, P.fst_pair1]
      · rw [← K.assoc1, P.snd_pair1, ← F.map1_comp, P.snd_pair1, F.map1_comp, ← K.assoc1, P.snd_pair1, K.assoc1, P.snd_pair1]
    have haux : ∀ {u1 u2 v1 v2 : K.Hom (F.obj (P.prod A B)) (P.prod (F.obj C) (F.obj D))}
        (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
        HEq x y → HEq (K.whiskerR (K.whiskerL invCD x) invAB) (K.whiskerR (K.whiskerL invCD y) invAB) := by
      intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact haux h1 h2 _ _ hmid
  have s4 : HEq (K.whiskerR (K.whiskerL invCD (K.whiskerR Fm cmpAB)) invAB)
      (K.whiskerL invCD (K.whiskerR (K.whiskerR Fm cmpAB) invAB)) :=
    K.whisker_assoc invCD (K.whiskerR Fm cmpAB) invAB
  have s5 : HEq (K.whiskerL invCD (K.whiskerR (K.whiskerR Fm cmpAB) invAB))
      (K.whiskerL invCD Fm) := by
    have h1 := (K.whiskerR_comp1 Fm cmpAB invAB).symm
    have h2 : HEq (K.whiskerR Fm (K.comp1 cmpAB invAB)) (K.whiskerR Fm (K.id1 _)) := by
      have haux : ∀ {u v : K.Hom (P.prod (F.obj A) (F.obj B)) (P.prod (F.obj A) (F.obj B))}, u = v →
          HEq (K.whiskerR Fm u) (K.whiskerR Fm v) := by
        intro u v huv; cases huv; exact HEq.rfl
      exact haux hAB_r
    have h3 := K.whiskerR_id1 Fm
    have haux : ∀ {u1 u2 v1 v2 : K.Hom (P.prod (F.obj A) (F.obj B)) (P.prod (F.obj C) (F.obj D))}
        (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
        HEq x y → HEq (K.whiskerL invCD x) (K.whiskerL invCD y) := by
      intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact haux ((K.assoc1 _ _ _).trans ((congrArg (K.comp1 _) hAB_r).trans (K.comp1_id1 _)))
               ((K.assoc1 _ _ _).trans ((congrArg (K.comp1 _) hAB_r).trans (K.comp1_id1 _)))
               _ _ (h1.trans (h2.trans h3))
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private abbrev pshvCatK (S : GrothendieckSite) : TwoCat := PshvTwoCat S.base Cat2
private abbrev pshvCatP (S : GrothendieckSite) : HasBinaryProducts2 (pshvCatK S) :=
  pshvBinProd S.base Cat2 cat2BinProd
private abbrev pshvCatT (S : GrothendieckSite) : HasTerminal2 (pshvCatK S) :=
  pshvTerm S.base Cat2 cat2Terminal

private theorem part2b_hmul_assoc (S : GrothendieckSite)
    (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2))
    (invP : ∀ A B : (pshvCatK S).Obj, (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj A) (R.L.obj B)) (R.L.obj ((pshvCatP S).prod A B)))
    (invP_l : ∀ A B : (pshvCatK S).Obj,
      (pshvCatK S).comp1 (invP A B) ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) = (pshvCatK S).id1 _)
    (invP_r : ∀ A B : (pshvCatK S).Obj,
      (pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) (invP A B) = (pshvCatK S).id1 _)
    (F : Pshv2Obj S.base MonCat2) :
    let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
    let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) :=
      fun F => monTensorPshvHom F
    let mulL : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
              (R.L.obj (forgetO F)) :=
      fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
    let A := R.L.obj (forgetO F)
    (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A)) =
    (pshvCatK S).comp1 (mulL F)
      ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst A ((pshvCatP S).prod A A)) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd A ((pshvCatP S).prod A A))))
        ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A)))) := by
  have hL_comp : ∀ {A B C : (pshvCatK S).Obj} (g : (pshvCatK S).Hom B C) (f : (pshvCatK S).Hom A B),
      R.L.map1 ((pshvCatK S).comp1 g f) = (pshvCatK S).comp1 (R.L.map1 g) (R.L.map1 f) := R.L.map1_comp
  have hfst_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).fst A B) ((pshvCatP S).pair1 f g) = f := (pshvCatP S).fst_pair1
  have hsnd_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).snd A B) ((pshvCatP S).pair1 f g) = g := (pshvCatP S).snd_pair1
  let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
  let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) :=
    fun F => monTensorPshvHom F
  let mulL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
            (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
  dsimp only []
  let UF : (pshvCatK S).Obj := forgetO F
  let A := R.L.obj UF
  let m : (pshvCatK S).Hom ((pshvCatP S).prod UF UF) UF := monTensH F
  let cmp2 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF))
  let cmp21 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF)) (R.L.map1 ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF))
  let cmp12 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF ((pshvCatP S).prod UF UF))) (R.L.map1 ((pshvCatP S).snd UF ((pshvCatP S).prod UF UF)))
  let cmp3L := (pshvCatP S).pair1 ((pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))) (R.L.map1 ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF))
  let cmp3R := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF ((pshvCatP S).prod UF UF))) ((pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).snd UF ((pshvCatP S).prod UF UF))))
  let inv3L := (pshvCatK S).comp1 (invP ((pshvCatP S).prod UF UF) UF)
    ((pshvCatP S).pair1 ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A))
  have hcmp3L_r : (pshvCatK S).comp1 cmp3L inv3L = (pshvCatK S).id1 ((pshvCatP S).prod ((pshvCatP S).prod A A) A) := by
    apply (pshvCatP S).pair1_uniq
    · calc (pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 cmp3L inv3L)
          = (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) cmp3L) inv3L := ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).fst _ _))) inv3L := congrArg (fun k => (pshvCatK S).comp1 k _) (hfst_pair1 _ _)
        _ = (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 (R.L.map1 ((pshvCatP S).fst _ _)) inv3L) := (pshvCatK S).assoc1 _ _ _
        _ = (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) cmp21) inv3L) :=
            congrArg ((pshvCatK S).comp1 cmp2) (congrArg (fun k => (pshvCatK S).comp1 k _) (hfst_pair1 _ _).symm)
        _ = (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 cmp21 inv3L)) := congrArg ((pshvCatK S).comp1 cmp2) ((pshvCatK S).assoc1 _ _ _)
        _ = (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 ((pshvCatK S).comp1 cmp21 (invP _ _))
              ((pshvCatP S).pair1 ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _)))) :=
            congrArg (fun k => (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) k)) ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 ((pshvCatP S).fst _ _)
              ((pshvCatP S).pair1 ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) := by
            dsimp only [cmp2, cmp21]; rw [invP_r, (pshvCatK S).id1_comp1]
        _ = (pshvCatK S).comp1 cmp2 ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).fst _ _)) := congrArg ((pshvCatK S).comp1 cmp2) (hfst_pair1 _ _)
        _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 cmp2 (invP UF UF)) ((pshvCatP S).fst _ _) := ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatK S).id1 _) := by dsimp only [cmp2]; rw [invP_r, (pshvCatK S).id1_comp1, (pshvCatK S).comp1_id1]
    · calc (pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatK S).comp1 cmp3L inv3L)
          = (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatP S).snd _ _) cmp3L) inv3L := ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 (R.L.map1 ((pshvCatP S).snd _ _)) inv3L := congrArg (fun k => (pshvCatK S).comp1 k _) (hsnd_pair1 _ _)
        _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatP S).snd _ _) cmp21) inv3L := congrArg (fun k => (pshvCatK S).comp1 k _) (hsnd_pair1 _ _).symm
        _ = (pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatK S).comp1 cmp21 inv3L) := (pshvCatK S).assoc1 _ _ _
        _ = (pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatK S).comp1 ((pshvCatK S).comp1 cmp21 (invP _ _))
              ((pshvCatP S).pair1 ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) :=
            congrArg ((pshvCatK S).comp1 ((pshvCatP S).snd _ _)) ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _)) := by
            dsimp only [cmp2, cmp21]; rw [invP_r, (pshvCatK S).id1_comp1]
        _ = (pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatK S).id1 _) := by rw [hsnd_pair1, (pshvCatK S).comp1_id1]
  have hmul_cmp2 : (pshvCatK S).comp1 (mulL F) cmp2 = R.L.map1 m := by
    calc (pshvCatK S).comp1 (mulL F) cmp2
        = (pshvCatK S).comp1 (R.L.map1 m) ((pshvCatK S).comp1 (invP UF UF) cmp2) := (pshvCatK S).assoc1 _ _ _
      _ = R.L.map1 m := by dsimp only [cmp2]; rw [invP_l, (pshvCatK S).comp1_id1]
  let assocUF := (pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))
    ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF)) ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF))
  let assocA := (pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
    ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A))
  have hassoc_nat : (pshvCatK S).comp1 assocA cmp3L = (pshvCatK S).comp1 cmp3R (R.L.map1 assocUF) := by
    apply (pshvCatP S).pair1_uniq
    · rw [← (pshvCatK S).assoc1, hfst_pair1, (pshvCatK S).assoc1, hfst_pair1, ← (pshvCatK S).assoc1, hfst_pair1,
          ← (pshvCatK S).assoc1, hfst_pair1, ← hL_comp, ← hL_comp]
      exact congrArg R.L.map1 (hfst_pair1 _ _).symm
    · apply (pshvCatP S).pair1_uniq
      · dsimp only [assocA, cmp3L, cmp3R, cmp2, assocUF]
        have hl : (pshvCatK S).comp1 ((pshvCatP S).fst A A)
            ((pshvCatK S).comp1 ((pshvCatP S).snd A ((pshvCatP S).prod A A))
              ((pshvCatK S).comp1
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
                  ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
                    ((pshvCatP S).snd ((pshvCatP S).prod A A) A)))
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF)))
                  (R.L.map1 ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))) (R.L.map1 ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF))))) =
            R.L.map1 ((pshvCatK S).comp1 ((pshvCatP S).snd UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF)) := by
          rw [← (pshvCatK S).assoc1 ((pshvCatP S).snd A ((pshvCatP S).prod A A)), hsnd_pair1,
              ← (pshvCatK S).assoc1 ((pshvCatP S).fst A A), hfst_pair1,
              (pshvCatK S).assoc1 ((pshvCatP S).snd A A), hfst_pair1,
              ← (pshvCatK S).assoc1 ((pshvCatP S).snd A A), hsnd_pair1, ← hL_comp]
        have hr : (pshvCatK S).comp1 ((pshvCatP S).fst A A)
            ((pshvCatK S).comp1 ((pshvCatP S).snd A ((pshvCatP S).prod A A))
              ((pshvCatK S).comp1
                ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF ((pshvCatP S).prod UF UF)))
                  ((pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF)))
                    (R.L.map1 ((pshvCatP S).snd UF ((pshvCatP S).prod UF UF)))))
                (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))
                  ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))
                    ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF)))))) =
            R.L.map1 ((pshvCatK S).comp1 ((pshvCatP S).snd UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF)) := by
          rw [← (pshvCatK S).assoc1 ((pshvCatP S).snd A ((pshvCatP S).prod A A)), hsnd_pair1,
              ← (pshvCatK S).assoc1 ((pshvCatP S).fst A A), ← (pshvCatK S).assoc1 ((pshvCatP S).fst A A),
              hfst_pair1, ← hL_comp, ← hL_comp, (pshvCatK S).assoc1, hsnd_pair1, hfst_pair1]
        exact hl.trans hr.symm
      · dsimp only [assocA, cmp3L, cmp3R, cmp2, assocUF]
        have hl : (pshvCatK S).comp1 ((pshvCatP S).snd A A)
            ((pshvCatK S).comp1 ((pshvCatP S).snd A ((pshvCatP S).prod A A))
              ((pshvCatK S).comp1
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
                  ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
                    ((pshvCatP S).snd ((pshvCatP S).prod A A) A)))
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF)))
                  (R.L.map1 ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))) (R.L.map1 ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF))))) =
            R.L.map1 ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF) := by
          rw [← (pshvCatK S).assoc1 ((pshvCatP S).snd A ((pshvCatP S).prod A A)), hsnd_pair1,
              ← (pshvCatK S).assoc1 ((pshvCatP S).snd A A), hsnd_pair1, hsnd_pair1]
        have hr : (pshvCatK S).comp1 ((pshvCatP S).snd A A)
            ((pshvCatK S).comp1 ((pshvCatP S).snd A ((pshvCatP S).prod A A))
              ((pshvCatK S).comp1
                ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF ((pshvCatP S).prod UF UF)))
                  ((pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF)))
                    (R.L.map1 ((pshvCatP S).snd UF ((pshvCatP S).prod UF UF)))))
                (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))
                  ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd UF UF) ((pshvCatP S).fst ((pshvCatP S).prod UF UF) UF))
                    ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF)))))) =
            R.L.map1 ((pshvCatP S).snd ((pshvCatP S).prod UF UF) UF) := by
          rw [← (pshvCatK S).assoc1 ((pshvCatP S).snd A ((pshvCatP S).prod A A)), hsnd_pair1,
              ← (pshvCatK S).assoc1 ((pshvCatP S).snd A A), ← (pshvCatK S).assoc1 ((pshvCatP S).snd A A),
              hsnd_pair1, ← hL_comp, ← hL_comp, (pshvCatK S).assoc1, hsnd_pair1, hsnd_pair1]
        exact hl.trans hr.symm
  have hlhs : (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) cmp3L =
      R.L.map1 ((pshvCatK S).comp1 m ((pshvCatP S).pair1 ((pshvCatK S).comp1 m ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) := by
    have hmid : (pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _)) cmp3L =
        (pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 m ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) := by
      apply (pshvCatP S).pair1_uniq
      · rw [← (pshvCatK S).assoc1, hfst_pair1, (pshvCatK S).assoc1, hfst_pair1, ← (pshvCatK S).assoc1, hmul_cmp2,
            ← (pshvCatK S).assoc1, hfst_pair1, ← hL_comp, ← hL_comp, hfst_pair1]
      · rw [← (pshvCatK S).assoc1, hsnd_pair1, hsnd_pair1, ← (pshvCatK S).assoc1, hsnd_pair1,
            ← hL_comp, hsnd_pair1]
    rw [(pshvCatK S).assoc1, hmid, ← (pshvCatK S).assoc1, hmul_cmp2, ← hL_comp]
  have hrhs : (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F)
        ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) assocA)) cmp3L =
      R.L.map1 ((pshvCatK S).comp1 m ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 m ((pshvCatP S).snd _ _))) assocUF)) := by
    have hmid : (pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) cmp3R =
        (pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 m ((pshvCatP S).snd _ _)))) := by
      apply (pshvCatP S).pair1_uniq
      · rw [← (pshvCatK S).assoc1, hfst_pair1, hfst_pair1, ← (pshvCatK S).assoc1, hfst_pair1,
            ← hL_comp, hfst_pair1]
      · rw [← (pshvCatK S).assoc1, hsnd_pair1, (pshvCatK S).assoc1, hsnd_pair1, ← (pshvCatK S).assoc1, hmul_cmp2,
            ← (pshvCatK S).assoc1, hsnd_pair1, ← hL_comp, ← hL_comp, hsnd_pair1]
    calc (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F)
            ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) assocA)) cmp3L
        = (pshvCatK S).comp1 (mulL F) ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _)))
            ((pshvCatK S).comp1 assocA cmp3L)) := ((pshvCatK S).assoc1 _ _ _).trans (congrArg ((pshvCatK S).comp1 (mulL F)) ((pshvCatK S).assoc1 _ _ _))
      _ = (pshvCatK S).comp1 (mulL F) ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _)))
            ((pshvCatK S).comp1 cmp3R (R.L.map1 assocUF))) := by rw [hassoc_nat]
      _ = (pshvCatK S).comp1 (mulL F) ((pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) cmp3R)
            (R.L.map1 assocUF)) := congrArg ((pshvCatK S).comp1 (mulL F)) ((pshvCatK S).assoc1 _ _ _).symm
      _ = (pshvCatK S).comp1 (mulL F) ((pshvCatK S).comp1 ((pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 m ((pshvCatP S).snd _ _)))))
            (R.L.map1 assocUF)) := by rw [hmid]
      _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F) cmp2)
            ((pshvCatK S).comp1 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 m ((pshvCatP S).snd _ _)))) (R.L.map1 assocUF)) := (congrArg ((pshvCatK S).comp1 (mulL F)) ((pshvCatK S).assoc1 _ _ _)).trans ((pshvCatK S).assoc1 _ _ _).symm
      _ = R.L.map1 ((pshvCatK S).comp1 m ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 m ((pshvCatP S).snd _ _))) assocUF)) := by
          rw [hmul_cmp2, ← hL_comp, ← hL_comp]
  have hF_assoc : (pshvCatK S).comp1 m ((pshvCatP S).pair1 ((pshvCatK S).comp1 m ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _)) =
      (pshvCatK S).comp1 m ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 m ((pshvCatP S).snd _ _))) assocUF) := by
    apply pshv2Hom_ext
    intro U
    apply catFunctor_ext (funext (fun (p : ((F.obj U).cat.Obj × (F.obj U).cat.Obj) × (F.obj U).cat.Obj) => (F.obj U).tensor_assoc_obj p.1.1 p.1.2 p.2))
    intro p q u
    exact (F.obj U).tensor_assoc_hom u.1.1 u.1.2 u.2
  have hcomp_eq : (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) cmp3L =
      (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F)
        ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) assocA)) cmp3L :=
    hlhs.trans ((congrArg R.L.map1 hF_assoc).trans hrhs.symm)
  calc (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))
      = (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) ((pshvCatK S).comp1 cmp3L inv3L) := by
        rw [hcmp3L_r, (pshvCatK S).comp1_id1]
    _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst _ _)) ((pshvCatP S).snd _ _))) cmp3L) inv3L :=
        ((pshvCatK S).assoc1 _ _ _).symm
    _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F)
          ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) assocA)) cmp3L) inv3L :=
        congrArg (fun k => (pshvCatK S).comp1 k inv3L) hcomp_eq
    _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 (mulL F)
          ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) assocA)) ((pshvCatK S).comp1 cmp3L inv3L) :=
        (pshvCatK S).assoc1 _ _ _
    _ = (pshvCatK S).comp1 (mulL F)
          ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst _ _) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd _ _))) assocA) := by
        rw [hcmp3L_r, (pshvCatK S).comp1_id1]

private theorem part2b_hmul_unit_l (S : GrothendieckSite)
    (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2))
    (invP : ∀ A B : (pshvCatK S).Obj, (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj A) (R.L.obj B)) (R.L.obj ((pshvCatP S).prod A B)))
    (invP_l : ∀ A B : (pshvCatK S).Obj,
      (pshvCatK S).comp1 (invP A B) ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) = (pshvCatK S).id1 _)
    (invT : (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (pshvCatT S).term))
    (hL_toTerm : ∀ A : (pshvCatK S).Obj, R.L.map1 ((pshvCatT S).toTerm A) = (pshvCatK S).comp1 invT ((pshvCatT S).toTerm (R.L.obj A)))
    (F : Pshv2Obj S.base MonCat2) :
    let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
    let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) := fun F => monTensorPshvHom F
    let monUnitH : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom (pshvCatT S).term (forgetO F) := fun F => monUnitPshvHom F
    let mulL : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (R.L.obj (forgetO F)) :=
      fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
    let unitL : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (forgetO F)) :=
      fun F => (pshvCatK S).comp1 (R.L.map1 (monUnitH F)) invT
    let A := R.L.obj (forgetO F)
    (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) ((pshvCatK S).id1 A)) = (pshvCatK S).id1 A := by
  have hL_comp : ∀ {A B C : (pshvCatK S).Obj} (g : (pshvCatK S).Hom B C) (f : (pshvCatK S).Hom A B),
      R.L.map1 ((pshvCatK S).comp1 g f) = (pshvCatK S).comp1 (R.L.map1 g) (R.L.map1 f) := R.L.map1_comp
  have hL_id : ∀ A : (pshvCatK S).Obj, R.L.map1 ((pshvCatK S).id1 A) = (pshvCatK S).id1 (R.L.obj A) := R.L.map1_id
  have hfst_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).fst A B) ((pshvCatP S).pair1 f g) = f := (pshvCatP S).fst_pair1
  have hsnd_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).snd A B) ((pshvCatP S).pair1 f g) = g := (pshvCatP S).snd_pair1
  let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
  let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) := fun F => monTensorPshvHom F
  let monUnitH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom (pshvCatT S).term (forgetO F) := fun F => monUnitPshvHom F
  let mulL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
  let unitL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monUnitH F)) invT
  dsimp only []
  let UF : (pshvCatK S).Obj := forgetO F
  let A := R.L.obj UF
  let cmp2 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF))
  have h1 : (pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF)) ((pshvCatK S).id1 UF))) =
      (pshvCatP S).pair1 ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) ((pshvCatK S).id1 A) := by
    apply (pshvCatP S).pair1_uniq
    · rw [← (pshvCatK S).assoc1, hfst_pair1, ← hL_comp, hfst_pair1, hL_comp, hL_toTerm UF,
          ← (pshvCatK S).assoc1, hfst_pair1]
    · rw [← (pshvCatK S).assoc1, hsnd_pair1, ← hL_comp, hsnd_pair1, hL_id, hsnd_pair1]
  have h2 : (pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) ((pshvCatK S).id1 A)) =
      R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF)) ((pshvCatK S).id1 UF)) := by
    rw [← h1, ← (pshvCatK S).assoc1]; dsimp only [cmp2]; rw [invP_l, (pshvCatK S).id1_comp1]
  have hF_ul : (pshvCatK S).comp1 (monTensH F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF)) ((pshvCatK S).id1 UF)) =
      (pshvCatK S).id1 UF := by
    apply pshv2Hom_ext
    intro U
    apply catFunctor_ext (funext (fun x => (F.obj U).tensor_unit_left_obj x))
    intro a b u
    exact (F.obj U).tensor_unit_left_hom u
  calc (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) ((pshvCatK S).id1 A))
      = (pshvCatK S).comp1 (R.L.map1 (monTensH F))
          ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) ((pshvCatK S).id1 A))) := (pshvCatK S).assoc1 _ _ _
    _ = (pshvCatK S).comp1 (R.L.map1 (monTensH F))
          (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF)) ((pshvCatK S).id1 UF))) := by rw [h2]
    _ = R.L.map1 ((pshvCatK S).id1 UF) := by rw [← hL_comp, hF_ul]
    _ = (pshvCatK S).id1 A := hL_id UF

private theorem part2b_hmul_unit_r (S : GrothendieckSite)
    (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2))
    (invP : ∀ A B : (pshvCatK S).Obj, (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj A) (R.L.obj B)) (R.L.obj ((pshvCatP S).prod A B)))
    (invP_l : ∀ A B : (pshvCatK S).Obj,
      (pshvCatK S).comp1 (invP A B) ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) = (pshvCatK S).id1 _)
    (invT : (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (pshvCatT S).term))
    (hL_toTerm : ∀ A : (pshvCatK S).Obj, R.L.map1 ((pshvCatT S).toTerm A) = (pshvCatK S).comp1 invT ((pshvCatT S).toTerm (R.L.obj A)))
    (F : Pshv2Obj S.base MonCat2) :
    let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
    let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) := fun F => monTensorPshvHom F
    let monUnitH : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom (pshvCatT S).term (forgetO F) := fun F => monUnitPshvHom F
    let mulL : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (R.L.obj (forgetO F)) :=
      fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
    let unitL : ∀ F : Pshv2Obj S.base MonCat2,
        (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (forgetO F)) :=
      fun F => (pshvCatK S).comp1 (R.L.map1 (monUnitH F)) invT
    let A := R.L.obj (forgetO F)
    (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).id1 A) ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A))) = (pshvCatK S).id1 A := by
  have hL_comp : ∀ {A B C : (pshvCatK S).Obj} (g : (pshvCatK S).Hom B C) (f : (pshvCatK S).Hom A B),
      R.L.map1 ((pshvCatK S).comp1 g f) = (pshvCatK S).comp1 (R.L.map1 g) (R.L.map1 f) := R.L.map1_comp
  have hL_id : ∀ A : (pshvCatK S).Obj, R.L.map1 ((pshvCatK S).id1 A) = (pshvCatK S).id1 (R.L.obj A) := R.L.map1_id
  have hfst_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).fst A B) ((pshvCatP S).pair1 f g) = f := (pshvCatP S).fst_pair1
  have hsnd_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).snd A B) ((pshvCatP S).pair1 f g) = g := (pshvCatP S).snd_pair1
  let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
  let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) := fun F => monTensorPshvHom F
  let monUnitH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom (pshvCatT S).term (forgetO F) := fun F => monUnitPshvHom F
  let mulL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
  let unitL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monUnitH F)) invT
  dsimp only []
  let UF : (pshvCatK S).Obj := forgetO F
  let A := R.L.obj UF
  let cmp2 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF))
  have h1 : (pshvCatK S).comp1 cmp2 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).id1 UF) ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF)))) =
      (pshvCatP S).pair1 ((pshvCatK S).id1 A) ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) := by
    apply (pshvCatP S).pair1_uniq
    · rw [← (pshvCatK S).assoc1, hfst_pair1, ← hL_comp, hfst_pair1, hL_id, hfst_pair1]
    · rw [← (pshvCatK S).assoc1, hsnd_pair1, ← hL_comp, hsnd_pair1, hL_comp, hL_toTerm UF,
          ← (pshvCatK S).assoc1, hsnd_pair1]
  have h2 : (pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).pair1 ((pshvCatK S).id1 A) ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A))) =
      R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).id1 UF) ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF))) := by
    rw [← h1, ← (pshvCatK S).assoc1]; dsimp only [cmp2]; rw [invP_l, (pshvCatK S).id1_comp1]
  have hF_ur : (pshvCatK S).comp1 (monTensH F) ((pshvCatP S).pair1 ((pshvCatK S).id1 UF) ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF))) =
      (pshvCatK S).id1 UF := by
    apply pshv2Hom_ext
    intro U
    apply catFunctor_ext (funext (fun x => (F.obj U).tensor_unit_right_obj x))
    intro a b u
    exact (F.obj U).tensor_unit_right_hom u
  calc (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).id1 A) ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)))
      = (pshvCatK S).comp1 (R.L.map1 (monTensH F))
          ((pshvCatK S).comp1 (invP UF UF) ((pshvCatP S).pair1 ((pshvCatK S).id1 A) ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)))) := (pshvCatK S).assoc1 _ _ _
    _ = (pshvCatK S).comp1 (R.L.map1 (monTensH F))
          (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).id1 UF) ((pshvCatK S).comp1 (monUnitH F) ((pshvCatT S).toTerm UF)))) := by rw [h2]
    _ = R.L.map1 ((pshvCatK S).id1 UF) := by rw [← hL_comp, hF_ur]
    _ = (pshvCatK S).id1 A := hL_id UF

private theorem part2b_hmul_cell (S : GrothendieckSite)
    (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2))
    (invP : ∀ A B : (pshvCatK S).Obj, (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj A) (R.L.obj B)) (R.L.obj ((pshvCatP S).prod A B)))
    (invP_l : ∀ A B : (pshvCatK S).Obj,
        (pshvCatK S).comp1 (invP A B) ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) = (pshvCatK S).id1 _)
    (invP_r : ∀ A B : (pshvCatK S).Obj,
        (pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) (invP A B) = (pshvCatK S).id1 _)
    {F G : Pshv2Obj S.base MonCat2} {η θ : Pshv2Hom F G} (m : Pshv2Cell η θ) :
    let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun X => forgetMonPshv S.base X
    let forgetH : ∀ {X Y : Pshv2Obj S.base MonCat2}, Pshv2Hom X Y → (pshvCatK S).Hom (forgetO X) (forgetO Y) := fun f => forgetMonHom f
    let monTensH : ∀ X : Pshv2Obj S.base MonCat2, (pshvCatK S).Hom ((pshvCatP S).prod (forgetO X) (forgetO X)) (forgetO X) := fun X => monTensorPshvHom X
    let mulL : ∀ X : Pshv2Obj S.base MonCat2, (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO X)) (R.L.obj (forgetO X))) (R.L.obj (forgetO X)) :=
      fun X => (pshvCatK S).comp1 (R.L.map1 (monTensH X)) (invP (forgetO X) (forgetO X))
    let Um : (pshvCatK S).TwoCell (forgetH η) (forgetH θ) := forgetMonCell m
    let LUm1 : (pshvCatK S).TwoCell
        ((pshvCatK S).comp1 ((pshvCatP S).fst (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))))
        ((pshvCatK S).comp1 ((pshvCatP S).fst (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))))) :=
      ((pshvCatP S).fst_pair1 _ _).symm ▸ ((pshvCatP S).fst_pair1 _ _).symm ▸ (pshvCatK S).whiskerR (R.L.map2 Um) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
    let LUm2 : (pshvCatK S).TwoCell
        ((pshvCatK S).comp1 ((pshvCatP S).snd (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))))
        ((pshvCatK S).comp1 ((pshvCatP S).snd (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))))) :=
      ((pshvCatP S).snd_pair1 _ _).symm ▸ ((pshvCatP S).snd_pair1 _ _).symm ▸ (pshvCatK S).whiskerR (R.L.map2 Um) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
    HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (mulL F))
        ((pshvCatK S).whiskerL (mulL G) ((pshvCatP S).pair2 LUm1 LUm2)) := by
  intro forgetO forgetH monTensH mulL Um LUm1 LUm2
  have hL_comp : ∀ {A B C : (pshvCatK S).Obj} (g : (pshvCatK S).Hom B C) (f : (pshvCatK S).Hom A B),
      R.L.map1 ((pshvCatK S).comp1 g f) = (pshvCatK S).comp1 (R.L.map1 g) (R.L.map1 f) := R.L.map1_comp
  have hfst_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).fst A B) ((pshvCatP S).pair1 f g) = f := (pshvCatP S).fst_pair1
  have hsnd_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).snd A B) ((pshvCatP S).pair1 f g) = g := (pshvCatP S).snd_pair1
  let mProd := (pshvCatP S).pair2
    (show (pshvCatK S).TwoCell ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).fst _ _))
                                                  ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).snd _ _))))
                    ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).fst _ _))
                                                  ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).snd _ _)))) from
      (hfst_pair1 _ _).symm ▸ (hfst_pair1 _ _).symm ▸ (pshvCatK S).whiskerR Um ((pshvCatP S).fst _ _))
    (show (pshvCatK S).TwoCell ((pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).fst _ _))
                                                  ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).snd _ _))))
                    ((pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).fst _ _))
                                                  ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).snd _ _)))) from
      (hsnd_pair1 _ _).symm ▸ (hsnd_pair1 _ _).symm ▸ (pshvCatK S).whiskerR Um ((pshvCatP S).snd _ _))
  have hm_t1 : (pshvCatK S).comp1 (forgetH η) (monTensH F) =
      (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).fst _ _))
                                            ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).snd _ _))) := by
    apply pshv2Hom_ext; intro U
    apply catFunctor_ext (funext (fun (p : (F.obj U).cat.Obj × (F.obj U).cat.Obj) => (η.app U).preserves_tensor_obj p.1 p.2))
    intro p q u; exact (η.app U).preserves_tensor_hom u.1 u.2
  have hm_t2 : (pshvCatK S).comp1 (forgetH θ) (monTensH F) =
      (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).fst _ _))
                                            ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).snd _ _))) := by
    apply pshv2Hom_ext; intro U
    apply catFunctor_ext (funext (fun (p : (F.obj U).cat.Obj × (F.obj U).cat.Obj) => (θ.app U).preserves_tensor_obj p.1 p.2))
    intro p q u; exact (θ.app U).preserves_tensor_hom u.1 u.2
  have hm_tens : HEq ((pshvCatK S).whiskerR Um (monTensH F)) ((pshvCatK S).whiskerL (monTensH G) mProd) := by
    have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom ((pshvCatP S).prod (forgetO F) (forgetO F))
        (forgetO G)} (hp : p1 = p2) (hq : q1 = q2)
        (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
        (∀ U p, HEq ((x.app U).app p) ((y.app U).app p)) → HEq x y := by
      intro p1 p2 q1 q2 hp hq x y hxy
      cases hp; cases hq; apply heq_of_eq; apply pshv2Cell_ext; intro U
      exact catNatTrans_ext (fun p => eq_of_heq (hxy U p))
    exact hmk hm_t1 hm_t2 _ _ (fun U p => (m.app U).tensor_app p.1 p.2)
  have s1 : HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (mulL F))
      ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR (R.L.map2 Um) (R.L.map1 (monTensH F))) (invP (forgetO F) (forgetO F))) :=
    (pshvCatK S).whiskerR_comp1 (R.L.map2 Um) (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
  have s2 : HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (R.L.map1 (monTensH F)))
      ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) (R.L.map2 mProd)) := by
    have h1 := (R.L.map2_whiskerR Um (monTensH F)).symm
    have h2 : HEq (R.L.map2 ((pshvCatK S).whiskerR Um (monTensH F)))
        (R.L.map2 ((pshvCatK S).whiskerL (monTensH G) mProd)) := by
      have haux : ∀ {p1 p2 q1 q2 : (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO G)} (hp : p1 = p2) (hq : q1 = q2)
          (x : (pshvCatK S).TwoCell p1 q1) (y : (pshvCatK S).TwoCell p2 q2), HEq x y → HEq (R.L.map2 x) (R.L.map2 y) := by
        intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq; cases eq_of_heq hxy; exact HEq.rfl
      exact haux hm_t1 hm_t2 _ _ hm_tens
    exact h1.trans (h2.trans (R.L.map2_whiskerL (monTensH G) mProd))
  have s3 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR (R.L.map2 Um) (R.L.map1 (monTensH F))) (invP (forgetO F) (forgetO F)))
      ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) (R.L.map2 mProd)) (invP (forgetO F) (forgetO F))) := by
    have haux : ∀ {p1 p2 q1 q2 : (pshvCatK S).Hom (R.L.obj ((pshvCatP S).prod (forgetO F) (forgetO F))) (R.L.obj (forgetO G))}
        (hp : p1 = p2) (hq : q1 = q2)
        (x : (pshvCatK S).TwoCell p1 q1) (y : (pshvCatK S).TwoCell p2 q2), HEq x y →
        HEq ((pshvCatK S).whiskerR x (invP (forgetO F) (forgetO F))) ((pshvCatK S).whiskerR y (invP (forgetO F) (forgetO F))) := by
      intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq; cases eq_of_heq hxy; exact HEq.rfl
    exact haux ((hL_comp _ _).symm.trans ((congrArg R.L.map1 hm_t1).trans (hL_comp _ _)))
               ((hL_comp _ _).symm.trans ((congrArg R.L.map1 hm_t2).trans (hL_comp _ _)))
               _ _ s2
  have s4 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) (R.L.map2 mProd)) (invP (forgetO F) (forgetO F)))
      ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) ((pshvCatK S).whiskerR (R.L.map2 mProd) (invP (forgetO F) (forgetO F)))) :=
    (pshvCatK S).whisker_assoc (R.L.map1 (monTensH G)) (R.L.map2 mProd) (invP (forgetO F) (forgetO F))
  have s5 := prod_map_cell_nat (pshvCatP S) R.L Um Um (invP (forgetO F) (forgetO F)) (invP_r (forgetO F) (forgetO F)) (invP (forgetO G) (forgetO G)) (invP_l (forgetO G) (forgetO G))
  have s6 : HEq ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) ((pshvCatK S).whiskerR (R.L.map2 mProd) (invP (forgetO F) (forgetO F))))
      ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) ((pshvCatK S).whiskerL (invP (forgetO G) (forgetO G)) ((pshvCatP S).pair2 LUm1 LUm2))) := by
    have haux : ∀ {p1 p2 q1 q2 : (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (R.L.obj ((pshvCatP S).prod (forgetO G) (forgetO G)))}
        (hp : p1 = p2) (hq : q1 = q2)
        (x : (pshvCatK S).TwoCell p1 q1) (y : (pshvCatK S).TwoCell p2 q2), HEq x y →
        HEq ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) x) ((pshvCatK S).whiskerL (R.L.map1 (monTensH G)) y) := by
      intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq; cases eq_of_heq hxy; exact HEq.rfl
    exact haux (prod_map_nat (pshvCatP S) R.L (forgetH η) (forgetH η) (invP (forgetO F) (forgetO F)) (invP_r (forgetO F) (forgetO F)) (invP (forgetO G) (forgetO G)) (invP_l (forgetO G) (forgetO G)))
               (prod_map_nat (pshvCatP S) R.L (forgetH θ) (forgetH θ) (invP (forgetO F) (forgetO F)) (invP_r (forgetO F) (forgetO F)) (invP (forgetO G) (forgetO G)) (invP_l (forgetO G) (forgetO G)))
               ((pshvCatK S).whiskerR (R.L.map2 mProd) (invP (forgetO F) (forgetO F)))
               ((pshvCatK S).whiskerL (invP (forgetO G) (forgetO G)) ((pshvCatP S).pair2 LUm1 LUm2)) s5
  have s7 := ((pshvCatK S).whiskerL_comp1 (R.L.map1 (monTensH G)) (invP (forgetO G) (forgetO G)) ((pshvCatP S).pair2 LUm1 LUm2)).symm
  exact s1.trans (s3.trans (s4.trans (s6.trans s7)))

private theorem part2b_monoidal_lifting (S : GrothendieckSite)
    (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2))
    (hSheaf : ∀ F, R.IsSheaf F ↔ IsCatTwoSheaf S F)
    (hProd : PreservesBinProd2 (PshvTwoCat S.base Cat2) (pshvBinProd S.base Cat2 cat2BinProd) R.L)
    (hTerm : PreservesTerm2 (PshvTwoCat S.base Cat2) (pshvTerm S.base Cat2 cat2Terminal) R.L) :
    ∃ R_mon : ReflectiveSubTwoCat (PshvTwoCat S.base MonCat2),
      (∀ F, R_mon.IsSheaf F ↔ IsMonTwoSheaf S F) ∧
      (∀ F, forgetMonPshv S.base (R_mon.L.obj F) = R.L.obj (forgetMonPshv S.base F)) := by
  let invP : ∀ A B : (pshvCatK S).Obj, (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj A) (R.L.obj B)) (R.L.obj ((pshvCatP S).prod A B)) :=
    fun A B => Classical.choose (hProd A B)
  have invP_l : ∀ A B : (pshvCatK S).Obj,
      (pshvCatK S).comp1 (invP A B) ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) = (pshvCatK S).id1 _ :=
    fun A B => (Classical.choose_spec (hProd A B)).1
  have invP_r : ∀ A B : (pshvCatK S).Obj,
      (pshvCatK S).comp1 ((pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst A B)) (R.L.map1 ((pshvCatP S).snd A B))) (invP A B) = (pshvCatK S).id1 _ :=
    fun A B => (Classical.choose_spec (hProd A B)).2
  let invT : (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (pshvCatT S).term) := Classical.choose hTerm
  have invT_l : (pshvCatK S).comp1 invT ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) = (pshvCatK S).id1 _ := (Classical.choose_spec hTerm).1
  have invT_r : (pshvCatK S).comp1 ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) invT = (pshvCatK S).id1 _ := (Classical.choose_spec hTerm).2
  have hL_comp : ∀ {A B C : (pshvCatK S).Obj} (g : (pshvCatK S).Hom B C) (f : (pshvCatK S).Hom A B),
      R.L.map1 ((pshvCatK S).comp1 g f) = (pshvCatK S).comp1 (R.L.map1 g) (R.L.map1 f) := R.L.map1_comp
  have hL_id : ∀ A : (pshvCatK S).Obj, R.L.map1 ((pshvCatK S).id1 A) = (pshvCatK S).id1 (R.L.obj A) := R.L.map1_id
  let ηApp : ∀ A : (pshvCatK S).Obj, (pshvCatK S).Hom A (R.L.obj A) := fun A => R.η.app A
  have hExt1_comp : ∀ {A B : (pshvCatK S).Obj} (hB : R.IsSheaf B) (f : (pshvCatK S).Hom A B),
      (pshvCatK S).comp1 (R.extend1 hB f) (ηApp A) = f := R.extend1_comp
  have hη_nat1 : ∀ {A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom A B),
      (pshvCatK S).comp1 (R.L.map1 f) (ηApp A) = (pshvCatK S).comp1 (ηApp B) f := R.η.nat1
  have hfst_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).fst A B) ((pshvCatP S).pair1 f g) = f := (pshvCatP S).fst_pair1
  have hsnd_pair1 : ∀ {X A B : (pshvCatK S).Obj} (f : (pshvCatK S).Hom X A) (g : (pshvCatK S).Hom X B),
      (pshvCatK S).comp1 ((pshvCatP S).snd A B) ((pshvCatP S).pair1 f g) = g := (pshvCatP S).snd_pair1
  have hL_toTerm : ∀ A : (pshvCatK S).Obj, R.L.map1 ((pshvCatT S).toTerm A) = (pshvCatK S).comp1 invT ((pshvCatT S).toTerm (R.L.obj A)) := fun A =>
    ((pshvCatK S).id1_comp1 _).symm.trans (
    (congrArg (fun k => (pshvCatK S).comp1 k _) invT_l.symm).trans (
    ((pshvCatK S).assoc1 _ _ _).trans (
    congrArg ((pshvCatK S).comp1 invT) ((pshvCatT S).toTerm_uniq _ _))))
  have hη_term : ηApp (pshvCatT S).term = invT :=
    ((pshvCatK S).id1_comp1 _).symm.trans (
    (congrArg (fun k => (pshvCatK S).comp1 k _) invT_l.symm).trans (
    ((pshvCatK S).assoc1 _ _ _).trans (
    (congrArg ((pshvCatK S).comp1 invT) ((pshvCatT S).toTerm_uniq ((pshvCatK S).comp1 ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) (ηApp (pshvCatT S).term)) ((pshvCatK S).id1 (pshvCatT S).term))).trans (
    (pshvCatK S).comp1_id1 _))))
  let forgetO : Pshv2Obj S.base MonCat2 → (pshvCatK S).Obj := fun F => forgetMonPshv S.base F
  let monTensH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (forgetO F) (forgetO F)) (forgetO F) :=
    fun F => monTensorPshvHom F
  let monUnitH : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom (pshvCatT S).term (forgetO F) :=
    fun F => monUnitPshvHom F
  let forgetH : ∀ {F G : Pshv2Obj S.base MonCat2},
      Pshv2Hom F G → (pshvCatK S).Hom (forgetO F) (forgetO G) :=
    fun η => forgetMonHom η
  let mulL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
            (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monTensH F)) (invP (forgetO F) (forgetO F))
  let unitL : ∀ F : Pshv2Obj S.base MonCat2,
      (pshvCatK S).Hom (pshvCatT S).term (R.L.obj (forgetO F)) :=
    fun F => (pshvCatK S).comp1 (R.L.map1 (monUnitH F)) invT
  have hmul_assoc : ∀ F : Pshv2Obj S.base MonCat2,
      let A := R.L.obj (forgetO F)
      (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A)) =
      (pshvCatK S).comp1 (mulL F)
        ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst A ((pshvCatP S).prod A A)) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd A ((pshvCatP S).prod A A))))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
            ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A)))) :=
    fun F => part2b_hmul_assoc S R invP invP_l invP_r F
  have hmul_unit_l : ∀ F : Pshv2Obj S.base MonCat2,
      let A := R.L.obj (forgetO F)
      (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A)) ((pshvCatK S).id1 A)) = (pshvCatK S).id1 A :=
    fun F => part2b_hmul_unit_l S R invP invP_l invT hL_toTerm F
  have hmul_unit_r : ∀ F : Pshv2Obj S.base MonCat2,
      let A := R.L.obj (forgetO F)
      (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).id1 A) ((pshvCatK S).comp1 (unitL F) ((pshvCatT S).toTerm A))) = (pshvCatK S).id1 A :=
    fun F => part2b_hmul_unit_r S R invP invP_l invT hL_toTerm F
  let L_obj : Pshv2Obj S.base MonCat2 → Pshv2Obj S.base MonCat2 := fun F =>
    let A := R.L.obj (forgetO F)
    { obj := fun U =>
        { cat := A.obj U
          tensorObj := fun x y => ((mulL F).app U).obj (x, y)
          tensorHom := fun f g => ((mulL F).app U).map (f, g)
          unit := ((unitL F).app U).obj ()
          tensor_id := fun x y => ((mulL F).app U).map_id (x, y)
          tensor_comp := fun {x₁ y₁ z₁ x₂ y₂ z₂} g₁ f₁ g₂ f₂ =>
            ((mulL F).app U).map_comp (X := (x₁, x₂)) (Y := (y₁, y₂)) (Z := (z₁, z₂)) (g₁, g₂) (f₁, f₂)
          tensor_assoc_obj := fun x y z =>
            congrArg (fun (q : Pshv2Hom ((pshvCatP S).prod ((pshvCatP S).prod A A) A) A) => (q.app U).obj ((x, y), z)) (hmul_assoc F)
          tensor_assoc_hom := fun {x₁ y₁ x₂ y₂ x₃ y₃} f₁ f₂ f₃ => by
            have h : (((pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A))).app U) =
                (((pshvCatK S).comp1 (mulL F)
                  ((pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatP S).fst A ((pshvCatP S).prod A A)) ((pshvCatK S).comp1 (mulL F) ((pshvCatP S).snd A ((pshvCatP S).prod A A))))
                    ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).fst A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A))
                      ((pshvCatP S).pair1 ((pshvCatK S).comp1 ((pshvCatP S).snd A A) ((pshvCatP S).fst ((pshvCatP S).prod A A) A)) ((pshvCatP S).snd ((pshvCatP S).prod A A) A))))).app U) :=
              congrArg (fun (q : Pshv2Hom ((pshvCatP S).prod ((pshvCatP S).prod A A) A) A) => q.app U) (hmul_assoc F)
            have haux : ∀ {p q : CatFunctor (prodSmallCat (prodSmallCat (A.obj U) (A.obj U)) (A.obj U)) (A.obj U)},
                p = q → HEq (p.map (X := ((x₁, x₂), x₃)) (Y := ((y₁, y₂), y₃)) ((f₁, f₂), f₃))
                            (q.map (X := ((x₁, x₂), x₃)) (Y := ((y₁, y₂), y₃)) ((f₁, f₂), f₃)) := by
              intro p q hpq; cases hpq; exact HEq.rfl
            exact haux h
          tensor_unit_left_obj := fun x =>
            congrArg (fun (q : Pshv2Hom A A) => (q.app U).obj x) (hmul_unit_l F)
          tensor_unit_left_hom := fun {x y} f => by
            have h := congrArg (fun (q : Pshv2Hom A A) => q.app U) (hmul_unit_l F)
            have haux : ∀ {p q : CatFunctor (A.obj U) (A.obj U)}, p = q →
                HEq (p.map f) (q.map f) := by
              intro p q hpq; cases hpq; exact HEq.rfl
            have hid : ((unitL F).app U).map (X := ()) (Y := ()) () = (A.obj U).id (((unitL F).app U).obj ()) :=
              ((unitL F).app U).map_id ()
            have h1 : ((mulL F).app U).map (X := (((unitL F).app U).obj (), x)) (Y := (((unitL F).app U).obj (), y))
                  (((A.obj U).id (((unitL F).app U).obj ()), f)) =
                ((mulL F).app U).map (X := (((unitL F).app U).obj (), x)) (Y := (((unitL F).app U).obj (), y))
                  ((((unitL F).app U).map (X := ()) (Y := ()) (), f)) :=
              congrArg (fun (k : (A.obj U).Hom (((unitL F).app U).obj ()) (((unitL F).app U).obj ())) =>
                ((mulL F).app U).map (X := (((unitL F).app U).obj (), x)) (Y := (((unitL F).app U).obj (), y)) (k, f)) hid.symm
            exact (heq_of_eq h1).trans (haux h)
          tensor_unit_right_obj := fun x =>
            congrArg (fun (q : Pshv2Hom A A) => (q.app U).obj x) (hmul_unit_r F)
          tensor_unit_right_hom := fun {x y} f => by
            have h := congrArg (fun (q : Pshv2Hom A A) => q.app U) (hmul_unit_r F)
            have haux : ∀ {p q : CatFunctor (A.obj U) (A.obj U)}, p = q →
                HEq (p.map f) (q.map f) := by
              intro p q hpq; cases hpq; exact HEq.rfl
            have hid : ((unitL F).app U).map (X := ()) (Y := ()) () = (A.obj U).id (((unitL F).app U).obj ()) :=
              ((unitL F).app U).map_id ()
            have h1 : ((mulL F).app U).map (X := (x, ((unitL F).app U).obj ())) (Y := (y, ((unitL F).app U).obj ()))
                  ((f, (A.obj U).id (((unitL F).app U).obj ()))) =
                ((mulL F).app U).map (X := (x, ((unitL F).app U).obj ())) (Y := (y, ((unitL F).app U).obj ()))
                  ((f, ((unitL F).app U).map (X := ()) (Y := ()) ())) :=
              congrArg (fun (k : (A.obj U).Hom (((unitL F).app U).obj ()) (((unitL F).app U).obj ())) =>
                ((mulL F).app U).map (X := (x, ((unitL F).app U).obj ())) (Y := (y, ((unitL F).app U).obj ())) (f, k)) hid.symm
            exact (heq_of_eq h1).trans (haux h) }
      map := fun {U V} f =>
        { toFunctor := A.map f
          preserves_unit := congrArg (fun (q : CatFunctor unitSmallCat (A.obj V)) => q.obj ()) ((unitL F).nat f)
          preserves_tensor_obj := fun x y =>
            congrArg (fun (q : CatFunctor (prodSmallCat (A.obj U) (A.obj U)) (A.obj V)) => q.obj (x, y)) ((mulL F).nat f)
          preserves_tensor_hom := fun {x₁ y₁ x₂ y₂} f₁ f₂ => by
            have h := (mulL F).nat f
            have haux : ∀ {p q : CatFunctor (prodSmallCat (A.obj U) (A.obj U)) (A.obj V)}, p = q →
                HEq (p.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂))
                    (q.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) := by
              intro p q hpq; cases hpq; exact HEq.rfl
            exact haux h }
      map_id := fun U => strictMonFunctor_ext (A.map_id U)
      map_comp := fun g f => strictMonFunctor_ext (A.map_comp g f) }
  let L_map1 : ∀ {F G : Pshv2Obj S.base MonCat2},
      Pshv2Hom F G → Pshv2Hom (L_obj F) (L_obj G) := fun {F G} η =>
    let Uη : (pshvCatK S).Hom (forgetO F) (forgetO G) := forgetH η
    have hunit : (pshvCatK S).comp1 (R.L.map1 Uη) (unitL F) = unitL G := by
      have hu : (pshvCatK S).comp1 Uη (monUnitH F) = monUnitH G := by
        apply pshv2Hom_ext; intro U
        apply catFunctor_ext (funext (fun _ => (η.app U).preserves_unit))
        intro _ _ _
        have hm := ((η.app U).toFunctor).map_id (F.obj U).unit
        have haux : ∀ {a b : (G.obj U).cat.Obj}, a = b →
            HEq ((G.obj U).cat.id a) ((G.obj U).cat.id b) := by
          intro a b hab; cases hab; exact HEq.rfl
        exact (heq_of_eq hm).trans (haux (η.app U).preserves_unit)
      calc (pshvCatK S).comp1 (R.L.map1 Uη) (unitL F)
          = (pshvCatK S).comp1 ((pshvCatK S).comp1 (R.L.map1 Uη) (R.L.map1 (monUnitH F))) invT := ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 (R.L.map1 ((pshvCatK S).comp1 Uη (monUnitH F))) invT := congrArg (fun k => (pshvCatK S).comp1 k invT) (hL_comp _ _).symm
        _ = unitL G := congrArg (fun k => (pshvCatK S).comp1 (R.L.map1 k) invT) hu
    have hmul : (pshvCatK S).comp1 (R.L.map1 Uη) (mulL F) =
        (pshvCatK S).comp1 (mulL G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 Uη) ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 (R.L.map1 Uη) ((pshvCatP S).snd _ _))) := by
      have hm : (pshvCatK S).comp1 Uη (monTensH F) =
          (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 Uη ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 Uη ((pshvCatP S).snd _ _))) := by
        apply pshv2Hom_ext; intro U
        apply catFunctor_ext (funext (fun (p : (F.obj U).cat.Obj × (F.obj U).cat.Obj) => (η.app U).preserves_tensor_obj p.1 p.2))
        intro p q u
        exact (η.app U).preserves_tensor_hom u.1 u.2
      calc (pshvCatK S).comp1 (R.L.map1 Uη) (mulL F)
          = (pshvCatK S).comp1 ((pshvCatK S).comp1 (R.L.map1 Uη) (R.L.map1 (monTensH F))) (invP _ _) := ((pshvCatK S).assoc1 _ _ _).symm
        _ = (pshvCatK S).comp1 (R.L.map1 ((pshvCatK S).comp1 Uη (monTensH F))) (invP _ _) :=
            congrArg (fun k => (pshvCatK S).comp1 k _) (hL_comp _ _).symm
        _ = (pshvCatK S).comp1 (R.L.map1 ((pshvCatK S).comp1 (monTensH G)
              ((pshvCatP S).pair1 ((pshvCatK S).comp1 Uη ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 Uη ((pshvCatP S).snd _ _))))) (invP _ _) :=
            congrArg (fun k => (pshvCatK S).comp1 (R.L.map1 k) _) hm
        _ = (pshvCatK S).comp1 (R.L.map1 (monTensH G))
              ((pshvCatK S).comp1 (R.L.map1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 Uη ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 Uη ((pshvCatP S).snd _ _)))) (invP _ _)) := by
            rw [hL_comp, (pshvCatK S).assoc1]
        _ = (pshvCatK S).comp1 (R.L.map1 (monTensH G))
              ((pshvCatK S).comp1 (invP _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 Uη) ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 (R.L.map1 Uη) ((pshvCatP S).snd _ _)))) := by
            rw [prod_map_nat (pshvCatP S) R.L Uη Uη (invP _ _) (invP_r _ _) (invP _ _) (invP_l _ _)]
        _ = (pshvCatK S).comp1 (mulL G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 Uη) ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 (R.L.map1 Uη) ((pshvCatP S).snd _ _))) :=
            ((pshvCatK S).assoc1 _ _ _).symm
    { app := fun U =>
        { toFunctor := (R.L.map1 Uη).app U
          preserves_unit := congrArg (fun (q : Pshv2Hom (A := Cat2) (pshvCatT S).term (R.L.obj (forgetO G))) => (q.app U).obj ()) hunit
          preserves_tensor_obj := fun x y => congrArg (fun (q : Pshv2Hom (A := Cat2) ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (R.L.obj (forgetO G))) => (q.app U).obj (x, y)) hmul
          preserves_tensor_hom := fun {x₁ y₁ x₂ y₂} f₁ f₂ => by
            have h := congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) hmul
            have haux : ∀ {p q : CatFunctor (prodSmallCat (((L_obj F).obj U).cat) (((L_obj F).obj U).cat)) (((L_obj G).obj U).cat)}, p = q →
                HEq (p.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) (q.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) := by
              intro p q hpq; cases hpq; exact HEq.rfl
            exact haux h }
      nat := fun f => strictMonFunctor_ext ((R.L.map1 Uη).nat f) }
  let L_map2 : ∀ {F G : Pshv2Obj S.base MonCat2} {η θ : Pshv2Hom F G},
      Pshv2Cell η θ → Pshv2Cell (L_map1 η) (L_map1 θ) := fun {F G η θ} m =>
    let Um : (pshvCatK S).TwoCell (forgetH η) (forgetH θ) := forgetMonCell m
    have hunit_cell : HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (unitL F)) ((pshvCatK S).id2 (unitL G)) := by
      have hu1 : (pshvCatK S).comp1 (forgetH η) (monUnitH F) = monUnitH G := by
        apply pshv2Hom_ext; intro U
        apply catFunctor_ext (funext (fun _ => (η.app U).preserves_unit))
        intro _ _ _
        have hm := ((η.app U).toFunctor).map_id (F.obj U).unit
        have haux : ∀ {a b : (G.obj U).cat.Obj}, a = b → HEq ((G.obj U).cat.id a) ((G.obj U).cat.id b) := by
          intro a b hab; cases hab; exact HEq.rfl
        exact (heq_of_eq hm).trans (haux (η.app U).preserves_unit)
      have hu2 : (pshvCatK S).comp1 (forgetH θ) (monUnitH F) = monUnitH G := by
        apply pshv2Hom_ext; intro U
        apply catFunctor_ext (funext (fun _ => (θ.app U).preserves_unit))
        intro _ _ _
        have hm := ((θ.app U).toFunctor).map_id (F.obj U).unit
        have haux : ∀ {a b : (G.obj U).cat.Obj}, a = b → HEq ((G.obj U).cat.id a) ((G.obj U).cat.id b) := by
          intro a b hab; cases hab; exact HEq.rfl
        exact (heq_of_eq hm).trans (haux (θ.app U).preserves_unit)
      have hm_u : HEq ((pshvCatK S).whiskerR Um (monUnitH F)) ((pshvCatK S).id2 (monUnitH G)) := by
        have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom (pshvCatT S).term (forgetO G)}
            (hp : p1 = p2) (hq : q1 = q2) (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
            (∀ U, HEq ((x.app U).app ()) ((y.app U).app ())) → HEq x y := by
          intro p1 p2 q1 q2 hp hq x y hxy
          cases hp; cases hq
          apply heq_of_eq; apply pshv2Cell_ext; intro U
          exact catNatTrans_ext (fun _ => eq_of_heq (hxy U))
        exact hmk hu1 hu2 _ _ (fun U => (m.app U).unit_app)
      have h1 : HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (unitL F))
          ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR (R.L.map2 Um) (R.L.map1 (monUnitH F))) invT) :=
        (pshvCatK S).whiskerR_comp1 (R.L.map2 Um) (R.L.map1 (monUnitH F)) invT
      have h2 : HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (R.L.map1 (monUnitH F)))
          (R.L.map2 ((pshvCatK S).whiskerR Um (monUnitH F))) :=
        (R.L.map2_whiskerR Um (monUnitH F)).symm
      have h3 : HEq (R.L.map2 ((pshvCatK S).whiskerR Um (monUnitH F))) ((pshvCatK S).id2 (R.L.map1 (monUnitH G))) := by
        have haux : ∀ {p1 p2 q1 q2 : Pshv2Hom (pshvCatT S).term (forgetO G)}
            (hp : p1 = p2) (hq : q1 = q2) (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
            HEq x y → HEq (R.L.map2 x) (R.L.map2 y) := by
          intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq; cases eq_of_heq hxy; exact HEq.rfl
        exact (haux hu1 hu2 _ _ hm_u).trans (heq_of_eq (R.L.map2_id (monUnitH G)))
      have h4 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR (R.L.map2 Um) (R.L.map1 (monUnitH F))) invT)
          ((pshvCatK S).whiskerR ((pshvCatK S).id2 (R.L.map1 (monUnitH G))) invT) := by
        have haux : ∀ {p1 p2 q1 q2 : (pshvCatK S).Hom (R.L.obj (pshvCatT S).term) (R.L.obj (forgetO G))}
            (hp : p1 = p2) (hq : q1 = q2) (x : (pshvCatK S).TwoCell p1 q1) (y : (pshvCatK S).TwoCell p2 q2),
            HEq x y → HEq ((pshvCatK S).whiskerR x invT) ((pshvCatK S).whiskerR y invT) := by
          intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq; cases eq_of_heq hxy; exact HEq.rfl
        exact haux ((hL_comp _ _).symm.trans (congrArg R.L.map1 hu1))
                   ((hL_comp _ _).symm.trans (congrArg R.L.map1 hu2))
                   _ _ (h2.trans h3)
      exact h1.trans (h4.trans (heq_of_eq ((pshvCatK S).whiskerR_id2 (R.L.map1 (monUnitH G)) invT)))
    let LUm1 : (pshvCatK S).TwoCell
        ((pshvCatK S).comp1 ((pshvCatP S).fst (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))))
        ((pshvCatK S).comp1 ((pshvCatP S).fst (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))))) :=
      (hfst_pair1 _ _).symm ▸ (hfst_pair1 _ _).symm ▸ (pshvCatK S).whiskerR (R.L.map2 Um) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
    let LUm2 : (pshvCatK S).TwoCell
        ((pshvCatK S).comp1 ((pshvCatP S).snd (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))))
        ((pshvCatK S).comp1 ((pshvCatP S).snd (R.L.obj (forgetO G)) (R.L.obj (forgetO G)))
          ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).fst (R.L.obj (forgetO F)) (R.L.obj (forgetO F))))
                              ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))))) :=
      (hsnd_pair1 _ _).symm ▸ (hsnd_pair1 _ _).symm ▸ (pshvCatK S).whiskerR (R.L.map2 Um) ((pshvCatP S).snd (R.L.obj (forgetO F)) (R.L.obj (forgetO F)))
    have hmul_cell : HEq ((pshvCatK S).whiskerR (R.L.map2 Um) (mulL F))
        ((pshvCatK S).whiskerL (mulL G) ((pshvCatP S).pair2 LUm1 LUm2)) :=
      part2b_hmul_cell S R invP invP_l invP_r m
    { app := fun U =>
        { toNatTrans := (R.L.map2 Um).app U
          unit_app := by
            have haux : ∀ {p1 p2 q1 q2 : Pshv2Hom (pshvCatT S).term (R.L.obj (forgetO G))}
                (hp : p1 = p2) (hq : q1 = q2) (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
                HEq x y → HEq ((x.app U).app ()) ((y.app U).app ()) := by
              intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq; cases eq_of_heq hxy; exact HEq.rfl
            have h1 : (pshvCatK S).comp1 (R.L.map1 (forgetH η)) (unitL F) = unitL G := by
              have hu : (pshvCatK S).comp1 (forgetH η) (monUnitH F) = monUnitH G := by
                apply pshv2Hom_ext; intro W
                apply catFunctor_ext (funext (fun _ => (η.app W).preserves_unit))
                intro _ _ _
                have hm := ((η.app W).toFunctor).map_id (F.obj W).unit
                have haux2 : ∀ {a b : (G.obj W).cat.Obj}, a = b → HEq ((G.obj W).cat.id a) ((G.obj W).cat.id b) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact (heq_of_eq hm).trans (haux2 (η.app W).preserves_unit)
              rw [← (pshvCatK S).assoc1, ← hL_comp, hu]
            have h2 : (pshvCatK S).comp1 (R.L.map1 (forgetH θ)) (unitL F) = unitL G := by
              have hu : (pshvCatK S).comp1 (forgetH θ) (monUnitH F) = monUnitH G := by
                apply pshv2Hom_ext; intro W
                apply catFunctor_ext (funext (fun _ => (θ.app W).preserves_unit))
                intro _ _ _
                have hm := ((θ.app W).toFunctor).map_id (F.obj W).unit
                have haux2 : ∀ {a b : (G.obj W).cat.Obj}, a = b → HEq ((G.obj W).cat.id a) ((G.obj W).cat.id b) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact (heq_of_eq hm).trans (haux2 (θ.app W).preserves_unit)
              rw [← (pshvCatK S).assoc1, ← hL_comp, hu]
            exact haux h1 h2 _ _ hunit_cell
          tensor_app := fun x y => by
            have haux : ∀ {p1 p2 q1 q2 : Pshv2Hom ((pshvCatP S).prod (R.L.obj (forgetO F))
                (R.L.obj (forgetO F))) (R.L.obj (forgetO G))}
                (hp : p1 = p2) (hq : q1 = q2) (a : Pshv2Cell p1 q1) (b : Pshv2Cell p2 q2),
                HEq a b → HEq ((a.app U).app (x, y)) ((b.app U).app (x, y)) := by
              intro p1 p2 q1 q2 hp hq a b hab; cases hp; cases hq; cases eq_of_heq hab; exact HEq.rfl
            have h1 : (pshvCatK S).comp1 (R.L.map1 (forgetH η)) (mulL F) =
                (pshvCatK S).comp1 (mulL G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).fst _ _))
                                          ((pshvCatK S).comp1 (R.L.map1 (forgetH η)) ((pshvCatP S).snd _ _))) := by
              have hm : (pshvCatK S).comp1 (forgetH η) (monTensH F) =
                  (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).fst _ _))
                                                        ((pshvCatK S).comp1 (forgetH η) ((pshvCatP S).snd _ _))) := by
                apply pshv2Hom_ext; intro W
                apply catFunctor_ext (funext (fun (p : (F.obj W).cat.Obj × (F.obj W).cat.Obj) => (η.app W).preserves_tensor_obj p.1 p.2))
                intro p q u; exact (η.app W).preserves_tensor_hom u.1 u.2
              rw [← (pshvCatK S).assoc1, ← hL_comp, hm, hL_comp, (pshvCatK S).assoc1,
                  prod_map_nat (pshvCatP S) R.L (forgetH η) (forgetH η) (invP _ _) (invP_r _ _) (invP _ _) (invP_l _ _),
                  ← (pshvCatK S).assoc1]
            have h2 : (pshvCatK S).comp1 (R.L.map1 (forgetH θ)) (mulL F) =
                (pshvCatK S).comp1 (mulL G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).fst _ _))
                                          ((pshvCatK S).comp1 (R.L.map1 (forgetH θ)) ((pshvCatP S).snd _ _))) := by
              have hm : (pshvCatK S).comp1 (forgetH θ) (monTensH F) =
                  (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).fst _ _))
                                                        ((pshvCatK S).comp1 (forgetH θ) ((pshvCatP S).snd _ _))) := by
                apply pshv2Hom_ext; intro W
                apply catFunctor_ext (funext (fun (p : (F.obj W).cat.Obj × (F.obj W).cat.Obj) => (θ.app W).preserves_tensor_obj p.1 p.2))
                intro p q u; exact (θ.app W).preserves_tensor_hom u.1 u.2
              rw [← (pshvCatK S).assoc1, ← hL_comp, hm, hL_comp, (pshvCatK S).assoc1,
                  prod_map_nat (pshvCatP S) R.L (forgetH θ) (forgetH θ) (invP _ _) (invP_r _ _) (invP _ _) (invP_l _ _),
                  ← (pshvCatK S).assoc1]
            exact haux h1 h2 _ _ hmul_cell }
      nat := fun {U V} f => by
        have haux : ∀ {u1 u2 v1 v2 : StrictMonFunctor ((L_obj F).obj U) ((L_obj G).obj V)} (hu : u1 = u2) (hv : v1 = v2)
            (a : StrictMonNatTrans u1 v1) (b : StrictMonNatTrans u2 v2),
            HEq a.toNatTrans b.toNatTrans → HEq a b := by
          intro u1 u2 v1 v2 hu hv a b hab; cases hu; cases hv
          exact heq_of_eq (strictMonNatTrans_ext (eq_of_heq hab))
        exact haux ((L_map1 η).nat f) ((L_map1 θ).nat f) _ _ ((R.L.map2 Um).nat f) }
  let L_fun : TwoFunctor (PshvTwoCat S.base MonCat2) (PshvTwoCat S.base MonCat2) :=
    { obj := L_obj
      map1 := L_map1
      map2 := L_map2
      map1_id := fun F => pshv2Hom_ext (fun U => strictMonFunctor_ext
        (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (hL_id (forgetO F))))
      map1_comp := fun g f => pshv2Hom_ext (fun U => strictMonFunctor_ext
        (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (hL_comp (forgetH g) (forgetH f))))
      map2_id := fun {F G} f => pshv2Cell_ext (fun U => strictMonNatTrans_ext
        (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U) (R.L.map2_id (forgetH f))))
      map2_vcomp := fun m₂ m₁ => pshv2Cell_ext (fun U => strictMonNatTrans_ext
        (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U) (R.L.map2_vcomp (forgetMonCell m₂) (forgetMonCell m₁))))
      map2_whiskerL := fun {F G H} g {f₁ f₂} m => by
        have haux : ∀ {u1 u2 v1 v2 : Pshv2Hom (L_obj F) (L_obj H)} (hu : u1 = u2) (hv : v1 = v2)
            (a : Pshv2Cell u1 v1) (b : Pshv2Cell u2 v2),
            HEq (forgetMonCell a) (forgetMonCell b) → HEq a b := by
          intro u1 u2 v1 v2 hu hv a b hab; cases hu; cases hv
          exact heq_of_eq (pshv2Cell_ext (fun U => strictMonNatTrans_ext
            (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U) (eq_of_heq hab))))
        exact haux (pshv2Hom_ext (fun U => strictMonFunctor_ext (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (hL_comp (forgetH g) (forgetH f₁)))))
                   (pshv2Hom_ext (fun U => strictMonFunctor_ext (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (hL_comp (forgetH g) (forgetH f₂)))))
                   _ _ (R.L.map2_whiskerL (forgetH g) (forgetMonCell m))
      map2_whiskerR := fun {F G H} {g₁ g₂} m f => by
        have haux : ∀ {u1 u2 v1 v2 : Pshv2Hom (L_obj F) (L_obj H)} (hu : u1 = u2) (hv : v1 = v2)
            (a : Pshv2Cell u1 v1) (b : Pshv2Cell u2 v2),
            HEq (forgetMonCell a) (forgetMonCell b) → HEq a b := by
          intro u1 u2 v1 v2 hu hv a b hab; cases hu; cases hv
          exact heq_of_eq (pshv2Cell_ext (fun U => strictMonNatTrans_ext
            (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U) (eq_of_heq hab))))
        exact haux (pshv2Hom_ext (fun U => strictMonFunctor_ext (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (hL_comp (forgetH g₁) (forgetH f)))))
                   (pshv2Hom_ext (fun U => strictMonFunctor_ext (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (hL_comp (forgetH g₂) (forgetH f)))))
                   _ _ (R.L.map2_whiskerR (forgetMonCell m) (forgetH f)) }
  have hη_prod : ∀ F : Pshv2Obj S.base MonCat2,
      let UF : (pshvCatK S).Obj := forgetO F
      ηApp ((pshvCatP S).prod UF UF) = (pshvCatK S).comp1 (invP UF UF)
        ((pshvCatP S).pair1 ((pshvCatK S).comp1 (ηApp UF) ((pshvCatP S).fst UF UF)) ((pshvCatK S).comp1 (ηApp UF) ((pshvCatP S).snd UF UF))) := fun F => by
    let UF : (pshvCatK S).Obj := forgetO F
    let cmp2 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF))
    have h1 : (pshvCatK S).comp1 cmp2 (ηApp ((pshvCatP S).prod UF UF)) =
        (pshvCatP S).pair1 ((pshvCatK S).comp1 (ηApp UF) ((pshvCatP S).fst UF UF)) ((pshvCatK S).comp1 (ηApp UF) ((pshvCatP S).snd UF UF)) := by
      apply (pshvCatP S).pair1_uniq
      · rw [← (pshvCatK S).assoc1, hfst_pair1, hη_nat1 ((pshvCatP S).fst UF UF)]; rw [hfst_pair1]
      · rw [← (pshvCatK S).assoc1, hsnd_pair1, hη_nat1 ((pshvCatP S).snd UF UF)]; rw [hsnd_pair1]
    exact ((pshvCatK S).id1_comp1 _).symm.trans (
    (congrArg (fun k => (pshvCatK S).comp1 k _) (invP_l UF UF).symm).trans (
    ((pshvCatK S).assoc1 _ _ _).trans (
    congrArg ((pshvCatK S).comp1 (invP UF UF)) h1)))
  let η_nat : TwoNatTrans (idTwoFunctor (PshvTwoCat S.base MonCat2)) L_fun :=
    { app := fun F =>
        have hu : (pshvCatK S).comp1 (ηApp (forgetO F)) (monUnitH F) = unitL F :=
          (R.η.nat1 (monUnitH F)).symm.trans (congrArg ((pshvCatK S).comp1 (R.L.map1 (monUnitH F))) hη_term)
        have hm : (pshvCatK S).comp1 (ηApp (forgetO F)) (monTensH F) =
            (pshvCatK S).comp1 (mulL F) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (ηApp (forgetO F)) ((pshvCatP S).fst (forgetO F) (forgetO F))) ((pshvCatK S).comp1 (ηApp (forgetO F)) ((pshvCatP S).snd (forgetO F) (forgetO F)))) :=
          (R.η.nat1 (monTensH F)).symm.trans (
          (congrArg ((pshvCatK S).comp1 (R.L.map1 (monTensH F))) (hη_prod F)).trans (
          ((pshvCatK S).assoc1 _ _ _).symm))
        { app := fun U =>
            { toFunctor := (ηApp (forgetO F)).app U
              preserves_unit := congrArg (fun (q : Pshv2Hom (A := Cat2) (pshvCatT S).term (R.L.obj (forgetO F))) => (q.app U).obj ()) hu
              preserves_tensor_obj := fun x y => congrArg (fun (q : Pshv2Hom (A := Cat2) ((pshvCatP S).prod (forgetO F) (forgetO F)) (R.L.obj (forgetO F))) => (q.app U).obj (x, y)) hm
              preserves_tensor_hom := fun {x₁ y₁ x₂ y₂} f₁ f₂ => by
                have h := congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) hm
                have haux : ∀ {p q : CatFunctor (prodSmallCat ((F.obj U).cat) ((F.obj U).cat)) (((L_obj F).obj U).cat)}, p = q →
                    HEq (p.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) (q.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) := by
                  intro p q hpq; cases hpq; exact HEq.rfl
                exact haux h }
          nat := fun f => strictMonFunctor_ext ((ηApp (forgetO F)).nat f) }
      nat1 := fun f => pshv2Hom_ext (fun U => strictMonFunctor_ext
        (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (R.η.nat1 (forgetH f))))
      nat2 := fun {F G f₁ f₂} m => by
        have haux : ∀ {u1 u2 v1 v2 : Pshv2Hom F (L_obj G)} (hu : u1 = u2) (hv : v1 = v2)
            (a : Pshv2Cell u1 v1) (b : Pshv2Cell u2 v2),
            HEq (forgetMonCell a) (forgetMonCell b) → HEq a b := by
          intro u1 u2 v1 v2 hu hv a b hab; cases hu; cases hv
          exact heq_of_eq (pshv2Cell_ext (fun U => strictMonNatTrans_ext
            (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U) (eq_of_heq hab))))
        exact haux (pshv2Hom_ext (fun U => strictMonFunctor_ext (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (R.η.nat1 (forgetH f₁)))))
                   (pshv2Hom_ext (fun U => strictMonFunctor_ext (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) (R.η.nat1 (forgetH f₂)))))
                   _ _ (R.η.nat2 (forgetMonCell m)) }
  refine ⟨{
    IsSheaf := IsMonTwoSheaf S
    L := L_fun
    η := η_nat
    L_is_sheaf := fun F => (part2a_creation S (L_obj F)).mpr ((hSheaf _).mp (R.L_is_sheaf (forgetO F)))
    extend1 := fun {F G : Pshv2Obj S.base MonCat2} hG (f : Pshv2Hom F G) =>
      let hG_cat : R.IsSheaf (forgetO G) := (hSheaf _).mpr ((part2a_creation S G).mp hG)
      let g : (pshvCatK S).Hom (R.L.obj (forgetO F)) (forgetO G) := R.extend1 hG_cat (forgetH f)
      have hg_unit : (pshvCatK S).comp1 g (unitL F) = monUnitH G := by
        have hu_f : (pshvCatK S).comp1 (forgetH f) (monUnitH F) = monUnitH G := by
          apply pshv2Hom_ext; intro U
          apply catFunctor_ext (funext (fun _ => (f.app U).preserves_unit))
          intro _ _ _
          have hm := ((f.app U).toFunctor).map_id (F.obj U).unit
          have haux : ∀ {a b : (G.obj U).cat.Obj}, a = b → HEq ((G.obj U).cat.id a) ((G.obj U).cat.id b) := by
            intro a b hab; cases hab; exact HEq.rfl
          exact (heq_of_eq hm).trans (haux (f.app U).preserves_unit)
        have hcomp_eq : (pshvCatK S).comp1 g (R.L.map1 (monUnitH F)) =
            (pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) :=
          R.extend1_uniq hG_cat _ _ (by
            change (pshvCatK S).comp1 ((pshvCatK S).comp1 g (R.L.map1 (monUnitH F))) (ηApp (pshvCatT S).term) =
              (pshvCatK S).comp1 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term))) (ηApp (pshvCatT S).term)
            rw [(pshvCatK S).assoc1, hη_nat1 (monUnitH F)]
            rw [← (pshvCatK S).assoc1]; dsimp only [g]; rw [hExt1_comp hG_cat (forgetH f), hu_f, (pshvCatK S).assoc1, hη_term, invT_r, (pshvCatK S).comp1_id1])
        calc (pshvCatK S).comp1 g (unitL F)
            = (pshvCatK S).comp1 ((pshvCatK S).comp1 g (R.L.map1 (monUnitH F))) invT := ((pshvCatK S).assoc1 _ _ _).symm
          _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term))) invT := by rw [hcomp_eq]
          _ = (pshvCatK S).comp1 (monUnitH G) ((pshvCatK S).comp1 ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) invT) := (pshvCatK S).assoc1 _ _ _
          _ = monUnitH G := by rw [invT_r, (pshvCatK S).comp1_id1]
      have hg_mul : (pshvCatK S).comp1 g (mulL F) =
          (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _))) := by
        let UF : (pshvCatK S).Obj := forgetO F
        let cmp2 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF))
        have hm_f : (pshvCatK S).comp1 (forgetH f) (monTensH F) =
            (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH f) ((pshvCatP S).fst _ _))
                                                  ((pshvCatK S).comp1 (forgetH f) ((pshvCatP S).snd _ _))) := by
          apply pshv2Hom_ext; intro U
          apply catFunctor_ext (funext (fun (p : (F.obj U).cat.Obj × (F.obj U).cat.Obj) => (f.app U).preserves_tensor_obj p.1 p.2))
          intro p q u; exact (f.app U).preserves_tensor_hom u.1 u.2
        have hcomp_eq : (pshvCatK S).comp1 g (R.L.map1 (monTensH F)) =
            (pshvCatK S).comp1 ((pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _)))) cmp2 :=
          R.extend1_uniq hG_cat _ _ (by
            change (pshvCatK S).comp1 ((pshvCatK S).comp1 g (R.L.map1 (monTensH F))) (ηApp ((pshvCatP S).prod UF UF)) =
              (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatK S).comp1 (monTensH G)
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _)))) cmp2) (ηApp ((pshvCatP S).prod UF UF))
            have hr : (pshvCatK S).comp1 ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _)))
                ((pshvCatK S).comp1 cmp2 (ηApp ((pshvCatP S).prod UF UF))) =
                (pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH f) ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 (forgetH f) ((pshvCatP S).snd _ _)) := by
              apply (pshvCatP S).pair1_uniq
              · rw [← (pshvCatK S).assoc1, hfst_pair1, (pshvCatK S).assoc1]
                dsimp only [cmp2]
                rw [← (pshvCatK S).assoc1 ((pshvCatP S).fst _ _), hfst_pair1, hη_nat1 ((pshvCatP S).fst UF UF), ← (pshvCatK S).assoc1]
                dsimp only [g]; rw [hExt1_comp hG_cat (forgetH f), hfst_pair1]
              · rw [← (pshvCatK S).assoc1, hsnd_pair1, (pshvCatK S).assoc1]
                dsimp only [cmp2]
                rw [← (pshvCatK S).assoc1 ((pshvCatP S).snd _ _), hsnd_pair1, hη_nat1 ((pshvCatP S).snd UF UF), ← (pshvCatK S).assoc1]
                dsimp only [g]; rw [hExt1_comp hG_cat (forgetH f), hsnd_pair1]
            rw [(pshvCatK S).assoc1, hη_nat1 (monTensH F)]
            rw [← (pshvCatK S).assoc1]; dsimp only [g]; rw [hExt1_comp hG_cat (forgetH f), hm_f, (pshvCatK S).assoc1, (pshvCatK S).assoc1, hr])
        calc (pshvCatK S).comp1 g (mulL F)
            = (pshvCatK S).comp1 ((pshvCatK S).comp1 g (R.L.map1 (monTensH F))) (invP UF UF) := ((pshvCatK S).assoc1 _ _ _).symm
          _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatK S).comp1 (monTensH G)
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _)))) cmp2) (invP UF UF) := by rw [hcomp_eq]
          _ = (pshvCatK S).comp1 ((pshvCatK S).comp1 (monTensH G)
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _)))) ((pshvCatK S).comp1 cmp2 (invP UF UF)) := (pshvCatK S).assoc1 _ _ _
          _ = (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 g ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 g ((pshvCatP S).snd _ _))) := by
              rw [invP_r UF UF, (pshvCatK S).comp1_id1]
      { app := fun U =>
          { toFunctor := g.app U
            preserves_unit := congrArg (fun (q : Pshv2Hom (A := Cat2) (pshvCatT S).term (forgetO G)) => (q.app U).obj ()) hg_unit
            preserves_tensor_obj := fun x y => congrArg (fun (q : Pshv2Hom (A := Cat2) ((pshvCatP S).prod (R.L.obj (forgetO F)) (R.L.obj (forgetO F))) (forgetO G)) => (q.app U).obj (x, y)) hg_mul
            preserves_tensor_hom := fun {x₁ y₁ x₂ y₂} f₁ f₂ => by
              have h := congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U) hg_mul
              have haux : ∀ {p q : CatFunctor (prodSmallCat (((L_obj F).obj U).cat) (((L_obj F).obj U).cat)) ((G.obj U).cat)}, p = q →
                  HEq (p.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) (q.map (X := (x₁, x₂)) (Y := (y₁, y₂)) (f₁, f₂)) := by
                intro p q hpq; cases hpq; exact HEq.rfl
              exact haux h }
        nat := fun u => strictMonFunctor_ext (g.nat u) }
    extend1_comp := fun hG f => pshv2Hom_ext (fun U => strictMonFunctor_ext
      (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U)
        (R.extend1_comp ((hSheaf _).mpr ((part2a_creation S _).mp hG)) (forgetH f))))
    extend1_uniq := fun hG g₁ g₂ h => pshv2Hom_ext (fun U => strictMonFunctor_ext
      (congrArg (fun (q : Pshv2Hom (A := Cat2) _ _) => q.app U)
        (R.extend1_uniq ((hSheaf _).mpr ((part2a_creation S _).mp hG))
          (forgetH g₁) (forgetH g₂)
          (pshv2Hom_ext (fun W => congrArg StrictMonFunctor.toFunctor (congrArg (fun (q : Pshv2Hom (A := MonCat2) _ _) => q.app W) h))))))
    extend2 := fun {F G} hG {g₁ g₂} α =>
      let hG_cat : R.IsSheaf (forgetO G) := (hSheaf _).mpr ((part2a_creation S G).mp hG)
      let αU : (pshvCatK S).TwoCell ((pshvCatK S).comp1 (forgetH g₁) (ηApp (forgetO F))) ((pshvCatK S).comp1 (forgetH g₂) (ηApp (forgetO F))) := forgetMonCell α
      let β := R.extend2 hG_cat αU
      let UF : (pshvCatK S).Obj := forgetO F
      let cmp2 := (pshvCatP S).pair1 (R.L.map1 ((pshvCatP S).fst UF UF)) (R.L.map1 ((pshvCatP S).snd UF UF))
      have hg_u : ∀ g : Pshv2Hom (L_obj F) G, (pshvCatK S).comp1 (forgetH g) (unitL F) = monUnitH G := fun g => by
        apply pshv2Hom_ext; intro U
        apply catFunctor_ext (funext (fun _ => (g.app U).preserves_unit))
        intro _ _ _
        have hid : ((unitL F).app U).map (X := ()) (Y := ()) () = ((L_obj F).obj U).cat.id ((L_obj F).obj U).unit :=
          ((unitL F).app U).map_id ()
        have hm : ((g.app U).toFunctor).map (((unitL F).app U).map (X := ()) (Y := ()) ()) =
            (G.obj U).cat.id (((g.app U).toFunctor).obj ((L_obj F).obj U).unit) :=
          (congrArg ((g.app U).toFunctor).map hid).trans (((g.app U).toFunctor).map_id ((L_obj F).obj U).unit)
        have haux : ∀ {a b : (G.obj U).cat.Obj}, a = b → HEq ((G.obj U).cat.id a) ((G.obj U).cat.id b) := by
          intro a b hab; cases hab; exact HEq.rfl
        exact (heq_of_eq hm).trans (haux (g.app U).preserves_unit)
      have hg_m : ∀ g : Pshv2Hom (L_obj F) G,
          (pshvCatK S).comp1 (forgetH g) (mulL F) =
            (pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g) ((pshvCatP S).fst _ _))
                                                  ((pshvCatK S).comp1 (forgetH g) ((pshvCatP S).snd _ _))) := fun g => by
        apply pshv2Hom_ext; intro U
        apply catFunctor_ext (funext (fun (p : ((L_obj F).obj U).cat.Obj × ((L_obj F).obj U).cat.Obj) => (g.app U).preserves_tensor_obj p.1 p.2))
        intro p q u; exact (g.app U).preserves_tensor_hom u.1 u.2
      have hβ_unit : HEq ((pshvCatK S).whiskerR β (unitL F)) ((pshvCatK S).id2 (monUnitH G)) := by
        have h1 : (pshvCatK S).comp1 (forgetH g₁) (R.L.map1 (monUnitH F)) =
            (pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) :=
          ((congrArg ((pshvCatK S).comp1 (forgetH g₁)) (((pshvCatK S).comp1_id1 _).symm.trans (congrArg ((pshvCatK S).comp1 _) invT_l.symm))).trans (
          (congrArg ((pshvCatK S).comp1 (forgetH g₁)) ((pshvCatK S).assoc1 _ _ _).symm).trans (
          (((pshvCatK S).assoc1 _ _ _).symm).trans (
          congrArg (fun k => (pshvCatK S).comp1 k _) (hg_u g₁)))))
        have h2 : (pshvCatK S).comp1 (forgetH g₂) (R.L.map1 (monUnitH F)) =
            (pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)) :=
          ((congrArg ((pshvCatK S).comp1 (forgetH g₂)) (((pshvCatK S).comp1_id1 _).symm.trans (congrArg ((pshvCatK S).comp1 _) invT_l.symm))).trans (
          (congrArg ((pshvCatK S).comp1 (forgetH g₂)) ((pshvCatK S).assoc1 _ _ _).symm).trans (
          (((pshvCatK S).assoc1 _ _ _).symm).trans (
          congrArg (fun k => (pshvCatK S).comp1 k _) (hg_u g₂)))))
        have hmid : HEq ((pshvCatK S).whiskerR β (R.L.map1 (monUnitH F)))
            ((pshvCatK S).id2 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)))) := by
          have hcast : ∀ {u1 u2 v1 v2 : (pshvCatK S).Hom (R.L.obj (pshvCatT S).term) (forgetO G)}
              (hu : u1 = u2) (hv : v1 = v2) (x : (pshvCatK S).TwoCell u1 v1) (y : (pshvCatK S).TwoCell u2 v2),
              HEq ((pshvCatK S).whiskerR x (ηApp (pshvCatT S).term)) ((pshvCatK S).whiskerR y (ηApp (pshvCatT S).term)) → HEq x y := by
            intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv
            exact heq_of_eq (R.extend2_uniq hG_cat x y (eq_of_heq hxy))
          apply hcast h1 h2
          have l1 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR β (R.L.map1 (monUnitH F))) (ηApp (pshvCatT S).term))
              ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR β (ηApp UF)) (monUnitH F)) := by
            have a1 := ((pshvCatK S).whiskerR_comp1 β (R.L.map1 (monUnitH F)) (ηApp (pshvCatT S).term)).symm
            have a2 : HEq ((pshvCatK S).whiskerR β ((pshvCatK S).comp1 (R.L.map1 (monUnitH F)) (ηApp (pshvCatT S).term)))
                ((pshvCatK S).whiskerR β ((pshvCatK S).comp1 (ηApp UF) (monUnitH F))) := by
              have haux : ∀ {u v : (pshvCatK S).Hom (pshvCatT S).term (R.L.obj UF)}, u = v → HEq ((pshvCatK S).whiskerR β u) ((pshvCatK S).whiskerR β v) := by
                intro u v huv; cases huv; exact HEq.rfl
              exact haux (R.η.nat1 (monUnitH F))
            exact a1.trans (a2.trans ((pshvCatK S).whiskerR_comp1 β (ηApp UF) (monUnitH F)))
          have l2 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR β (ηApp UF)) (monUnitH F))
              ((pshvCatK S).whiskerR αU (monUnitH F)) :=
            heq_of_eq (congrArg (fun k => (pshvCatK S).whiskerR k (monUnitH F)) (R.extend2_whisker hG_cat αU))
          have l3 : HEq ((pshvCatK S).whiskerR αU (monUnitH F)) ((pshvCatK S).id2 (monUnitH G)) := by
            have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom (pshvCatT S).term (forgetO G)}
                (hp : p1 = p2) (hq : q1 = q2) (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
                (∀ U, HEq ((x.app U).app ()) ((y.app U).app ())) → HEq x y := by
              intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq
              apply heq_of_eq; apply pshv2Cell_ext; intro U
              exact catNatTrans_ext (fun _ => eq_of_heq (hxy U))
            have ha1 : (pshvCatK S).comp1 ((pshvCatK S).comp1 (forgetH g₁) (ηApp UF)) (monUnitH F) = monUnitH G :=
              ((pshvCatK S).assoc1 _ _ _).trans ((congrArg ((pshvCatK S).comp1 (forgetH g₁)) ((R.η.nat1 (monUnitH F)).symm.trans (congrArg ((pshvCatK S).comp1 _) hη_term))).trans (hg_u g₁))
            have ha2 : (pshvCatK S).comp1 ((pshvCatK S).comp1 (forgetH g₂) (ηApp UF)) (monUnitH F) = monUnitH G :=
              ((pshvCatK S).assoc1 _ _ _).trans ((congrArg ((pshvCatK S).comp1 (forgetH g₂)) ((R.η.nat1 (monUnitH F)).symm.trans (congrArg ((pshvCatK S).comp1 _) hη_term))).trans (hg_u g₂))
            exact hmk ha1 ha2 _ _ (fun U => (α.app U).unit_app)
          have r1 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).id2 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)))) (ηApp (pshvCatT S).term))
              ((pshvCatK S).id2 (monUnitH G)) := by
            have e1 := heq_of_eq ((pshvCatK S).whiskerR_id2 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term))) (ηApp (pshvCatT S).term))
            have haux : ∀ {u v : (pshvCatK S).Hom (pshvCatT S).term (forgetO G)}, u = v → HEq ((pshvCatK S).id2 u) ((pshvCatK S).id2 v) := by
              intro u v huv; cases huv; exact HEq.rfl
            exact e1.trans (haux (((pshvCatK S).assoc1 _ _ _).trans ((congrArg ((pshvCatK S).comp1 (monUnitH G)) ((congrArg ((pshvCatK S).comp1 _) hη_term).trans invT_r)).trans ((pshvCatK S).comp1_id1 _))))
          exact l1.trans (l2.trans (l3.trans r1.symm))
        have s1 := (pshvCatK S).whiskerR_comp1 β (R.L.map1 (monUnitH F)) invT
        have s2 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR β (R.L.map1 (monUnitH F))) invT)
            ((pshvCatK S).whiskerR ((pshvCatK S).id2 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)))) invT) := by
          have haux : ∀ {u1 u2 v1 v2 : (pshvCatK S).Hom (R.L.obj (pshvCatT S).term) (forgetO G)}
              (hu : u1 = u2) (hv : v1 = v2) (x : (pshvCatK S).TwoCell u1 v1) (y : (pshvCatK S).TwoCell u2 v2),
              HEq x y → HEq ((pshvCatK S).whiskerR x invT) ((pshvCatK S).whiskerR y invT) := by
            intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux h1 h2 _ _ hmid
        have s3 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).id2 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term)))) invT)
            ((pshvCatK S).id2 (monUnitH G)) := by
          have e1 := heq_of_eq ((pshvCatK S).whiskerR_id2 ((pshvCatK S).comp1 (monUnitH G) ((pshvCatT S).toTerm (R.L.obj (pshvCatT S).term))) invT)
          have haux : ∀ {u v : (pshvCatK S).Hom (pshvCatT S).term (forgetO G)}, u = v → HEq ((pshvCatK S).id2 u) ((pshvCatK S).id2 v) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact e1.trans (haux (by rw [(pshvCatK S).assoc1, invT_r, (pshvCatK S).comp1_id1]))
        exact s1.trans (s2.trans s3)
      let βP1 : (pshvCatK S).TwoCell
          ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g₁) ((pshvCatP S).fst _ _))
                                                        ((pshvCatK S).comp1 (forgetH g₁) ((pshvCatP S).snd _ _))))
          ((pshvCatK S).comp1 ((pshvCatP S).fst _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g₂) ((pshvCatP S).fst _ _))
                                                        ((pshvCatK S).comp1 (forgetH g₂) ((pshvCatP S).snd _ _)))) :=
        (hfst_pair1 _ _).symm ▸ (hfst_pair1 _ _).symm ▸ (pshvCatK S).whiskerR β ((pshvCatP S).fst _ _)
      let βP2 : (pshvCatK S).TwoCell
          ((pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g₁) ((pshvCatP S).fst _ _))
                                                        ((pshvCatK S).comp1 (forgetH g₁) ((pshvCatP S).snd _ _))))
          ((pshvCatK S).comp1 ((pshvCatP S).snd _ _) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g₂) ((pshvCatP S).fst _ _))
                                                        ((pshvCatK S).comp1 (forgetH g₂) ((pshvCatP S).snd _ _)))) :=
        (hsnd_pair1 _ _).symm ▸ (hsnd_pair1 _ _).symm ▸ (pshvCatK S).whiskerR β ((pshvCatP S).snd _ _)
      let βP := (pshvCatP S).pair2 βP1 βP2
      have hβ_mul : HEq ((pshvCatK S).whiskerR β (mulL F)) ((pshvCatK S).whiskerL (monTensH G) βP) := by
        have hg_cmp_fn : ∀ g : Pshv2Hom (L_obj F) G,
            (pshvCatK S).comp1 (forgetH g) (R.L.map1 (monTensH F)) =
            (pshvCatK S).comp1 ((pshvCatK S).comp1 (monTensH G) ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g) ((pshvCatP S).fst _ _))
                                                           ((pshvCatK S).comp1 (forgetH g) ((pshvCatP S).snd _ _)))) cmp2 := fun g =>
          (congrArg ((pshvCatK S).comp1 (forgetH g)) (((pshvCatK S).comp1_id1 _).symm.trans (congrArg ((pshvCatK S).comp1 _) (invP_l UF UF).symm))).trans (
          (congrArg ((pshvCatK S).comp1 (forgetH g)) ((pshvCatK S).assoc1 _ _ _).symm).trans (
          (((pshvCatK S).assoc1 _ _ _).symm).trans (
          congrArg (fun k => (pshvCatK S).comp1 k cmp2) (hg_m g))))
        have h1 := hg_cmp_fn g₁
        have h2 := hg_cmp_fn g₂
        have hmid : HEq ((pshvCatK S).whiskerR β (R.L.map1 (monTensH F)))
            ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) cmp2) := by
          have hcast : ∀ {u1 u2 v1 v2 : (pshvCatK S).Hom (R.L.obj ((pshvCatP S).prod UF UF)) (forgetO G)}
              (hu : u1 = u2) (hv : v1 = v2) (x : (pshvCatK S).TwoCell u1 v1) (y : (pshvCatK S).TwoCell u2 v2),
              HEq ((pshvCatK S).whiskerR x (ηApp ((pshvCatP S).prod UF UF))) ((pshvCatK S).whiskerR y (ηApp ((pshvCatP S).prod UF UF))) → HEq x y := by
            intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv
            exact heq_of_eq (R.extend2_uniq hG_cat x y (eq_of_heq hxy))
          apply hcast h1 h2
          have l1 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR β (R.L.map1 (monTensH F))) (ηApp ((pshvCatP S).prod UF UF)))
              ((pshvCatK S).whiskerR αU (monTensH F)) := by
            have a1 := ((pshvCatK S).whiskerR_comp1 β (R.L.map1 (monTensH F)) (ηApp ((pshvCatP S).prod UF UF))).symm
            have a2 : HEq ((pshvCatK S).whiskerR β ((pshvCatK S).comp1 (R.L.map1 (monTensH F)) (ηApp ((pshvCatP S).prod UF UF))))
                ((pshvCatK S).whiskerR β ((pshvCatK S).comp1 (ηApp UF) (monTensH F))) := by
              have haux : ∀ {u v : (pshvCatK S).Hom ((pshvCatP S).prod UF UF) (R.L.obj UF)}, u = v → HEq ((pshvCatK S).whiskerR β u) ((pshvCatK S).whiskerR β v) := by
                intro u v huv; cases huv; exact HEq.rfl
              exact haux (R.η.nat1 (monTensH F))
            have a3 := (pshvCatK S).whiskerR_comp1 β (ηApp UF) (monTensH F)
            have a4 := heq_of_eq (congrArg (fun k => (pshvCatK S).whiskerR k (monTensH F)) (R.extend2_whisker hG_cat αU))
            exact a1.trans (a2.trans (a3.trans a4))
          have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom ((pshvCatP S).prod UF UF) (forgetO G)}
              (hp : p1 = p2) (hq : q1 = q2) (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
              (∀ U p, HEq ((x.app U).app p) ((y.app U).app p)) → HEq x y := by
            intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq
            apply heq_of_eq; apply pshv2Cell_ext; intro U
            exact catNatTrans_ext (fun p => eq_of_heq (hxy U p))
          have hcmp_η : (pshvCatK S).comp1 cmp2 (ηApp ((pshvCatP S).prod UF UF)) =
              (pshvCatP S).pair1 ((pshvCatK S).comp1 (ηApp UF) ((pshvCatP S).fst UF UF)) ((pshvCatK S).comp1 (ηApp UF) ((pshvCatP S).snd UF UF)) := by
            apply (pshvCatP S).pair1_uniq
            · rw [← (pshvCatK S).assoc1, hfst_pair1, hη_nat1 ((pshvCatP S).fst UF UF)]; rw [hfst_pair1]
            · rw [← (pshvCatK S).assoc1, hsnd_pair1, hη_nat1 ((pshvCatP S).snd UF UF)]; rw [hsnd_pair1]
          have hcmp_eq : ∀ g : Pshv2Hom (L_obj F) G,
              (pshvCatK S).comp1 ((pshvCatK S).comp1 (forgetH g) (ηApp UF)) (monTensH F) =
              (pshvCatK S).comp1 ((pshvCatK S).comp1 ((pshvCatK S).comp1 (monTensH G)
                ((pshvCatP S).pair1 ((pshvCatK S).comp1 (forgetH g) ((pshvCatP S).fst _ _)) ((pshvCatK S).comp1 (forgetH g) ((pshvCatP S).snd _ _)))) cmp2)
                (ηApp ((pshvCatP S).prod UF UF)) := fun g =>
            ((pshvCatK S).assoc1 _ _ _).trans (
            (congrArg ((pshvCatK S).comp1 (forgetH g)) (R.η.nat1 (monTensH F)).symm).trans (
            (((pshvCatK S).assoc1 _ _ _).symm).trans (
            congrArg (fun k => (pshvCatK S).comp1 k (ηApp ((pshvCatP S).prod UF UF))) (hg_cmp_fn g))))
          have l2 : HEq ((pshvCatK S).whiskerR αU (monTensH F))
              ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) cmp2) (ηApp ((pshvCatP S).prod UF UF))) := by
            apply hmk (hcmp_eq g₁) (hcmp_eq g₂)
            intro U p
            have hα := (α.app U).tensor_app p.1 p.2
            have hβ1 : ((β.app U).app (((ηApp UF).app U).obj p.1)) = ((α.app U).toNatTrans).app p.1 :=
              congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => (q.app U).app p.1) (R.extend2_whisker hG_cat αU)
            have hβ2 : ((β.app U).app (((ηApp UF).app U).obj p.2)) = ((α.app U).toNatTrans).app p.2 :=
              congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => (q.app U).app p.2) (R.extend2_whisker hG_cat αU)
            have hp1 : ((cmp2.app U).obj (((ηApp ((pshvCatP S).prod UF UF)).app U).obj p)).1 =
                ((ηApp UF).app U).obj p.1 :=
              congrArg (fun (q : Pshv2Hom (A := Cat2) ((pshvCatP S).prod UF UF) ((pshvCatP S).prod (R.L.obj UF) (R.L.obj UF))) => ((q.app U).obj p).1) hcmp_η
            have hp2 : ((cmp2.app U).obj (((ηApp ((pshvCatP S).prod UF UF)).app U).obj p)).2 =
                ((ηApp UF).app U).obj p.2 :=
              congrArg (fun (q : Pshv2Hom (A := Cat2) ((pshvCatP S).prod UF UF) ((pshvCatP S).prod (R.L.obj UF) (R.L.obj UF))) => ((q.app U).obj p).2) hcmp_η
            have hβ_app : HEq ((G.obj U).tensorHom ((α.app U).toNatTrans.app p.1) ((α.app U).toNatTrans.app p.2))
                ((G.obj U).tensorHom
                  ((β.app U).app ((cmp2.app U).obj (((ηApp ((pshvCatP S).prod UF UF)).app U).obj p)).1)
                  ((β.app U).app ((cmp2.app U).obj (((ηApp ((pshvCatP S).prod UF UF)).app U).obj p)).2)) := by
              rw [← hβ1, ← hβ2]
              have haux : ∀ {a1 a2 b1 b2 : ((R.L.obj UF).obj U).Obj} (ha : a1 = a2) (hb : b1 = b2),
                  HEq ((G.obj U).tensorHom ((β.app U).app a1) ((β.app U).app b1))
                      ((G.obj U).tensorHom ((β.app U).app a2) ((β.app U).app b2)) := by
                intro a1 a2 b1 b2 ha hb; cases ha; cases hb; exact HEq.rfl
              exact haux hp1.symm hp2.symm
            exact hα.trans hβ_app
          exact l1.trans l2
        have s1 := (pshvCatK S).whiskerR_comp1 β (R.L.map1 (monTensH F)) (invP UF UF)
        have s2 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR β (R.L.map1 (monTensH F))) (invP UF UF))
            ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) cmp2) (invP UF UF)) := by
          have haux : ∀ {u1 u2 v1 v2 : (pshvCatK S).Hom (R.L.obj ((pshvCatP S).prod UF UF)) (forgetO G)}
              (hu : u1 = u2) (hv : v1 = v2) (x : (pshvCatK S).TwoCell u1 v1) (y : (pshvCatK S).TwoCell u2 v2),
              HEq x y → HEq ((pshvCatK S).whiskerR x (invP UF UF)) ((pshvCatK S).whiskerR y (invP UF UF)) := by
            intro u1 u2 v1 v2 hu hv x y hxy; cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux h1 h2 _ _ hmid
        have s3 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) cmp2) (invP UF UF))
            ((pshvCatK S).whiskerL (monTensH G) βP) := by
          have e1 := ((pshvCatK S).whiskerR_comp1 ((pshvCatK S).whiskerL (monTensH G) βP) cmp2 (invP UF UF)).symm
          have e2 : HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) ((pshvCatK S).comp1 cmp2 (invP UF UF)))
              ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) ((pshvCatK S).id1 _)) := by
            have haux : ∀ {u v : (pshvCatK S).Hom ((pshvCatP S).prod (R.L.obj UF) (R.L.obj UF)) ((pshvCatP S).prod (R.L.obj UF) (R.L.obj UF))},
                u = v → HEq ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) u)
                            ((pshvCatK S).whiskerR ((pshvCatK S).whiskerL (monTensH G) βP) v) := by
              intro u v huv; cases huv; exact HEq.rfl
            exact haux (invP_r UF UF)
          exact e1.trans (e2.trans ((pshvCatK S).whiskerR_id1 ((pshvCatK S).whiskerL (monTensH G) βP)))
        exact s1.trans (s2.trans s3)
      { app := fun U =>
          { toNatTrans := β.app U
            unit_app := by
              have haux : ∀ {p1 p2 q1 q2 : Pshv2Hom (pshvCatT S).term (forgetO G)}
                  (hp : p1 = p2) (hq : q1 = q2) (a : Pshv2Cell p1 q1) (b : Pshv2Cell p2 q2),
                  HEq a b → HEq ((a.app U).app ()) ((b.app U).app ()) := by
                intro p1 p2 q1 q2 hp hq a b hab; cases hp; cases hq; cases eq_of_heq hab; exact HEq.rfl
              exact haux (hg_u g₁) (hg_u g₂) _ _ hβ_unit
            tensor_app := fun x y => by
              have haux : ∀ {p1 p2 q1 q2 : Pshv2Hom ((pshvCatP S).prod (R.L.obj UF) (R.L.obj UF)) (forgetO G)}
                  (hp : p1 = p2) (hq : q1 = q2) (a : Pshv2Cell p1 q1) (b : Pshv2Cell p2 q2),
                  HEq a b → HEq ((a.app U).app (x, y)) ((b.app U).app (x, y)) := by
                intro p1 p2 q1 q2 hp hq a b hab; cases hp; cases hq; cases eq_of_heq hab; exact HEq.rfl
              exact haux (hg_m g₁) (hg_m g₂) ((pshvCatK S).whiskerR β (mulL F)) ((pshvCatK S).whiskerL (monTensH G) βP) hβ_mul }
        nat := fun {U V} u => by
          have haux : ∀ {u1 u2 v1 v2 : StrictMonFunctor ((L_obj F).obj U) (G.obj V)} (hu : u1 = u2) (hv : v1 = v2)
              (a : StrictMonNatTrans u1 v1) (b : StrictMonNatTrans u2 v2),
              HEq a.toNatTrans b.toNatTrans → HEq a b := by
            intro u1 u2 v1 v2 hu hv a b hab; cases hu; cases hv
            exact heq_of_eq (strictMonNatTrans_ext (eq_of_heq hab))
          exact haux (g₁.nat u) (g₂.nat u) _ _ (β.nat u) }
    extend2_whisker := fun {F G} hG {g₁ g₂} α => pshv2Cell_ext (fun U => strictMonNatTrans_ext
      (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U)
        (R.extend2_whisker ((hSheaf _).mpr ((part2a_creation S _).mp hG))
          (show (pshvCatK S).TwoCell ((pshvCatK S).comp1 (forgetH g₁) (ηApp (forgetO F))) ((pshvCatK S).comp1 (forgetH g₂) (ηApp (forgetO F))) from forgetMonCell α))))
    extend2_uniq := fun {F G} hG {g₁ g₂} β₁ β₂ h => pshv2Cell_ext (fun U => strictMonNatTrans_ext
      (congrArg (fun (q : Pshv2Cell (A := Cat2) _ _) => q.app U)
        (R.extend2_uniq ((hSheaf _).mpr ((part2a_creation S _).mp hG))
          (forgetMonCell β₁) (forgetMonCell β₂)
          (pshv2Cell_ext (fun W => congrArg StrictMonNatTrans.toNatTrans (congrArg (fun (q : Pshv2Cell (A := MonCat2) _ _) => q.app W) h))))))
  }, fun _ => Iff.rfl, fun _ => rfl⟩

/-! ### Part 3a: Explicit 2-Sheafification on `TwoPointCat` for Any Target 2-Category with Binary Products -/

private abbrev part3a_L_fun (A : TwoCat) (P : HasBinaryProducts2 A) :
    TwoFunctor (PshvTwoCat TwoPointCat A) (PshvTwoCat TwoPointCat A) :=
  let L_obj : Pshv2Obj TwoPointCat A → Pshv2Obj TwoPointCat A := fun F =>
    { obj := fun u =>
        match u with
        | .left => F.obj .left
        | .right => F.obj .right
        | .mid => P.prod (F.obj .left) (F.obj .right)
      map := fun {u v} f =>
        match u, v, f with
        | .left, .left, () => A.id1 (F.obj .left)
        | .right, .right, () => A.id1 (F.obj .right)
        | .mid, .mid, () => A.id1 (P.prod (F.obj .left) (F.obj .right))
        | .mid, .left, () => P.fst (F.obj .left) (F.obj .right)
        | .mid, .right, () => P.snd (F.obj .left) (F.obj .right)
        | .left, .right, f => Empty.elim f
        | .right, .left, f => Empty.elim f
        | .left, .mid, f => Empty.elim f
        | .right, .mid, f => Empty.elim f
      map_id := fun u => by cases u <;> rfl
      map_comp := fun {u v w} g f => by
        cases u <;> cases v <;> cases w <;> cases f <;> cases g
        · exact (A.id1_comp1 _).symm
        · exact (A.id1_comp1 _).symm
        · exact (A.id1_comp1 _).symm
        · exact (A.id1_comp1 _).symm
        · exact (A.comp1_id1 _).symm
        · exact (A.comp1_id1 _).symm
        · exact (A.id1_comp1 _).symm }
  let L_map1 : ∀ {F G : Pshv2Obj TwoPointCat A}, Pshv2Hom F G → Pshv2Hom (L_obj F) (L_obj G) :=
    fun {F G} η =>
      { app := fun u =>
          match u with
          | .left => η.app .left
          | .right => η.app .right
          | .mid => P.pair1 (A.comp1 (η.app .left) (P.fst (F.obj .left) (F.obj .right)))
                            (A.comp1 (η.app .right) (P.snd (F.obj .left) (F.obj .right)))
        nat := fun {u v} f => by
          cases u <;> cases v <;> cases f
          · exact (A.id1_comp1 _).trans (A.comp1_id1 _).symm
          · exact (A.id1_comp1 _).trans (A.comp1_id1 _).symm
          · exact P.fst_pair1 _ _
          · exact P.snd_pair1 _ _
          · exact (A.id1_comp1 _).trans (A.comp1_id1 _).symm }
  let L_map2 : ∀ {F G : Pshv2Obj TwoPointCat A} {η θ : Pshv2Hom F G},
      Pshv2Cell η θ → Pshv2Cell (L_map1 η) (L_map1 θ) := fun {F G η θ} m =>
    let m1 : A.TwoCell (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (η.app .left) (P.fst _ _)) (A.comp1 (η.app .right) (P.snd _ _))))
                       (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (θ.app .left) (P.fst _ _)) (A.comp1 (θ.app .right) (P.snd _ _)))) :=
      (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ A.whiskerR (m.app .left) (P.fst _ _)
    let m2 : A.TwoCell (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (η.app .left) (P.fst _ _)) (A.comp1 (η.app .right) (P.snd _ _))))
                       (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (θ.app .left) (P.fst _ _)) (A.comp1 (θ.app .right) (P.snd _ _)))) :=
      (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ A.whiskerR (m.app .right) (P.snd _ _)
    { app := fun u =>
        match u with
        | .left => m.app .left
        | .right => m.app .right
        | .mid => P.pair2 m1 m2
      nat := fun {u v} f => by
        cases u <;> cases v <;> cases f
        · exact (A.whiskerL_id1 (m.app .left)).trans (A.whiskerR_id1 (m.app .left)).symm
        · exact (A.whiskerL_id1 (m.app .right)).trans (A.whiskerR_id1 (m.app .right)).symm
        · have h1 := heq_of_eq (P.fst_pair2 m1 m2)
          have htr : ∀ {u1 u2 v1 v2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1), HEq (hu ▸ hv ▸ x) x := by
            intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
          exact h1.trans (htr (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (A.whiskerR (m.app .left) (P.fst _ _)))
        · have h1 := heq_of_eq (P.snd_pair2 m1 m2)
          have htr : ∀ {u1 u2 v1 v2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1), HEq (hu ▸ hv ▸ x) x := by
            intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
          exact h1.trans (htr (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (A.whiskerR (m.app .right) (P.snd _ _)))
        · exact (A.whiskerL_id1 _).trans (A.whiskerR_id1 _).symm }
  let L_fun : TwoFunctor (PshvTwoCat TwoPointCat A) (PshvTwoCat TwoPointCat A) :=
    { obj := L_obj
      map1 := L_map1
      map2 := L_map2
      map1_id := fun F => pshv2Hom_ext (fun u => by
        cases u with
        | left => rfl
        | right => rfl
        | mid =>
          apply P.pair1_uniq
          · dsimp only [PshvTwoCat]; rw [P.fst_pair1, A.id1_comp1, A.comp1_id1]
          · dsimp only [PshvTwoCat]; rw [P.snd_pair1, A.id1_comp1, A.comp1_id1])
      map1_comp := fun g f => pshv2Hom_ext (fun u => by
        cases u with
        | left => rfl
        | right => rfl
        | mid =>
          apply P.pair1_uniq
          · dsimp only [PshvTwoCat]; rw [P.fst_pair1, A.assoc1, ← A.assoc1 (P.fst _ _), P.fst_pair1, A.assoc1, P.fst_pair1]
          · dsimp only [PshvTwoCat]; rw [P.snd_pair1, A.assoc1, ← A.assoc1 (P.snd _ _), P.snd_pair1, A.assoc1, P.snd_pair1])
      map2_id := fun {F G} f => pshv2Cell_ext (fun u => by
        cases u with
        | left => rfl
        | right => rfl
        | mid =>
          apply P.pair2_uniq
          · dsimp only [L_map2, PshvTwoCat]; rw [P.fst_pair2, A.whiskerL_id2]
            have htr : ∀ {u1 u2 v1 v2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1),
                HEq (hu ▸ hv ▸ x) x := by intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
            have h1 := (htr (P.fst_pair1 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))) (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right)))).symm
                            (P.fst_pair1 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))) (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right)))).symm
                            (A.whiskerR (A.id2 (f.app .left)) (P.fst _ _))).trans
              (heq_of_eq (A.whiskerR_id2 (f.app .left) (P.fst _ _)))
            have h2 : HEq (A.id2 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))))
                (A.id2 (A.comp1 (P.fst (G.obj .left) (G.obj .right)) (P.pair1 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))) (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right)))))) := by
              have haux : ∀ {a b : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)}, a = b → HEq (A.id2 a) (A.id2 b) := by intro a b hab; cases hab; exact HEq.rfl
              exact haux (P.fst_pair1 _ _).symm
            exact eq_of_heq (h1.trans h2)
          · dsimp only [L_map2, PshvTwoCat]; rw [P.snd_pair2, A.whiskerL_id2]
            have htr : ∀ {u1 u2 v1 v2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1),
                HEq (hu ▸ hv ▸ x) x := by intro u1 u2 v1 v2 hu hv x; cases hu; cases hv; exact HEq.rfl
            have h1 := (htr (P.snd_pair1 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))) (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right)))).symm
                            (P.snd_pair1 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))) (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right)))).symm
                            (A.whiskerR (A.id2 (f.app .right)) (P.snd _ _))).trans
              (heq_of_eq (A.whiskerR_id2 (f.app .right) (P.snd _ _)))
            have h2 : HEq (A.id2 (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right))))
                (A.id2 (A.comp1 (P.snd (G.obj .left) (G.obj .right)) (P.pair1 (A.comp1 (f.app .left) (P.fst (F.obj .left) (F.obj .right))) (A.comp1 (f.app .right) (P.snd (F.obj .left) (F.obj .right)))))) := by
              have haux : ∀ {a b : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)}, a = b → HEq (A.id2 a) (A.id2 b) := by intro a b hab; cases hab; exact HEq.rfl
              exact haux (P.snd_pair1 _ _).symm
            exact eq_of_heq (h1.trans h2))
      map2_vcomp := fun {F G} {_ _ _} m₂ m₁ => pshv2Cell_ext (fun u => by
        cases u with
        | left => rfl
        | right => rfl
        | mid =>
          apply P.pair2_uniq
          · dsimp only [L_map2, PshvTwoCat]; rw [P.fst_pair2, A.whiskerL_vcomp, P.fst_pair2, P.fst_pair2]
            have htr : ∀ {a1 a2 b1 b2 c1 c2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
                (x : A.TwoCell b1 c1) (y : A.TwoCell a1 b1),
                (ha ▸ hc ▸ A.vcomp x y) = A.vcomp (hb ▸ hc ▸ x) (ha ▸ hb ▸ y) := by
              intro a1 a2 b1 b2 c1 c2 ha hb hc x y; cases ha; cases hb; cases hc; rfl
            rw [A.whiskerR_vcomp]
            exact htr (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm _ _
          · dsimp only [L_map2, PshvTwoCat]; rw [P.snd_pair2, A.whiskerL_vcomp, P.snd_pair2, P.snd_pair2]
            have htr : ∀ {a1 a2 b1 b2 c1 c2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
                (x : A.TwoCell b1 c1) (y : A.TwoCell a1 b1),
                (ha ▸ hc ▸ A.vcomp x y) = A.vcomp (hb ▸ hc ▸ x) (ha ▸ hb ▸ y) := by
              intro a1 a2 b1 b2 c1 c2 ha hb hc x y; cases ha; cases hb; cases hc; rfl
            rw [A.whiskerR_vcomp]
            exact htr (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm _ _)
      map2_whiskerL := fun {F G H} g {f₁ f₂} m => by
        have hL_map2_fst : ∀ {X Y : Pshv2Obj TwoPointCat A} {η θ : Pshv2Hom X Y} (α : Pshv2Cell η θ),
            HEq (A.whiskerL (P.fst (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid))
                (A.whiskerR (α.app .left) (P.fst (X.obj .left) (X.obj .right))) := fun {X Y _ _} α => by
          have e : A.whiskerL (P.fst (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid) = _ :=
            P.fst_pair2 _ _
          have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (X.obj .left) (X.obj .right)) (Y.obj .left)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
              HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
          exact (heq_of_eq e).trans (htr _ _ _)
        have hL_map2_snd : ∀ {X Y : Pshv2Obj TwoPointCat A} {η θ : Pshv2Hom X Y} (α : Pshv2Cell η θ),
            HEq (A.whiskerL (P.snd (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid))
                (A.whiskerR (α.app .right) (P.snd (X.obj .left) (X.obj .right))) := fun {X Y _ _} α => by
          have e : A.whiskerL (P.snd (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid) = _ :=
            P.snd_pair2 _ _
          have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (X.obj .left) (X.obj .right)) (Y.obj .right)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
              HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
          exact (heq_of_eq e).trans (htr _ _ _)
        have h1 : L_map1 ((PshvTwoCat TwoPointCat A).comp1 g f₁) =
            (PshvTwoCat TwoPointCat A).comp1 (L_map1 g) (L_map1 f₁) := pshv2Hom_ext (fun u => by
          cases u with
          | left => rfl | right => rfl
          | mid =>
            apply P.pair1_uniq
            · dsimp only [PshvTwoCat]; rw [P.fst_pair1, A.assoc1, ← A.assoc1 (P.fst _ _), P.fst_pair1, A.assoc1, P.fst_pair1]
            · dsimp only [PshvTwoCat]; rw [P.snd_pair1, A.assoc1, ← A.assoc1 (P.snd _ _), P.snd_pair1, A.assoc1, P.snd_pair1])
        have h2 : L_map1 ((PshvTwoCat TwoPointCat A).comp1 g f₂) =
            (PshvTwoCat TwoPointCat A).comp1 (L_map1 g) (L_map1 f₂) := pshv2Hom_ext (fun u => by
          cases u with
          | left => rfl | right => rfl
          | mid =>
            apply P.pair1_uniq
            · dsimp only [PshvTwoCat]; rw [P.fst_pair1, A.assoc1, ← A.assoc1 (P.fst _ _), P.fst_pair1, A.assoc1, P.fst_pair1]
            · dsimp only [PshvTwoCat]; rw [P.snd_pair1, A.assoc1, ← A.assoc1 (P.snd _ _), P.snd_pair1, A.assoc1, P.snd_pair1])
        have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom (L_obj F) (L_obj H)} (hp : p1 = p2) (hq : q1 = q2)
            (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
            (∀ u, HEq (x.app u) (y.app u)) → HEq x y := by
          intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq
          exact heq_of_eq (pshv2Cell_ext (fun u => eq_of_heq (hxy u)))
        apply hmk h1 h2
        intro u
        cases u with
        | left => exact HEq.rfl
        | right => exact HEq.rfl
        | mid =>
          have hproj : ∀ {u1 u2 v1 v2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (P.prod (H.obj .left) (H.obj .right))}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1) (y : A.TwoCell u2 v2),
              HEq (A.whiskerL (P.fst _ _) x) (A.whiskerL (P.fst _ _) y) →
              HEq (A.whiskerL (P.snd _ _) x) (A.whiskerL (P.snd _ _) y) → HEq x y := by
            intro u1 u2 v1 v2 hu hv x y hx hy; cases hu; cases hv
            exact heq_of_eq (P.pair2_uniq x y (eq_of_heq hx) (eq_of_heq hy))
          apply hproj (congrArg (fun (q : Pshv2Hom (L_obj F) (L_obj H)) => q.app TwoPointObj.mid) h1)
                      (congrArg (fun (q : Pshv2Hom (L_obj F) (L_obj H)) => q.app TwoPointObj.mid) h2)
          · have l1 : HEq (A.whiskerL (P.fst (H.obj .left) (H.obj .right)) ((L_map2 ((PshvTwoCat TwoPointCat A).whiskerL g m)).app .mid))
                (A.whiskerR (A.whiskerL (g.app .left) (m.app .left)) (P.fst (F.obj .left) (F.obj .right))) :=
              hL_map2_fst ((PshvTwoCat TwoPointCat A).whiskerL g m)
            have r1 : HEq (A.whiskerL (P.fst (H.obj .left) (H.obj .right)) (A.whiskerL ((L_map1 g).app .mid) ((L_map2 m).app .mid)))
                (A.whiskerL (A.comp1 (g.app .left) (P.fst (G.obj .left) (G.obj .right))) ((L_map2 m).app .mid)) :=
              (A.whiskerL_comp1 (P.fst (H.obj .left) (H.obj .right)) ((L_map1 g).app .mid) ((L_map2 m).app .mid)).symm.trans (by
                have haux : ∀ {a b : A.Hom (P.prod (G.obj .left) (G.obj .right)) (H.obj .left)}, a = b →
                    HEq (A.whiskerL a ((L_map2 m).app .mid)) (A.whiskerL b ((L_map2 m).app .mid)) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact haux (P.fst_pair1 _ _))
            have r2 := A.whiskerL_comp1 (g.app .left) (P.fst (G.obj .left) (G.obj .right)) ((L_map2 m).app .mid)
            have r3 : HEq (A.whiskerL (g.app .left) (A.whiskerL (P.fst (G.obj .left) (G.obj .right)) ((L_map2 m).app .mid)))
                (A.whiskerL (g.app .left) (A.whiskerR (m.app .left) (P.fst (F.obj .left) (F.obj .right)))) := by
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerL (g.app .left) x) (A.whiskerL (g.app .left) y) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (P.fst_pair1 _ _) (P.fst_pair1 _ _) _ _ (hL_map2_fst m)
            have r4 := (A.whisker_assoc (g.app .left) (m.app .left) (P.fst (F.obj .left) (F.obj .right))).symm
            exact l1.trans (r4.symm.trans (r3.symm.trans (r2.symm.trans r1.symm)))
          · have l1 : HEq (A.whiskerL (P.snd (H.obj .left) (H.obj .right)) ((L_map2 ((PshvTwoCat TwoPointCat A).whiskerL g m)).app .mid))
                (A.whiskerR (A.whiskerL (g.app .right) (m.app .right)) (P.snd (F.obj .left) (F.obj .right))) :=
              hL_map2_snd ((PshvTwoCat TwoPointCat A).whiskerL g m)
            have r1 : HEq (A.whiskerL (P.snd (H.obj .left) (H.obj .right)) (A.whiskerL ((L_map1 g).app .mid) ((L_map2 m).app .mid)))
                (A.whiskerL (A.comp1 (g.app .right) (P.snd (G.obj .left) (G.obj .right))) ((L_map2 m).app .mid)) :=
              (A.whiskerL_comp1 (P.snd (H.obj .left) (H.obj .right)) ((L_map1 g).app .mid) ((L_map2 m).app .mid)).symm.trans (by
                have haux : ∀ {a b : A.Hom (P.prod (G.obj .left) (G.obj .right)) (H.obj .right)}, a = b →
                    HEq (A.whiskerL a ((L_map2 m).app .mid)) (A.whiskerL b ((L_map2 m).app .mid)) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact haux (P.snd_pair1 _ _))
            have r2 := A.whiskerL_comp1 (g.app .right) (P.snd (G.obj .left) (G.obj .right)) ((L_map2 m).app .mid)
            have r3 : HEq (A.whiskerL (g.app .right) (A.whiskerL (P.snd (G.obj .left) (G.obj .right)) ((L_map2 m).app .mid)))
                (A.whiskerL (g.app .right) (A.whiskerR (m.app .right) (P.snd (F.obj .left) (F.obj .right)))) := by
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerL (g.app .right) x) (A.whiskerL (g.app .right) y) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (P.snd_pair1 _ _) (P.snd_pair1 _ _) _ _ (hL_map2_snd m)
            have r4 := (A.whisker_assoc (g.app .right) (m.app .right) (P.snd (F.obj .left) (F.obj .right))).symm
            exact l1.trans (r4.symm.trans (r3.symm.trans (r2.symm.trans r1.symm)))
      map2_whiskerR := fun {F G H} {g₁ g₂} m f => by
        have hL_map2_fst : ∀ {X Y : Pshv2Obj TwoPointCat A} {η θ : Pshv2Hom X Y} (α : Pshv2Cell η θ),
            HEq (A.whiskerL (P.fst (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid))
                (A.whiskerR (α.app .left) (P.fst (X.obj .left) (X.obj .right))) := fun {X Y _ _} α => by
          have e : A.whiskerL (P.fst (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid) = _ :=
            P.fst_pair2 _ _
          have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (X.obj .left) (X.obj .right)) (Y.obj .left)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
              HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
          exact (heq_of_eq e).trans (htr _ _ _)
        have hL_map2_snd : ∀ {X Y : Pshv2Obj TwoPointCat A} {η θ : Pshv2Hom X Y} (α : Pshv2Cell η θ),
            HEq (A.whiskerL (P.snd (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid))
                (A.whiskerR (α.app .right) (P.snd (X.obj .left) (X.obj .right))) := fun {X Y _ _} α => by
          have e : A.whiskerL (P.snd (Y.obj .left) (Y.obj .right)) ((L_map2 α).app .mid) = _ :=
            P.snd_pair2 _ _
          have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (X.obj .left) (X.obj .right)) (Y.obj .right)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
              HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
          exact (heq_of_eq e).trans (htr _ _ _)
        have h1 : L_map1 ((PshvTwoCat TwoPointCat A).comp1 g₁ f) =
            (PshvTwoCat TwoPointCat A).comp1 (L_map1 g₁) (L_map1 f) := pshv2Hom_ext (fun u => by
          cases u with
          | left => rfl | right => rfl
          | mid =>
            apply P.pair1_uniq
            · dsimp only [PshvTwoCat]; rw [P.fst_pair1, A.assoc1, ← A.assoc1 (P.fst _ _), P.fst_pair1, A.assoc1, P.fst_pair1]
            · dsimp only [PshvTwoCat]; rw [P.snd_pair1, A.assoc1, ← A.assoc1 (P.snd _ _), P.snd_pair1, A.assoc1, P.snd_pair1])
        have h2 : L_map1 ((PshvTwoCat TwoPointCat A).comp1 g₂ f) =
            (PshvTwoCat TwoPointCat A).comp1 (L_map1 g₂) (L_map1 f) := pshv2Hom_ext (fun u => by
          cases u with
          | left => rfl | right => rfl
          | mid =>
            apply P.pair1_uniq
            · dsimp only [PshvTwoCat]; rw [P.fst_pair1, A.assoc1, ← A.assoc1 (P.fst _ _), P.fst_pair1, A.assoc1, P.fst_pair1]
            · dsimp only [PshvTwoCat]; rw [P.snd_pair1, A.assoc1, ← A.assoc1 (P.snd _ _), P.snd_pair1, A.assoc1, P.snd_pair1])
        have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom (L_obj F) (L_obj H)} (hp : p1 = p2) (hq : q1 = q2)
            (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
            (∀ u, HEq (x.app u) (y.app u)) → HEq x y := by
          intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq
          exact heq_of_eq (pshv2Cell_ext (fun u => eq_of_heq (hxy u)))
        apply hmk h1 h2
        intro u
        cases u with
        | left => exact HEq.rfl
        | right => exact HEq.rfl
        | mid =>
          have hproj : ∀ {u1 u2 v1 v2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (P.prod (H.obj .left) (H.obj .right))}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1) (y : A.TwoCell u2 v2),
              HEq (A.whiskerL (P.fst _ _) x) (A.whiskerL (P.fst _ _) y) →
              HEq (A.whiskerL (P.snd _ _) x) (A.whiskerL (P.snd _ _) y) → HEq x y := by
            intro u1 u2 v1 v2 hu hv x y hx hy; cases hu; cases hv
            exact heq_of_eq (P.pair2_uniq x y (eq_of_heq hx) (eq_of_heq hy))
          apply hproj (congrArg (fun (q : Pshv2Hom (L_obj F) (L_obj H)) => q.app TwoPointObj.mid) h1)
                      (congrArg (fun (q : Pshv2Hom (L_obj F) (L_obj H)) => q.app TwoPointObj.mid) h2)
          · have l1 : HEq (A.whiskerL (P.fst (H.obj .left) (H.obj .right)) ((L_map2 ((PshvTwoCat TwoPointCat A).whiskerR m f)).app .mid))
                (A.whiskerR (A.whiskerR (m.app .left) (f.app .left)) (P.fst (F.obj .left) (F.obj .right))) :=
              hL_map2_fst ((PshvTwoCat TwoPointCat A).whiskerR m f)
            have l2 := (A.whiskerR_comp1 (m.app .left) (f.app .left) (P.fst (F.obj .left) (F.obj .right))).symm
            have r1 := (A.whisker_assoc (P.fst (H.obj .left) (H.obj .right)) ((L_map2 m).app .mid) ((L_map1 f).app .mid)).symm
            have r2 : HEq (A.whiskerR (A.whiskerL (P.fst (H.obj .left) (H.obj .right)) ((L_map2 m).app .mid)) ((L_map1 f).app .mid))
                (A.whiskerR (A.whiskerR (m.app .left) (P.fst (G.obj .left) (G.obj .right))) ((L_map1 f).app .mid)) := by
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (G.obj .left) (G.obj .right)) (H.obj .left)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerR x ((L_map1 f).app .mid)) (A.whiskerR y ((L_map1 f).app .mid)) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (P.fst_pair1 _ _) (P.fst_pair1 _ _) _ _ (hL_map2_fst m)
            have r3 := (A.whiskerR_comp1 (m.app .left) (P.fst (G.obj .left) (G.obj .right)) ((L_map1 f).app .mid)).symm.trans (by
              have haux : ∀ {a b : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)}, a = b →
                  HEq (A.whiskerR (m.app .left) a) (A.whiskerR (m.app .left) b) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (P.fst_pair1 _ _))
            exact l1.trans (l2.trans (r3.symm.trans (r2.symm.trans r1.symm)))
          · have l1 : HEq (A.whiskerL (P.snd (H.obj .left) (H.obj .right)) ((L_map2 ((PshvTwoCat TwoPointCat A).whiskerR m f)).app .mid))
                (A.whiskerR (A.whiskerR (m.app .right) (f.app .right)) (P.snd (F.obj .left) (F.obj .right))) :=
              hL_map2_snd ((PshvTwoCat TwoPointCat A).whiskerR m f)
            have l2 := (A.whiskerR_comp1 (m.app .right) (f.app .right) (P.snd (F.obj .left) (F.obj .right))).symm
            have r1 := (A.whisker_assoc (P.snd (H.obj .left) (H.obj .right)) ((L_map2 m).app .mid) ((L_map1 f).app .mid)).symm
            have r2 : HEq (A.whiskerR (A.whiskerL (P.snd (H.obj .left) (H.obj .right)) ((L_map2 m).app .mid)) ((L_map1 f).app .mid))
                (A.whiskerR (A.whiskerR (m.app .right) (P.snd (G.obj .left) (G.obj .right))) ((L_map1 f).app .mid)) := by
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (G.obj .left) (G.obj .right)) (H.obj .right)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerR x ((L_map1 f).app .mid)) (A.whiskerR y ((L_map1 f).app .mid)) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (P.snd_pair1 _ _) (P.snd_pair1 _ _) _ _ (hL_map2_snd m)
            have r3 := (A.whiskerR_comp1 (m.app .right) (P.snd (G.obj .left) (G.obj .right)) ((L_map1 f).app .mid)).symm.trans (by
              have haux : ∀ {a b : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)}, a = b →
                  HEq (A.whiskerR (m.app .right) a) (A.whiskerR (m.app .right) b) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (P.snd_pair1 _ _))
            exact l1.trans (l2.trans (r3.symm.trans (r2.symm.trans r1.symm))) }
  L_fun

private theorem part3a_preserves_binprod (A : TwoCat) (P : HasBinaryProducts2 A) :
    PreservesBinProd2 (PshvTwoCat TwoPointCat A) (pshvBinProd TwoPointCat A P) (part3a_L_fun A P) := by
  intro F G
  let swap : A.Hom (P.prod (P.prod (F.obj .left) (F.obj .right)) (P.prod (G.obj .left) (G.obj .right)))
                   (P.prod (P.prod (F.obj .left) (G.obj .left)) (P.prod (F.obj .right) (G.obj .right))) :=
    P.pair1 (P.pair1 (A.comp1 (P.fst _ _) (P.fst _ _)) (A.comp1 (P.fst _ _) (P.snd _ _)))
            (P.pair1 (A.comp1 (P.snd _ _) (P.fst _ _)) (A.comp1 (P.snd _ _) (P.snd _ _)))
  refine ⟨{
    app := fun u =>
      match u with
      | .left => A.id1 (P.prod (F.obj .left) (G.obj .left))
      | .right => A.id1 (P.prod (F.obj .right) (G.obj .right))
      | .mid => swap
    nat := fun {u v} e => by
      cases u <;> cases v <;> cases e
      · dsimp only [pshvBinProd, part3a_L_fun, TwoPointCat, swap]
        rw [A.comp1_id1, A.id1_comp1]
        apply P.pair1_uniq
        · rw [A.comp1_id1, P.fst_pair1, A.id1_comp1]
        · rw [A.comp1_id1, P.snd_pair1, A.id1_comp1]
      · dsimp only [pshvBinProd, part3a_L_fun, TwoPointCat, swap]
        rw [A.comp1_id1, A.id1_comp1]
        apply P.pair1_uniq
        · rw [A.comp1_id1, P.fst_pair1, A.id1_comp1]
        · rw [A.comp1_id1, P.snd_pair1, A.id1_comp1]
      · dsimp only [pshvBinProd, part3a_L_fun, TwoPointCat, swap]
        rw [P.fst_pair1, A.id1_comp1]
      · dsimp only [pshvBinProd, part3a_L_fun, TwoPointCat, swap]
        rw [P.snd_pair1, A.id1_comp1]
      · dsimp only [pshvBinProd, part3a_L_fun, TwoPointCat, swap]
        have hid : P.pair1 (A.comp1 (A.id1 (P.prod (F.obj .left) (F.obj .right))) (P.fst _ _))
                           (A.comp1 (A.id1 (P.prod (G.obj .left) (G.obj .right))) (P.snd _ _)) =
            A.id1 (P.prod (P.prod (F.obj .left) (F.obj .right)) (P.prod (G.obj .left) (G.obj .right))) := by
          apply P.pair1_uniq
          · rw [P.fst_pair1, A.id1_comp1, A.comp1_id1]
          · rw [P.snd_pair1, A.id1_comp1, A.comp1_id1]
        rw [hid, A.id1_comp1, A.comp1_id1]
  }, ?_, ?_⟩
  · apply pshv2Hom_ext; intro u
    cases u with
    | left =>
      dsimp only [PshvTwoCat, pshvBinProd, part3a_L_fun, swap]
      rw [A.id1_comp1]
      apply P.pair1_uniq
      · rw [P.fst_pair1, A.comp1_id1]
      · rw [P.snd_pair1, A.comp1_id1]
    | right =>
      dsimp only [PshvTwoCat, pshvBinProd, part3a_L_fun, swap]
      rw [A.id1_comp1]
      apply P.pair1_uniq
      · rw [P.fst_pair1, A.comp1_id1]
      · rw [P.snd_pair1, A.comp1_id1]
    | mid =>
      dsimp only [PshvTwoCat, pshvBinProd, part3a_L_fun, swap]
      apply P.pair1_uniq
      · rw [← A.assoc1, P.fst_pair1]; apply P.pair1_uniq
        · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← A.assoc1, P.fst_pair1, A.comp1_id1]
        · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← A.assoc1, P.fst_pair1, A.comp1_id1]
      · rw [← A.assoc1, P.snd_pair1]; apply P.pair1_uniq
        · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← A.assoc1, P.snd_pair1, A.comp1_id1]
        · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← A.assoc1, P.snd_pair1, A.comp1_id1]
  · apply pshv2Hom_ext; intro u
    cases u with
    | left =>
      dsimp only [PshvTwoCat, pshvBinProd, part3a_L_fun, swap]
      rw [A.comp1_id1]
      apply P.pair1_uniq
      · rw [P.fst_pair1, A.comp1_id1]
      · rw [P.snd_pair1, A.comp1_id1]
    | right =>
      dsimp only [PshvTwoCat, pshvBinProd, part3a_L_fun, swap]
      rw [A.comp1_id1]
      apply P.pair1_uniq
      · rw [P.fst_pair1, A.comp1_id1]
      · rw [P.snd_pair1, A.comp1_id1]
    | mid =>
      dsimp only [PshvTwoCat, pshvBinProd, part3a_L_fun, swap]
      apply P.pair1_uniq
      · rw [← A.assoc1, P.fst_pair1]; apply P.pair1_uniq
        · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← A.assoc1, P.fst_pair1, A.comp1_id1]
        · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← A.assoc1, P.fst_pair1, A.comp1_id1]
      · rw [← A.assoc1, P.snd_pair1]; apply P.pair1_uniq
        · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← A.assoc1, P.snd_pair1, A.comp1_id1]
        · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← A.assoc1, P.snd_pair1, A.comp1_id1]

private theorem part3a_twoPoint_sheafification (A : TwoCat) (P : HasBinaryProducts2 A) :
    ∃ R_A : ReflectiveSubTwoCat (PshvTwoCat TwoPointCat A),
      (∀ F, R_A.IsSheaf F ↔ IsTwoPointSheaf A P F) ∧
      PreservesBinProd2 (PshvTwoCat TwoPointCat A) (pshvBinProd TwoPointCat A P) R_A.L := by
  let L_fun := part3a_L_fun A P
  let L_obj : Pshv2Obj TwoPointCat A → Pshv2Obj TwoPointCat A := L_fun.obj
  let L_map1 : ∀ {F G : Pshv2Obj TwoPointCat A}, Pshv2Hom F G → Pshv2Hom (L_obj F) (L_obj G) := fun η => L_fun.map1 η
  let L_map2 : ∀ {F G : Pshv2Obj TwoPointCat A} {η θ : Pshv2Hom F G}, Pshv2Cell η θ → Pshv2Cell (L_map1 η) (L_map1 θ) := fun m => L_fun.map2 m
  let η_app : ∀ F : Pshv2Obj TwoPointCat A, Pshv2Hom F (L_obj F) := fun F =>
    { app := fun u =>
        match u with
        | .left => A.id1 (F.obj .left)
        | .right => A.id1 (F.obj .right)
        | .mid => P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())
      nat := fun {u v} f => by
        cases u <;> cases v <;> cases f
        · change A.comp1 (A.id1 _) (A.id1 _) = A.comp1 (A.id1 _) (F.map (TwoPointCat.id .left))
          rw [F.map_id .left]
        · change A.comp1 (A.id1 _) (A.id1 _) = A.comp1 (A.id1 _) (F.map (TwoPointCat.id .right))
          rw [F.map_id .right]
        · exact (P.fst_pair1 _ _).trans (A.id1_comp1 _).symm
        · exact (P.snd_pair1 _ _).trans (A.id1_comp1 _).symm
        · change A.comp1 (A.id1 _) (P.pair1 _ _) = A.comp1 (P.pair1 _ _) (F.map (TwoPointCat.id .mid))
          rw [F.map_id .mid, A.id1_comp1, A.comp1_id1] }
  let η_nat : TwoNatTrans (idTwoFunctor (PshvTwoCat TwoPointCat A)) L_fun :=
    { app := η_app
      nat1 := fun {F G} f => pshv2Hom_ext (fun u => by
        cases u with
        | left => dsimp only [part3a_L_fun, PshvTwoCat, L_fun, L_map1, η_app, idTwoFunctor]; rw [A.comp1_id1, A.id1_comp1]
        | right => dsimp only [part3a_L_fun, PshvTwoCat, L_fun, L_map1, η_app, idTwoFunctor]; rw [A.comp1_id1, A.id1_comp1]
        | mid =>
          dsimp only [part3a_L_fun, PshvTwoCat, L_fun, L_map1, η_app, idTwoFunctor]
          apply P.pair1_uniq
          · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← f.nat (U := .mid) (V := .left) (),
                ← A.assoc1, P.fst_pair1]
          · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← f.nat (U := .mid) (V := .right) (),
                ← A.assoc1, P.snd_pair1])
      nat2 := fun {F G f₁ f₂} m => by
        have hnat : ∀ f : Pshv2Hom F G,
            (PshvTwoCat TwoPointCat A).comp1 (L_map1 f) (η_app F) =
            (PshvTwoCat TwoPointCat A).comp1 (η_app G) f := fun f => pshv2Hom_ext (fun u => by
          cases u with
          | left => dsimp only [part3a_L_fun, PshvTwoCat, L_map1, η_app]; rw [A.comp1_id1, A.id1_comp1]
          | right => dsimp only [part3a_L_fun, PshvTwoCat, L_map1, η_app]; rw [A.comp1_id1, A.id1_comp1]
          | mid =>
            dsimp only [part3a_L_fun, PshvTwoCat, L_map1, η_app]
            apply P.pair1_uniq
            · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← f.nat (U := .mid) (V := .left) (), ← A.assoc1, P.fst_pair1]
            · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← f.nat (U := .mid) (V := .right) (), ← A.assoc1, P.snd_pair1])
        have hmk : ∀ {p1 p2 q1 q2 : Pshv2Hom F (L_obj G)} (hp : p1 = p2) (hq : q1 = q2)
            (x : Pshv2Cell p1 q1) (y : Pshv2Cell p2 q2),
            (∀ u, HEq (x.app u) (y.app u)) → HEq x y := by
          intro p1 p2 q1 q2 hp hq x y hxy; cases hp; cases hq
          exact heq_of_eq (pshv2Cell_ext (fun u => eq_of_heq (hxy u)))
        apply hmk (hnat f₁) (hnat f₂)
        intro u
        cases u with
        | left => exact (A.whiskerR_id1 (m.app .left)).trans (A.whiskerL_id1 (m.app .left)).symm
        | right => exact (A.whiskerR_id1 (m.app .right)).trans (A.whiskerL_id1 (m.app .right)).symm
        | mid =>
          have hproj : ∀ {u1 u2 v1 v2 : A.Hom (F.obj .mid) (P.prod (G.obj .left) (G.obj .right))}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1) (y : A.TwoCell u2 v2),
              HEq (A.whiskerL (P.fst _ _) x) (A.whiskerL (P.fst _ _) y) →
              HEq (A.whiskerL (P.snd _ _) x) (A.whiskerL (P.snd _ _) y) → HEq x y := by
            intro u1 u2 v1 v2 hu hv x y hx hy; cases hu; cases hv
            exact heq_of_eq (P.pair2_uniq x y (eq_of_heq hx) (eq_of_heq hy))
          apply hproj (congrArg (fun (q : Pshv2Hom F (L_obj G)) => q.app TwoPointObj.mid) (hnat f₁))
                      (congrArg (fun (q : Pshv2Hom F (L_obj G)) => q.app TwoPointObj.mid) (hnat f₂))
          · let pm1 : A.TwoCell (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (f₁.app .left) (P.fst _ _)) (A.comp1 (f₁.app .right) (P.snd _ _))))
                                (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (f₂.app .left) (P.fst _ _)) (A.comp1 (f₂.app .right) (P.snd _ _)))) :=
              (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ A.whiskerR (m.app .left) (P.fst _ _)
            let pm2 : A.TwoCell (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (f₁.app .left) (P.fst _ _)) (A.comp1 (f₁.app .right) (P.snd _ _))))
                                (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (f₂.app .left) (P.fst _ _)) (A.comp1 (f₂.app .right) (P.snd _ _)))) :=
              (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ A.whiskerR (m.app .right) (P.snd _ _)
            have l1 := (A.whisker_assoc (P.fst _ _) ((L_map2 m).app .mid)
              (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm
            have l2 : HEq (A.whiskerR (A.whiskerL (P.fst _ _) ((L_map2 m).app .mid))
                  (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                (A.whiskerR (A.whiskerR (m.app .left) (P.fst _ _))
                  (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
              have e := heq_of_eq (P.fst_pair2 pm1 pm2)
              have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
                  HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerR x (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                      (A.whiskerR y (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (P.fst_pair1 _ _) (P.fst_pair1 _ _) _ _ (e.trans (htr (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (A.whiskerR (m.app .left) (P.fst _ _))))
            have l3 := (A.whiskerR_comp1 (m.app .left) (P.fst _ _)
              (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm.trans (by
                have haux : ∀ {a b : A.Hom (F.obj .mid) (F.obj .left)}, a = b →
                    HEq (A.whiskerR (m.app .left) a) (A.whiskerR (m.app .left) b) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact haux (P.fst_pair1 _ _))
            have r1 := (A.whiskerL_comp1 (P.fst _ _)
              (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (m.app .mid)).symm.trans (by
                have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .left)}, a = b →
                    HEq (A.whiskerL a (m.app .mid)) (A.whiskerL b (m.app .mid)) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact haux (P.fst_pair1 _ _))
            exact l1.trans (l2.trans (l3.trans ((m.nat (U := .mid) (V := .left) ()).symm.trans r1.symm)))
          · let pm1 : A.TwoCell (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (f₁.app .left) (P.fst _ _)) (A.comp1 (f₁.app .right) (P.snd _ _))))
                                (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (f₂.app .left) (P.fst _ _)) (A.comp1 (f₂.app .right) (P.snd _ _)))) :=
              (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ A.whiskerR (m.app .left) (P.fst _ _)
            let pm2 : A.TwoCell (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (f₁.app .left) (P.fst _ _)) (A.comp1 (f₁.app .right) (P.snd _ _))))
                                (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (f₂.app .left) (P.fst _ _)) (A.comp1 (f₂.app .right) (P.snd _ _)))) :=
              (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ A.whiskerR (m.app .right) (P.snd _ _)
            have l1 := (A.whisker_assoc (P.snd _ _) ((L_map2 m).app .mid)
              (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm
            have l2 : HEq (A.whiskerR (A.whiskerL (P.snd _ _) ((L_map2 m).app .mid))
                  (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                (A.whiskerR (A.whiskerR (m.app .right) (P.snd _ _))
                  (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
              have e := heq_of_eq (P.snd_pair2 pm1 pm2)
              have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
                  HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerR x (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                      (A.whiskerR y (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (P.snd_pair1 _ _) (P.snd_pair1 _ _) _ _ (e.trans (htr (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (A.whiskerR (m.app .right) (P.snd _ _))))
            have l3 := (A.whiskerR_comp1 (m.app .right) (P.snd _ _)
              (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm.trans (by
                have haux : ∀ {a b : A.Hom (F.obj .mid) (F.obj .right)}, a = b →
                    HEq (A.whiskerR (m.app .right) a) (A.whiskerR (m.app .right) b) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact haux (P.snd_pair1 _ _))
            have r1 := (A.whiskerL_comp1 (P.snd _ _)
              (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (m.app .mid)).symm.trans (by
                have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .right)}, a = b →
                    HEq (A.whiskerL a (m.app .mid)) (A.whiskerL b (m.app .mid)) := by
                  intro a b hab; cases hab; exact HEq.rfl
                exact haux (P.snd_pair1 _ _))
            exact l1.trans (l2.trans (l3.trans ((m.nat (U := .mid) (V := .right) ()).symm.trans r1.symm))) }
  let ext2_fn : ∀ {F G : Pshv2Obj TwoPointCat A}, IsTwoPointSheaf A P G →
      ∀ {g₁ g₂ : Pshv2Hom (L_obj F) G},
      Pshv2Cell ((PshvTwoCat TwoPointCat A).comp1 g₁ (η_app F)) ((PshvTwoCat TwoPointCat A).comp1 g₂ (η_app F)) →
      Pshv2Cell g₁ g₂ :=
    fun {F G} hG {g₁ g₂} α =>
      let invG := Classical.choose hG
      have hG_l : A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) =
          A.id1 (G.obj .mid) := (Classical.choose_spec hG).1
      have hG_r : A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) invG =
          A.id1 (P.prod (G.obj .left) (G.obj .right)) := (Classical.choose_spec hG).2
      let αL : A.TwoCell (g₁.app .left) (g₂.app .left) :=
        (A.comp1_id1 (g₁.app .left)) ▸ (A.comp1_id1 (g₂.app .left)) ▸ (α.app .left)
      let αR : A.TwoCell (g₁.app .right) (g₂.app .right) :=
        (A.comp1_id1 (g₁.app .right)) ▸ (A.comp1_id1 (g₂.app .right)) ▸ (α.app .right)
      have hmid_eq : ∀ g : Pshv2Hom (L_obj F) G,
          A.comp1 invG (P.pair1 (A.comp1 (g.app .left) (P.fst _ _)) (A.comp1 (g.app .right) (P.snd _ _))) = g.app .mid := fun g => by
        have hpair : P.pair1 (A.comp1 (g.app .left) (P.fst _ _)) (A.comp1 (g.app .right) (P.snd _ _)) =
            A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (g.app .mid) := by
          apply P.pair1_uniq
          · rw [P.fst_pair1, ← A.assoc1, P.fst_pair1, g.nat (U := .mid) (V := .left) ()]
          · rw [P.snd_pair1, ← A.assoc1, P.snd_pair1, g.nat (U := .mid) (V := .right) ()]
        rw [hpair, ← A.assoc1, hG_l, A.id1_comp1]
      let p1 : A.TwoCell
          (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (g₁.app .left) (P.fst _ _)) (A.comp1 (g₁.app .right) (P.snd _ _))))
          (A.comp1 (P.fst _ _) (P.pair1 (A.comp1 (g₂.app .left) (P.fst _ _)) (A.comp1 (g₂.app .right) (P.snd _ _)))) :=
        (P.fst_pair1 _ _).symm ▸ (P.fst_pair1 _ _).symm ▸ A.whiskerR αL (P.fst _ _)
      let p2 : A.TwoCell
          (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (g₁.app .left) (P.fst _ _)) (A.comp1 (g₁.app .right) (P.snd _ _))))
          (A.comp1 (P.snd _ _) (P.pair1 (A.comp1 (g₂.app .left) (P.fst _ _)) (A.comp1 (g₂.app .right) (P.snd _ _)))) :=
        (P.snd_pair1 _ _).symm ▸ (P.snd_pair1 _ _).symm ▸ A.whiskerR αR (P.snd _ _)
      let αM_raw : A.TwoCell
          (A.comp1 invG (P.pair1 (A.comp1 (g₁.app .left) (P.fst _ _)) (A.comp1 (g₁.app .right) (P.snd _ _))))
          (A.comp1 invG (P.pair1 (A.comp1 (g₂.app .left) (P.fst _ _)) (A.comp1 (g₂.app .right) (P.snd _ _)))) :=
        A.whiskerL invG (P.pair2 p1 p2)
      let αM : A.TwoCell (g₁.app .mid) (g₂.app .mid) := (hmid_eq g₁) ▸ (hmid_eq g₂) ▸ αM_raw
      { app := fun u =>
          match u with
          | .left => αL
          | .right => αR
          | .mid => αM
        nat := fun {u v} e => by
          cases u <;> cases v <;> cases e
          · have h1 : HEq (A.whiskerL (G.map (U := .left) (V := .left) ()) αL) (A.whiskerL (A.id1 _) αL) := by
              have haux : ∀ {a b : A.Hom (G.obj .left) (G.obj .left)}, a = b → HEq (A.whiskerL a αL) (A.whiskerL b αL) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (G.map_id .left)
            exact h1.trans ((A.whiskerL_id1 αL).trans (A.whiskerR_id1 αL).symm)
          · have h1 : HEq (A.whiskerL (G.map (U := .right) (V := .right) ()) αR) (A.whiskerL (A.id1 _) αR) := by
              have haux : ∀ {a b : A.Hom (G.obj .right) (G.obj .right)}, a = b → HEq (A.whiskerL a αR) (A.whiskerL b αR) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (G.map_id .right)
            exact h1.trans ((A.whiskerL_id1 αR).trans (A.whiskerR_id1 αR).symm)
          · have htr_M : HEq αM αM_raw := by
              have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .mid)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1), HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
              exact htr (hmid_eq g₁) (hmid_eq g₂) αM_raw
            have s1 : HEq (A.whiskerL (G.map (U := .mid) (V := .left) ()) αM)
                (A.whiskerL (G.map (U := .mid) (V := .left) ()) αM_raw) := by
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .mid)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerL (G.map (U := .mid) (V := .left) ()) x)
                      (A.whiskerL (G.map (U := .mid) (V := .left) ()) y) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (hmid_eq g₁).symm (hmid_eq g₂).symm _ _ htr_M
            have s2 : HEq (A.whiskerL (G.map (U := .mid) (V := .left) ()) αM_raw)
                (A.whiskerL (A.comp1 (G.map (U := .mid) (V := .left) ()) invG) _) :=
              (A.whiskerL_comp1 (G.map (U := .mid) (V := .left) ()) invG _).symm
            have hGi : A.comp1 (G.map (U := .mid) (V := .left) ()) invG = P.fst _ _ := by
              calc A.comp1 (G.map (U := .mid) (V := .left) ()) invG
                  = A.comp1 (A.comp1 (P.fst _ _) (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ()))) invG :=
                    congrArg (fun k => A.comp1 k invG) (P.fst_pair1 _ _).symm
                _ = A.comp1 (P.fst _ _) (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) invG) :=
                    A.assoc1 _ _ _
                _ = P.fst _ _ := by rw [hG_r, A.comp1_id1]
            have s3 : HEq (A.whiskerL (A.comp1 (G.map (U := .mid) (V := .left) ()) invG) (P.pair2 p1 p2))
                (A.whiskerR αL (P.fst (F.obj .left) (F.obj .right))) := by
              have haux : ∀ {a b : A.Hom (P.prod (G.obj .left) (G.obj .right)) (G.obj .left)}, a = b →
                  HEq (A.whiskerL a (P.pair2 p1 p2)) (A.whiskerL b (P.pair2 p1 p2)) := by
                intro a b hab; cases hab; exact HEq.rfl
              have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
                  HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
              exact (haux hGi).trans ((heq_of_eq (P.fst_pair2 p1 p2)).trans (htr (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (A.whiskerR αL (P.fst _ _))))
            exact s1.trans (s2.trans s3)
          · have htr_M : HEq αM αM_raw := by
              have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .mid)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1), HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
              exact htr (hmid_eq g₁) (hmid_eq g₂) αM_raw
            have s1 : HEq (A.whiskerL (G.map (U := .mid) (V := .right) ()) αM)
                (A.whiskerL (G.map (U := .mid) (V := .right) ()) αM_raw) := by
              have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .mid)} (ha : a1 = a2) (hb : b1 = b2)
                  (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                  HEq (A.whiskerL (G.map (U := .mid) (V := .right) ()) x)
                      (A.whiskerL (G.map (U := .mid) (V := .right) ()) y) := by
                intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
              exact haux (hmid_eq g₁).symm (hmid_eq g₂).symm _ _ htr_M
            have s2 : HEq (A.whiskerL (G.map (U := .mid) (V := .right) ()) αM_raw)
                (A.whiskerL (A.comp1 (G.map (U := .mid) (V := .right) ()) invG) _) :=
              (A.whiskerL_comp1 (G.map (U := .mid) (V := .right) ()) invG _).symm
            have hGi : A.comp1 (G.map (U := .mid) (V := .right) ()) invG = P.snd _ _ := by
              calc A.comp1 (G.map (U := .mid) (V := .right) ()) invG
                  = A.comp1 (A.comp1 (P.snd _ _) (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ()))) invG :=
                    congrArg (fun k => A.comp1 k invG) (P.snd_pair1 _ _).symm
                _ = A.comp1 (P.snd _ _) (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) invG) :=
                    A.assoc1 _ _ _
                _ = P.snd _ _ := by rw [hG_r, A.comp1_id1]
            have s3 : HEq (A.whiskerL (A.comp1 (G.map (U := .mid) (V := .right) ()) invG) (P.pair2 p1 p2))
                (A.whiskerR αR (P.snd (F.obj .left) (F.obj .right))) := by
              have haux : ∀ {a b : A.Hom (P.prod (G.obj .left) (G.obj .right)) (G.obj .right)}, a = b →
                  HEq (A.whiskerL a (P.pair2 p1 p2)) (A.whiskerL b (P.pair2 p1 p2)) := by
                intro a b hab; cases hab; exact HEq.rfl
              have htr : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1),
                  HEq (ha ▸ hb ▸ x) x := by intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
              exact (haux hGi).trans ((heq_of_eq (P.snd_pair2 p1 p2)).trans (htr (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (A.whiskerR αR (P.snd _ _))))
            exact s1.trans (s2.trans s3)
          · have h1 : HEq (A.whiskerL (G.map (U := .mid) (V := .mid) ()) αM) (A.whiskerL (A.id1 _) αM) := by
              have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .mid)}, a = b → HEq (A.whiskerL a αM) (A.whiskerL b αM) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (G.map_id .mid)
            exact h1.trans ((A.whiskerL_id1 αM).trans (A.whiskerR_id1 αM).symm) }
  refine ⟨{
    IsSheaf := IsTwoPointSheaf A P
    L := L_fun
    η := η_nat
    L_is_sheaf := fun F =>
      have hid : P.pair1 (P.fst (F.obj .left) (F.obj .right)) (P.snd (F.obj .left) (F.obj .right)) =
          A.id1 (P.prod (F.obj .left) (F.obj .right)) :=
        P.pair1_uniq _ _ ((P.fst_pair1 _ _).trans (A.comp1_id1 _).symm)
                         ((P.snd_pair1 _ _).trans (A.comp1_id1 _).symm)
      ⟨A.id1 _, by rw [hid, A.id1_comp1], by rw [hid, A.id1_comp1]⟩
    extend1 := fun {F G} hG f =>
      let invG := Classical.choose hG
      have hG_l : A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) =
          A.id1 (G.obj .mid) := (Classical.choose_spec hG).1
      have hG_r : A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) invG =
          A.id1 (P.prod (G.obj .left) (G.obj .right)) := (Classical.choose_spec hG).2
      { app := fun u =>
          match u with
          | .left => f.app .left
          | .right => f.app .right
          | .mid => A.comp1 invG (P.pair1 (A.comp1 (f.app .left) (P.fst _ _))
                                          (A.comp1 (f.app .right) (P.snd _ _)))
        nat := fun {u v} e => by
          cases u <;> cases v <;> cases e
          · change A.comp1 (G.map (TwoPointCat.id .left)) (f.app .left) = A.comp1 (f.app .left) (A.id1 _)
            rw [G.map_id .left, A.id1_comp1, A.comp1_id1]
          · change A.comp1 (G.map (TwoPointCat.id .right)) (f.app .right) = A.comp1 (f.app .right) (A.id1 _)
            rw [G.map_id .right, A.id1_comp1, A.comp1_id1]
          · calc A.comp1 (G.map (U := .mid) (V := .left) ())
                    (A.comp1 invG (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _))))
                = A.comp1 (A.comp1 (P.fst _ _) (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())))
                    (A.comp1 invG (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))) :=
                  congrArg (fun k => A.comp1 k _) (P.fst_pair1 _ _).symm
              _ = A.comp1 (P.fst _ _) (A.comp1 (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) invG)
                    (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))) :=
                  (A.assoc1 _ _ _).trans (congrArg (A.comp1 (P.fst _ _)) (A.assoc1 _ _ _).symm)
              _ = A.comp1 (f.app .left) (P.fst _ _) := by rw [hG_r, A.id1_comp1, P.fst_pair1]
          · calc A.comp1 (G.map (U := .mid) (V := .right) ())
                    (A.comp1 invG (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _))))
                = A.comp1 (A.comp1 (P.snd _ _) (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())))
                    (A.comp1 invG (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))) :=
                  congrArg (fun k => A.comp1 k _) (P.snd_pair1 _ _).symm
              _ = A.comp1 (P.snd _ _) (A.comp1 (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) invG)
                    (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))) :=
                  (A.assoc1 _ _ _).trans (congrArg (A.comp1 (P.snd _ _)) (A.assoc1 _ _ _).symm)
              _ = A.comp1 (f.app .right) (P.snd _ _) := by rw [hG_r, A.id1_comp1, P.snd_pair1]
          · change A.comp1 (G.map (TwoPointCat.id .mid)) _ = A.comp1 _ (A.id1 _)
            rw [G.map_id .mid, A.id1_comp1, A.comp1_id1] }
    extend1_comp := fun {F G} hG f => pshv2Hom_ext (fun u => by
      cases u with
      | left => exact A.comp1_id1 _
      | right => exact A.comp1_id1 _
      | mid =>
        let invG := Classical.choose hG
        have hG_l : A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) =
            A.id1 (G.obj .mid) := (Classical.choose_spec hG).1
        have hpair : A.comp1 (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))
            (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())) =
            A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (f.app .mid) := by
          apply P.pair1_uniq
          · rw [← A.assoc1, P.fst_pair1, A.assoc1, P.fst_pair1, ← f.nat (U := .mid) (V := .left) (), ← A.assoc1, P.fst_pair1]
          · rw [← A.assoc1, P.snd_pair1, A.assoc1, P.snd_pair1, ← f.nat (U := .mid) (V := .right) (), ← A.assoc1, P.snd_pair1]
        calc A.comp1 (A.comp1 invG (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _))))
                (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))
            = A.comp1 invG (A.comp1 (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))
                (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := A.assoc1 _ _ _
          _ = A.comp1 invG (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (f.app .mid)) :=
              congrArg (A.comp1 invG) hpair
          _ = A.comp1 (A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ()))) (f.app .mid) :=
              (A.assoc1 _ _ _).symm
          _ = f.app .mid := by rw [hG_l, A.id1_comp1])
    extend1_uniq := fun {F G} hG g₁ g₂ h => pshv2Hom_ext (fun u => by
      have hl : g₁.app .left = g₂.app .left := by
        have e := congrArg (fun (q : Pshv2Hom F G) => q.app TwoPointObj.left) h
        exact (A.comp1_id1 _).symm.trans (e.trans (A.comp1_id1 _))
      have hr : g₁.app .right = g₂.app .right := by
        have e := congrArg (fun (q : Pshv2Hom F G) => q.app TwoPointObj.right) h
        exact (A.comp1_id1 _).symm.trans (e.trans (A.comp1_id1 _))
      cases u with
      | left => exact hl
      | right => exact hr
      | mid =>
        rcases hG with ⟨invG, hG_l, _⟩
        have hpair : A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (g₁.app .mid) =
            A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (g₂.app .mid) := by
          apply P.pair1_uniq
          · rw [← A.assoc1, P.fst_pair1, ← A.assoc1, P.fst_pair1, g₁.nat (U := .mid) (V := .left) (),
                g₂.nat (U := .mid) (V := .left) (), hl]
          · rw [← A.assoc1, P.snd_pair1, ← A.assoc1, P.snd_pair1, g₁.nat (U := .mid) (V := .right) (),
                g₂.nat (U := .mid) (V := .right) (), hr]
        calc g₁.app .mid
            = A.comp1 (A.id1 _) (g₁.app .mid) := (A.id1_comp1 _).symm
          _ = A.comp1 (A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ()))) (g₁.app .mid) :=
              congrArg (fun k => A.comp1 k _) hG_l.symm
          _ = A.comp1 invG (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (g₁.app .mid)) :=
              A.assoc1 _ _ _
          _ = A.comp1 invG (A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (g₂.app .mid)) :=
              congrArg (A.comp1 invG) hpair
          _ = A.comp1 (A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ()))) (g₂.app .mid) :=
              (A.assoc1 _ _ _).symm
          _ = g₂.app .mid := by rw [hG_l, A.id1_comp1])
    extend2 := ext2_fn
    extend2_whisker := fun {F G} hG {g₁ g₂} α => pshv2Cell_ext (fun u => by
      let β := ext2_fn hG α
      have htrL : HEq ((A.comp1_id1 (g₁.app .left)) ▸ (A.comp1_id1 (g₂.app .left)) ▸ (show A.TwoCell (A.comp1 (g₁.app .left) (A.id1 _)) (A.comp1 (g₂.app .left) (A.id1 _)) from α.app .left)) (α.app .left) := by
        have htr : ∀ {a1 a2 b1 b2 : A.Hom (F.obj .left) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1), HEq (ha ▸ hb ▸ x) x := by
          intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
        exact htr (A.comp1_id1 (g₁.app .left)) (A.comp1_id1 (g₂.app .left)) (α.app .left)
      have htrR : HEq ((A.comp1_id1 (g₁.app .right)) ▸ (A.comp1_id1 (g₂.app .right)) ▸ (show A.TwoCell (A.comp1 (g₁.app .right) (A.id1 _)) (A.comp1 (g₂.app .right) (A.id1 _)) from α.app .right)) (α.app .right) := by
        have htr : ∀ {a1 a2 b1 b2 : A.Hom (F.obj .right) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2) (x : A.TwoCell a1 b1), HEq (ha ▸ hb ▸ x) x := by
          intro a1 a2 b1 b2 ha hb x; cases ha; cases hb; exact HEq.rfl
        exact htr (A.comp1_id1 (g₁.app .right)) (A.comp1_id1 (g₂.app .right)) (α.app .right)
      cases u with
      | left => exact eq_of_heq ((A.whiskerR_id1 _).trans htrL)
      | right => exact eq_of_heq ((A.whiskerR_id1 _).trans htrR)
      | mid =>
        let invG := Classical.choose hG
        have hG_l : A.comp1 invG (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) =
            A.id1 (G.obj .mid) := (Classical.choose_spec hG).1
        have hcancel : ∀ (x y : A.TwoCell (A.comp1 (g₁.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                                          (A.comp1 (g₂.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))),
            HEq (A.whiskerL (G.map (U := .mid) (V := .left) ()) x) (A.whiskerL (G.map (U := .mid) (V := .left) ()) y) →
            HEq (A.whiskerL (G.map (U := .mid) (V := .right) ()) x) (A.whiskerL (G.map (U := .mid) (V := .right) ()) y) →
            x = y := by
          intro x y hx hy
          let pG := P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())
          have hp : A.whiskerL pG x = A.whiskerL pG y := by
            apply P.pair2_uniq
            · exact eq_of_heq ((A.whiskerL_comp1 (P.fst _ _) pG x).symm.trans (by
                have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .left)} (hab : a = b)
                    (z : A.TwoCell (A.comp1 (g₁.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                                   (A.comp1 (g₂.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))),
                    HEq (A.whiskerL a z) (A.whiskerL b z) := by intro a b hab z; cases hab; exact HEq.rfl
                exact (haux (P.fst_pair1 _ _) x).trans (hx.trans ((haux (P.fst_pair1 _ _) y).symm.trans (A.whiskerL_comp1 (P.fst _ _) pG y)))))
            · exact eq_of_heq ((A.whiskerL_comp1 (P.snd _ _) pG x).symm.trans (by
                have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .right)} (hab : a = b)
                    (z : A.TwoCell (A.comp1 (g₁.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                                   (A.comp1 (g₂.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))),
                    HEq (A.whiskerL a z) (A.whiskerL b z) := by intro a b hab z; cases hab; exact HEq.rfl
                exact (haux (P.snd_pair1 _ _) x).trans (hy.trans ((haux (P.snd_pair1 _ _) y).symm.trans (A.whiskerL_comp1 (P.snd _ _) pG y)))))
          have hinv : ∀ z : A.TwoCell (A.comp1 (g₁.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                                      (A.comp1 (g₂.app .mid) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))),
              HEq (A.whiskerL invG (A.whiskerL pG z)) z := fun z => by
            have e1 := (A.whiskerL_comp1 invG pG z).symm
            have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .mid)}, a = b → HEq (A.whiskerL a z) (A.whiskerL b z) := by
              intro a b hab; cases hab; exact HEq.rfl
            exact e1.trans ((haux hG_l).trans (A.whiskerL_id1 z))
          exact eq_of_heq ((hinv x).symm.trans ((heq_of_eq (congrArg (A.whiskerL invG) hp)).trans (hinv y)))
        apply hcancel
        · have l1 := (A.whisker_assoc (G.map (U := .mid) (V := .left) ()) (β.app .mid)
            (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm
          have l2 := β.nat (U := .mid) (V := .left) ()
          have l3 : HEq (A.whiskerR (A.whiskerL (G.map (U := .mid) (V := .left) ()) (β.app .mid))
                (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
              (A.whiskerR (A.whiskerR (β.app .left) (P.fst (F.obj .left) (F.obj .right)))
                (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
            have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2)
                (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                HEq (A.whiskerR x (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                    (A.whiskerR y (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
              intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
            exact haux (g₁.nat (U := .mid) (V := .left) ()) (g₂.nat (U := .mid) (V := .left) ()) _ _ l2
          have l4 := (A.whiskerR_comp1 (β.app .left)
            (P.fst (F.obj .left) (F.obj .right)) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm.trans (by
              have haux : ∀ {a b : A.Hom (F.obj .mid) (F.obj .left)}, a = b →
                  HEq (A.whiskerR (β.app .left) a) (A.whiskerR (β.app .left) b) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (P.fst_pair1 _ _))
          have l5 : HEq (A.whiskerR (β.app .left) (F.map (U := .mid) (V := .left) ()))
              (A.whiskerR (α.app .left) (F.map (U := .mid) (V := .left) ())) := by
            have haux : ∀ {a1 a2 b1 b2 : A.Hom (F.obj .left) (G.obj .left)} (ha : a1 = a2) (hb : b1 = b2)
                (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                HEq (A.whiskerR x (F.map (U := .mid) (V := .left) ()))
                    (A.whiskerR y (F.map (U := .mid) (V := .left) ())) := by
              intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
            exact haux (A.comp1_id1 _).symm (A.comp1_id1 _).symm _ _ htrL
          exact l1.trans (l3.trans (l4.trans (l5.trans (α.nat (U := .mid) (V := .left) ()).symm)))
        · have l1 := (A.whisker_assoc (G.map (U := .mid) (V := .right) ()) (β.app .mid)
            (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm
          have l2 := β.nat (U := .mid) (V := .right) ()
          have l3 : HEq (A.whiskerR (A.whiskerL (G.map (U := .mid) (V := .right) ()) (β.app .mid))
                (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
              (A.whiskerR (A.whiskerR (β.app .right) (P.snd (F.obj .left) (F.obj .right)))
                (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
            have haux : ∀ {a1 a2 b1 b2 : A.Hom (P.prod (F.obj .left) (F.obj .right)) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2)
                (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                HEq (A.whiskerR x (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())))
                    (A.whiskerR y (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))) := by
              intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
            exact haux (g₁.nat (U := .mid) (V := .right) ()) (g₂.nat (U := .mid) (V := .right) ()) _ _ l2
          have l4 := (A.whiskerR_comp1 (β.app .right)
            (P.snd (F.obj .left) (F.obj .right)) (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ()))).symm.trans (by
              have haux : ∀ {a b : A.Hom (F.obj .mid) (F.obj .right)}, a = b →
                  HEq (A.whiskerR (β.app .right) a) (A.whiskerR (β.app .right) b) := by
                intro a b hab; cases hab; exact HEq.rfl
              exact haux (P.snd_pair1 _ _))
          have l5 : HEq (A.whiskerR (β.app .right) (F.map (U := .mid) (V := .right) ()))
              (A.whiskerR (α.app .right) (F.map (U := .mid) (V := .right) ())) := by
            have haux : ∀ {a1 a2 b1 b2 : A.Hom (F.obj .right) (G.obj .right)} (ha : a1 = a2) (hb : b1 = b2)
                (x : A.TwoCell a1 b1) (y : A.TwoCell a2 b2), HEq x y →
                HEq (A.whiskerR x (F.map (U := .mid) (V := .right) ()))
                    (A.whiskerR y (F.map (U := .mid) (V := .right) ())) := by
              intro a1 a2 b1 b2 ha hb x y hxy; cases ha; cases hb; cases eq_of_heq hxy; exact HEq.rfl
            exact haux (A.comp1_id1 _).symm (A.comp1_id1 _).symm _ _ htrR
          exact l1.trans (l3.trans (l4.trans (l5.trans (α.nat (U := .mid) (V := .right) ()).symm))))
    extend2_uniq := fun {F G} hG {g₁ g₂} β₁ β₂ h => pshv2Cell_ext (fun u => by
      have hl : β₁.app .left = β₂.app .left := by
        have e := congrArg (fun (q : Pshv2Cell (A := A) _ _) => q.app TwoPointObj.left) h
        exact eq_of_heq ((A.whiskerR_id1 (β₁.app .left)).symm.trans ((heq_of_eq e).trans (A.whiskerR_id1 (β₂.app .left))))
      have hr : β₁.app .right = β₂.app .right := by
        have e := congrArg (fun (q : Pshv2Cell (A := A) _ _) => q.app TwoPointObj.right) h
        exact eq_of_heq ((A.whiskerR_id1 (β₁.app .right)).symm.trans ((heq_of_eq e).trans (A.whiskerR_id1 (β₂.app .right))))
      cases u with
      | left => exact hl
      | right => exact hr
      | mid =>
        rcases hG with ⟨invG, hG_l, _⟩
        let pG := P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())
        have hp : A.whiskerL pG (β₁.app .mid) = A.whiskerL pG (β₂.app .mid) := by
          apply P.pair2_uniq
          · exact eq_of_heq ((A.whiskerL_comp1 (P.fst _ _) pG (β₁.app .mid)).symm.trans (by
              have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .left)} (hab : a = b) (z : A.TwoCell (g₁.app .mid) (g₂.app .mid)),
                  HEq (A.whiskerL a z) (A.whiskerL b z) := by intro a b hab z; cases hab; exact HEq.rfl
              have e1 := (haux (P.fst_pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (β₁.app .mid)).trans (β₁.nat (U := .mid) (V := .left) ())
              have e2 := (haux (P.fst_pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (β₂.app .mid)).trans (β₂.nat (U := .mid) (V := .left) ())
              exact e1.trans ((heq_of_eq (congrArg (fun k => A.whiskerR k (P.fst (F.obj .left) (F.obj .right))) hl)).trans (e2.symm.trans (A.whiskerL_comp1 (P.fst _ _) pG (β₂.app .mid))))))
          · exact eq_of_heq ((A.whiskerL_comp1 (P.snd _ _) pG (β₁.app .mid)).symm.trans (by
              have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .right)} (hab : a = b) (z : A.TwoCell (g₁.app .mid) (g₂.app .mid)),
                  HEq (A.whiskerL a z) (A.whiskerL b z) := by intro a b hab z; cases hab; exact HEq.rfl
              have e1 := (haux (P.snd_pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (β₁.app .mid)).trans (β₁.nat (U := .mid) (V := .right) ())
              have e2 := (haux (P.snd_pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())) (β₂.app .mid)).trans (β₂.nat (U := .mid) (V := .right) ())
              exact e1.trans ((heq_of_eq (congrArg (fun k => A.whiskerR k (P.snd (F.obj .left) (F.obj .right))) hr)).trans (e2.symm.trans (A.whiskerL_comp1 (P.snd _ _) pG (β₂.app .mid))))))
        have hinv : ∀ z : A.TwoCell (g₁.app .mid) (g₂.app .mid),
            HEq (A.whiskerL invG (A.whiskerL pG z)) z := fun z => by
          have e1 := (A.whiskerL_comp1 invG pG z).symm
          have haux : ∀ {a b : A.Hom (G.obj .mid) (G.obj .mid)}, a = b → HEq (A.whiskerL a z) (A.whiskerL b z) := by
            intro a b hab; cases hab; exact HEq.rfl
          exact e1.trans ((haux hG_l).trans (A.whiskerL_id1 z))
        exact eq_of_heq ((hinv (β₁.app .mid)).symm.trans ((heq_of_eq (congrArg (A.whiskerL invG) hp)).trans (hinv (β₂.app .mid)))))
  }, fun _ => Iff.rfl, part3a_preserves_binprod A P⟩

/-! ### Part 3b: General Plus-Construction Fixed Points and Binary Product Exactness -/

private theorem part3b_plus_exactness (S : GrothendieckSite) (A : TwoCat)
    (P : HasBinaryProducts2 A) (Pl : PlusSystem S A P) :
    (∀ G : Pshv2Obj S.base A, Pl.IsSheaf G →
      Nonempty (Iso1 (PshvTwoCat S.base A) G (Pl.plus.obj G))) ∧
    PreservesBinProd2 (PshvTwoCat S.base A) (pshvBinProd S.base A P) Pl.plus := by
  constructor
  · intro G hG
    let invC : ∀ (U : S.base.Obj) (c : S.Cov U), A.Hom (Pl.desc G U c) (G.obj U) :=
      fun U c => Classical.choose (Pl.sheaf_desc_iso G hG U c)
    have invC_l : ∀ (U : S.base.Obj) (c : S.Cov U),
        A.comp1 (invC U c) (Pl.descProj G U c) = A.id1 (G.obj U) :=
      fun U c => (Classical.choose_spec (Pl.sheaf_desc_iso G hG U c)).1
    have invC_r : ∀ (U : S.base.Obj) (c : S.Cov U),
        A.comp1 (Pl.descProj G U c) (invC U c) = A.id1 (Pl.desc G U c) :=
      fun U c => (Classical.choose_spec (Pl.sheaf_desc_iso G hG U c)).2
    have hcocone : ∀ (U : S.base.Obj) (c₁ c₂ : S.Cov U),
        A.comp1 (invC U c₁) (Pl.descProj G U c₁) = A.comp1 (invC U c₂) (Pl.descProj G U c₂) :=
      fun U c₁ c₂ => (invC_l U c₁).trans (invC_l U c₂).symm
    let invU : ∀ U : S.base.Obj, A.Hom ((Pl.plus.obj G).obj U) (G.obj U) :=
      fun U => Classical.choose (Pl.colimUniv G U (G.obj U) (invC U) (hcocone U))
    have invU_comm : ∀ (U : S.base.Obj) (c : S.Cov U),
        A.comp1 (invU U) (Pl.colimInj G U c) = invC U c :=
      fun U => (Classical.choose_spec (Pl.colimUniv G U (G.obj U) (invC U) (hcocone U))).1
    have hleft : ∀ U : S.base.Obj, A.comp1 (invU U) ((Pl.toPlus.app G).app U) = A.id1 (G.obj U) := fun U => by
      rcases Pl.covNonempty U with ⟨c⟩
      exact (congrArg (A.comp1 (invU U)) (Pl.colimInj_comm G U c).symm).trans
        ((A.assoc1 (invU U) (Pl.colimInj G U c) (Pl.descProj G U c)).symm.trans
          ((congrArg (fun k => A.comp1 k (Pl.descProj G U c)) (invU_comm U c)).trans (invC_l U c)))
    have hright : ∀ U : S.base.Obj,
        A.comp1 ((Pl.toPlus.app G).app U) (invU U) = A.id1 ((Pl.plus.obj G).obj U) := fun U => by
      rcases Pl.colimUniv G U ((Pl.plus.obj G).obj U) (Pl.colimInj G U)
        (fun c₁ c₂ => (Pl.colimInj_comm G U c₁).trans (Pl.colimInj_comm G U c₂).symm) with ⟨h0, _, h0_uniq⟩
      have h1 : A.comp1 ((Pl.toPlus.app G).app U) (invU U) = h0 := h0_uniq _ (fun c =>
        (A.assoc1 ((Pl.toPlus.app G).app U) (invU U) (Pl.colimInj G U c)).trans
          ((congrArg (A.comp1 ((Pl.toPlus.app G).app U)) (invU_comm U c)).trans
            ((congrArg (fun k => A.comp1 k (invC U c)) (Pl.colimInj_comm G U c).symm).trans
              ((A.assoc1 (Pl.colimInj G U c) (Pl.descProj G U c) (invC U c)).trans
                ((congrArg (A.comp1 (Pl.colimInj G U c)) (invC_r U c)).trans (A.comp1_id1 _))))))
      have h2 : A.id1 ((Pl.plus.obj G).obj U) = h0 := h0_uniq _ (fun c => A.id1_comp1 _)
      exact h1.trans h2.symm
    refine ⟨{
      hom := Pl.toPlus.app G
      inv :=
        { app := invU
          nat := fun {U V} f =>
            (A.id1_comp1 (A.comp1 (G.map f) (invU U))).symm.trans
              ((congrArg (fun k => A.comp1 k (A.comp1 (G.map f) (invU U))) (hleft V).symm).trans
                ((A.assoc1 (invU V) ((Pl.toPlus.app G).app V) (A.comp1 (G.map f) (invU U))).trans
                  ((congrArg (A.comp1 (invU V)) (A.assoc1 ((Pl.toPlus.app G).app V) (G.map f) (invU U)).symm).trans
                    ((congrArg (fun k => A.comp1 (invU V) (A.comp1 k (invU U))) ((Pl.toPlus.app G).nat f).symm).trans
                      ((congrArg (A.comp1 (invU V)) (A.assoc1 ((Pl.plus.obj G).map f) ((Pl.toPlus.app G).app U) (invU U))).trans
                        ((congrArg (fun k => A.comp1 (invU V) (A.comp1 ((Pl.plus.obj G).map f) k)) (hright U)).trans
                          (congrArg (A.comp1 (invU V)) (A.comp1_id1 ((Pl.plus.obj G).map f))))))))) }
      inv_hom := pshv2Hom_ext hleft
      hom_inv := pshv2Hom_ext hright }⟩
  · intro F G
    let P_pshv := pshvBinProd S.base A P
    let cmp := P_pshv.pair1 (Pl.plus.map1 (P_pshv.fst F G)) (Pl.plus.map1 (P_pshv.snd F G))
    let invU : ∀ U : S.base.Obj,
        A.Hom (P.prod ((Pl.plus.obj F).obj U) ((Pl.plus.obj G).obj U))
              ((Pl.plus.obj (P_pshv.prod F G)).obj U) :=
      fun U => Classical.choose (Pl.exact_colim_prod F G U)
    have invU_spec : ∀ (U : S.base.Obj) (c : S.Cov U),
        A.comp1 (invU U) (P.pair1 (A.comp1 (Pl.colimInj F U c) (P.fst _ _))
                                  (A.comp1 (Pl.colimInj G U c) (P.snd _ _))) =
          A.comp1 (Pl.colimInj (P_pshv.prod F G) U c) (Pl.desc_prod_iso F G U c).inv :=
      fun U => Classical.choose_spec (Pl.exact_colim_prod F G U)
    have hleft : ∀ U : S.base.Obj,
        A.comp1 (invU U) (cmp.app U) = A.id1 ((Pl.plus.obj (P_pshv.prod F G)).obj U) := fun U => by
      rcases Pl.colimUniv (P_pshv.prod F G) U ((Pl.plus.obj (P_pshv.prod F G)).obj U)
        (Pl.colimInj (P_pshv.prod F G) U)
        (fun c₁ c₂ => (Pl.colimInj_comm _ U c₁).trans (Pl.colimInj_comm _ U c₂).symm) with ⟨h0, _, h0_uniq⟩
      have h1 : A.comp1 (invU U) (cmp.app U) = h0 := h0_uniq _ (fun c => by
        calc A.comp1 (A.comp1 (invU U) (cmp.app U)) (Pl.colimInj (P_pshv.prod F G) U c)
            = A.comp1 (invU U) (A.comp1 (cmp.app U) (Pl.colimInj (P_pshv.prod F G) U c)) := A.assoc1 _ _ _
          _ = A.comp1 (invU U) (A.comp1 (P.pair1 (A.comp1 (Pl.colimInj F U c) (P.fst _ _))
                                                 (A.comp1 (Pl.colimInj G U c) (P.snd _ _)))
                (Pl.desc_prod_iso F G U c).hom) := congrArg (A.comp1 (invU U)) (Pl.exact_colim_prod_nat F G U c)
          _ = A.comp1 (A.comp1 (invU U) (P.pair1 (A.comp1 (Pl.colimInj F U c) (P.fst _ _))
                                                 (A.comp1 (Pl.colimInj G U c) (P.snd _ _))))
                (Pl.desc_prod_iso F G U c).hom := (A.assoc1 _ _ _).symm
          _ = A.comp1 (A.comp1 (Pl.colimInj (P_pshv.prod F G) U c) (Pl.desc_prod_iso F G U c).inv)
                (Pl.desc_prod_iso F G U c).hom := congrArg (fun k => A.comp1 k _) (invU_spec U c)
          _ = A.comp1 (Pl.colimInj (P_pshv.prod F G) U c)
                (A.comp1 (Pl.desc_prod_iso F G U c).inv (Pl.desc_prod_iso F G U c).hom) := A.assoc1 _ _ _
          _ = Pl.colimInj (P_pshv.prod F G) U c := by rw [(Pl.desc_prod_iso F G U c).inv_hom, A.comp1_id1])
      have h2 : A.id1 _ = h0 := h0_uniq _ (fun c => A.id1_comp1 _)
      exact h1.trans h2.symm
    have hright : ∀ U : S.base.Obj,
        A.comp1 (cmp.app U) (invU U) = A.id1 (P.prod ((Pl.plus.obj F).obj U) ((Pl.plus.obj G).obj U)) := fun U =>
      Pl.exact_colim_prod_epic F G U _ _ _ (fun c =>
        (A.assoc1 (cmp.app U) (invU U) _).trans
          ((congrArg (A.comp1 (cmp.app U)) (invU_spec U c)).trans
            ((A.assoc1 (cmp.app U) (Pl.colimInj (P_pshv.prod F G) U c) (Pl.desc_prod_iso F G U c).inv).symm.trans
              ((congrArg (fun k => A.comp1 k (Pl.desc_prod_iso F G U c).inv) (Pl.exact_colim_prod_nat F G U c)).trans
                ((A.assoc1 _ (Pl.desc_prod_iso F G U c).hom (Pl.desc_prod_iso F G U c).inv).trans
                  ((congrArg (A.comp1 _) (Pl.desc_prod_iso F G U c).hom_inv).trans
                    ((A.comp1_id1 _).trans (A.id1_comp1 _).symm)))))))
    refine ⟨{
      app := invU
      nat := fun {U V} f =>
        (A.id1_comp1 (A.comp1 ((Pl.plus.obj (P_pshv.prod F G)).map f) (invU U))).symm.trans
          ((congrArg (fun k => A.comp1 k (A.comp1 ((Pl.plus.obj (P_pshv.prod F G)).map f) (invU U))) (hleft V).symm).trans
            ((A.assoc1 (invU V) (cmp.app V) (A.comp1 ((Pl.plus.obj (P_pshv.prod F G)).map f) (invU U))).trans
              ((congrArg (A.comp1 (invU V)) (A.assoc1 (cmp.app V) ((Pl.plus.obj (P_pshv.prod F G)).map f) (invU U)).symm).trans
                ((congrArg (fun k => A.comp1 (invU V) (A.comp1 k (invU U))) (cmp.nat f).symm).trans
                  ((congrArg (A.comp1 (invU V)) (A.assoc1 ((P_pshv.prod (Pl.plus.obj F) (Pl.plus.obj G)).map f) (cmp.app U) (invU U))).trans
                    ((congrArg (fun k => A.comp1 (invU V) (A.comp1 ((P_pshv.prod (Pl.plus.obj F) (Pl.plus.obj G)).map f) k)) (hright U)).trans
                      (congrArg (A.comp1 (invU V)) (A.comp1_id1 ((P_pshv.prod (Pl.plus.obj F) (Pl.plus.obj G)).map f)))))))))
    }, pshv2Hom_ext hleft, pshv2Hom_ext hright⟩

/-! ### Part 4: Necessity of Descent Limits (`LinOrd2` Obstruction) -/

private theorem arrowCat_isLinOrd : IsLinOrdCat arrowCat := by
  constructor
  · intro x y f g; cases x <;> cases y <;> cases f <;> cases g <;> rfl
  · intro x y
    cases x <;> cases y
    · exact Or.inl ⟨()⟩
    · exact Or.inl ⟨()⟩
    · exact Or.inr ⟨()⟩
    · exact Or.inl ⟨()⟩

private theorem part4_linord_obstruction :
    (∀ u : TwoPointObj, IsLinOrdCat (linOrdObstructionPshv.obj u)) ∧
    (∀ G : Pshv2Obj TwoPointCat Cat2,
      IsTwoPointSheaf Cat2 cat2BinProd G →
      Iso1 Cat2 (G.obj .left) arrowCat →
      Iso1 Cat2 (G.obj .right) arrowCat →
      ¬ IsLinOrdCat (G.obj .mid)) := by
  constructor
  · intro u
    cases u with
    | left => exact arrowCat_isLinOrd
    | right => exact arrowCat_isLinOrd
    | mid =>
      refine ⟨fun _ _ => rfl, fun _ _ => Or.inl ⟨()⟩⟩
  · intro G hSheaf isoL isoR hLin
    rcases hSheaf with ⟨invG, _, hG_r⟩
    let pairG : CatFunctor (G.obj .mid) (prodSmallCat (G.obj .left) (G.obj .right)) :=
      cat2BinProd.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ())
    let toProd : CatFunctor (G.obj .mid) (prodSmallCat arrowCat arrowCat) :=
      { obj := fun x => (isoL.hom.obj (pairG.obj x).1, isoR.hom.obj (pairG.obj x).2)
        map := fun f => (isoL.hom.map (pairG.map f).1, isoR.hom.map (pairG.map f).2)
        map_id := fun x => Prod.ext
          ((congrArg isoL.hom.map (congrArg Prod.fst (pairG.map_id x))).trans (isoL.hom.map_id _))
          ((congrArg isoR.hom.map (congrArg Prod.snd (pairG.map_id x))).trans (isoR.hom.map_id _))
        map_comp := fun g f => Prod.ext
          ((congrArg isoL.hom.map (congrArg Prod.fst (pairG.map_comp g f))).trans (isoL.hom.map_comp _ _))
          ((congrArg isoR.hom.map (congrArg Prod.snd (pairG.map_comp g f))).trans (isoR.hom.map_comp _ _)) }
    let fromProd : CatFunctor (prodSmallCat arrowCat arrowCat) (G.obj .mid) :=
      { obj := fun p => invG.obj (isoL.inv.obj p.1, isoR.inv.obj p.2)
        map := fun u => invG.map (isoL.inv.map u.1, isoR.inv.map u.2)
        map_id := fun p =>
          (congrArg invG.map (Prod.ext (isoL.inv.map_id p.1) (isoR.inv.map_id p.2))).trans (invG.map_id _)
        map_comp := fun v u =>
          (congrArg invG.map (Prod.ext (isoL.inv.map_comp v.1 u.1) (isoR.inv.map_comp v.2 u.2))).trans
            (invG.map_comp _ _) }
    have hrt : ∀ p : Bool × Bool, toProd.obj (fromProd.obj p) = p := fun p => by
      have hp : pairG.obj (invG.obj (isoL.inv.obj p.1, isoR.inv.obj p.2)) =
          (isoL.inv.obj p.1, isoR.inv.obj p.2) :=
        congrArg (fun (q : CatFunctor (prodSmallCat (G.obj .left) (G.obj .right)) (prodSmallCat (G.obj .left) (G.obj .right))) =>
          q.obj (isoL.inv.obj p.1, isoR.inv.obj p.2)) hG_r
      have h1 : isoL.hom.obj (isoL.inv.obj p.1) = p.1 :=
        congrArg (fun (q : CatFunctor arrowCat arrowCat) => q.obj p.1) isoL.hom_inv
      have h2 : isoR.hom.obj (isoR.inv.obj p.2) = p.2 :=
        congrArg (fun (q : CatFunctor arrowCat arrowCat) => q.obj p.2) isoR.hom_inv
      change (isoL.hom.obj (pairG.obj (invG.obj (isoL.inv.obj p.1, isoR.inv.obj p.2))).1,
              isoR.hom.obj (pairG.obj (invG.obj (isoL.inv.obj p.1, isoR.inv.obj p.2))).2) = p
      rw [hp]
      exact Prod.ext h1 h2
    let x := fromProd.obj (false, true)
    let y := fromProd.obj (true, false)
    cases hLin.2 x y with
    | inl hf0 =>
      cases hf0 with
      | intro f =>
        have hf : arrowCat.Hom (toProd.obj x).2 (toProd.obj y).2 := (toProd.map f).2
        have hx : (toProd.obj x).2 = true := congrArg Prod.snd (hrt (false, true))
        have hy : (toProd.obj y).2 = false := congrArg Prod.snd (hrt (true, false))
        rw [hx, hy] at hf
        exact Empty.elim hf
    | inr hg0 =>
      cases hg0 with
      | intro g =>
        have hg : arrowCat.Hom (toProd.obj y).1 (toProd.obj x).1 := (toProd.map g).1
        have hy : (toProd.obj y).1 = true := congrArg Prod.fst (hrt (true, false))
        have hx : (toProd.obj x).1 = false := congrArg Prod.fst (hrt (false, true))
        rw [hy, hx] at hg
        exact Empty.elim hg

end OMA.P_mo_245484

theorem OMA.solution : type_of% @OMA.S_mo_245484.main :=
  ⟨OMA.P_mo_245484.part1_monad_lifting,
   OMA.P_mo_245484.part2a_creation,
   OMA.P_mo_245484.part2b_monoidal_lifting,
   OMA.P_mo_245484.part3a_twoPoint_sheafification,
   OMA.P_mo_245484.part3b_plus_exactness,
   OMA.P_mo_245484.part4_linord_obstruction⟩
