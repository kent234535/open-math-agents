import OMAStatements.S_mo_194071

namespace OMA.P_mo_194071

open OMA.S_mo_194071

universe u u'

/-! ## Part 1: Categorical Adjunction Helpers & Strong Monoidal Inverse Lemmas -/

private theorem actHom_ext {C : MonCat} {G : MonoidObj C} {X Y : ActObj G}
    {f g : ActHom X Y} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

private theorem zgModHom_ext {G : FinGroup} {M N : ZGModule G}
    {f g : ZGModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk tf ma ms =>
    cases g with
    | mk tg ma' ms' =>
      have hfun : tf = tg := funext h
      subst hfun
      rfl

private def adjCounit {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) (y : D.Obj) : D.Hom (L.obj (R.obj y)) y :=
  adj.toLeft (C.id (R.obj y))

private theorem adj_toRight_counit {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) (y : D.Obj) :
    adj.toRight (adjCounit adj y) = C.id (R.obj y) :=
  adj.right_inv (C.id (R.obj y))

private theorem adj_toLeft_eq {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)) :
    adj.toLeft g = D.comp (adjCounit adj y) (L.map g) := by
  have h : adj.toRight (adj.toLeft g) =
      adj.toRight (D.comp (adjCounit adj y) (L.map g)) := by
    rw [adj.right_inv, adj.nat_left, adj_toRight_counit, C.id_comp]
  calc adj.toLeft g
      = adj.toLeft (adj.toRight (adj.toLeft g)) := by rw [adj.right_inv]
    _ = adj.toLeft (adj.toRight (D.comp (adjCounit adj y) (L.map g))) := by rw [h]
    _ = D.comp (adjCounit adj y) (L.map g) := adj.left_inv _

private theorem adj_counit_nat {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {y₁ y₂ : D.Obj} (v : D.Hom y₁ y₂) :
    D.comp v (adjCounit adj y₁) = D.comp (adjCounit adj y₂) (L.map (R.map v)) := by
  have h : adj.toRight (D.comp v (adjCounit adj y₁)) =
      adj.toRight (D.comp (adjCounit adj y₂) (L.map (R.map v))) := by
    rw [adj.nat_right, adj.nat_left, adj_toRight_counit, adj_toRight_counit,
        C.comp_id, C.id_comp]
  calc D.comp v (adjCounit adj y₁)
      = adj.toLeft (adj.toRight (D.comp v (adjCounit adj y₁))) := (adj.left_inv _).symm
    _ = adj.toLeft (adj.toRight (D.comp (adjCounit adj y₂) (L.map (R.map v)))) := by rw [h]
    _ = D.comp (adjCounit adj y₂) (L.map (R.map v)) := adj.left_inv _

private theorem adj_toLeft_nat_left {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x₁ x₂ : C.Obj} {y : D.Obj}
    (u : C.Hom x₁ x₂) (g : C.Hom x₂ (R.obj y)) :
    adj.toLeft (C.comp g u) = D.comp (adj.toLeft g) (L.map u) := by
  rw [adj_toLeft_eq, adj_toLeft_eq, L.map_comp, D.assoc]

private theorem adj_toLeft_nat_right {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y₁ y₂ : D.Obj}
    (g : C.Hom x (R.obj y₁)) (v : D.Hom y₁ y₂) :
    adj.toLeft (C.comp (R.map v) g) = D.comp v (adj.toLeft g) := by
  rw [adj_toLeft_eq, adj_toLeft_eq, L.map_comp, ← D.assoc, ← adj_counit_nat, D.assoc]

private theorem adj_counit_L_toRight {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (f : D.Hom (L.obj x) y) :
    D.comp (adjCounit adj y) (L.map (adj.toRight f)) = f := by
  rw [← adj_toLeft_eq, adj.left_inv]

private theorem μInv_nat {T S : MonCat} (M : MonoidalAdjunction T S)
    {x₁ y₁ x₂ y₂ : T.cat.Obj} (f : T.cat.Hom x₁ y₁) (g : T.cat.Hom x₂ y₂) :
    S.cat.comp (M.μInv y₁ y₂) (M.L.map (T.tensorHom f g)) =
      S.cat.comp (S.tensorHom (M.L.map f) (M.L.map g)) (M.μInv x₁ x₂) := by
  calc S.cat.comp (M.μInv y₁ y₂) (M.L.map (T.tensorHom f g))
      = S.cat.comp (M.μInv y₁ y₂)
          (S.cat.comp (M.L.map (T.tensorHom f g)) (S.cat.id (M.L.obj (T.tensorObj x₁ x₂)))) := by
        rw [S.cat.comp_id]
    _ = S.cat.comp (M.μInv y₁ y₂)
          (S.cat.comp (M.L.map (T.tensorHom f g))
            (S.cat.comp (M.μHom x₁ x₂) (M.μInv x₁ x₂))) := by
        rw [M.μ_right_inv]
    _ = S.cat.comp (M.μInv y₁ y₂)
          (S.cat.comp (S.cat.comp (M.L.map (T.tensorHom f g)) (M.μHom x₁ x₂)) (M.μInv x₁ x₂)) := by
        rw [S.cat.assoc]
    _ = S.cat.comp (M.μInv y₁ y₂)
          (S.cat.comp (S.cat.comp (M.μHom y₁ y₂) (S.tensorHom (M.L.map f) (M.L.map g)))
            (M.μInv x₁ x₂)) := by
        rw [M.μ_nat]
    _ = S.cat.comp (S.cat.comp (M.μInv y₁ y₂) (M.μHom y₁ y₂))
          (S.cat.comp (S.tensorHom (M.L.map f) (M.L.map g)) (M.μInv x₁ x₂)) := by
        rw [← S.cat.assoc, ← S.cat.assoc, S.cat.assoc]
    _ = S.cat.comp (S.tensorHom (M.L.map f) (M.L.map g)) (M.μInv x₁ x₂) := by
        rw [M.μ_left_inv, S.cat.id_comp]

private theorem μInv_leftUnit {T S : MonCat} (M : MonoidalAdjunction T S) (x : T.cat.Obj) :
    S.cat.comp (S.leftUnitor (M.L.obj x))
      (S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj x))) (M.μInv T.unit x)) =
      M.L.map (T.leftUnitor x) := by
  rw [← M.μ_leftUnit x]
  calc S.cat.comp
          (S.cat.comp (M.L.map (T.leftUnitor x))
            (S.cat.comp (M.μHom T.unit x) (S.tensorHom M.εHom (S.cat.id (M.L.obj x)))))
          (S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj x))) (M.μInv T.unit x))
      = S.cat.comp (M.L.map (T.leftUnitor x))
          (S.cat.comp (M.μHom T.unit x)
            (S.cat.comp
              (S.cat.comp (S.tensorHom M.εHom (S.cat.id (M.L.obj x)))
                (S.tensorHom M.εInv (S.cat.id (M.L.obj x))))
              (M.μInv T.unit x))) := by
        rw [S.cat.assoc, S.cat.assoc, ← S.cat.assoc (S.tensorHom M.εHom _)]
    _ = S.cat.comp (M.L.map (T.leftUnitor x))
          (S.cat.comp (M.μHom T.unit x) (M.μInv T.unit x)) := by
        rw [← S.tensor_comp, M.ε_right_inv, S.cat.id_comp, S.tensor_id, S.cat.id_comp]
    _ = M.L.map (T.leftUnitor x) := by
        rw [M.μ_right_inv, S.cat.comp_id]

private theorem μInv_assoc {T S : MonCat} (M : MonoidalAdjunction T S)
    (x y z : T.cat.Obj) :
    S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
      (S.cat.comp (M.μInv x (T.tensorObj y z)) (M.L.map (T.assocHom x y z))) =
    S.cat.comp (S.assocHom (M.L.obj x) (M.L.obj y) (M.L.obj z))
      (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
        (M.μInv (T.tensorObj x y) z)) := by
  have hR : S.cat.comp
      (S.cat.comp (M.μHom (T.tensorObj x y) z)
        (S.tensorHom (M.μHom x y) (S.cat.id (M.L.obj z))))
      (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
        (M.μInv (T.tensorObj x y) z)) =
      S.cat.id (M.L.obj (T.tensorObj (T.tensorObj x y) z)) := by
    rw [S.cat.assoc, ← S.cat.assoc (S.tensorHom (M.μHom x y) _),
        ← S.tensor_comp, M.μ_right_inv, S.cat.id_comp, S.tensor_id, S.cat.id_comp,
        M.μ_right_inv]
  have hL : S.cat.comp
      (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
        (M.μInv x (T.tensorObj y z)))
      (S.cat.comp (M.μHom x (T.tensorObj y z))
        (S.tensorHom (S.cat.id (M.L.obj x)) (M.μHom y z))) =
      S.cat.id (S.tensorObj (M.L.obj x) (S.tensorObj (M.L.obj y) (M.L.obj z))) := by
    rw [S.cat.assoc, ← S.cat.assoc (M.μInv x _), M.μ_left_inv, S.cat.id_comp,
        ← S.tensor_comp, S.cat.id_comp, M.μ_left_inv, S.tensor_id]
  calc S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
          (S.cat.comp (M.μInv x (T.tensorObj y z)) (M.L.map (T.assocHom x y z)))
      = S.cat.comp
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
            (M.μInv x (T.tensorObj y z)))
          (S.cat.comp (M.L.map (T.assocHom x y z))
            (S.cat.id (M.L.obj (T.tensorObj (T.tensorObj x y) z)))) := by
        rw [S.cat.comp_id, S.cat.assoc]
    _ = S.cat.comp
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
            (M.μInv x (T.tensorObj y z)))
          (S.cat.comp
            (S.cat.comp (M.L.map (T.assocHom x y z))
              (S.cat.comp (M.μHom (T.tensorObj x y) z)
                (S.tensorHom (M.μHom x y) (S.cat.id (M.L.obj z)))))
            (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
              (M.μInv (T.tensorObj x y) z))) := by
        rw [← hR]; simp only [S.cat.assoc]
    _ = S.cat.comp
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
            (M.μInv x (T.tensorObj y z)))
          (S.cat.comp
            (S.cat.comp (M.μHom x (T.tensorObj y z))
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μHom y z))
                (S.assocHom (M.L.obj x) (M.L.obj y) (M.L.obj z))))
            (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
              (M.μInv (T.tensorObj x y) z))) := by
        rw [M.μ_assoc]
    _ = S.cat.comp
          (S.cat.comp
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
              (M.μInv x (T.tensorObj y z)))
            (S.cat.comp (M.μHom x (T.tensorObj y z))
              (S.tensorHom (S.cat.id (M.L.obj x)) (M.μHom y z))))
          (S.cat.comp (S.assocHom (M.L.obj x) (M.L.obj y) (M.L.obj z))
            (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
              (M.μInv (T.tensorObj x y) z))) := by
        rw [← S.cat.assoc (M.μHom x _), ← S.cat.assoc (S.cat.comp (S.tensorHom _ _) _),
            ← S.cat.assoc (S.cat.comp (S.tensorHom _ _) _), S.cat.assoc]
    _ = S.cat.comp (S.assocHom (M.L.obj x) (M.L.obj y) (M.L.obj z))
          (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
            (M.μInv (T.tensorObj x y) z)) := by
        rw [hL, S.cat.id_comp]

private theorem rightUnitorInv_nat (C : MonCat) {x y : C.cat.Obj} (f : C.cat.Hom x y) :
    C.cat.comp (C.rightUnitorInv y) f =
      C.cat.comp (C.tensorHom f (C.cat.id C.unit)) (C.rightUnitorInv x) := by
  calc C.cat.comp (C.rightUnitorInv y) f
      = C.cat.comp (C.rightUnitorInv y) (C.cat.comp f (C.cat.id x)) := by rw [C.cat.comp_id]
    _ = C.cat.comp (C.rightUnitorInv y)
          (C.cat.comp f (C.cat.comp (C.rightUnitor x) (C.rightUnitorInv x))) := by
        rw [C.rightUnitor_right_inv]
    _ = C.cat.comp (C.rightUnitorInv y)
          (C.cat.comp (C.cat.comp f (C.rightUnitor x)) (C.rightUnitorInv x)) := by
        rw [C.cat.assoc]
    _ = C.cat.comp (C.rightUnitorInv y)
          (C.cat.comp (C.cat.comp (C.rightUnitor y) (C.tensorHom f (C.cat.id C.unit)))
            (C.rightUnitorInv x)) := by
        rw [← C.rightUnitor_nat]
    _ = C.cat.comp (C.cat.comp (C.rightUnitorInv y) (C.rightUnitor y))
          (C.cat.comp (C.tensorHom f (C.cat.id C.unit)) (C.rightUnitorInv x)) := by
        rw [← C.cat.assoc, ← C.cat.assoc, C.cat.assoc]
    _ = C.cat.comp (C.tensorHom f (C.cat.id C.unit)) (C.rightUnitorInv x) := by
        rw [C.rightUnitor_left_inv, C.cat.id_comp]

private theorem assoc_rightUnitorInv (C : MonCat) (x y : C.cat.Obj) :
    C.cat.comp (C.assocHom x y C.unit) (C.rightUnitorInv (C.tensorObj x y)) =
      C.tensorHom (C.cat.id x) (C.rightUnitorInv y) := by
  have h1 : C.cat.comp (C.tensorHom (C.cat.id x) (C.rightUnitorInv y))
      (C.tensorHom (C.cat.id x) (C.rightUnitor y)) =
      C.cat.id (C.tensorObj x (C.tensorObj y C.unit)) := by
    rw [← C.tensor_comp, C.cat.id_comp, C.rightUnitor_left_inv, C.tensor_id]
  calc C.cat.comp (C.assocHom x y C.unit) (C.rightUnitorInv (C.tensorObj x y))
      = C.cat.comp (C.cat.id (C.tensorObj x (C.tensorObj y C.unit)))
          (C.cat.comp (C.assocHom x y C.unit) (C.rightUnitorInv (C.tensorObj x y))) := by
        rw [C.cat.id_comp]
    _ = C.cat.comp
          (C.cat.comp (C.tensorHom (C.cat.id x) (C.rightUnitorInv y))
            (C.tensorHom (C.cat.id x) (C.rightUnitor y)))
          (C.cat.comp (C.assocHom x y C.unit) (C.rightUnitorInv (C.tensorObj x y))) := by
        rw [h1]
    _ = C.cat.comp (C.tensorHom (C.cat.id x) (C.rightUnitorInv y))
          (C.cat.comp
            (C.cat.comp (C.tensorHom (C.cat.id x) (C.rightUnitor y)) (C.assocHom x y C.unit))
            (C.rightUnitorInv (C.tensorObj x y))) := by
        rw [C.cat.assoc, ← C.cat.assoc (C.tensorHom (C.cat.id x) (C.rightUnitor y))]
    _ = C.cat.comp (C.tensorHom (C.cat.id x) (C.rightUnitorInv y))
          (C.cat.comp (C.rightUnitor (C.tensorObj x y)) (C.rightUnitorInv (C.tensorObj x y))) := by
        rw [C.rightUnitor_tensor]
    _ = C.tensorHom (C.cat.id x) (C.rightUnitorInv y) := by
        rw [C.rightUnitor_right_inv, C.cat.comp_id]

/-! ## Part 2: Lifted Functors `L_G`, `R_G`, and Adjunction `L_G ⊣ R_G` -/

private def liftLeftObj {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (X : ActObj G) : ActObj (liftMonoid M G) where
  carrier := M.L.obj X.carrier
  act := S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)
  act_assoc := by
    have hspL : S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                            (S.cat.id (M.L.obj X.carrier)) =
                S.cat.comp (S.tensorHom (M.L.map G.mul) (S.cat.id (M.L.obj X.carrier)))
                           (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj X.carrier))) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    have hspR : S.tensorHom (S.cat.id (M.L.obj G.carrier))
                            (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
                S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map X.act))
                           (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier X.carrier)) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    have hL :
        S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
          (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                       (S.cat.id (M.L.obj X.carrier))) =
        S.cat.comp (M.L.map (T.cat.comp X.act (T.tensorHom G.mul (T.cat.id X.carrier))))
          (S.cat.comp (M.μHom (T.tensorObj G.carrier G.carrier) X.carrier)
            (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj X.carrier)))) := by
      rw [S.cat.assoc, hspL, ← S.cat.assoc (M.μHom G.carrier X.carrier),
          ← M.L.map_id X.carrier, ← M.μ_nat G.mul (T.cat.id X.carrier),
          M.L.map_id X.carrier, ← S.cat.assoc (M.L.map X.act),
          ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp, S.cat.assoc]
    have hR :
        S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                                   (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)))
                      (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj X.carrier))) =
        S.cat.comp (M.L.map (T.cat.comp X.act (T.tensorHom (T.cat.id G.carrier) X.act)))
          (S.cat.comp (M.μHom G.carrier (T.tensorObj G.carrier X.carrier))
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier X.carrier))
              (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj X.carrier)))) := by
      rw [S.cat.assoc, ← S.cat.assoc (M.μHom G.carrier X.carrier), hspR,
          ← S.cat.assoc (M.μHom G.carrier X.carrier),
          ← M.L.map_id G.carrier, ← M.μ_nat (T.cat.id G.carrier) X.act,
          M.L.map_id G.carrier, ← S.cat.assoc (M.L.map X.act),
          ← S.cat.assoc (M.L.map X.act), ← S.cat.assoc (M.L.map X.act),
          ← M.L.map_comp, S.cat.assoc, S.cat.assoc]
    change S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
        (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                     (S.cat.id (M.L.obj X.carrier))) =
      S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
        (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                                 (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)))
                    (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj X.carrier)))
    rw [hL, hR, X.act_assoc, M.L.map_comp, M.L.map_comp, S.cat.assoc, S.cat.assoc,
        M.μ_assoc G.carrier G.carrier X.carrier, ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp]
  act_one := by
    have hsp : S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id (M.L.obj X.carrier)) =
               S.cat.comp (S.tensorHom (M.L.map G.one) (S.cat.id (M.L.obj X.carrier)))
                          (S.tensorHom M.εHom (S.cat.id (M.L.obj X.carrier))) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    change S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
        (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id (M.L.obj X.carrier))) =
      S.leftUnitor (M.L.obj X.carrier)
    rw [S.cat.assoc, hsp, ← S.cat.assoc (M.μHom G.carrier X.carrier),
        ← M.L.map_id X.carrier, ← M.μ_nat G.one (T.cat.id X.carrier),
        M.L.map_id X.carrier, ← S.cat.assoc (M.L.map X.act),
        ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp, X.act_one, S.cat.assoc]
    exact M.μ_leftUnit X.carrier

private def liftLeftFunctor {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    CatFunctor (actCat G) (actCat (liftMonoid M G)) where
  obj := liftLeftObj M G
  map := fun {X Y} f =>
    { toHom := M.L.map f.toHom
      equivar := by
        change S.cat.comp (M.L.map f.toHom) (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
          S.cat.comp (S.cat.comp (M.L.map Y.act) (M.μHom G.carrier Y.carrier))
            (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map f.toHom))
        rw [← S.cat.assoc, ← M.L.map_comp, f.equivar, M.L.map_comp, S.cat.assoc,
            M.μ_nat (T.cat.id G.carrier) f.toHom, M.L.map_id G.carrier, S.cat.assoc] }
  map_id := fun X => actHom_ext (M.L.map_id X.carrier)
  map_comp := fun g f => actHom_ext (M.L.map_comp g.toHom f.toHom)

private def liftRightActRaw {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (Y : ActObj (liftMonoid M G)) :
    S.cat.Hom (M.L.obj (T.tensorObj G.carrier (M.R.obj Y.carrier))) Y.carrier :=
  S.cat.comp Y.act
    (S.cat.comp
      (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
      (M.μInv G.carrier (M.R.obj Y.carrier)))

private def liftRightObj {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (Y : ActObj (liftMonoid M G)) : ActObj G where
  carrier := M.R.obj Y.carrier
  act := M.adj.toRight (liftRightActRaw M G Y)
  act_assoc := by
    rw [← M.adj.nat_left, ← M.adj.nat_left]
    apply congrArg M.adj.toRight
    rw [M.L.map_comp, ← S.cat.assoc]
    unfold liftRightActRaw
    let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act
    change S.cat.comp
        (S.cat.comp yAct
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
            (M.μInv G.carrier (M.R.obj Y.carrier))))
        (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier)))) =
      S.cat.comp
        (S.cat.comp
          (S.cat.comp yAct
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
              (M.μInv G.carrier (M.R.obj Y.carrier))))
          (M.L.map (T.tensorHom (T.cat.id G.carrier)
            (M.adj.toRight
              (S.cat.comp yAct
                (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                  (M.μInv G.carrier (M.R.obj Y.carrier))))))))
        (M.L.map (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier)))
    have hL :
        S.cat.comp
          (S.cat.comp yAct
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
              (M.μInv G.carrier (M.R.obj Y.carrier))))
          (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier)))) =
        S.cat.comp yAct
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
            (S.cat.comp
              (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)
              (S.cat.comp
                (S.tensorHom (M.μInv G.carrier G.carrier) (adjCounit M.adj Y.carrier))
                (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))))) := by
      have hmid :
          S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
            (S.tensorHom (M.L.map G.mul) (M.L.map (T.cat.id (M.R.obj Y.carrier)))) =
          S.cat.comp
            (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
              (S.cat.id Y.carrier))
            (S.tensorHom (M.μInv G.carrier G.carrier) (adjCounit M.adj Y.carrier)) := by
        rw [← S.tensor_comp, ← S.tensor_comp, S.cat.id_comp, M.L.map_id, S.cat.comp_id,
            S.cat.assoc, M.μ_right_inv, S.cat.comp_id, S.cat.id_comp]
      calc S.cat.comp
              (S.cat.comp yAct
                (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                  (M.μInv G.carrier (M.R.obj Y.carrier))))
              (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier))))
          = S.cat.comp yAct
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                (S.cat.comp (M.μInv G.carrier (M.R.obj Y.carrier))
                  (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier)))))) := by
            rw [S.cat.assoc, S.cat.assoc]
        _ = S.cat.comp yAct
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                (S.cat.comp (S.tensorHom (M.L.map G.mul) (M.L.map (T.cat.id (M.R.obj Y.carrier))))
                  (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier)))) := by
            rw [μInv_nat]
        _ = S.cat.comp yAct
              (S.cat.comp
                (S.cat.comp
                  (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                    (S.cat.id Y.carrier))
                  (S.tensorHom (M.μInv G.carrier G.carrier) (adjCounit M.adj Y.carrier)))
                (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))) := by
            rw [← S.cat.assoc (S.tensorHom (S.cat.id _) _), hmid]
        _ = S.cat.comp
              (S.cat.comp yAct
                (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                  (S.cat.id Y.carrier)))
              (S.cat.comp
                (S.tensorHom (M.μInv G.carrier G.carrier) (adjCounit M.adj Y.carrier))
                (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))) := by
            rw [S.cat.assoc, ← S.cat.assoc yAct]
        _ = S.cat.comp yAct
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
                (S.cat.comp
                  (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)
                  (S.cat.comp
                    (S.tensorHom (M.μInv G.carrier G.carrier) (adjCounit M.adj Y.carrier))
                    (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))))) := by
            have hya : S.cat.comp yAct
                (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                  (S.cat.id Y.carrier)) =
                S.cat.comp yAct
                  (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
                    (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)) :=
              Y.act_assoc
            rw [hya, S.cat.assoc, S.cat.assoc]
    have hR :
        S.cat.comp
          (S.cat.comp
            (S.cat.comp yAct
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                (M.μInv G.carrier (M.R.obj Y.carrier))))
            (M.L.map (T.tensorHom (T.cat.id G.carrier)
              (M.adj.toRight
                (S.cat.comp yAct
                  (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                    (M.μInv G.carrier (M.R.obj Y.carrier))))))))
          (M.L.map (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier))) =
        S.cat.comp yAct
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
            (S.cat.comp
              (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier)))
              (S.cat.comp
                (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                  (M.μInv G.carrier (M.R.obj Y.carrier)))
                (S.cat.comp
                  (M.μInv G.carrier (T.tensorObj G.carrier (M.R.obj Y.carrier)))
                  (M.L.map (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier))))))) := by
      have hcou :
          S.cat.comp (adjCounit M.adj Y.carrier)
            (M.L.map (M.adj.toRight
              (S.cat.comp yAct
                (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                  (M.μInv G.carrier (M.R.obj Y.carrier)))))) =
          S.cat.comp yAct
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
              (M.μInv G.carrier (M.R.obj Y.carrier))) :=
        adj_counit_L_toRight M.adj _
      have hsp :
          S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
            (S.tensorHom (M.L.map (T.cat.id G.carrier))
              (M.L.map (M.adj.toRight
                (S.cat.comp yAct
                  (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                    (M.μInv G.carrier (M.R.obj Y.carrier))))))) =
          S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
            (S.cat.comp
              (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier)))
              (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                (M.μInv G.carrier (M.R.obj Y.carrier)))) := by
        rw [← S.tensor_comp, M.L.map_id, S.cat.id_comp, hcou,
            ← S.tensor_comp, ← S.tensor_comp, S.cat.id_comp, S.cat.id_comp]
      rw [S.cat.assoc, S.cat.assoc, S.cat.assoc,
          ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)), μInv_nat,
          S.cat.assoc, ← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier)),
          hsp, S.cat.assoc, S.cat.assoc]
    rw [hL, hR, μInv_assoc]
    have hass :
        S.cat.comp
          (S.tensorHom (S.cat.id (M.L.obj G.carrier))
            (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier)))
          (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj (M.R.obj Y.carrier))) =
        S.cat.comp
          (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)
          (S.tensorHom (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (S.cat.id (M.L.obj G.carrier)))
            (adjCounit M.adj Y.carrier)) :=
      (S.assoc_nat (S.cat.id (M.L.obj G.carrier)) (S.cat.id (M.L.obj G.carrier))
        (adjCounit M.adj Y.carrier)).symm
    apply congrArg (S.cat.comp yAct)
    apply congrArg (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct))
    have hcore :
        S.cat.comp (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)
          (S.cat.comp (S.tensorHom (M.μInv G.carrier G.carrier) (adjCounit M.adj Y.carrier))
            (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))) =
        S.cat.comp
          (S.tensorHom (S.cat.id (M.L.obj G.carrier))
            (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier)))
          (S.cat.comp (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj (M.R.obj Y.carrier)))
            (S.cat.comp (S.tensorHom (M.μInv G.carrier G.carrier) (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
              (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier)))) := by
      rw [← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (S.tensorHom _ _)),
          hass, S.cat.assoc,
          ← S.cat.assoc (S.tensorHom (S.tensorHom _ _) _),
          S.tensor_id, ← S.tensor_comp, S.cat.id_comp, S.cat.comp_id]
    exact hcore
  act_one := by
    rw [← M.adj.nat_left]
    have hrhs : T.leftUnitor (M.R.obj Y.carrier) =
        M.adj.toRight (S.cat.comp (adjCounit M.adj Y.carrier)
          (M.L.map (T.leftUnitor (M.R.obj Y.carrier)))) := by
      rw [M.adj.nat_left, adj_toRight_counit, T.cat.id_comp]
    rw [hrhs]
    apply congrArg M.adj.toRight
    unfold liftRightActRaw
    let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act
    change S.cat.comp
        (S.cat.comp yAct
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
            (M.μInv G.carrier (M.R.obj Y.carrier))))
        (M.L.map (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier)))) =
      S.cat.comp (adjCounit M.adj Y.carrier) (M.L.map (T.leftUnitor (M.R.obj Y.carrier)))
    have hmid :
        S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
          (S.tensorHom (M.L.map G.one) (M.L.map (T.cat.id (M.R.obj Y.carrier)))) =
        S.cat.comp
          (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id Y.carrier))
          (S.cat.comp
            (S.tensorHom (S.cat.id S.unit) (adjCounit M.adj Y.carrier))
            (S.tensorHom M.εInv (S.cat.id (M.L.obj (M.R.obj Y.carrier))))) := by
      rw [← S.tensor_comp, ← S.tensor_comp, ← S.tensor_comp, M.L.map_id,
          S.cat.id_comp, S.cat.comp_id, S.cat.id_comp,
          S.cat.assoc, M.ε_right_inv, S.cat.comp_id, S.cat.id_comp]
    calc S.cat.comp
            (S.cat.comp yAct
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                (M.μInv G.carrier (M.R.obj Y.carrier))))
            (M.L.map (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier))))
        = S.cat.comp yAct
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
              (S.cat.comp (M.μInv G.carrier (M.R.obj Y.carrier))
                (M.L.map (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier)))))) := by
          rw [S.cat.assoc, S.cat.assoc]
      _ = S.cat.comp yAct
            (S.cat.comp
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y.carrier))
                (S.tensorHom (M.L.map G.one) (M.L.map (T.cat.id (M.R.obj Y.carrier)))))
              (M.μInv T.unit (M.R.obj Y.carrier))) := by
          rw [μInv_nat, ← S.cat.assoc (S.tensorHom _ _)]
      _ = S.cat.comp
            (S.cat.comp yAct (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id Y.carrier)))
            (S.cat.comp (S.tensorHom (S.cat.id S.unit) (adjCounit M.adj Y.carrier))
              (S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
                (M.μInv T.unit (M.R.obj Y.carrier)))) := by
          rw [hmid, S.cat.assoc, S.cat.assoc, ← S.cat.assoc yAct]
      _ = S.cat.comp (S.leftUnitor Y.carrier)
            (S.cat.comp (S.tensorHom (S.cat.id S.unit) (adjCounit M.adj Y.carrier))
              (S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
                (M.μInv T.unit (M.R.obj Y.carrier)))) := by
          have hy1 : S.cat.comp yAct
              (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id Y.carrier)) =
              S.leftUnitor Y.carrier := Y.act_one
          rw [hy1]
      _ = S.cat.comp (adjCounit M.adj Y.carrier)
            (S.cat.comp (S.leftUnitor (M.L.obj (M.R.obj Y.carrier)))
              (S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
                (M.μInv T.unit (M.R.obj Y.carrier)))) := by
          rw [← S.cat.assoc, S.leftUnitor_nat, S.cat.assoc]
      _ = S.cat.comp (adjCounit M.adj Y.carrier) (M.L.map (T.leftUnitor (M.R.obj Y.carrier))) := by
          rw [μInv_leftUnit]

private def liftRightFunctor {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    CatFunctor (actCat (liftMonoid M G)) (actCat G) where
  obj := liftRightObj M G
  map := fun {Y₁ Y₂} v =>
    { toHom := M.R.map v.toHom
      equivar := by
        let Y₁' : ActObj (liftMonoid M G) := Y₁
        let Y₂' : ActObj (liftMonoid M G) := Y₂
        let v' : ActHom Y₁' Y₂' := v
        let y1Act : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y₁'.carrier) Y₁'.carrier := Y₁'.act
        let y2Act : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y₂'.carrier) Y₂'.carrier := Y₂'.act
        have hveq : S.cat.comp v'.toHom y1Act =
            S.cat.comp y2Act (S.tensorHom (S.cat.id (M.L.obj G.carrier)) v'.toHom) := v'.equivar
        change T.cat.comp (M.R.map v'.toHom) (M.adj.toRight (liftRightActRaw M G Y₁')) =
          T.cat.comp (M.adj.toRight (liftRightActRaw M G Y₂'))
            (T.tensorHom (T.cat.id G.carrier) (M.R.map v'.toHom))
        rw [← M.adj.nat_right, ← M.adj.nat_left]
        apply congrArg M.adj.toRight
        unfold liftRightActRaw
        change S.cat.comp v'.toHom
            (S.cat.comp y1Act
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y₁'.carrier))
                (M.μInv G.carrier (M.R.obj Y₁'.carrier)))) =
          S.cat.comp
            (S.cat.comp y2Act
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y₂'.carrier))
                (M.μInv G.carrier (M.R.obj Y₂'.carrier))))
            (M.L.map (T.tensorHom (T.cat.id G.carrier) (M.R.map v'.toHom)))
        rw [← S.cat.assoc, hveq, S.cat.assoc, S.cat.assoc,
            ← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) v'.toHom),
            ← S.tensor_comp, S.cat.id_comp, adj_counit_nat,
            S.cat.assoc (S.tensorHom _ _), μInv_nat, M.L.map_id,
            ← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y₂'.carrier)),
            ← S.tensor_comp, S.cat.id_comp] }
  map_id := fun Y => actHom_ext (M.R.map_id Y.carrier)
  map_comp := fun w v => actHom_ext (M.R.map_comp w.toHom v.toHom)

private def liftAdjunction {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    Adjunction (liftLeftFunctor M G) (liftRightFunctor M G) where
  toRight := fun {X Y} f =>
    { toHom := M.adj.toRight f.toHom
      equivar := by
        let X' : ActObj G := X
        let Y' : ActObj (liftMonoid M G) := Y
        let f' : ActHom (liftLeftObj M G X') Y' := f
        let fHom : S.cat.Hom (M.L.obj X'.carrier) Y'.carrier := f'.toHom
        let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y'.carrier) Y'.carrier := Y'.act
        change T.cat.comp (M.adj.toRight fHom) X'.act =
          T.cat.comp (M.adj.toRight (liftRightActRaw M G Y'))
            (T.tensorHom (T.cat.id G.carrier) (M.adj.toRight fHom))
        rw [← M.adj.nat_left, ← M.adj.nat_left]
        apply congrArg M.adj.toRight
        unfold liftRightActRaw
        change S.cat.comp fHom (M.L.map X'.act) =
          S.cat.comp
            (S.cat.comp yAct
              (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y'.carrier))
                (M.μInv G.carrier (M.R.obj Y'.carrier))))
            (M.L.map (T.tensorHom (T.cat.id G.carrier) (M.adj.toRight fHom)))
        rw [S.cat.assoc, S.cat.assoc, μInv_nat, M.L.map_id,
            ← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y'.carrier)),
            ← S.tensor_comp, S.cat.id_comp, adj_counit_L_toRight,
            ← S.cat.assoc yAct]
        have hfeq : S.cat.comp fHom (S.cat.comp (M.L.map X'.act) (M.μHom G.carrier X'.carrier)) =
            S.cat.comp yAct (S.tensorHom (S.cat.id (M.L.obj G.carrier)) fHom) := f'.equivar
        rw [← hfeq, S.cat.assoc, S.cat.assoc, M.μ_right_inv, S.cat.comp_id] }
  toLeft := fun {X Y} g =>
    { toHom := M.adj.toLeft g.toHom
      equivar := by
        let X' : ActObj G := X
        let Y' : ActObj (liftMonoid M G) := Y
        let g' : ActHom X' (liftRightObj M G Y') := g
        let gHom : T.cat.Hom X'.carrier (M.R.obj Y'.carrier) := g'.toHom
        let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y'.carrier) Y'.carrier := Y'.act
        change S.cat.comp (M.adj.toLeft gHom)
            (S.cat.comp (M.L.map X'.act) (M.μHom G.carrier X'.carrier)) =
          S.cat.comp yAct (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.adj.toLeft gHom))
        rw [← S.cat.assoc, ← adj_toLeft_nat_left]
        have hgeq : T.cat.comp gHom X'.act =
            T.cat.comp (M.adj.toRight (liftRightActRaw M G Y'))
              (T.tensorHom (T.cat.id G.carrier) gHom) := g'.equivar
        rw [hgeq, adj_toLeft_nat_left, M.adj.left_inv]
        unfold liftRightActRaw
        change S.cat.comp
            (S.cat.comp
              (S.cat.comp yAct
                (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M.adj Y'.carrier))
                  (M.μInv G.carrier (M.R.obj Y'.carrier))))
              (M.L.map (T.tensorHom (T.cat.id G.carrier) gHom)))
            (M.μHom G.carrier X'.carrier) =
          S.cat.comp yAct (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.adj.toLeft gHom))
        rw [S.cat.assoc, S.cat.assoc, S.cat.assoc,
            ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y'.carrier)), μInv_nat, M.L.map_id,
            S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map gHom)),
            M.μ_left_inv, S.cat.comp_id, ← S.tensor_comp, S.cat.id_comp, ← adj_toLeft_eq] }
  left_inv := fun f => actHom_ext (M.adj.left_inv f.toHom)
  right_inv := fun g => actHom_ext (M.adj.right_inv g.toHom)
  nat_left := fun u f => actHom_ext (M.adj.nat_left u.toHom f.toHom)
  nat_right := fun f v => actHom_ext (M.adj.nat_right f.toHom v.toHom)

/-! ## Part 3: Quillen Adjunctions, Cofibrancy Preservation & Free `G`-Object Cofibrancy -/

private theorem leftQuillen_preserves_cofibrant {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) (MC : ModelClass C) (MD : ModelClass D)
    (hQ : IsQuillenAdjunction adj MC MD)
    (X : C.Obj) (hX : IsCofibrant MC X) :
    IsCofibrant MD (L.obj X) := by
  intro a b p hp f
  have hRp : TrivialFib MC (R.map p) := hQ.2 p hp
  rcases hX (R.map p) hRp (adj.toRight f) with ⟨u, hu⟩
  refine ⟨adj.toLeft u, ?_⟩
  rw [← adj_toLeft_nat_right, hu, adj.left_inv]

private theorem freeMonoidAct_cofibrant {T : MonCat} (G : MonoidObj T)
    (MT : ModelClass T.cat) (hUnit : IsCofibrant MT T.unit) :
    IsCofibrant (projModelClass MT G) (freeMonoidAct G) := by
  intro A B p hp f
  rcases hUnit p.toHom hp (T.cat.comp f.toHom G.one) with ⟨u, hu⟩
  let gHom : T.cat.Hom G.carrier A.carrier :=
    T.cat.comp A.act (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u) (T.rightUnitorInv G.carrier))
  have hgeq : T.cat.comp gHom G.mul =
      T.cat.comp A.act (T.tensorHom (T.cat.id G.carrier) gHom) := by
    dsimp only [gHom]
    calc T.cat.comp
            (T.cat.comp A.act
              (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u) (T.rightUnitorInv G.carrier)))
            G.mul
        = T.cat.comp A.act
            (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u)
              (T.cat.comp (T.rightUnitorInv G.carrier) G.mul)) := by
          rw [T.cat.assoc, T.cat.assoc]
      _ = T.cat.comp A.act
            (T.cat.comp
              (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u)
                (T.tensorHom G.mul (T.cat.id T.unit)))
              (T.rightUnitorInv (T.tensorObj G.carrier G.carrier))) := by
          rw [rightUnitorInv_nat, ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) u)]
      _ = T.cat.comp A.act
            (T.cat.comp
              (T.cat.comp (T.tensorHom G.mul (T.cat.id A.carrier))
                (T.tensorHom (T.tensorHom (T.cat.id G.carrier) (T.cat.id G.carrier)) u))
              (T.rightUnitorInv (T.tensorObj G.carrier G.carrier))) := by
          rw [← T.tensor_comp, ← T.tensor_comp, T.cat.id_comp, T.cat.comp_id,
              T.tensor_id, T.cat.comp_id, T.cat.id_comp]
      _ = T.cat.comp
            (T.cat.comp A.act (T.tensorHom G.mul (T.cat.id A.carrier)))
            (T.cat.comp
              (T.tensorHom (T.tensorHom (T.cat.id G.carrier) (T.cat.id G.carrier)) u)
              (T.rightUnitorInv (T.tensorObj G.carrier G.carrier))) := by
          rw [T.cat.assoc, ← T.cat.assoc A.act]
      _ = T.cat.comp A.act
            (T.cat.comp (T.tensorHom (T.cat.id G.carrier) A.act)
              (T.cat.comp
                (T.cat.comp (T.assocHom G.carrier G.carrier A.carrier)
                  (T.tensorHom (T.tensorHom (T.cat.id G.carrier) (T.cat.id G.carrier)) u))
                (T.rightUnitorInv (T.tensorObj G.carrier G.carrier)))) := by
          rw [A.act_assoc, T.cat.assoc, T.cat.assoc,
              ← T.cat.assoc (T.assocHom G.carrier G.carrier A.carrier)]
      _ = T.cat.comp A.act
            (T.cat.comp (T.tensorHom (T.cat.id G.carrier) A.act)
              (T.cat.comp
                (T.tensorHom (T.cat.id G.carrier) (T.tensorHom (T.cat.id G.carrier) u))
                (T.cat.comp (T.assocHom G.carrier G.carrier T.unit)
                  (T.rightUnitorInv (T.tensorObj G.carrier G.carrier))))) := by
          rw [T.assoc_nat (T.cat.id G.carrier) (T.cat.id G.carrier) u, T.cat.assoc]
      _ = T.cat.comp A.act
            (T.cat.comp (T.tensorHom (T.cat.id G.carrier) A.act)
              (T.cat.comp
                (T.tensorHom (T.cat.id G.carrier) (T.tensorHom (T.cat.id G.carrier) u))
                (T.tensorHom (T.cat.id G.carrier) (T.rightUnitorInv G.carrier)))) := by
          rw [assoc_rightUnitorInv]
      _ = T.cat.comp A.act
            (T.tensorHom (T.cat.id G.carrier)
              (T.cat.comp A.act
                (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u) (T.rightUnitorInv G.carrier)))) := by
          rw [← T.tensor_comp, ← T.tensor_comp, T.cat.id_comp, T.cat.id_comp]
  let g : ActHom (freeMonoidAct G) A := { toHom := gHom, equivar := hgeq }
  refine ⟨g, actHom_ext ?_⟩
  let fHom : T.cat.Hom G.carrier B.carrier := f.toHom
  change T.cat.comp p.toHom gHom = fHom
  dsimp only [gHom]
  have hu' : T.cat.comp p.toHom u = T.cat.comp fHom G.one := hu
  calc T.cat.comp p.toHom
          (T.cat.comp A.act
            (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u) (T.rightUnitorInv G.carrier)))
      = T.cat.comp (T.cat.comp p.toHom A.act)
          (T.cat.comp (T.tensorHom (T.cat.id G.carrier) u) (T.rightUnitorInv G.carrier)) := by
        rw [← T.cat.assoc]
    _ = T.cat.comp B.act
          (T.cat.comp
            (T.cat.comp (T.tensorHom (T.cat.id G.carrier) p.toHom)
              (T.tensorHom (T.cat.id G.carrier) u))
            (T.rightUnitorInv G.carrier)) := by
        rw [p.equivar, T.cat.assoc, ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) p.toHom)]
    _ = T.cat.comp B.act
          (T.cat.comp (T.tensorHom (T.cat.id G.carrier) (T.cat.comp fHom G.one))
            (T.rightUnitorInv G.carrier)) := by
        rw [← T.tensor_comp, T.cat.id_comp, hu']
    _ = T.cat.comp
          (T.cat.comp B.act (T.tensorHom (T.cat.id G.carrier) fHom))
          (T.cat.comp (T.tensorHom (T.cat.id G.carrier) G.one) (T.rightUnitorInv G.carrier)) := by
        have hsplit : T.tensorHom (T.cat.id G.carrier) (T.cat.comp fHom G.one) =
            T.cat.comp (T.tensorHom (T.cat.id G.carrier) fHom)
              (T.tensorHom (T.cat.id G.carrier) G.one) := by
          rw [← T.tensor_comp, T.cat.id_comp]
        rw [hsplit, T.cat.assoc, ← T.cat.assoc B.act]
    _ = T.cat.comp fHom
          (T.cat.comp (T.cat.comp G.mul (T.tensorHom (T.cat.id G.carrier) G.one))
            (T.rightUnitorInv G.carrier)) := by
        have hfeq : T.cat.comp fHom G.mul =
            T.cat.comp B.act (T.tensorHom (T.cat.id G.carrier) fHom) := f.equivar
        rw [← hfeq, T.cat.assoc, ← T.cat.assoc G.mul]
    _ = fHom := by
        rw [G.mul_one, T.rightUnitor_right_inv, T.cat.comp_id]

private theorem part1_lifted_quillen {T S : MonCat} (M : MonoidalAdjunction T S)
    (G : MonoidObj T) (MT : ModelClass T.cat) (MS : ModelClass S.cat)
    (hQ : IsQuillenAdjunction M.adj MT MS) :
    ∃ (LG : CatFunctor (actCat G) (actCat (liftMonoid M G)))
      (RG : CatFunctor (actCat (liftMonoid M G)) (actCat G))
      (adjG : Adjunction LG RG),
      CatFunctor.comp (forgetAct G) RG = CatFunctor.comp M.R (forgetAct (liftMonoid M G)) ∧
      IsQuillenAdjunction adjG (projModelClass MT G) (projModelClass MS (liftMonoid M G)) ∧
      (∀ X : (actCat G).Obj,
        IsCofibrant (projModelClass MT G) X →
        IsCofibrant (projModelClass MS (liftMonoid M G)) (LG.obj X)) ∧
      (IsCofibrant MT T.unit →
        IsCofibrant (projModelClass MT G) (freeMonoidAct G) ∧
        IsCofibrant (projModelClass MS (liftMonoid M G)) (LG.obj (freeMonoidAct G))) := by
  refine ⟨liftLeftFunctor M G, liftRightFunctor M G, liftAdjunction M G, rfl, ?_, ?_, ?_⟩
  · constructor
    · intro x y p hp
      exact hQ.1 p.toHom hp
    · intro x y p hp
      exact hQ.2 p.toHom hp
  · intro X hX
    exact leftQuillen_preserves_cofibrant (liftAdjunction M G)
      (projModelClass MT G) (projModelClass MS (liftMonoid M G))
      ⟨fun p hp => hQ.1 p.toHom hp, fun p hp => hQ.2 p.toHom hp⟩ X hX
  · intro hUnit
    have hFree : IsCofibrant (projModelClass MT G) (freeMonoidAct G) :=
      freeMonoidAct_cofibrant G MT hUnit
    refine ⟨hFree, leftQuillen_preserves_cofibrant (liftAdjunction M G)
      (projModelClass MT G) (projModelClass MS (liftMonoid M G))
      ⟨fun p hp => hQ.1 p.toHom hp, fun p hp => hQ.2 p.toHom hp⟩ (freeMonoidAct G) hFree⟩

/-! ## Part 4: Finite Sums on `Fin n`, Group Ring `ℤ[G]`, and Augmentation Obstruction -/

private def sumFin : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
      sumFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have hfun : f = g := funext h
  rw [hfun]

private theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

private theorem sumFin_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero =>
    unfold sumFin
    omega
  | succ n ih =>
    unfold sumFin
    rw [ih]
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem sumFin_single {n : Nat} (k : Fin n) (b : Int) :
    sumFin (fun i : Fin n => if i = k then b else 0) = b := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold sumFin
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        have hrest :
            sumFin (fun i : Fin n =>
              if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
                  ⟨0, Nat.zero_lt_succ n⟩ then b else 0) = 0 := by
          have h0 :
              (fun i : Fin n =>
                if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
                    ⟨0, Nat.zero_lt_succ n⟩ then b else 0) =
              (fun _ : Fin n => (0 : Int)) := by
            funext i
            have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠
                ⟨0, Nat.zero_lt_succ n⟩ := by
              intro heq
              have hv : i.val + 1 = 0 := congrArg Fin.val heq
              omega
            simp only [hne, ↓reduceIte]
          rw [h0, sumFin_const]
          omega
        simp only [↓reduceIte, hrest, Int.add_zero]
      | succ m =>
        have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨m + 1, hk⟩ := by
          intro heq
          have hv : 0 = m + 1 := congrArg Fin.val heq
          omega
        simp only [hne0, ↓reduceIte, Int.zero_add]
        have hm : m < n := Nat.lt_of_succ_lt_succ hk
        have hsub :
            (fun i : Fin n =>
              if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
                  ⟨m + 1, hk⟩ then b else 0) =
            (fun i : Fin n => if i = ⟨m, hm⟩ then b else 0) := by
          funext i
          by_cases hi : i = ⟨m, hm⟩
          · subst hi
            simp only [↓reduceIte]
          · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠ ⟨m + 1, hk⟩ := by
              intro heq
              apply hi
              apply Fin.ext
              have hv : i.val + 1 = m + 1 := congrArg Fin.val heq
              dsimp only
              omega
            simp only [hi, hne, ↓reduceIte]
        rw [hsub]
        exact ih ⟨m, hm⟩

private theorem sumFin_update {n : Nat} (f : Fin n → Int) (k : Fin n) (v : Int) :
    sumFin (fun i => if i = k then v else f i) + f k = sumFin f + v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold sumFin
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        have hrest :
            sumFin (fun i : Fin n =>
              if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
                  ⟨0, Nat.zero_lt_succ n⟩ then v
              else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            sumFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
          apply sumFin_congr
          intro i
          have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠
              ⟨0, Nat.zero_lt_succ n⟩ := by
            intro heq
            have hv : i.val + 1 = 0 := congrArg Fin.val heq
            omega
          simp only [hne, ↓reduceIte]
        simp only [↓reduceIte, hrest]
        omega
      | succ m =>
        have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨m + 1, hk⟩ := by
          intro heq
          have hv : 0 = m + 1 := congrArg Fin.val heq
          omega
        simp only [hne0, ↓reduceIte]
        have hm : m < n := Nat.lt_of_succ_lt_succ hk
        have hsub :
            sumFin (fun i : Fin n =>
              if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
                  ⟨m + 1, hk⟩ then v
              else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            sumFin (fun i : Fin n =>
              if i = ⟨m, hm⟩ then v else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
          apply sumFin_congr
          intro i
          by_cases hi : i = ⟨m, hm⟩
          · subst hi
            simp only [↓reduceIte]
          · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠ ⟨m + 1, hk⟩ := by
              intro heq
              apply hi
              apply Fin.ext
              have hv : i.val + 1 = m + 1 := congrArg Fin.val heq
              dsimp only
              omega
            simp only [hi, hne, ↓reduceIte]
        rw [hsub]
        have hrec := ih (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨m, hm⟩
        dsimp only at hrec
        omega

private def finSwap {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem finSwap_invol {n : Nat} (a b x : Fin n) :
    finSwap a b (finSwap a b x) = x := by
  unfold finSwap
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b
    · subst hab; simp only [↓reduceIte]
    · have hba : b ≠ x := fun h => hab h.symm
      simp only [↓reduceIte, hba]
  · by_cases hxb : x = b
    · subst hxb
      simp only [hxa, ↓reduceIte]
    · simp only [hxa, hxb, ↓reduceIte]

private theorem sumFin_swap {n : Nat} (f : Fin n → Int) (a b : Fin n) :
    sumFin (fun i => f (finSwap a b i)) = sumFin f := by
  by_cases hab : a = b
  · subst hab
    apply sumFin_congr
    intro i
    unfold finSwap
    by_cases hia : i = a
    · subst hia; simp only [↓reduceIte]
    · simp only [hia, ↓reduceIte]
  · let f1 : Fin n → Int := fun i => if i = a then f b else f i
    have h1 : sumFin f1 + f a = sumFin f + f b := sumFin_update f a (f b)
    have h2 : sumFin (fun i => if i = b then f a else f1 i) + f1 b = sumFin f1 + f a :=
      sumFin_update f1 b (f a)
    have hf1b : f1 b = f b := by
      dsimp only [f1]
      have hba : b ≠ a := fun h => hab h.symm
      simp only [hba, ↓reduceIte]
    have hswapEq : (fun i => f (finSwap a b i)) = (fun i => if i = b then f a else f1 i) := by
      funext i
      unfold finSwap
      dsimp only [f1]
      by_cases hia : i = a
      · subst hia
        simp only [hab, ↓reduceIte]
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte]
        · simp only [hia, hib, ↓reduceIte]
    rw [hswapEq]
    omega

private theorem sumFin_bij : ∀ {n : Nat} (f : Fin n → Int)
    (σ τ : Fin n → Fin n),
    (∀ i, σ (τ i) = i) → (∀ i, τ (σ i) = i) →
    sumFin (fun i => f (σ i)) = sumFin f
  | 0, _, _, _, _, _ => rfl
  | n + 1, f, σ, τ, hστ, hτσ => by
    let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let j : Fin (n + 1) := σ z0
    let f' : Fin (n + 1) → Int := fun y => f (finSwap z0 j y)
    let σ₁ : Fin (n + 1) → Fin (n + 1) := fun i => finSwap z0 j (σ i)
    let τ₁ : Fin (n + 1) → Fin (n + 1) := fun i => τ (finSwap z0 j i)
    have hσ₁0 : σ₁ z0 = z0 := by
      dsimp only [σ₁, j, finSwap]
      by_cases hz : σ z0 = z0
      · simp only [hz, ↓reduceIte]
      · simp only [hz, ↓reduceIte]
    have hτ₁0 : τ₁ z0 = z0 := by
      dsimp only [τ₁, j, finSwap]
      simp only [↓reduceIte, hτσ]
    have hσ₁τ₁ : ∀ i, σ₁ (τ₁ i) = i := fun i => by
      dsimp only [σ₁, τ₁]
      rw [hστ, finSwap_invol]
    have hτ₁σ₁ : ∀ i, τ₁ (σ₁ i) = i := fun i => by
      dsimp only [σ₁, τ₁]
      rw [finSwap_invol, hτσ]
    have hσ₁_pos : ∀ i : Fin n, 0 < (σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val := by
      intro i
      have hne : σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ z0 := by
        intro heq
        have h1 : τ₁ (σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = τ₁ z0 := congrArg τ₁ heq
        rw [hτ₁σ₁, hτ₁0] at h1
        have hv : i.val + 1 = 0 := congrArg Fin.val h1
        omega
      have hv : (σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ 0 := fun h =>
        hne (Fin.ext h)
      omega
    have hτ₁_pos : ∀ i : Fin n, 0 < (τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val := by
      intro i
      have hne : τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ z0 := by
        intro heq
        have h1 : σ₁ (τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = σ₁ z0 := congrArg σ₁ heq
        rw [hσ₁τ₁, hσ₁0] at h1
        have hv : i.val + 1 = 0 := congrArg Fin.val h1
        omega
      have hv : (τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ 0 := fun h =>
        hne (Fin.ext h)
      omega
    let σ' : Fin n → Fin n := fun i =>
      ⟨(σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1,
        by have hlt := (σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt
           have hp := hσ₁_pos i
           omega⟩
    let τ' : Fin n → Fin n := fun i =>
      ⟨(τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1,
        by have hlt := (τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt
           have hp := hτ₁_pos i
           omega⟩
    have hσ'τ' : ∀ i : Fin n, σ' (τ' i) = i := by
      intro i
      apply Fin.ext
      dsimp only [σ', τ']
      have hp := hτ₁_pos i
      have heq : (⟨(τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1 + 1,
          Nat.succ_lt_succ (by have := (τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt; omega)⟩ :
          Fin (n + 1)) = τ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq, hσ₁τ₁]
      dsimp only
      omega
    have hτ'σ' : ∀ i : Fin n, τ' (σ' i) = i := by
      intro i
      apply Fin.ext
      dsimp only [σ', τ']
      have hp := hσ₁_pos i
      have heq : (⟨(σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1 + 1,
          Nat.succ_lt_succ (by have := (σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt; omega)⟩ :
          Fin (n + 1)) = σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq, hτ₁σ₁]
      dsimp only
      omega
    have hstep1 : sumFin (fun i => f (σ i)) = sumFin (fun i => f' (σ₁ i)) := by
      apply sumFin_congr
      intro i
      dsimp only [f', σ₁]
      rw [finSwap_invol]
    have hstep2 : sumFin (fun i => f' (σ₁ i)) = sumFin f' := by
      unfold sumFin
      dsimp only
      have hhead : f' (σ₁ ⟨0, Nat.zero_lt_succ n⟩) = f' ⟨0, Nat.zero_lt_succ n⟩ := by
        exact congrArg f' hσ₁0
      rw [hhead]
      have htail :
          (fun i : Fin n => f' (σ₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
          (fun i : Fin n => (fun k : Fin n => f' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) (σ' i)) := by
        funext i
        dsimp only [σ']
        apply congrArg f'
        apply Fin.ext
        dsimp only
        have hp := hσ₁_pos i
        omega
      rw [htail, sumFin_bij (fun k : Fin n => f' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
            σ' τ' hσ'τ' hτ'σ']
    rw [hstep1, hstep2]
    exact sumFin_swap f z0 j

private theorem finGroup_inv_one (G : FinGroup) : G.inv G.one = G.one := by
  calc G.inv G.one
      = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.inv_mul G.one

private theorem finGroup_inv_mul (G : FinGroup) (g h : Fin G.order) :
    G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  have h1 : G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv g) g h, G.inv_mul, G.one_mul, G.inv_mul]
  calc G.inv (G.mul g h)
      = G.mul G.one (G.inv (G.mul g h)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h)) (G.inv (G.mul g h)) := by rw [h1]
    _ = G.mul (G.mul (G.inv h) (G.inv g)) (G.mul (G.mul g h) (G.inv (G.mul g h))) := by
        rw [G.mul_assoc]
    _ = G.mul (G.inv h) (G.inv g) := by rw [G.mul_inv, G.mul_one]

private def zGroupRingMod (G : FinGroup) : ZGModule G where
  Carrier := Fin G.order → Int
  zero := fun _ => 0
  add := fun f h i => f i + h i
  neg := fun f i => -f i
  smul := fun g f i => f (G.mul (G.inv g) i)
  add_assoc := fun f h k => funext fun i => Int.add_assoc (f i) (h i) (k i)
  zero_add := fun f => funext fun i => Int.zero_add (f i)
  add_neg := fun f => funext fun i => Int.add_right_neg (f i)
  add_comm := fun f h => funext fun i => Int.add_comm (f i) (h i)
  smul_one := fun f => funext fun i => by rw [finGroup_inv_one, G.one_mul]
  smul_mul := fun g h f => funext fun i => by rw [finGroup_inv_mul, G.mul_assoc]
  smul_add := fun _ _ _ => rfl

private def augHom (G : FinGroup) : ZGModHom (zGroupRingMod G) (zTrivMod G) where
  toFun := sumFin
  map_add := fun f h => sumFin_add f h
  map_smul := fun g f =>
    sumFin_bij f (fun i => G.mul (G.inv g) i) (fun i => G.mul g i)
      (fun i => by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
      (fun i => by rw [← G.mul_assoc, G.mul_inv, G.one_mul])

private theorem augHom_surj (G : FinGroup) (b : Int) :
    ∃ f : (zGroupRingMod G).Carrier, (augHom G).toFun f = b :=
  ⟨fun i => if i = G.one then b else 0, sumFin_single G.one b⟩

private theorem not_projective_zTrivMod (G : FinGroup) (hord : 2 ≤ G.order) :
    ¬ IsProjectiveZGMod G (zTrivMod G) := by
  intro hProj
  rcases hProj (augHom G) (augHom_surj G) ((zgModCat G).id (zTrivMod G)) with ⟨s, hs⟩
  let v : Fin G.order → Int := s.toFun (1 : Int)
  have hconst : ∀ g : Fin G.order, v g = v G.one := by
    intro g
    have hsm : (zGroupRingMod G).smul g v = v := by
      have h1 := s.map_smul g (1 : Int)
      exact h1.symm
    have hpt : v (G.mul (G.inv g) g) = v g := congrFun hsm g
    rw [G.inv_mul] at hpt
    exact hpt.symm
  have hsum : sumFin v = (G.order : Int) * v G.one := by
    have hveq : v = fun _ => v G.one := funext hconst
    rw [hveq, sumFin_const]
  have hone : sumFin v = 1 := hs (1 : Int)
  rw [hone] at hsum
  have hn : (2 : Int) ≤ (G.order : Int) := Int.ofNat_le.mpr hord
  by_cases hc : v G.one ≤ 0
  · have hmul : (G.order : Int) * v G.one ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hc
    omega
  · have hc1 : 1 ≤ v G.one := by omega
    have hmul : (2 : Int) ≤ (G.order : Int) * v G.one := by
      calc (2 : Int) = (2 : Int) * 1 := by omega
        _ ≤ (G.order : Int) * 1 := Int.mul_le_mul_of_nonneg_right hn (by omega)
        _ ≤ (G.order : Int) * v G.one := Int.mul_le_mul_of_nonneg_left hc1 (by omega)
    omega

private theorem not_cofibrant_zTrivMod (G : FinGroup) (hord : 2 ≤ G.order) :
    ¬ IsCofibrant (zgModProjClass G) (zTrivMod G) := by
  intro hCof
  apply not_projective_zTrivMod G hord
  intro A B p hp f
  rcases hCof p ⟨hp, hp⟩ f with ⟨s, hs⟩
  refine ⟨s, fun x => ?_⟩
  exact congrArg (fun h => h.toFun x) hs

private theorem part2_obstruction (G : FinGroup) (hord : 2 ≤ G.order)
    {C D : Cat.{0}} (MC : ModelClass C) (MD : ModelClass D)
    (LG : CatFunctor C D) (RG : CatFunctor D C) (adjG : Adjunction LG RG)
    (H : CatFunctor D (zgModCat G)) (pt : C.Obj)
    (hQ : IsQuillenAdjunction adjG MC MD)
    (hH : ∀ X : D.Obj, IsCofibrant MD X → IsCofibrant (zgModProjClass G) (H.obj X))
    (hpt : H.obj (LG.obj pt) = zTrivMod G) :
    ¬ IsCofibrant MC pt := by
  intro hCofPt
  have hCofL : IsCofibrant MD (LG.obj pt) :=
    leftQuillen_preserves_cofibrant adjG MC MD hQ pt hCofPt
  have hCofH : IsCofibrant (zgModProjClass G) (H.obj (LG.obj pt)) := hH (LG.obj pt) hCofL
  rw [hpt] at hCofH
  exact not_cofibrant_zTrivMod G hord hCofH

/-! ## Part 5: Sharp Boundary (`trivialGroup` Projectivity & `trivialUnitAct`) -/

private theorem zgMod_add_zero {G : FinGroup} (M : ZGModule G) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem zgMod_neg_add {G : FinGroup} (M : ZGModule G) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem zgMod_add_left_cancel {G : FinGroup} (M : ZGModule G)
    {x y z : M.Carrier} (h : M.add x y = M.add x z) : y = z := by
  calc y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [zgMod_neg_add]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) (M.add x z) := by rw [h]
    _ = M.add (M.add (M.neg x) x) z := (M.add_assoc _ _ _).symm
    _ = M.add M.zero z := by rw [zgMod_neg_add]
    _ = z := M.zero_add z

private theorem zgMod_neg_unique {G : FinGroup} (M : ZGModule G)
    {x y : M.Carrier} (h : M.add x y = M.zero) : y = M.neg x :=
  zgMod_add_left_cancel M (by rw [h, M.add_neg])

private theorem zgMod_neg_add_distrib {G : FinGroup} (M : ZGModule G) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply zgMod_neg_unique M
  calc M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add (M.add (M.add x y) (M.neg x)) (M.neg y) := (M.add_assoc _ _ _).symm
    _ = M.add (M.add (M.add y x) (M.neg x)) (M.neg y) := by rw [M.add_comm x y]
    _ = M.add (M.add y (M.add x (M.neg x))) (M.neg y) := by rw [M.add_assoc y x (M.neg x)]
    _ = M.add (M.add y M.zero) (M.neg y) := by rw [M.add_neg]
    _ = M.add y (M.neg y) := by rw [zgMod_add_zero]
    _ = M.zero := M.add_neg y

private theorem zgMod_map_zero {G : FinGroup} {M N : ZGModule G} (f : ZGModHom M N) :
    f.toFun M.zero = N.zero := by
  apply zgMod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, zgMod_add_zero]

private theorem zgMod_map_neg {G : FinGroup} {M N : ZGModule G} (f : ZGModHom M N)
    (x : M.Carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply zgMod_neg_unique N
  rw [← f.map_add, M.add_neg, zgMod_map_zero]

private def nsmulZG {G : FinGroup} (M : ZGModule G) : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (nsmulZG M n x) x

private theorem nsmulZG_map {G : FinGroup} {M N : ZGModule G} (f : ZGModHom M N)
    (n : Nat) (x : M.Carrier) :
    f.toFun (nsmulZG M n x) = nsmulZG N n (f.toFun x) := by
  induction n with
  | zero => exact zgMod_map_zero f
  | succ n ih =>
    unfold nsmulZG
    rw [f.map_add, ih]

private def zsmulZG {G : FinGroup} (M : ZGModule G) : Int → M.Carrier → M.Carrier
  | Int.ofNat n, x => nsmulZG M n x
  | Int.negSucc n, x => M.neg (nsmulZG M (n + 1) x)

private theorem zsmulZG_succ {G : FinGroup} (M : ZGModule G) (k : Int) (x : M.Carrier) :
    zsmulZG M (k + 1) x = M.add (zsmulZG M k x) x := by
  cases k with
  | ofNat n =>
    change nsmulZG M (n + 1) x = M.add (nsmulZG M n x) x
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change M.zero = M.add (M.neg (M.add M.zero x)) x
      rw [M.zero_add, zgMod_neg_add]
    | succ m =>
      have hEq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hEq]
      dsimp only [zsmulZG]
      change M.neg (nsmulZG M (m + 1) x) =
        M.add (M.neg (M.add (nsmulZG M (m + 1) x) x)) x
      rw [zgMod_neg_add_distrib, M.add_assoc, zgMod_neg_add, zgMod_add_zero]

private theorem zsmulZG_pred {G : FinGroup} (M : ZGModule G) (k : Int) (x : M.Carrier) :
    zsmulZG M (k - 1) x = M.add (zsmulZG M k x) (M.neg x) := by
  have h1 : zsmulZG M ((k - 1) + 1) x = M.add (zsmulZG M (k - 1) x) x :=
    zsmulZG_succ M (k - 1) x
  have h2 : (k - 1) + 1 = k := by omega
  rw [h2] at h1
  calc zsmulZG M (k - 1) x
      = M.add (zsmulZG M (k - 1) x) M.zero := (zgMod_add_zero M _).symm
    _ = M.add (zsmulZG M (k - 1) x) (M.add x (M.neg x)) := by rw [M.add_neg]
    _ = M.add (M.add (zsmulZG M (k - 1) x) x) (M.neg x) := (M.add_assoc _ _ _).symm
    _ = M.add (zsmulZG M k x) (M.neg x) := by rw [← h1]

private theorem zsmulZG_add {G : FinGroup} (M : ZGModule G) (a b : Int) (x : M.Carrier) :
    zsmulZG M (a + b) x = M.add (zsmulZG M a x) (zsmulZG M b x) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : a + Int.ofNat 0 = a := Int.add_zero a
      rw [h0]
      change zsmulZG M a x = M.add (zsmulZG M a x) M.zero
      rw [zgMod_add_zero]
    | succ n ih =>
      have hs : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := by
        change a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1
        omega
      rw [hs, zsmulZG_succ, ih]
      change M.add (M.add (zsmulZG M a x) (nsmulZG M n x)) x =
        M.add (zsmulZG M a x) (M.add (nsmulZG M n x) x)
      rw [M.add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have hm1 : a + Int.negSucc 0 = a - 1 := by omega
      rw [hm1, zsmulZG_pred]
      change M.add (zsmulZG M a x) (M.neg x) =
        M.add (zsmulZG M a x) (M.neg (M.add M.zero x))
      rw [M.zero_add]
    | succ n ih =>
      have hmp : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by omega
      rw [hmp, zsmulZG_pred, ih]
      dsimp only [zsmulZG]
      change M.add (M.add (zsmulZG M a x) (M.neg (nsmulZG M (n + 1) x))) (M.neg x) =
        M.add (zsmulZG M a x) (M.neg (M.add (nsmulZG M (n + 1) x) x))
      rw [zgMod_neg_add_distrib, M.add_assoc]

private theorem zsmulZG_map {G : FinGroup} {M N : ZGModule G} (f : ZGModHom M N)
    (k : Int) (x : M.Carrier) :
    f.toFun (zsmulZG M k x) = zsmulZG N k (f.toFun x) := by
  cases k with
  | ofNat n => exact nsmulZG_map f n x
  | negSucc n =>
    dsimp only [zsmulZG]
    rw [zgMod_map_neg, nsmulZG_map]

private theorem zsmulZG_zTrivMod_one (G : FinGroup) (k : Int) :
    zsmulZG (zTrivMod G) k (1 : Int) = k := by
  have hnat : ∀ n : Nat, nsmulZG (zTrivMod G) n (1 : Int) = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change Int.add (nsmulZG (zTrivMod G) n (1 : Int)) (1 : Int) = ((n + 1 : Nat) : Int)
      rw [ih]
      change (n : Int) + 1 = ((n + 1 : Nat) : Int)
      omega
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change Int.neg (nsmulZG (zTrivMod G) (n + 1) (1 : Int)) = Int.negSucc n
    rw [hnat (n + 1)]
    change -((n + 1 : Nat) : Int) = Int.negSucc n
    omega

private theorem trivialGroup_projective :
    IsProjectiveZGMod trivialGroup (zTrivMod trivialGroup) := by
  intro A B p hp f
  rcases hp (f.toFun (1 : Int)) with ⟨a₀, ha₀⟩
  let s : ZGModHom (zTrivMod trivialGroup) A :=
    { toFun := fun k => zsmulZG A k a₀
      map_add := fun a b => zsmulZG_add A a b a₀
      map_smul := fun g k => by
        have hg : g = trivialGroup.one :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp g.isLt))
        rw [hg, A.smul_one]
        rfl }
  refine ⟨s, fun k => ?_⟩
  let k' : Int := k
  change p.toFun (zsmulZG A k' a₀) = f.toFun k'
  calc p.toFun (zsmulZG A k' a₀)
      = zsmulZG B k' (p.toFun a₀) := zsmulZG_map p k' a₀
    _ = zsmulZG B k' (f.toFun (1 : Int)) := by rw [ha₀]
    _ = f.toFun (zsmulZG (zTrivMod trivialGroup) k' (1 : Int)) := (zsmulZG_map f k' (1 : Int)).symm
    _ = f.toFun k' := by rw [zsmulZG_zTrivMod_one]

private theorem trivialGroup_cofibrant :
    IsCofibrant (zgModProjClass trivialGroup) (zTrivMod trivialGroup) := by
  intro A B p hp f
  rcases trivialGroup_projective p hp.1 f with ⟨s, hs⟩
  exact ⟨s, zgModHom_ext hs⟩

end OMA.P_mo_194071

open OMA.S_mo_194071 OMA.P_mo_194071 in
theorem OMA.solution : type_of% @OMA.S_mo_194071.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro T S M G MT MS hQ
    exact part1_lifted_quillen M G MT MS hQ
  · intro G hord
    exact ⟨not_projective_zTrivMod G hord, not_cofibrant_zTrivMod G hord⟩
  · exact not_projective_zTrivMod z2Group (Nat.le_refl 2)
  · intro G hord C D MC MD LG RG adjG H pt hQ hH hpt
    exact part2_obstruction G hord MC MD LG RG adjG H pt hQ hH hpt
  · exact ⟨trivialGroup_projective, trivialGroup_cofibrant⟩
  · intro T S M G MT MS aug aug_one aug_mul hQ hUnit
    exact leftQuillen_preserves_cofibrant M.adj MT MS hQ T.unit hUnit
