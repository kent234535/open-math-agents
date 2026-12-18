import OMAStatements.S_mo_290023

/-!
# Proof of Day Convolution for Prederivators (MathOverflow 290023)

Constructive (zero `Classical.choice`) proof of all three parts of
`OMA.S_mo_290023.main`:
1. Pointwise monoidal structure on `[[X, V]](J)`.
2. Day convolution monoidal prederivator on `[[X, VSet]]`, Im-Kelly universal
   property, strong monoidality of the Yoneda morphism, and the prederivator
   Yoneda lemma via ends.
3. Concrete separation benchmark on the constant `Z/2Z` monoidal prederivator.
-/

namespace OMA.S_mo_290023

/-! ### Auxiliary Categorical Helpers -/

private theorem small_eqToHom_cancel_l {C : SmallCat} {a b : C.Obj} (h : a = b) :
    C.comp (SmallCat.eqToHom h.symm) (SmallCat.eqToHom h) = C.id a := by
  cases h; exact C.id_comp _

private theorem small_eqToHom_cancel_r {C : SmallCat} {a b : C.Obj} (h : a = b) :
    C.comp (SmallCat.eqToHom h) (SmallCat.eqToHom h.symm) = C.id b := by
  cases h; exact C.id_comp _

private theorem large_eqToHom_trans {C : LargeCat} {a b c : C.Obj}
    (h₁ : a = b) (h₂ : b = c) :
    C.comp (LargeCat.eqToHom h₂) (LargeCat.eqToHom h₁) =
      LargeCat.eqToHom (h₁.trans h₂) := by
  cases h₁; cases h₂; exact C.id_comp _

private theorem large_eqToHom_cancel_l {C : LargeCat} {a b : C.Obj} (h : a = b) :
    C.comp (LargeCat.eqToHom h.symm) (LargeCat.eqToHom h) = C.id a := by
  cases h; exact C.id_comp _

private theorem large_eqToHom_cancel_r {C : LargeCat} {a b : C.Obj} (h : a = b) :
    C.comp (LargeCat.eqToHom h) (LargeCat.eqToHom h.symm) = C.id b := by
  cases h; exact C.id_comp _

private theorem large_map_eqToHom {C D : LargeCat} (F : LargeFunctor C D)
    {a b : C.Obj} (h : a = b) :
    F.map (LargeCat.eqToHom h) = LargeCat.eqToHom (congrArg F.obj h) := by
  cases h; exact F.map_id a

private theorem large_tensor_eqToHom {C : LargeCat} (M : MonStructureOn C)
    {a₁ b₁ a₂ b₂ : C.Obj} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    M.tensorHom (LargeCat.eqToHom h₁) (LargeCat.eqToHom h₂) =
      LargeCat.eqToHom (Eq.trans (congrArg (M.tensorObj · a₂) h₁) (congrArg (M.tensorObj b₁ ·) h₂)) := by
  cases h₁; cases h₂; exact M.tensor_id a₁ a₂

private theorem large_iso_inv_sq {C : LargeCat} {a b c d : C.Obj}
    (i₁ : @LargeIso C a b) (i₂ : @LargeIso C c d) (f : C.Hom c a) (g : C.Hom d b)
    (h : C.comp i₁.hom f = C.comp g i₂.hom) :
    C.comp i₁.inv g = C.comp f i₂.inv := by
  have h1 := congrArg (fun k => C.comp i₁.inv (C.comp k i₂.inv)) h
  rw [← C.comp_assoc, ← C.comp_assoc, i₁.hom_inv, C.id_comp,
      C.comp_assoc, i₂.inv_hom, C.comp_id] at h1
  exact h1.symm

private theorem mod_ext {X : SmallPrederivator} {W : LargePrederivator}
    {P Q : PsdNat X W} {α β : Modification P Q}
    (h : ∀ I x, α.app I x = β.app I x) : α = β := by
  cases α; cases β; congr 1; funext I x; exact h I x

private theorem setDiagHom_ext {I : SmallCat} {F G : SetDiagram I}
    {α β : SetDiagramHom F G} (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α; cases β; congr 1; funext a x; exact h a x

/-! ### Part 1: Pointwise Monoidal Structure on `[[X, V]](J)` -/

private def pwTensorObj (X : SmallPrederivator) (V : LargePrederivator)
    (MV : MonPrederivStructureOn V) (J : SmallCat)
    (P Q : PsdNat X (shiftPrederiv V J)) : PsdNat X (shiftPrederiv V J) where
  comp := fun I =>
    { obj := fun x =>
        (MV.mon (prodCat I J)).tensorObj ((P.comp I).obj x) ((Q.comp I).obj x)
      map := fun f =>
        (MV.mon (prodCat I J)).tensorHom ((P.comp I).map f) ((Q.comp I).map f)
      map_id := fun x => by
        rw [(P.comp I).map_id, (Q.comp I).map_id, (MV.mon (prodCat I J)).tensor_id]
      map_comp := fun g f => by
        rw [(P.comp I).map_comp, (Q.comp I).map_comp, (MV.mon (prodCat I J)).tensor_comp] }
  psIso := fun {I K} u x =>
    let uJ := prodFunctor u (CatFunctor.id J)
    let M := MV.mon (prodCat I J)
    let C := V.cat (prodCat I J)
    { hom := C.comp (M.tensorHom (P.psIso u x).hom (Q.psIso u x).hom)
        (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x)))
      inv := C.comp
        (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x)).symm)
        (M.tensorHom (P.psIso u x).inv (Q.psIso u x).inv)
      hom_inv := by
        dsimp only [C, M]
        rw [V.cat (prodCat I J) |>.comp_assoc, ← (V.cat (prodCat I J)).comp_assoc
              (M.tensorHom (P.psIso u x).inv (Q.psIso u x).inv),
            ← M.tensor_comp, (P.psIso u x).hom_inv, (Q.psIso u x).hom_inv, M.tensor_id,
            (V.cat (prodCat I J)).id_comp, large_eqToHom_cancel_l]
      inv_hom := by
        dsimp only [C, M]
        rw [(V.cat (prodCat I J)).comp_assoc,
            ← (V.cat (prodCat I J)).comp_assoc (LargeCat.eqToHom _),
            large_eqToHom_cancel_r, (V.cat (prodCat I J)).id_comp,
            ← M.tensor_comp, (P.psIso u x).inv_hom, (Q.psIso u x).inv_hom, M.tensor_id] }
  psIso_nat := fun {I K} u {x y} f => by
    let uJ := prodFunctor u (CatFunctor.id J)
    let M := MV.mon (prodCat I J)
    let C := V.cat (prodCat I J)
    dsimp only [shiftPrederiv]
    rw [MV.pb_tensor_map uJ ((P.comp K).map f) ((Q.comp K).map f)]
    rw [← C.comp_assoc, ← M.tensor_comp, P.psIso_nat u f, Q.psIso_nat u f, M.tensor_comp]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (LargeCat.eqToHom _),
        large_eqToHom_cancel_r, C.id_comp, ← C.comp_assoc]
  psIso_id := fun I x => by
    let M := MV.mon (prodCat I J)
    let C := V.cat (prodCat I J)
    dsimp only [shiftPrederiv]
    rw [← C.comp_assoc, ← M.tensor_comp, P.psIso_id I x, Q.psIso_id I x]
    rw [large_tensor_eqToHom, large_eqToHom_trans]
  psIso_comp := fun {I K L} v u x => by
    let M := MV.mon (prodCat I J)
    let C := V.cat (prodCat I J)
    let uJ := prodFunctor u (CatFunctor.id J)
    let vJ := prodFunctor v (CatFunctor.id J)
    dsimp only [shiftPrederiv]
    rw [(V.pb uJ).map_comp, MV.pb_tensor_map uJ (P.psIso v x).hom (Q.psIso v x).hom]
    rw [← C.comp_assoc, ← M.tensor_comp, P.psIso_comp v u x, Q.psIso_comp v u x]
    rw [M.tensor_comp, M.tensor_comp]
    rw [C.comp_assoc (M.tensorHom (P.psIso u _).hom (Q.psIso u _).hom),
        C.comp_assoc (M.tensorHom ((V.pb uJ).map (P.psIso v x).hom) ((V.pb uJ).map (Q.psIso v x).hom)),
        large_tensor_eqToHom, large_eqToHom_trans]
    have hcancel : ∀ {p q r s t : C.Obj} (f : C.Hom r q)
        (e₁ : p = q) (e₂ : s = r) (e₃ : t = s) (e₄ : t = r),
        C.comp f (LargeCat.eqToHom e₄) =
        C.comp (LargeCat.eqToHom e₁)
          (C.comp
            (C.comp
              (C.comp (LargeCat.eqToHom e₁.symm) (C.comp f (LargeCat.eqToHom e₂)))
              (LargeCat.eqToHom e₃))
            (LargeCat.eqToHom (rfl : t = t))) := by
      intro _ _ _ _ _ f e₁ e₂ e₃ e₄
      cases e₁; cases e₂; cases e₃
      dsimp only [LargeCat.eqToHom]
      rw [C.id_comp, C.comp_id, C.comp_id, C.comp_id, C.id_comp]
    dsimp only [C, M, uJ, vJ]
    rw [large_map_eqToHom]
    have hstep : ∀ {p q r s t w : (V.cat (prodCat I J)).Obj} (f : (V.cat (prodCat I J)).Hom r q)
        (e₁ : p = q) (e₂ : s = r) (e₃ : t = s) (e₄ : w = t) (e₅ : w = r),
        (V.cat (prodCat I J)).comp f (LargeCat.eqToHom e₅) =
        (V.cat (prodCat I J)).comp (LargeCat.eqToHom e₁)
          ((V.cat (prodCat I J)).comp
            ((V.cat (prodCat I J)).comp
              ((V.cat (prodCat I J)).comp (LargeCat.eqToHom e₁.symm)
                ((V.cat (prodCat I J)).comp f (LargeCat.eqToHom e₂)))
              (LargeCat.eqToHom e₃))
            (LargeCat.eqToHom e₄)) := by
      intro _ _ _ _ _ _ f e₁ e₂ e₃ e₄ e₅
      cases e₁; cases e₂; cases e₃; cases e₄
      dsimp only [LargeCat.eqToHom]
      rw [(V.cat (prodCat I J)).id_comp, (V.cat (prodCat I J)).comp_id,
          (V.cat (prodCat I J)).comp_id, (V.cat (prodCat I J)).comp_id,
          (V.cat (prodCat I J)).id_comp]
    clear hcancel
    rw [(V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).tensorHom (P.psIso u _).hom (Q.psIso u _).hom)]
    exact congrArg ((V.cat (prodCat I J)).comp _) (hstep _ _ _ _ _ _)
  psIso_2cell := fun {I K} {u v} α x => by
    let M := MV.mon (prodCat I J)
    let C := V.cat (prodCat I J)
    let αJ := prodNatTrans α (CatNatTrans.id (CatFunctor.id J))
    dsimp only [shiftPrederiv]
    rw [MV.pb2_tensor αJ ((P.comp K).obj x) ((Q.comp K).obj x)]
    rw [← C.comp_assoc, ← M.tensor_comp, P.psIso_2cell α x, Q.psIso_2cell α x, M.tensor_comp]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (LargeCat.eqToHom _),
        large_eqToHom_cancel_r, C.id_comp, ← C.comp_assoc]

private def pwUnitObj (X : SmallPrederivator) (V : LargePrederivator)
    (MV : MonPrederivStructureOn V) (J : SmallCat) :
    PsdNat X (shiftPrederiv V J) where
  comp := fun I =>
    { obj := fun _ => (MV.mon (prodCat I J)).unitObj
      map := fun _ => (V.cat (prodCat I J)).id _
      map_id := fun _ => rfl
      map_comp := fun _ _ => ((V.cat (prodCat I J)).id_comp _).symm }
  psIso := fun {I K} u _ =>
    let uJ := prodFunctor u (CatFunctor.id J)
    { hom := LargeCat.eqToHom (MV.pb_unit_obj uJ)
      inv := LargeCat.eqToHom (MV.pb_unit_obj uJ).symm
      hom_inv := large_eqToHom_cancel_l _
      inv_hom := large_eqToHom_cancel_r _ }
  psIso_nat := fun {I K} u {_ _} _ => by
    dsimp only [shiftPrederiv]
    rw [(V.pb (prodFunctor u (CatFunctor.id J))).map_id,
        (V.cat (prodCat I J)).id_comp, (V.cat (prodCat I J)).comp_id]
  psIso_id := fun I _ => by
    dsimp only [shiftPrederiv]
    exact (V.cat (prodCat I J)).id_comp _
  psIso_comp := fun {I K L} v u _ => by
    dsimp only [shiftPrederiv]
    rw [(V.cat (prodCat I J)).id_comp, large_map_eqToHom,
        large_eqToHom_trans, large_eqToHom_trans]
  psIso_2cell := fun {I K} {u v} α _ => by
    let αJ := prodNatTrans α (CatNatTrans.id (CatFunctor.id J))
    dsimp only [shiftPrederiv]
    rw [(V.cat (prodCat I J)).id_comp, MV.pb2_unit αJ,
        ← (V.cat (prodCat I J)).comp_assoc, large_eqToHom_cancel_r,
        (V.cat (prodCat I J)).id_comp]

private def pwTensorHom {X : SmallPrederivator} {V : LargePrederivator}
    (MV : MonPrederivStructureOn V) (J : SmallCat)
    {P₁ Q₁ P₂ Q₂ : PsdNat X (shiftPrederiv V J)}
    (α : Modification P₁ Q₁) (β : Modification P₂ Q₂) :
    Modification (pwTensorObj X V MV J P₁ P₂) (pwTensorObj X V MV J Q₁ Q₂) where
  app := fun I x => (MV.mon (prodCat I J)).tensorHom (α.app I x) (β.app I x)
  naturality := fun I {_ _} f => by
    dsimp only [pwTensorObj, shiftPrederiv]
    rw [← (MV.mon (prodCat I J)).tensor_comp, α.naturality I f, β.naturality I f,
        (MV.mon (prodCat I J)).tensor_comp]
  ps_compat := fun {I K} u x => by
    let uJ := prodFunctor u (CatFunctor.id J)
    let M := MV.mon (prodCat I J)
    let C := V.cat (prodCat I J)
    dsimp only [pwTensorObj, shiftPrederiv]
    rw [MV.pb_tensor_map uJ (α.app K x) (β.app K x)]
    rw [← C.comp_assoc, ← M.tensor_comp, α.ps_compat u x, β.ps_compat u x, M.tensor_comp]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (LargeCat.eqToHom _),
        large_eqToHom_cancel_r, C.id_comp, ← C.comp_assoc]

private def pwMonStructure (X : SmallPrederivator) (V : LargePrederivator)
    (MV : MonPrederivStructureOn V) (J : SmallCat) :
    MonStructureOn (internalHomCat X (shiftPrederiv V J)) where
  tensorObj := pwTensorObj X V MV J
  tensorHom := pwTensorHom MV J
  tensor_id := fun P Q => mod_ext fun I x => (MV.mon (prodCat I J)).tensor_id _ _
  tensor_comp := fun g₁ f₁ g₂ f₂ => mod_ext fun I x =>
    (MV.mon (prodCat I J)).tensor_comp _ _ _ _
  unitObj := pwUnitObj X V MV J
  assoc := fun P Q R =>
    { hom :=
        { app := fun I x =>
            ((MV.mon (prodCat I J)).assoc ((P.comp I).obj x) ((Q.comp I).obj x) ((R.comp I).obj x)).hom
          naturality := fun I {_ _} f => (MV.mon (prodCat I J)).assoc_nat _ _ _
          ps_compat := fun {I K} u x => by
            let uJ := prodFunctor u (CatFunctor.id J)
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            dsimp only [pwTensorObj, shiftPrederiv]
            have ha := MV.pb_assoc uJ ((P.comp K).obj x) ((Q.comp K).obj x) ((R.comp K).obj x)
            have hnat := M.assoc_nat (P.psIso u x).hom (Q.psIso u x).hom (R.psIso u x).hom
            have h1 : C.comp (M.tensorHom (M.tensorHom (P.psIso u x).hom (Q.psIso u x).hom) (R.psIso u x).hom)
                (C.comp (M.tensorHom (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x)))
                    (C.id ((V.pb uJ).obj ((R.comp K).obj x))))
                  (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((MV.mon (prodCat K J)).tensorObj ((P.comp K).obj x) ((Q.comp K).obj x)) ((R.comp K).obj x)))) =
                C.comp (M.tensorHom (C.comp (M.tensorHom (P.psIso u x).hom (Q.psIso u x).hom)
                    (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x))))
                  (R.psIso u x).hom)
                  (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((R.comp K).obj x))) := by
              rw [← C.comp_assoc, ← M.tensor_comp, C.comp_id]
            rw [← h1]
            rw [← C.comp_assoc, ← hnat]
            rw [C.comp_assoc (M.tensorHom (P.psIso u x).hom _),
                C.comp_assoc (M.tensorHom (P.psIso u x).hom _)]
            have h2 : C.comp (M.assoc _ _ _).hom
                (C.comp (M.tensorHom (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x)))
                    (C.id ((V.pb uJ).obj ((R.comp K).obj x))))
                  (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((R.comp K).obj x)))) =
                C.comp (M.tensorHom (C.id ((V.pb uJ).obj ((P.comp K).obj x)))
                    (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((Q.comp K).obj x) ((R.comp K).obj x))))
                  (C.comp (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) _))
                    ((V.pb uJ).map ((MV.mon (prodCat K J)).assoc _ _ _).hom)) := by
              have hha := congrArg (fun k => C.comp (M.tensorHom (C.id _) (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((Q.comp K).obj x) ((R.comp K).obj x))))
                (C.comp k (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((R.comp K).obj x))))) ha
              rw [C.comp_assoc (LargeCat.eqToHom _), C.comp_assoc ((V.pb uJ).map _),
                  large_eqToHom_cancel_l, C.comp_id] at hha
              dsimp only [C, M] at hha
              rw [(V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).tensorHom _ _),
                  ← (V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).tensorHom _ _) ((MV.mon (prodCat I J)).tensorHom _ _),
                  ← (MV.mon (prodCat I J)).tensor_comp, (V.cat (prodCat I J)).id_comp,
                  large_eqToHom_cancel_r, (MV.mon (prodCat I J)).tensor_id, (V.cat (prodCat I J)).id_comp,
                  (V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).assoc _ _ _).hom] at hha
              exact hha.symm
            rw [h2, ← C.comp_assoc, ← C.comp_assoc, ← M.tensor_comp, C.comp_id]
            rw [C.comp_assoc (M.tensorHom (P.psIso u x).hom _), ← C.comp_assoc (M.tensorHom (P.psIso u x).hom _)] }
      inv :=
        { app := fun I x =>
            ((MV.mon (prodCat I J)).assoc ((P.comp I).obj x) ((Q.comp I).obj x) ((R.comp I).obj x)).inv
          naturality := fun I {_ _} f => by
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            have h1 := M.assoc_nat ((P.comp I).map f) ((Q.comp I).map f) ((R.comp I).map f)
            have h2 := congrArg (fun k => C.comp (M.assoc _ _ _).inv (C.comp k (M.assoc _ _ _).inv)) h1
            rw [C.comp_assoc (M.tensorHom _ _), (M.assoc _ _ _).inv_hom, C.comp_id] at h2
            rw [← C.comp_assoc (M.assoc _ _ _).inv, ← C.comp_assoc (M.assoc _ _ _).inv,
                (M.assoc _ _ _).hom_inv, C.id_comp] at h2
            exact h2.symm
          ps_compat := fun {I K} u x => by
            let uJ := prodFunctor u (CatFunctor.id J)
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            let aI := M.assoc ((P.comp I).obj ((X.pb u).obj x)) ((Q.comp I).obj ((X.pb u).obj x)) ((R.comp I).obj ((X.pb u).obj x))
            let aK := (MV.mon (prodCat K J)).assoc ((P.comp K).obj x) ((Q.comp K).obj x) ((R.comp K).obj x)
            have hfwd : C.comp aI.hom ((pwTensorObj X V MV J (pwTensorObj X V MV J P Q) R).psIso u x).hom =
                C.comp ((pwTensorObj X V MV J P (pwTensorObj X V MV J Q R)).psIso u x).hom ((V.pb uJ).map aK.hom) := by
              dsimp only [pwTensorObj, shiftPrederiv, aI, aK]
              have ha := MV.pb_assoc uJ ((P.comp K).obj x) ((Q.comp K).obj x) ((R.comp K).obj x)
              have hnat := M.assoc_nat (P.psIso u x).hom (Q.psIso u x).hom (R.psIso u x).hom
              have h1 : C.comp (M.tensorHom (M.tensorHom (P.psIso u x).hom (Q.psIso u x).hom) (R.psIso u x).hom)
                  (C.comp (M.tensorHom (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x)))
                      (C.id ((V.pb uJ).obj ((R.comp K).obj x))))
                    (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((MV.mon (prodCat K J)).tensorObj ((P.comp K).obj x) ((Q.comp K).obj x)) ((R.comp K).obj x)))) =
                  C.comp (M.tensorHom (C.comp (M.tensorHom (P.psIso u x).hom (Q.psIso u x).hom)
                      (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x))))
                    (R.psIso u x).hom)
                    (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((R.comp K).obj x))) := by
                rw [← C.comp_assoc, ← M.tensor_comp, C.comp_id]
              rw [← h1, ← C.comp_assoc, ← hnat, C.comp_assoc (M.tensorHom (P.psIso u x).hom _),
                  C.comp_assoc (M.tensorHom (P.psIso u x).hom _)]
              have h2 : C.comp (M.assoc _ _ _).hom
                  (C.comp (M.tensorHom (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) ((Q.comp K).obj x)))
                      (C.id ((V.pb uJ).obj ((R.comp K).obj x))))
                    (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((R.comp K).obj x)))) =
                  C.comp (M.tensorHom (C.id ((V.pb uJ).obj ((P.comp K).obj x)))
                      (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((Q.comp K).obj x) ((R.comp K).obj x))))
                    (C.comp (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) _))
                      ((V.pb uJ).map aK.hom)) := by
                have hha := congrArg (fun k => C.comp (M.tensorHom (C.id _) (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((Q.comp K).obj x) ((R.comp K).obj x))))
                  (C.comp k (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((R.comp K).obj x))))) ha
                rw [C.comp_assoc (LargeCat.eqToHom _), C.comp_assoc ((V.pb uJ).map _),
                    large_eqToHom_cancel_l, C.comp_id] at hha
                dsimp only [C, M] at hha
                rw [(V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).tensorHom _ _),
                    ← (V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).tensorHom _ _) ((MV.mon (prodCat I J)).tensorHom _ _),
                    ← (MV.mon (prodCat I J)).tensor_comp, (V.cat (prodCat I J)).id_comp,
                    large_eqToHom_cancel_r, (MV.mon (prodCat I J)).tensor_id, (V.cat (prodCat I J)).id_comp,
                    (V.cat (prodCat I J)).comp_assoc ((MV.mon (prodCat I J)).assoc _ _ _).hom] at hha
                exact hha.symm
              rw [h2, ← C.comp_assoc, ← C.comp_assoc, ← M.tensor_comp, C.comp_id,
                  C.comp_assoc (M.tensorHom (P.psIso u x).hom _), ← C.comp_assoc (M.tensorHom (P.psIso u x).hom _)]
            exact large_iso_inv_sq aI
              { hom := (V.pb uJ).map aK.hom
                inv := (V.pb uJ).map aK.inv
                hom_inv := by rw [← (V.pb uJ).map_comp, aK.hom_inv, (V.pb uJ).map_id]
                inv_hom := by rw [← (V.pb uJ).map_comp, aK.inv_hom, (V.pb uJ).map_id] }
              _ _ hfwd }
      hom_inv := mod_ext fun I x => ((MV.mon (prodCat I J)).assoc _ _ _).hom_inv
      inv_hom := mod_ext fun I x => ((MV.mon (prodCat I J)).assoc _ _ _).inv_hom }
  assoc_nat := fun f g h => mod_ext fun I x =>
    (MV.mon (prodCat I J)).assoc_nat (f.app I x) (g.app I x) (h.app I x)
  leftUnitor := fun P =>
    { hom :=
        { app := fun I x => ((MV.mon (prodCat I J)).leftUnitor ((P.comp I).obj x)).hom
          naturality := fun I {_ _} f => (MV.mon (prodCat I J)).leftUnitor_nat _
          ps_compat := fun {I K} u x => by
            let uJ := prodFunctor u (CatFunctor.id J)
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            dsimp only [pwTensorObj, pwUnitObj, shiftPrederiv]
            have hl := MV.pb_leftUnitor uJ ((P.comp K).obj x)
            have hnat := M.leftUnitor_nat (P.psIso u x).hom
            have h1 : C.comp (M.tensorHom (C.id M.unitObj) (P.psIso u x).hom)
                (M.tensorHom (LargeCat.eqToHom (MV.pb_unit_obj uJ)) (C.id ((V.pb uJ).obj ((P.comp K).obj x)))) =
                M.tensorHom (LargeCat.eqToHom (MV.pb_unit_obj uJ)) (P.psIso u x).hom := by
              rw [← M.tensor_comp, C.id_comp, C.comp_id]
            rw [← h1, ← C.comp_assoc, ← C.comp_assoc, ← hnat, C.comp_assoc (P.psIso u x).hom]
            have h2 := congrArg (fun k => C.comp k (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((P.comp K).obj x)))) hl
            rw [C.comp_assoc ((V.pb uJ).map _), large_eqToHom_cancel_l, C.comp_id] at h2
            rw [C.comp_assoc (M.leftUnitor _).hom] at h2
            rw [C.comp_assoc (P.psIso u x).hom, C.comp_assoc (M.leftUnitor _).hom]
            dsimp only [C, M, uJ] at h2 ⊢
            rw [← h2] }
      inv :=
        { app := fun I x => ((MV.mon (prodCat I J)).leftUnitor ((P.comp I).obj x)).inv
          naturality := fun I {_ _} f => by
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            have h1 := M.leftUnitor_nat ((P.comp I).map f)
            have h2 := congrArg (fun k => C.comp (M.leftUnitor _).inv (C.comp k (M.leftUnitor _).inv)) h1
            rw [C.comp_assoc ((P.comp I).map f), (M.leftUnitor _).inv_hom, C.comp_id] at h2
            rw [← C.comp_assoc (M.leftUnitor _).inv, ← C.comp_assoc (M.leftUnitor _).inv,
                (M.leftUnitor _).hom_inv, C.id_comp] at h2
            exact h2.symm
          ps_compat := fun {I K} u x => by
            let uJ := prodFunctor u (CatFunctor.id J)
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            let lI := M.leftUnitor ((P.comp I).obj ((X.pb u).obj x))
            let lK := (MV.mon (prodCat K J)).leftUnitor ((P.comp K).obj x)
            have hfwd : C.comp lI.hom ((pwTensorObj X V MV J (pwUnitObj X V MV J) P).psIso u x).hom =
                C.comp (P.psIso u x).hom ((V.pb uJ).map lK.hom) := by
              dsimp only [pwTensorObj, pwUnitObj, shiftPrederiv, lI, lK]
              have hl := MV.pb_leftUnitor uJ ((P.comp K).obj x)
              have hnat := M.leftUnitor_nat (P.psIso u x).hom
              have h1 : C.comp (M.tensorHom (C.id M.unitObj) (P.psIso u x).hom)
                  (M.tensorHom (LargeCat.eqToHom (MV.pb_unit_obj uJ)) (C.id ((V.pb uJ).obj ((P.comp K).obj x)))) =
                  M.tensorHom (LargeCat.eqToHom (MV.pb_unit_obj uJ)) (P.psIso u x).hom := by
                rw [← M.tensor_comp, C.id_comp, C.comp_id]
              rw [← h1, ← C.comp_assoc, ← C.comp_assoc, ← hnat, C.comp_assoc (P.psIso u x).hom]
              have h2 := congrArg (fun k => C.comp k (LargeCat.eqToHom (MV.pb_tensor_obj uJ _ ((P.comp K).obj x)))) hl
              rw [C.comp_assoc ((V.pb uJ).map _), large_eqToHom_cancel_l, C.comp_id,
                  C.comp_assoc (M.leftUnitor _).hom] at h2
              rw [C.comp_assoc (P.psIso u x).hom, C.comp_assoc (M.leftUnitor _).hom]
              dsimp only [C, M, uJ] at h2 ⊢
              rw [← h2]
            exact large_iso_inv_sq lI
              { hom := (V.pb uJ).map lK.hom
                inv := (V.pb uJ).map lK.inv
                hom_inv := by rw [← (V.pb uJ).map_comp, lK.hom_inv, (V.pb uJ).map_id]
                inv_hom := by rw [← (V.pb uJ).map_comp, lK.inv_hom, (V.pb uJ).map_id] }
              _ _ hfwd }
      hom_inv := mod_ext fun I x => ((MV.mon (prodCat I J)).leftUnitor _).hom_inv
      inv_hom := mod_ext fun I x => ((MV.mon (prodCat I J)).leftUnitor _).inv_hom }
  leftUnitor_nat := fun f => mod_ext fun I x => (MV.mon (prodCat I J)).leftUnitor_nat (f.app I x)
  rightUnitor := fun P =>
    { hom :=
        { app := fun I x => ((MV.mon (prodCat I J)).rightUnitor ((P.comp I).obj x)).hom
          naturality := fun I {_ _} f => (MV.mon (prodCat I J)).rightUnitor_nat _
          ps_compat := fun {I K} u x => by
            let uJ := prodFunctor u (CatFunctor.id J)
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            dsimp only [pwTensorObj, pwUnitObj, shiftPrederiv]
            have hr := MV.pb_rightUnitor uJ ((P.comp K).obj x)
            have hnat := M.rightUnitor_nat (P.psIso u x).hom
            have h1 : C.comp (M.tensorHom (P.psIso u x).hom (C.id M.unitObj))
                (M.tensorHom (C.id ((V.pb uJ).obj ((P.comp K).obj x))) (LargeCat.eqToHom (MV.pb_unit_obj uJ))) =
                M.tensorHom (P.psIso u x).hom (LargeCat.eqToHom (MV.pb_unit_obj uJ)) := by
              rw [← M.tensor_comp, C.comp_id, C.id_comp]
            rw [← h1, ← C.comp_assoc, ← C.comp_assoc, ← hnat, C.comp_assoc (P.psIso u x).hom]
            have h2 := congrArg (fun k => C.comp k (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) _))) hr
            rw [C.comp_assoc ((V.pb uJ).map _), large_eqToHom_cancel_l, C.comp_id,
                C.comp_assoc (M.rightUnitor _).hom] at h2
            rw [C.comp_assoc (P.psIso u x).hom, C.comp_assoc (M.rightUnitor _).hom]
            dsimp only [C, M, uJ] at h2 ⊢
            rw [← h2] }
      inv :=
        { app := fun I x => ((MV.mon (prodCat I J)).rightUnitor ((P.comp I).obj x)).inv
          naturality := fun I {_ _} f => by
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            have h1 := M.rightUnitor_nat ((P.comp I).map f)
            have h2 := congrArg (fun k => C.comp (M.rightUnitor _).inv (C.comp k (M.rightUnitor _).inv)) h1
            rw [C.comp_assoc ((P.comp I).map f), (M.rightUnitor _).inv_hom, C.comp_id] at h2
            rw [← C.comp_assoc (M.rightUnitor _).inv, ← C.comp_assoc (M.rightUnitor _).inv,
                (M.rightUnitor _).hom_inv, C.id_comp] at h2
            exact h2.symm
          ps_compat := fun {I K} u x => by
            let uJ := prodFunctor u (CatFunctor.id J)
            let M := MV.mon (prodCat I J)
            let C := V.cat (prodCat I J)
            let rI := M.rightUnitor ((P.comp I).obj ((X.pb u).obj x))
            let rK := (MV.mon (prodCat K J)).rightUnitor ((P.comp K).obj x)
            have hfwd : C.comp rI.hom ((pwTensorObj X V MV J P (pwUnitObj X V MV J)).psIso u x).hom =
                C.comp (P.psIso u x).hom ((V.pb uJ).map rK.hom) := by
              dsimp only [pwTensorObj, pwUnitObj, shiftPrederiv, rI, rK]
              have hr := MV.pb_rightUnitor uJ ((P.comp K).obj x)
              have hnat := M.rightUnitor_nat (P.psIso u x).hom
              have h1 : C.comp (M.tensorHom (P.psIso u x).hom (C.id M.unitObj))
                  (M.tensorHom (C.id ((V.pb uJ).obj ((P.comp K).obj x))) (LargeCat.eqToHom (MV.pb_unit_obj uJ))) =
                  M.tensorHom (P.psIso u x).hom (LargeCat.eqToHom (MV.pb_unit_obj uJ)) := by
                rw [← M.tensor_comp, C.comp_id, C.id_comp]
              rw [← h1, ← C.comp_assoc, ← C.comp_assoc, ← hnat, C.comp_assoc (P.psIso u x).hom]
              have h2 := congrArg (fun k => C.comp k (LargeCat.eqToHom (MV.pb_tensor_obj uJ ((P.comp K).obj x) _))) hr
              rw [C.comp_assoc ((V.pb uJ).map _), large_eqToHom_cancel_l, C.comp_id,
                  C.comp_assoc (M.rightUnitor _).hom] at h2
              rw [C.comp_assoc (P.psIso u x).hom, C.comp_assoc (M.rightUnitor _).hom]
              dsimp only [C, M, uJ] at h2 ⊢
              rw [← h2]
            exact large_iso_inv_sq rI
              { hom := (V.pb uJ).map rK.hom
                inv := (V.pb uJ).map rK.inv
                hom_inv := by rw [← (V.pb uJ).map_comp, rK.hom_inv, (V.pb uJ).map_id]
                inv_hom := by rw [← (V.pb uJ).map_comp, rK.inv_hom, (V.pb uJ).map_id] }
              _ _ hfwd }
      hom_inv := mod_ext fun I x => ((MV.mon (prodCat I J)).rightUnitor _).hom_inv
      inv_hom := mod_ext fun I x => ((MV.mon (prodCat I J)).rightUnitor _).inv_hom }
  rightUnitor_nat := fun f => mod_ext fun I x => (MV.mon (prodCat I J)).rightUnitor_nat (f.app I x)
  pentagon := fun P Q R S => mod_ext fun I x =>
    (MV.mon (prodCat I J)).pentagon ((P.comp I).obj x) ((Q.comp I).obj x)
      ((R.comp I).obj x) ((S.comp I).obj x)
  triangle := fun P Q => mod_ext fun I x =>
    (MV.mon (prodCat I J)).triangle ((P.comp I).obj x) ((Q.comp I).obj x)

private theorem part1 :
    ∀ (X : SmallPrederivator) (V : LargePrederivator) (MV : MonPrederivStructureOn V)
      (J : SmallCat),
    Nonempty { M : MonStructureOn (internalHomCat X (shiftPrederiv V J)) //
      (∀ (P Q : PsdNat X (shiftPrederiv V J)) (I : SmallCat) (x : (X.cat I).Obj),
        ((M.tensorObj P Q).comp I).obj x =
          (MV.mon (prodCat I J)).tensorObj ((P.comp I).obj x) ((Q.comp I).obj x)) ∧
      (∀ (I : SmallCat) (x : (X.cat I).Obj),
        (M.unitObj.comp I).obj x = (MV.mon (prodCat I J)).unitObj) } :=
  fun X V MV J => ⟨⟨pwMonStructure X V MV J, fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩


/-! ### Part 2A: Day Convolution Construction on `[[X, VSet]]` -/

private theorem pointFunctor_unit_eq_id :
    pointFunctor (I := unitCat) PUnit.unit = CatFunctor.id unitCat := rfl

private theorem small_pb_id_map_eq {X : SmallMonPrederivator}
    {a b : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom a b) :
    (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b))
      ((X.pb (pointFunctor PUnit.unit)).map f) =
      (X.mcat unitCat).comp f (SmallCat.eqToHom (X.pb_id_obj unitCat a)) := by
  rw [pointFunctor_unit_eq_id, X.pb_id_map f, ← (X.mcat unitCat).comp_assoc,
      small_eqToHom_cancel_r, (X.mcat unitCat).id_comp]

private theorem small_pb_id_map_eq' {X : SmallMonPrederivator}
    {a b : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom a b) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor PUnit.unit)).map f)
      (SmallCat.eqToHom (X.pb_id_obj unitCat a).symm) =
      (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b).symm) f := by
  rw [pointFunctor_unit_eq_id, X.pb_id_map f, (X.mcat unitCat).comp_assoc,
      (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_r, (X.mcat unitCat).comp_id]

private theorem pbPointIso_nat_map (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) (i : I.Obj) {x y : (X.mcat K).Obj} (f : (X.mcat K).Hom x y) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb u).map f))
        (pbPointIso X u i x).hom =
      (X.mcat unitCat).comp (pbPointIso X u i y).hom
        ((X.pb (pointFunctor (u.obj i))).map f) := by
  have hcm := X.pb_comp_map u (pointFunctor i) f
  have haux : ∀ (F : CatFunctor unitCat K) (hc : CatFunctor.comp u (pointFunctor i) = F)
      (ex : (X.pb F).obj x = (X.pb (pointFunctor i)).obj ((X.pb u).obj x))
      (ey : (X.pb F).obj y = (X.pb (pointFunctor i)).obj ((X.pb u).obj y)),
      (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb u).map f)) (SmallCat.eqToHom ex) =
        (X.mcat unitCat).comp (SmallCat.eqToHom ey) ((X.pb F).map f) := by
    intro F hc ex ey; cases hc
    rw [hcm, ← (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_r, (X.mcat unitCat).id_comp]
  exact haux _
    (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
    _ _

private theorem pbPointIso_nat_2cell (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) {i₁ i₂ : I.Obj} (f₁ : I.Hom i₁ i₂) (x : (X.mcat K).Obj) :
    (X.mcat unitCat).comp (pbPointIso X u i₂ x).hom
        ((X.pb2 (pointNatTrans (I := K) (u.map f₁))).app x) =
      (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x))
        (pbPointIso X u i₁ x).hom := by
  have hw := X.pb2_whiskerL u (pointNatTrans f₁) x
  have haux : ∀ (F₁ F₂ : CatFunctor unitCat K)
      (hc₁ : CatFunctor.comp u (pointFunctor i₁) = F₁)
      (hc₂ : CatFunctor.comp u (pointFunctor i₂) = F₂)
      (η : CatNatTrans F₁ F₂)
      (hη : ∀ a, HEq (η.app a) (u.map f₁))
      (e₁ : (X.pb F₁).obj x = (X.pb (pointFunctor i₁)).obj ((X.pb u).obj x))
      (e₂ : (X.pb F₂).obj x = (X.pb (pointFunctor i₂)).obj ((X.pb u).obj x)),
      (X.mcat unitCat).comp (SmallCat.eqToHom e₂) ((X.pb2 η).app x) =
        (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x))
          (SmallCat.eqToHom e₁) := by
    intro F₁ F₂ hc₁ hc₂ η hη e₁ e₂
    cases hc₁; cases hc₂
    have hnt : η = CatNatTrans.whiskerL u (pointNatTrans f₁) := by
      cases η; dsimp only [CatNatTrans.whiskerL, pointNatTrans]
      congr 1; funext a; exact eq_of_heq (hη a)
    rw [hnt, hw, ← (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_r, (X.mcat unitCat).id_comp]
  exact haux _ _
    (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
    (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
    (pointNatTrans (I := K) (u.map f₁)) (fun _ => HEq.rfl) _ _

private theorem pbPointIso_inv_nat_2cell (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) {i₁ i₂ : I.Obj} (f₁ : I.Hom i₁ i₂) (x : (X.mcat K).Obj) :
    (X.mcat unitCat).comp (pbPointIso X u i₂ x).inv
        ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x)) =
      (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := K) (u.map f₁))).app x)
        (pbPointIso X u i₁ x).inv := by
  have h := pbPointIso_nat_2cell X u f₁ x
  have h1 := congrArg (fun k => (X.mcat unitCat).comp (pbPointIso X u i₂ x).inv
      ((X.mcat unitCat).comp k (pbPointIso X u i₁ x).inv)) h
  rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
      (pbPointIso X u i₂ x).hom_inv, (X.mcat unitCat).id_comp,
      (X.mcat unitCat).comp_assoc ((X.pb2 (pointNatTrans f₁)).app _),
      (pbPointIso X u i₁ x).inv_hom, (X.mcat unitCat).comp_id] at h1
  exact h1.symm

private theorem pbPointIso_id_step (X : SmallMonPrederivator) (I : SmallCat)
    (i : I.Obj) (x : (X.mcat I).Obj) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom (X.pb_id_obj I x)))
        (pbPointIso X (CatFunctor.id I) i x).hom =
      (X.mcat unitCat).id ((X.pb (pointFunctor i)).obj x) := by
  dsimp only [pbPointIso]
  have hstep : ∀ {p q : (X.mcat I).Obj} (eid : p = q)
      (ecomp : (X.pb (pointFunctor i)).obj q = (X.pb (pointFunctor i)).obj p),
      (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom eid))
        (SmallCat.eqToHom ecomp) = (X.mcat unitCat).id _ := by
    intro _ _ eid ecomp; cases eid; cases ecomp
    dsimp only [SmallCat.eqToHom]; rw [(X.pb (pointFunctor i)).map_id, (X.mcat unitCat).id_comp]
  exact hstep (X.pb_id_obj I x) _

private theorem pbPointIso_comp_step (X : SmallMonPrederivator) {I K L : SmallCat}
    (v : CatFunctor K L) (u : CatFunctor I K) (i : I.Obj) (x : (X.mcat L).Obj) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom (X.pb_comp_obj v u x)))
        (pbPointIso X (CatFunctor.comp v u) i x).hom =
      (X.mcat unitCat).comp (pbPointIso X u i ((X.pb v).obj x)).hom
        (pbPointIso X v (u.obj i) x).hom := by
  dsimp only [pbPointIso, CatFunctor.comp]
  have hstep : ∀ {p q : (X.mcat I).Obj} {a b : (X.mcat unitCat).Obj}
      (e1 : p = q) (e2 : a = (X.pb (pointFunctor i)).obj p)
      (e3 : b = (X.pb (pointFunctor i)).obj q) (e4 : a = b),
      (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom e1))
        (SmallCat.eqToHom e2) =
        (X.mcat unitCat).comp (SmallCat.eqToHom e3) (SmallCat.eqToHom e4) := by
    intro _ _ _ _ e1 e2 e3 e4; cases e1; cases e4; cases e2; cases e3
    dsimp only [SmallCat.eqToHom]; rw [(X.pb (pointFunctor i)).map_id, (X.mcat unitCat).id_comp]
  exact hstep _ _ _ _

private theorem pbPointIso_2cell_step (X : SmallMonPrederivator) {I K : SmallCat}
    {u v : CatFunctor I K} (α : CatNatTrans u v) (i : I.Obj) (x : (X.mcat K).Obj) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb2 α).app x))
        (pbPointIso X u i x).hom =
      (X.mcat unitCat).comp (pbPointIso X v i x).hom
        ((X.pb2 (pointNatTrans (α.app i))).app x) := by
  have hwr := X.pb2_whiskerR α (pointFunctor i) x
  have haux : ∀ (Fu Fv : CatFunctor unitCat K)
      (hcu : CatFunctor.comp u (pointFunctor i) = Fu)
      (hcv : CatFunctor.comp v (pointFunctor i) = Fv)
      (η : CatNatTrans Fu Fv)
      (hη : ∀ a, HEq (η.app a) (α.app i))
      (eu : (X.pb Fu).obj x = (X.pb (pointFunctor i)).obj ((X.pb u).obj x))
      (ev : (X.pb Fv).obj x = (X.pb (pointFunctor i)).obj ((X.pb v).obj x)),
      (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb2 α).app x))
          (SmallCat.eqToHom eu) =
        (X.mcat unitCat).comp (SmallCat.eqToHom ev) ((X.pb2 η).app x) := by
    intro Fu Fv hcu hcv η hη eu ev
    cases hcu; cases hcv
    have hnt : η = CatNatTrans.whiskerR α (pointFunctor i) := by
      cases η; dsimp only [CatNatTrans.whiskerR, pointFunctor]
      congr 1; funext a; exact eq_of_heq (hη a)
    rw [hnt, hwr, ← (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_r, (X.mcat unitCat).id_comp]
  exact haux _ _
    (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
    (by cases v with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
    (pointNatTrans (α.app i)) (fun _ => HEq.rfl) _ _

private structure DayRaw (X : SmallMonPrederivator)
    (P0 Q0 : (X.mcat unitCat).Obj → Type) (target : (X.mcat unitCat).Obj) : Type where
  x : (X.mcat unitCat).Obj
  y : (X.mcat unitCat).Obj
  p : P0 x
  q : Q0 y
  f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj x y) target

private inductive DayRel (X : SmallMonPrederivator)
    (P0 Q0 : (X.mcat unitCat).Obj → Type)
    (Pmap : ∀ {x x' : (X.mcat unitCat).Obj}, (X.mcat unitCat).Hom x x' → P0 x → P0 x')
    (Qmap : ∀ {y y' : (X.mcat unitCat).Obj}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y')
    (target : (X.mcat unitCat).Obj) :
    DayRaw X P0 Q0 target → DayRaw X P0 Q0 target → Prop where
  | actL {x x' y : (X.mcat unitCat).Obj} (α : (X.mcat unitCat).Hom x x')
      (p : P0 x) (q : Q0 y)
      (f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj x' y) target) :
      DayRel X P0 Q0 Pmap Qmap target
        ⟨x', y, Pmap α p, q, f⟩
        ⟨x, y, p, q, (X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom α ((X.mcat unitCat).id y))⟩
  | actR {x y y' : (X.mcat unitCat).Obj} (β : (X.mcat unitCat).Hom y y')
      (p : P0 x) (q : Q0 y)
      (f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj x y') target) :
      DayRel X P0 Q0 Pmap Qmap target
        ⟨x, y', p, Qmap β q, f⟩
        ⟨x, y, p, q, (X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β)⟩

private abbrev DayObj (X : SmallMonPrederivator)
    (P0 Q0 : (X.mcat unitCat).Obj → Type)
    (Pmap : ∀ {x x' : (X.mcat unitCat).Obj}, (X.mcat unitCat).Hom x x' → P0 x → P0 x')
    (Qmap : ∀ {y y' : (X.mcat unitCat).Obj}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y')
    (target : (X.mcat unitCat).Obj) : Type :=
  Quot (DayRel X P0 Q0 Pmap Qmap target)

private theorem dayObj_mk_eq_f {X : SmallMonPrederivator}
    {P0 Q0 : (X.mcat unitCat).Obj → Type}
    {Pmap : ∀ {x x'}, (X.mcat unitCat).Hom x x' → P0 x → P0 x'}
    {Qmap : ∀ {y y'}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y'}
    {target x y : (X.mcat unitCat).Obj} {p : P0 x} {q : Q0 y}
    {f₁ f₂ : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj x y) target}
    (h : f₁ = f₂) :
    (Quot.mk (DayRel X P0 Q0 Pmap Qmap target) ⟨x, y, p, q, f₁⟩ : DayObj X P0 Q0 Pmap Qmap target) =
      Quot.mk _ ⟨x, y, p, q, f₂⟩ := by
  cases h; rfl

private theorem dayObj_mk_eq_p {X : SmallMonPrederivator}
    {P0 Q0 : (X.mcat unitCat).Obj → Type}
    {Pmap : ∀ {x x'}, (X.mcat unitCat).Hom x x' → P0 x → P0 x'}
    {Qmap : ∀ {y y'}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y'}
    {target x y : (X.mcat unitCat).Obj} {p₁ p₂ : P0 x} {q : Q0 y}
    {f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj x y) target}
    (h : p₁ = p₂) :
    (Quot.mk (DayRel X P0 Q0 Pmap Qmap target) ⟨x, y, p₁, q, f⟩ : DayObj X P0 Q0 Pmap Qmap target) =
      Quot.mk _ ⟨x, y, p₂, q, f⟩ := by
  cases h; rfl

private theorem dayObj_mk_eq_q {X : SmallMonPrederivator}
    {P0 Q0 : (X.mcat unitCat).Obj → Type}
    {Pmap : ∀ {x x'}, (X.mcat unitCat).Hom x x' → P0 x → P0 x'}
    {Qmap : ∀ {y y'}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y'}
    {target x y : (X.mcat unitCat).Obj} {p : P0 x} {q₁ q₂ : Q0 y}
    {f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj x y) target}
    (h : q₁ = q₂) :
    (Quot.mk (DayRel X P0 Q0 Pmap Qmap target) ⟨x, y, p, q₁, f⟩ : DayObj X P0 Q0 Pmap Qmap target) =
      Quot.mk _ ⟨x, y, p, q₂, f⟩ := by
  cases h; rfl

private def dayPost {X : SmallMonPrederivator}
    {P0 Q0 : (X.mcat unitCat).Obj → Type}
    {Pmap : ∀ {x x'}, (X.mcat unitCat).Hom x x' → P0 x → P0 x'}
    {Qmap : ∀ {y y'}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y'}
    {t₁ t₂ : (X.mcat unitCat).Obj} (k : (X.mcat unitCat).Hom t₁ t₂) :
    DayObj X P0 Q0 Pmap Qmap t₁ → DayObj X P0 Q0 Pmap Qmap t₂ :=
  Quot.lift (fun r => Quot.mk _ ⟨r.x, r.y, r.p, r.q, (X.mcat unitCat).comp k r.f⟩)
    (by
      intro a b h
      cases h with
      | actL α p q f =>
        dsimp only
        rw [← (X.mcat unitCat).comp_assoc]
        exact Quot.sound (DayRel.actL α p q ((X.mcat unitCat).comp k f))
      | actR β p q f =>
        dsimp only
        rw [← (X.mcat unitCat).comp_assoc]
        exact Quot.sound (DayRel.actR β p q ((X.mcat unitCat).comp k f)))

private def dayBimap {X : SmallMonPrederivator}
    {P0 Q0 P1 Q1 : (X.mcat unitCat).Obj → Type}
    {P0map : ∀ {x x'}, (X.mcat unitCat).Hom x x' → P0 x → P0 x'}
    {Q0map : ∀ {y y'}, (X.mcat unitCat).Hom y y' → Q0 y → Q0 y'}
    {P1map : ∀ {x x'}, (X.mcat unitCat).Hom x x' → P1 x → P1 x'}
    {Q1map : ∀ {y y'}, (X.mcat unitCat).Hom y y' → Q1 y → Q1 y'}
    (ϕ : ∀ x, P0 x → P1 x) (ψ : ∀ y, Q0 y → Q1 y)
    (hϕ : ∀ {x x'} (α : (X.mcat unitCat).Hom x x') (p : P0 x), ϕ x' (P0map α p) = P1map α (ϕ x p))
    (hψ : ∀ {y y'} (β : (X.mcat unitCat).Hom y y') (q : Q0 y), ψ y' (Q0map β q) = Q1map β (ψ y q))
    {t₁ t₂ : (X.mcat unitCat).Obj} (k : (X.mcat unitCat).Hom t₁ t₂) :
    DayObj X P0 Q0 P0map Q0map t₁ → DayObj X P1 Q1 P1map Q1map t₂ :=
  Quot.lift (fun r => Quot.mk _ ⟨r.x, r.y, ϕ r.x r.p, ψ r.y r.q, (X.mcat unitCat).comp k r.f⟩)
    (by
      intro a b h
      cases h with
      | actL α p q f =>
        dsimp only
        rw [hϕ α p, ← (X.mcat unitCat).comp_assoc]
        exact Quot.sound (DayRel.actL α (ϕ _ p) (ψ _ q) ((X.mcat unitCat).comp k f))
      | actR β p q f =>
        dsimp only
        rw [hψ β q, ← (X.mcat unitCat).comp_assoc]
        exact Quot.sound (DayRel.actR β (ϕ _ p) (ψ _ q) ((X.mcat unitCat).comp k f)))

private def dayTensorComp (X : SmallMonPrederivator) (J : SmallCat)
    (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) :
    SmallToLargeFunctor (X.toSmallPrederivator.cat I)
      ((shiftPrederiv vSetLargePrederiv J).cat I) where
  obj := fun z =>
    { obj := fun ij =>
        DayObj X
          (fun x => ((P.comp unitCat).obj x).obj (PUnit.unit, ij.2))
          (fun y => ((Q.comp unitCat).obj y).obj (PUnit.unit, ij.2))
          (fun α p => ((P.comp unitCat).map α).app (PUnit.unit, ij.2) p)
          (fun β q => ((Q.comp unitCat).map β).app (PUnit.unit, ij.2) q)
          ((X.pb (pointFunctor ij.1)).obj z)
      map := fun {ij₁ ij₂} fg =>
        dayBimap
          (fun x p => ((P.comp unitCat).obj x).map (PUnit.unit, fg.2) p)
          (fun y q => ((Q.comp unitCat).obj y).map (PUnit.unit, fg.2) q)
          (fun α p => (((P.comp unitCat).map α).naturality (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) p))
          (fun β q => (((Q.comp unitCat).map β).naturality (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) q))
          ((X.pb2 (pointNatTrans fg.1)).app z)
      map_id := fun ij d => by
        induction d using Quot.ind with
        | _ r =>
          dsimp only [dayBimap]
          have hi : pointNatTrans (I.id ij.1) = CatNatTrans.id (pointFunctor ij.1) := rfl
          have hp := ((P.comp unitCat).obj r.x).map_id (PUnit.unit, ij.2) r.p
          have hq := ((Q.comp unitCat).obj r.y).map_id (PUnit.unit, ij.2) r.q
          have hf : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I.id ij.1))).app z) r.f = r.f := by
            rw [hi, X.pb2_id, (X.mcat unitCat).id_comp]
          exact congrArg (Quot.mk _) (by cases r; dsimp only [unitCat] at hp hq hf ⊢; rw [hp, hq, hf])
      map_comp := fun {ij₁ ij₂ ij₃} g f d => by
        dsimp only [DayObj] at d ⊢
        induction d using Quot.ind with
        | _ r =>
        dsimp only [dayBimap]
        have hi : pointNatTrans (I.comp g.1 f.1) =
            CatNatTrans.vcomp (pointNatTrans g.1) (pointNatTrans f.1) := rfl
        have hp := ((P.comp unitCat).obj r.x).map_comp
          (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (c := (PUnit.unit, ij₃.2))
          (PUnit.unit, g.2) (PUnit.unit, f.2) r.p
        have hq := ((Q.comp unitCat).obj r.y).map_comp
          (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (c := (PUnit.unit, ij₃.2))
          (PUnit.unit, g.2) (PUnit.unit, f.2) r.q
        have hf : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I.comp g.1 f.1))).app z) r.f =
            (X.mcat unitCat).comp ((X.pb2 (pointNatTrans g.1)).app z)
              ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans f.1)).app z) r.f) := by
          rw [hi, X.pb2_vcomp, (X.mcat unitCat).comp_assoc]
        exact congrArg (Quot.mk _) (by cases r; dsimp only [unitCat] at hp hq hf ⊢; rw [hp, hq, hf]) }
  map := fun {z₁ z₂} g =>
    { app := fun ij => dayPost ((X.pb (pointFunctor ij.1)).map g)
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only at d ⊢
        induction d using Quot.ind with
        | _ r =>
        dsimp only [dayPost, dayBimap]
        have hnat := (X.pb2 (pointNatTrans fg.1)).naturality g
        exact congrArg (Quot.mk _) (by
          cases r; dsimp only at hnat ⊢
          rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, hnat]) }
  map_id := fun z => setDiagHom_ext fun ij d => by
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      dsimp only [dayPost]
      exact congrArg (Quot.mk _) (by cases r; dsimp only; rw [(X.pb (pointFunctor ij.1)).map_id, (X.mcat unitCat).id_comp])
  map_comp := fun g f => setDiagHom_ext fun ij d => by
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact congrArg (Quot.mk _) (by cases r; dsimp only; rw [(X.pb (pointFunctor ij.1)).map_comp, (X.mcat unitCat).comp_assoc])

private def dayTensorPsIso (X : SmallMonPrederivator) (J : SmallCat)
    (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I K : SmallCat} (u : CatFunctor I K) (z : (X.toSmallPrederivator.cat K).Obj) :
    @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I)
      (((shiftPrederiv vSetLargePrederiv J).pb u).obj ((dayTensorComp X J P Q K).obj z))
      ((dayTensorComp X J P Q I).obj ((X.toSmallPrederivator.pb u).obj z)) where
  hom :=
    { app := fun ij => dayPost (pbPointIso X u ij.1 z).hom
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only [dayTensorComp, shiftPrederiv, vSetLargePrederiv] at d ⊢
        induction d using Quot.ind with
        | _ r =>
        dsimp only [dayPost, dayBimap]
        exact congrArg (Quot.mk _) (by
          cases r; dsimp only
          rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
              pbPointIso_nat_2cell X u fg.1 z]) }
  inv :=
    { app := fun ij => dayPost (pbPointIso X u ij.1 z).inv
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only [dayTensorComp, shiftPrederiv, vSetLargePrederiv] at d ⊢
        induction d using Quot.ind with
        | _ r =>
        dsimp only [dayPost, dayBimap]
        exact congrArg (Quot.mk _) (by
          cases r; dsimp only
          rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
              pbPointIso_inv_nat_2cell X u fg.1 z]) }
  hom_inv := setDiagHom_ext fun ij d => by
    dsimp only [dayTensorComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at d ⊢
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost]; exact congrArg (Quot.mk _) (by cases r; dsimp only; rw [← (X.mcat unitCat).comp_assoc, (pbPointIso X u ij.1 z).hom_inv, (X.mcat unitCat).id_comp])
  inv_hom := setDiagHom_ext fun ij d => by
    dsimp only [dayTensorComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at d ⊢
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost]; exact congrArg (Quot.mk _) (by cases r; dsimp only; rw [← (X.mcat unitCat).comp_assoc, (pbPointIso X u ij.1 z).inv_hom, (X.mcat unitCat).id_comp])

private def dayTensorObj (X : SmallMonPrederivator) (J : SmallCat)
    (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) where
  comp := dayTensorComp X J P Q
  psIso := dayTensorPsIso X J P Q
  psIso_nat := fun {I K} u {x y} f => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorComp, dayTensorPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at d ⊢
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost]
    exact congrArg (Quot.mk _) (by
      cases r; dsimp only
      rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, pbPointIso_nat_map X u ij.1 f])
  psIso_id := fun I x => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorComp, dayTensorPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at d ⊢
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost]; exact congrArg (Quot.mk _) (by cases r; dsimp only; rw [← (X.mcat unitCat).comp_assoc, pbPointIso_id_step X I ij.1 x, (X.mcat unitCat).id_comp])
  psIso_comp := fun {I K L} v u x => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorComp, dayTensorPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at d ⊢
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost]
    exact congrArg (Quot.mk _) (by
      cases r; dsimp only
      rw [← (X.mcat unitCat).comp_assoc, pbPointIso_comp_step X v u ij.1 x]
      exact congrArg (DayRaw.mk _ _ _ _) ((X.mcat unitCat).comp_assoc _ _ _))
  psIso_2cell := fun {I K} {u v} α x => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorComp, dayTensorPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodNatTrans, CatNatTrans.id] at d ⊢
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayPost, dayBimap]
    have hp : ((P.comp unitCat).obj r.x).map (PUnit.unit, J.id ij.2) r.p = r.p :=
      ((P.comp unitCat).obj r.x).map_id (PUnit.unit, ij.2) r.p
    have hq : ((Q.comp unitCat).obj r.y).map (PUnit.unit, J.id ij.2) r.q = r.q :=
      ((Q.comp unitCat).obj r.y).map_id (PUnit.unit, ij.2) r.q
    exact congrArg (Quot.mk _) (by
      cases r; dsimp only
      rw [hp, hq, ← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, pbPointIso_2cell_step X α ij.1 x])

private def dayTensorHom (X : SmallMonPrederivator) (J : SmallCat)
    {P₁ Q₁ P₂ Q₂ : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (α : Modification P₁ Q₁) (β : Modification P₂ Q₂) :
    Modification (dayTensorObj X J P₁ P₂) (dayTensorObj X J Q₁ Q₂) where
  app := fun I z =>
    { app := fun ij =>
        dayBimap
          (fun x p => (α.app unitCat x).app (PUnit.unit, ij.2) p)
          (fun y q => (β.app unitCat y).app (PUnit.unit, ij.2) q)
          (fun f p => congrArg (fun m => m.app (PUnit.unit, ij.2) p) (α.naturality unitCat f).symm)
          (fun g q => congrArg (fun m => m.app (PUnit.unit, ij.2) q) (β.naturality unitCat g).symm)
          ((X.mcat unitCat).id ((X.pb (pointFunctor ij.1)).obj z))
      naturality := fun {ij₁ ij₂} fg d => by
        induction d using Quot.ind with
        | _ r =>
        dsimp only [dayTensorObj, dayTensorComp, dayBimap]
        have hp := (α.app unitCat r.x).naturality (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) r.p
        have hq := (β.app unitCat r.y).naturality (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) r.q
        exact congrArg (Quot.mk _) (by
          cases r; dsimp only at hp hq ⊢
          rw [hp, hq, (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp]) }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij d => by
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayTensorObj, dayTensorComp, dayPost, dayBimap, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact congrArg (Quot.mk _) (by
      cases r; dsimp only; rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp])
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    induction d using Quot.ind with
        | _ r =>
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso, dayPost, dayBimap, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact congrArg (Quot.mk _) (by
      cases r; dsimp only; rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp])

private def dayUnitComp (X : SmallMonPrederivator) (J : SmallCat) (I : SmallCat) :
    SmallToLargeFunctor (X.toSmallPrederivator.cat I)
      ((shiftPrederiv vSetLargePrederiv J).cat I) where
  obj := fun z =>
    { obj := fun ij =>
        (X.mcat unitCat).Hom (X.mcat unitCat).unitObj ((X.pb (pointFunctor ij.1)).obj z)
      map := fun fg h => (X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) h
      map_id := fun ij h => by
        have hi : pointNatTrans (I.id ij.1) = CatNatTrans.id (pointFunctor ij.1) := rfl
        dsimp only; rw [hi, X.pb2_id, (X.mcat unitCat).id_comp]
      map_comp := fun g f h => by
        have hi : pointNatTrans (I.comp g.1 f.1) =
            CatNatTrans.vcomp (pointNatTrans g.1) (pointNatTrans f.1) := rfl
        dsimp only; rw [hi, X.pb2_vcomp, (X.mcat unitCat).comp_assoc] }
  map := fun f =>
    { app := fun ij h => (X.mcat unitCat).comp ((X.pb (pointFunctor ij.1)).map f) h
      naturality := fun fg h => by
        have hnat := (X.pb2 (pointNatTrans fg.1)).naturality f
        dsimp only at hnat ⊢
        rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, hnat] }
  map_id := fun z => setDiagHom_ext fun ij h => by
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    rw [(X.pb (pointFunctor ij.1)).map_id, (X.mcat unitCat).id_comp]
  map_comp := fun g f => setDiagHom_ext fun ij h => by
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    rw [(X.pb (pointFunctor ij.1)).map_comp, (X.mcat unitCat).comp_assoc]

private def dayUnitPsIso (X : SmallMonPrederivator) (J : SmallCat)
    {I K : SmallCat} (u : CatFunctor I K) (z : (X.toSmallPrederivator.cat K).Obj) :
    @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I)
      (((shiftPrederiv vSetLargePrederiv J).pb u).obj ((dayUnitComp X J K).obj z))
      ((dayUnitComp X J I).obj ((X.toSmallPrederivator.pb u).obj z)) where
  hom :=
    { app := fun ij h => (X.mcat unitCat).comp (pbPointIso X u ij.1 z).hom h
      naturality := fun fg h => by
        dsimp only [dayUnitComp, shiftPrederiv, vSetLargePrederiv] at h ⊢
        rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
            pbPointIso_nat_2cell X u fg.1 z] }
  inv :=
    { app := fun ij h => (X.mcat unitCat).comp (pbPointIso X u ij.1 z).inv h
      naturality := fun fg h => by
        dsimp only [dayUnitComp, shiftPrederiv, vSetLargePrederiv] at h ⊢
        rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
            pbPointIso_inv_nat_2cell X u fg.1 z] }
  hom_inv := setDiagHom_ext fun ij h => by
    dsimp only [dayUnitComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, (pbPointIso X u ij.1 z).hom_inv, (X.mcat unitCat).id_comp]
  inv_hom := setDiagHom_ext fun ij h => by
    dsimp only [dayUnitComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, (pbPointIso X u ij.1 z).inv_hom, (X.mcat unitCat).id_comp]

private def dayUnitObj (X : SmallMonPrederivator) (J : SmallCat) :
    PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) where
  comp := dayUnitComp X J
  psIso := dayUnitPsIso X J
  psIso_nat := fun {I K} u {_ _} f => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitComp, dayUnitPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, pbPointIso_nat_map X u ij.1 f]
  psIso_id := fun I x => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitComp, dayUnitPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, pbPointIso_id_step X I ij.1 x, (X.mcat unitCat).id_comp]
  psIso_comp := fun {I K L} v u x => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitComp, dayUnitPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, pbPointIso_comp_step X v u ij.1 x]
    exact (X.mcat unitCat).comp_assoc _ _ _
  psIso_2cell := fun {I K} {u v} α x => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitComp, dayUnitPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodNatTrans, CatNatTrans.id] at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, pbPointIso_2cell_step X α ij.1 x]


/-! ### Part 2B: Reusable `PsdNat` Point-Iso Lemmas & Day Monoidal Coherence -/

private theorem psdNat_psIso_inv_hom {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I K : SmallCat} (u : CatFunctor I K) (z : (X.mcat K).Obj) (ij : (prodCat I J).Obj)
    (a : ((P.comp K).obj z).obj (u.obj ij.1, ij.2)) :
    (P.psIso u z).inv.app ij ((P.psIso u z).hom.app ij a) = a :=
  congrArg (fun m => m.app ij a) (P.psIso u z).hom_inv

private theorem psdNat_psIso_hom_inv {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I K : SmallCat} (u : CatFunctor I K) (z : (X.mcat K).Obj) (ij : (prodCat I J).Obj)
    (b : ((P.comp I).obj ((X.pb u).obj z)).obj ij) :
    (P.psIso u z).hom.app ij ((P.psIso u z).inv.app ij b) = b :=
  congrArg (fun m => m.app ij b) (P.psIso u z).inv_hom

private theorem psdNat_psIso_inv_map_point {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I : SmallCat} (i : I.Obj) (j : J.Obj) {x y : (X.mcat I).Obj} (f : (X.mcat I).Hom x y)
    (b : ((P.comp unitCat).obj ((X.pb (pointFunctor i)).obj x)).obj (PUnit.unit, j)) :
    ((P.comp I).map f).app (i, j) ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) b) =
      (P.psIso (pointFunctor i) y).inv.app (PUnit.unit, j)
        (((P.comp unitCat).map ((X.pb (pointFunctor i)).map f)).app (PUnit.unit, j) b) := by
  have hn := congrArg (fun m => m.app (PUnit.unit, j) ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) b))
    (P.psIso_nat (pointFunctor i) f)
  dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hn
  rw [psdNat_psIso_hom_inv P (pointFunctor i) x (PUnit.unit, j) b] at hn
  have h2 := congrArg ((P.psIso (pointFunctor i) y).inv.app (PUnit.unit, j)) hn
  rw [psdNat_psIso_inv_hom P (pointFunctor i) y (PUnit.unit, j)] at h2
  exact h2.symm

private theorem psdNat_psIso_hom_map_point {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I : SmallCat} (i : I.Obj) (j : J.Obj) {x y : (X.mcat I).Obj} (f : (X.mcat I).Hom x y)
    (a : ((P.comp I).obj x).obj (i, j)) :
    (P.psIso (pointFunctor i) y).hom.app (PUnit.unit, j) (((P.comp I).map f).app (i, j) a) =
      ((P.comp unitCat).map ((X.pb (pointFunctor i)).map f)).app (PUnit.unit, j)
        ((P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) a) := by
  have hn := congrArg (fun m => m.app (PUnit.unit, j) a) (P.psIso_nat (pointFunctor i) f)
  dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hn
  exact hn.symm

private theorem psdNat_psIso_point_nat2 {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I : SmallCat} (z : (X.mcat I).Obj) {ij₁ ij₂ : (prodCat I J).Obj}
    (fg : (prodCat I J).Hom ij₁ ij₂)
    (b : ((P.comp unitCat).obj ((X.pb (pointFunctor ij₁.1)).obj z)).obj (PUnit.unit, ij₁.2)) :
    ((P.comp I).obj z).map fg ((P.psIso (pointFunctor ij₁.1) z).inv.app (PUnit.unit, ij₁.2) b) =
      (P.psIso (pointFunctor ij₂.1) z).inv.app (PUnit.unit, ij₂.2)
        (((P.comp unitCat).map ((X.pb2 (pointNatTrans fg.1)).app z)).app (PUnit.unit, ij₂.2)
          (((P.comp unitCat).obj ((X.pb (pointFunctor ij₁.1)).obj z)).map (PUnit.unit, fg.2) b)) := by
  rcases ij₁ with ⟨i₁, j₁⟩
  rcases ij₂ with ⟨i₂, j₂⟩
  rcases fg with ⟨f, g⟩
  have h2 : ((P.comp unitCat).map ((X.pb2 (pointNatTrans f)).app z)).app (PUnit.unit, j₂)
      ((P.psIso (pointFunctor i₁) z).hom.app (PUnit.unit, j₂)
        (((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g)
          ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b))) =
      (P.psIso (pointFunctor i₂) z).hom.app (PUnit.unit, j₂)
        (((P.comp I).obj z).map (a := (i₁, j₂)) (b := (i₂, j₂)) (f, J.id j₂)
          (((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g)
            ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b))) :=
    congrArg (fun m => m.app (PUnit.unit, j₂)
      (((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g)
        ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b)))
      (P.psIso_2cell (pointNatTrans f) z)
  have hnat : ((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g)
        ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b) =
      (P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₂)
        (((P.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj z)).map (PUnit.unit, g) b) :=
    (P.psIso (pointFunctor i₁) z).inv.naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) b
  have hL : (P.psIso (pointFunctor i₁) z).hom.app (PUnit.unit, j₂)
        (((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g)
          ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b)) =
      ((P.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj z)).map (PUnit.unit, g) b :=
    (congrArg ((P.psIso (pointFunctor i₁) z).hom.app (PUnit.unit, j₂)) hnat).trans
      (psdNat_psIso_hom_inv P (pointFunctor i₁) z (PUnit.unit, j₂) _)
  have hcomp : ((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g)
        ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b) =
      ((P.comp I).obj z).map (a := (i₁, j₂)) (b := (i₂, j₂)) (f, J.id j₂)
        (((P.comp I).obj z).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g)
          ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b)) := by
    have hc := ((P.comp I).obj z).map_comp
      (a := (i₁, j₁)) (b := (i₁, j₂)) (c := (i₂, j₂))
      (f, J.id j₂) (I.id i₁, g) ((P.psIso (pointFunctor i₁) z).inv.app (PUnit.unit, j₁) b)
    dsimp only [prodCat] at hc
    rw [I.comp_id, J.id_comp] at hc
    exact hc
  have h2' := (congrArg (((P.comp unitCat).map ((X.pb2 (pointNatTrans f)).app z)).app (PUnit.unit, j₂)) hL.symm).trans
    (h2.trans (congrArg ((P.psIso (pointFunctor i₂) z).hom.app (PUnit.unit, j₂)) hcomp.symm))
  have h3 := congrArg ((P.psIso (pointFunctor i₂) z).inv.app (PUnit.unit, j₂)) h2'
  exact ((psdNat_psIso_inv_hom P (pointFunctor i₂) z (PUnit.unit, j₂) _).symm.trans h3.symm)

private theorem psdNat_psIso_point_comp {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    {I K : SmallCat} (u : CatFunctor I K) (z : (X.mcat K).Obj) (ij : (prodCat I J).Obj)
    (b : ((P.comp unitCat).obj ((X.pb (pointFunctor (u.obj ij.1))).obj z)).obj (PUnit.unit, ij.2)) :
    (P.psIso (pointFunctor ij.1) ((X.pb u).obj z)).inv.app (PUnit.unit, ij.2)
      (((P.comp unitCat).map (pbPointIso X u ij.1 z).hom).app (PUnit.unit, ij.2) b) =
      (P.psIso u z).hom.app ij ((P.psIso (pointFunctor (u.obj ij.1)) z).inv.app (PUnit.unit, ij.2) b) := by
  have hc : CatFunctor.comp u (pointFunctor ij.1) = pointFunctor (u.obj ij.1) := by
    cases u with
    | mk obj map map_id map_comp =>
      dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext a b f; exact map_id ij.1
  have haux : ∀ (F : CatFunctor unitCat K) (hF : CatFunctor.comp u (pointFunctor ij.1) = F)
      (e : (X.pb F).obj z = (X.pb (pointFunctor ij.1)).obj ((X.pb u).obj z))
      (b' : ((P.comp unitCat).obj ((X.pb F).obj z)).obj (PUnit.unit, ij.2)),
      (P.psIso (pointFunctor ij.1) ((X.pb u).obj z)).inv.app (PUnit.unit, ij.2)
        (((P.comp unitCat).map (SmallCat.eqToHom e)).app (PUnit.unit, ij.2) b') =
      (P.psIso u z).hom.app ij
        (Eq.mp (congrArg (fun G => ((P.comp K).obj z).obj (G.obj PUnit.unit, ij.2)) hF.symm)
          ((P.psIso F z).inv.app (PUnit.unit, ij.2) b')) := by
    intro F hF e b'; cases hF
    have hpc := congrArg (fun m => m.app (PUnit.unit, ij.2)
        ((P.psIso (CatFunctor.comp u (pointFunctor ij.1)) z).inv.app (PUnit.unit, ij.2) b'))
      (P.psIso_comp u (pointFunctor ij.1) z)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at hpc
    rw [psdNat_psIso_hom_inv P (CatFunctor.comp u (pointFunctor ij.1)) z (PUnit.unit, ij.2) b'] at hpc
    have h2 := congrArg ((P.psIso (pointFunctor ij.1) ((X.pb u).obj z)).inv.app (PUnit.unit, ij.2)) hpc
    rw [psdNat_psIso_inv_hom P (pointFunctor ij.1) ((X.pb u).obj z) (PUnit.unit, ij.2)] at h2
    exact h2
  exact haux _ hc _ b

private theorem psdNat_psIso_unit_id {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (x : (X.mcat unitCat).Obj) (j : J.Obj) (p : ((P.comp unitCat).obj x).obj (PUnit.unit, j)) :
    ((P.comp unitCat).map (SmallCat.eqToHom (X.pb_id_obj unitCat x))).app (PUnit.unit, j)
      ((P.psIso (pointFunctor (I := unitCat) PUnit.unit) x).hom.app (PUnit.unit, j) p) = p := by
  have h := congrArg (fun m => m.app (PUnit.unit, j) p) (P.psIso_id unitCat x)
  dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at h
  exact h

private theorem psdNat_psIso_unit_id_inv {X : SmallMonPrederivator} {J : SmallCat}
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (x : (X.mcat unitCat).Obj) (j : J.Obj)
    (b : ((P.comp unitCat).obj ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj x)).obj (PUnit.unit, j)) :
    (P.psIso (pointFunctor (I := unitCat) PUnit.unit) x).inv.app (PUnit.unit, j) b =
      ((P.comp unitCat).map (SmallCat.eqToHom (X.pb_id_obj unitCat x))).app (PUnit.unit, j) b := by
  have h := psdNat_psIso_unit_id P x j
    ((P.psIso (pointFunctor (I := unitCat) PUnit.unit) x).inv.app (PUnit.unit, j) b)
  rw [psdNat_psIso_hom_inv P (pointFunctor (I := unitCat) PUnit.unit) x (PUnit.unit, j) b] at h
  exact h.symm

/-! #### Pure Monoidal-Category Morphism Identities for Day Coherence -/

private theorem mon_assoc_inv_nat {M : MonSmallCat} {a₁ b₁ a₂ b₂ a₃ b₃ : M.Obj}
    (f : M.Hom a₁ b₁) (g : M.Hom a₂ b₂) (h : M.Hom a₃ b₃) :
    M.comp (M.assoc b₁ b₂ b₃).inv (M.tensorHom f (M.tensorHom g h)) =
      M.comp (M.tensorHom (M.tensorHom f g) h) (M.assoc a₁ a₂ a₃).inv := by
  have h1 := congrArg (fun k => M.comp (M.assoc b₁ b₂ b₃).inv (M.comp k (M.assoc a₁ a₂ a₃).inv))
    (M.assoc_nat f g h)
  rw [M.comp_assoc (M.tensorHom f _), (M.assoc a₁ a₂ a₃).inv_hom, M.comp_id,
      ← M.comp_assoc (M.assoc b₁ b₂ b₃).inv, ← M.comp_assoc (M.assoc b₁ b₂ b₃).inv,
      (M.assoc b₁ b₂ b₃).hom_inv, M.id_comp] at h1
  exact h1

private theorem mon_leftUnitor_inv_nat {M : MonSmallCat} {a b : M.Obj} (f : M.Hom a b) :
    M.comp (M.leftUnitor b).inv f = M.comp (M.tensorHom (M.id M.unitObj) f) (M.leftUnitor a).inv := by
  have h1 := congrArg (fun k => M.comp (M.leftUnitor b).inv (M.comp k (M.leftUnitor a).inv))
    (M.leftUnitor_nat f)
  rw [M.comp_assoc f, (M.leftUnitor a).inv_hom, M.comp_id,
      ← M.comp_assoc (M.leftUnitor b).inv, ← M.comp_assoc (M.leftUnitor b).inv,
      (M.leftUnitor b).hom_inv, M.id_comp] at h1
  exact h1

private theorem mon_rightUnitor_inv_nat {M : MonSmallCat} {a b : M.Obj} (f : M.Hom a b) :
    M.comp (M.rightUnitor b).inv f = M.comp (M.tensorHom f (M.id M.unitObj)) (M.rightUnitor a).inv := by
  have h1 := congrArg (fun k => M.comp (M.rightUnitor b).inv (M.comp k (M.rightUnitor a).inv))
    (M.rightUnitor_nat f)
  rw [M.comp_assoc f, (M.rightUnitor a).inv_hom, M.comp_id,
      ← M.comp_assoc (M.rightUnitor b).inv, ← M.comp_assoc (M.rightUnitor b).inv,
      (M.rightUnitor b).hom_inv, M.id_comp] at h1
  exact h1

private theorem mon_triangle_inv {M : MonSmallCat} (a b : M.Obj) :
    M.comp (M.assoc a M.unitObj b).inv (M.tensorHom (M.id a) (M.leftUnitor b).inv) =
      M.tensorHom (M.rightUnitor a).inv (M.id b) := by
  have h1 := congrArg (fun k => M.comp (M.assoc a M.unitObj b).inv
    (M.comp (M.tensorHom (M.id a) (M.leftUnitor b).inv) k)) (M.triangle a b)
  rw [← M.comp_assoc (M.tensorHom (M.id a) _), ← M.tensor_comp, M.id_comp,
      (M.leftUnitor b).hom_inv, M.tensor_id, M.id_comp,
      (M.assoc a M.unitObj b).hom_inv] at h1
  have h2 := congrArg (fun k => M.comp k (M.tensorHom (M.rightUnitor a).inv (M.id b))) h1
  rw [M.id_comp, M.comp_assoc, M.comp_assoc, ← M.tensor_comp,
      (M.rightUnitor a).inv_hom, M.id_comp, M.tensor_id, M.comp_id] at h2
  exact h2.symm

private theorem mon_tensorHom_comp_id {M : MonSmallCat} {a b c d : M.Obj}
    (g : M.Hom b c) (f : M.Hom a b) :
    M.tensorHom (M.comp g f) (M.id d) = M.comp (M.tensorHom g (M.id d)) (M.tensorHom f (M.id d)) := by
  rw [← M.tensor_comp, M.id_comp]

private theorem mon_tensorHom_id_comp {M : MonSmallCat} {a b c d : M.Obj}
    (g : M.Hom c d) (f : M.Hom b c) :
    M.tensorHom (M.id a) (M.comp g f) = M.comp (M.tensorHom (M.id a) g) (M.tensorHom (M.id a) f) := by
  rw [← M.tensor_comp, M.id_comp]

private theorem mon_eqToHom_cancel_r {M : MonSmallCat} {a b : M.Obj} (h : a = b) :
    M.comp (SmallCat.eqToHom h) (SmallCat.eqToHom h.symm) = M.id b :=
  small_eqToHom_cancel_r (C := M.toSmallCat) h

private theorem mon_eqToHom_cancel_l {M : MonSmallCat} {a b : M.Obj} (h : a = b) :
    M.comp (SmallCat.eqToHom h.symm) (SmallCat.eqToHom h) = M.id a :=
  small_eqToHom_cancel_l (C := M.toSmallCat) h

private theorem mon_eqToHom_cancel_l_comp {M : MonSmallCat} {a b c : M.Obj} (h : a = b) (f : M.Hom c a) :
    M.comp (SmallCat.eqToHom h.symm) (M.comp (SmallCat.eqToHom h) f) = f := by
  rw [← M.comp_assoc, mon_eqToHom_cancel_l, M.id_comp]

private theorem small_pb_id_map_comp_eq (X : SmallMonPrederivator) {w₁ w₂ a : (X.mcat unitCat).Obj}
    (γ : (X.mcat unitCat).Hom w₁ w₂) (f : (X.mcat unitCat).Hom a ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj w₁)) :
    (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂))
      ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map γ) f) =
    (X.mcat unitCat).comp γ ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) f) :=
  ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
    ((congrArg (fun m => (X.mcat unitCat).comp m f) (small_pb_id_map_eq γ)).trans
      ((X.mcat unitCat).comp_assoc _ _ _))

private theorem mon_tensorHom_swap {M : MonSmallCat} {a₁ b₁ a₂ b₂ : M.Obj}
    (f : M.Hom a₁ b₁) (g : M.Hom a₂ b₂) :
    M.comp (M.tensorHom (M.id b₁) g) (M.tensorHom f (M.id a₂)) =
      M.comp (M.tensorHom f (M.id b₂)) (M.tensorHom (M.id a₁) g) := by
  rw [← M.tensor_comp, ← M.tensor_comp, M.id_comp, M.comp_id, M.comp_id, M.id_comp]

private theorem mon_pentagon_day_hom {M : MonSmallCat} {z w₁ w₂ a₀ b₀ c₀ d₀ : M.Obj}
    (f₁ : M.Hom (M.tensorObj w₁ d₀) z)
    (g₂ : M.Hom (M.tensorObj w₂ c₀) w₁)
    (g₃ : M.Hom (M.tensorObj a₀ b₀) w₂) :
    M.comp (M.comp f₁ (M.comp (M.tensorHom (M.comp g₂ (M.comp (M.tensorHom g₃ (M.id c₀)) (M.assoc a₀ b₀ c₀).inv))
        (M.id d₀)) (M.assoc a₀ (M.tensorObj b₀ c₀) d₀).inv))
      (M.tensorHom (M.id a₀) (M.assoc b₀ c₀ d₀).inv) =
    M.comp (M.comp f₁ (M.comp (M.tensorHom g₂ (M.id d₀)) (M.assoc w₂ c₀ d₀).inv))
      (M.comp (M.tensorHom g₃ (M.id (M.tensorObj c₀ d₀))) (M.assoc a₀ b₀ (M.tensorObj c₀ d₀)).inv) := by
  have hp := M.op.pentagon a₀ b₀ c₀ d₀
  dsimp only [MonSmallCat.op] at hp
  have hnat := mon_assoc_inv_nat g₃ (M.id c₀) (M.id d₀)
  rw [M.tensor_id] at hnat
  calc
    M.comp (M.comp f₁ (M.comp (M.tensorHom (M.comp g₂ (M.comp (M.tensorHom g₃ (M.id c₀)) (M.assoc a₀ b₀ c₀).inv))
        (M.id d₀)) (M.assoc a₀ (M.tensorObj b₀ c₀) d₀).inv))
      (M.tensorHom (M.id a₀) (M.assoc b₀ c₀ d₀).inv)
      = M.comp f₁ (M.comp (M.tensorHom (M.comp g₂ (M.comp (M.tensorHom g₃ (M.id c₀)) (M.assoc a₀ b₀ c₀).inv)) (M.id d₀))
          (M.comp (M.assoc a₀ (M.tensorObj b₀ c₀) d₀).inv (M.tensorHom (M.id a₀) (M.assoc b₀ c₀ d₀).inv))) := by
        rw [M.comp_assoc f₁, M.comp_assoc (M.tensorHom _ (M.id d₀))]
    _ = M.comp f₁ (M.comp (M.tensorHom g₂ (M.id d₀))
          (M.comp (M.tensorHom (M.tensorHom g₃ (M.id c₀)) (M.id d₀))
            (M.comp (M.tensorHom (M.assoc a₀ b₀ c₀).inv (M.id d₀))
              (M.comp (M.assoc a₀ (M.tensorObj b₀ c₀) d₀).inv (M.tensorHom (M.id a₀) (M.assoc b₀ c₀ d₀).inv))))) := by
        rw [mon_tensorHom_comp_id g₂, mon_tensorHom_comp_id (M.tensorHom g₃ (M.id c₀)),
            M.comp_assoc (M.tensorHom g₂ (M.id d₀)),
            M.comp_assoc (M.tensorHom (M.tensorHom g₃ (M.id c₀)) (M.id d₀))]
    _ = M.comp f₁ (M.comp (M.tensorHom g₂ (M.id d₀))
          (M.comp (M.tensorHom (M.tensorHom g₃ (M.id c₀)) (M.id d₀))
            (M.comp (M.assoc (M.tensorObj a₀ b₀) c₀ d₀).inv (M.assoc a₀ b₀ (M.tensorObj c₀ d₀)).inv))) := by
        rw [← M.comp_assoc (M.tensorHom (M.assoc a₀ b₀ c₀).inv (M.id d₀)), hp]
    _ = M.comp f₁ (M.comp (M.tensorHom g₂ (M.id d₀))
          (M.comp (M.assoc w₂ c₀ d₀).inv
            (M.comp (M.tensorHom g₃ (M.id (M.tensorObj c₀ d₀))) (M.assoc a₀ b₀ (M.tensorObj c₀ d₀)).inv))) := by
        rw [← M.comp_assoc (M.tensorHom (M.tensorHom g₃ (M.id c₀)) (M.id d₀)), ← hnat,
            M.comp_assoc (M.assoc w₂ c₀ d₀).inv]
    _ = M.comp (M.comp f₁ (M.comp (M.tensorHom g₂ (M.id d₀)) (M.assoc w₂ c₀ d₀).inv))
          (M.comp (M.tensorHom g₃ (M.id (M.tensorObj c₀ d₀))) (M.assoc a₀ b₀ (M.tensorObj c₀ d₀)).inv) := by
        rw [← M.comp_assoc (M.tensorHom g₂ (M.id d₀)), ← M.comp_assoc f₁]

private theorem mon_triangle_day_hom {M : MonSmallCat} {z w a₀ u₀ b₀ : M.Obj}
    (f₁ : M.Hom (M.tensorObj w b₀) z)
    (g₂ : M.Hom (M.tensorObj a₀ u₀) w)
    (α' : M.Hom M.unitObj u₀) :
    M.comp (M.comp f₁ (M.comp (M.tensorHom g₂ (M.id b₀)) (M.assoc a₀ u₀ b₀).inv))
      (M.tensorHom (M.id a₀) (M.comp (M.tensorHom α' (M.id b₀)) (M.leftUnitor b₀).inv)) =
    M.comp f₁ (M.tensorHom (M.comp g₂ (M.comp (M.tensorHom (M.id a₀) α') (M.rightUnitor a₀).inv)) (M.id b₀)) := by
  have hnat := mon_assoc_inv_nat (M.id a₀) α' (M.id b₀)
  calc
    M.comp (M.comp f₁ (M.comp (M.tensorHom g₂ (M.id b₀)) (M.assoc a₀ u₀ b₀).inv))
      (M.tensorHom (M.id a₀) (M.comp (M.tensorHom α' (M.id b₀)) (M.leftUnitor b₀).inv))
      = M.comp f₁ (M.comp (M.tensorHom g₂ (M.id b₀))
          (M.comp (M.comp (M.assoc a₀ u₀ b₀).inv (M.tensorHom (M.id a₀) (M.tensorHom α' (M.id b₀))))
            (M.tensorHom (M.id a₀) (M.leftUnitor b₀).inv))) := by
        rw [mon_tensorHom_id_comp (M.tensorHom α' (M.id b₀)),
            M.comp_assoc f₁, M.comp_assoc (M.tensorHom g₂ (M.id b₀)),
            ← M.comp_assoc (M.assoc a₀ u₀ b₀).inv]
    _ = M.comp f₁ (M.comp (M.tensorHom g₂ (M.id b₀))
          (M.comp (M.tensorHom (M.tensorHom (M.id a₀) α') (M.id b₀))
            (M.comp (M.assoc a₀ M.unitObj b₀).inv (M.tensorHom (M.id a₀) (M.leftUnitor b₀).inv)))) := by
        rw [hnat, M.comp_assoc (M.tensorHom (M.tensorHom (M.id a₀) α') (M.id b₀))]
    _ = M.comp f₁ (M.comp (M.tensorHom g₂ (M.id b₀))
          (M.comp (M.tensorHom (M.tensorHom (M.id a₀) α') (M.id b₀))
            (M.tensorHom (M.rightUnitor a₀).inv (M.id b₀)))) := by
        rw [mon_triangle_inv a₀ b₀]
    _ = M.comp f₁ (M.tensorHom (M.comp g₂ (M.comp (M.tensorHom (M.id a₀) α') (M.rightUnitor a₀).inv)) (M.id b₀)) := by
        rw [← mon_tensorHom_comp_id (M.tensorHom (M.id a₀) α'), ← mon_tensorHom_comp_id g₂]

/-! #### Day Associator -/

private theorem mon_day_assoc_stepL {M : MonSmallCat} {z z_eq r_x r_y x₁ x₂ y : M.Obj}
    (f : M.Hom (M.tensorObj r_x r_y) z) (e : M.Hom z_eq r_x)
    (g : M.Hom (M.tensorObj x₂ y) z_eq) (α : M.Hom x₁ x₂) :
    M.comp f (M.comp (M.tensorHom (M.comp e (M.comp g (M.tensorHom α (M.id y)))) (M.id r_y))
      (M.assoc x₁ y r_y).inv) =
    M.comp (M.comp f (M.comp (M.tensorHom (M.comp e g) (M.id r_y)) (M.assoc x₂ y r_y).inv))
      (M.tensorHom α (M.id (M.tensorObj y r_y))) := by
  have hnat := mon_assoc_inv_nat α (M.id y) (M.id r_y)
  rw [M.tensor_id] at hnat
  have h0 : M.comp e (M.comp g (M.tensorHom α (M.id y))) = M.comp (M.comp e g) (M.tensorHom α (M.id y)) :=
    (M.comp_assoc e g _).symm
  rw [h0, mon_tensorHom_comp_id (M.comp e g), M.comp_assoc (M.tensorHom (M.comp e g) (M.id r_y)),
      ← hnat, ← M.comp_assoc (M.tensorHom (M.comp e g) (M.id r_y)), ← M.comp_assoc f]

private theorem mon_day_assoc_stepR {M : MonSmallCat} {z z_eq r_x r_y x y₁ y₂ : M.Obj}
    (f : M.Hom (M.tensorObj r_x r_y) z) (e : M.Hom z_eq r_x)
    (g : M.Hom (M.tensorObj x y₂) z_eq) (β : M.Hom y₁ y₂) :
    M.comp f (M.comp (M.tensorHom (M.comp e (M.comp g (M.tensorHom (M.id x) β))) (M.id r_y))
      (M.assoc x y₁ r_y).inv) =
    M.comp (M.comp f (M.comp (M.tensorHom (M.comp e g) (M.id r_y)) (M.assoc x y₂ r_y).inv))
      (M.tensorHom (M.id x) (M.tensorHom β (M.id r_y))) := by
  have hnat := mon_assoc_inv_nat (M.id x) β (M.id r_y)
  have h0 : M.comp e (M.comp g (M.tensorHom (M.id x) β)) = M.comp (M.comp e g) (M.tensorHom (M.id x) β) :=
    (M.comp_assoc e g _).symm
  rw [h0, mon_tensorHom_comp_id (M.comp e g), M.comp_assoc (M.tensorHom (M.comp e g) (M.id r_y)),
      ← hnat, ← M.comp_assoc (M.tensorHom (M.comp e g) (M.id r_y)), ← M.comp_assoc f]

private theorem mon_day_assoc_inv_stepL {M : MonSmallCat} {z z_eq r_x r_y y₁ y₂ c : M.Obj}
    (f : M.Hom (M.tensorObj r_x r_y) z) (e : M.Hom z_eq r_y)
    (g : M.Hom (M.tensorObj y₂ c) z_eq) (α : M.Hom y₁ y₂) :
    M.comp f (M.comp (M.tensorHom (M.id r_x) (M.comp e (M.comp g (M.tensorHom α (M.id c)))))
      (M.assoc r_x y₁ c).hom) =
    M.comp (M.comp f (M.comp (M.tensorHom (M.id r_x) (M.comp e g)) (M.assoc r_x y₂ c).hom))
      (M.tensorHom (M.tensorHom (M.id r_x) α) (M.id c)) := by
  have hnat := M.assoc_nat (M.id r_x) α (M.id c)
  have h0 : M.comp e (M.comp g (M.tensorHom α (M.id c))) = M.comp (M.comp e g) (M.tensorHom α (M.id c)) :=
    (M.comp_assoc e g _).symm
  rw [h0, mon_tensorHom_id_comp (M.comp e g), M.comp_assoc (M.tensorHom (M.id r_x) (M.comp e g)),
      hnat, ← M.comp_assoc (M.tensorHom (M.id r_x) (M.comp e g)), ← M.comp_assoc f]

private theorem mon_day_assoc_inv_stepR {M : MonSmallCat} {z z_eq r_x r_y y c₁ c₂ : M.Obj}
    (f : M.Hom (M.tensorObj r_x r_y) z) (e : M.Hom z_eq r_y)
    (g : M.Hom (M.tensorObj y c₂) z_eq) (β : M.Hom c₁ c₂) :
    M.comp f (M.comp (M.tensorHom (M.id r_x) (M.comp e (M.comp g (M.tensorHom (M.id y) β))))
      (M.assoc r_x y c₁).hom) =
    M.comp (M.comp f (M.comp (M.tensorHom (M.id r_x) (M.comp e g)) (M.assoc r_x y c₂).hom))
      (M.tensorHom (M.id (M.tensorObj r_x y)) β) := by
  have hnat := M.assoc_nat (M.id r_x) (M.id y) β
  rw [M.tensor_id] at hnat
  have h0 : M.comp e (M.comp g (M.tensorHom (M.id y) β)) = M.comp (M.comp e g) (M.tensorHom (M.id y) β) :=
    (M.comp_assoc e g _).symm
  rw [h0, mon_tensorHom_id_comp (M.comp e g), M.comp_assoc (M.tensorHom (M.id r_x) (M.comp e g)),
      hnat, ← M.comp_assoc (M.tensorHom (M.id r_x) (M.comp e g)), ← M.comp_assoc f]

private def dayAssocHomApp (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj) :
    (((dayTensorObj X J (dayTensorObj X J P Q) R).comp I).obj z).obj ij →
      (((dayTensorObj X J P (dayTensorObj X J Q R)).comp I).obj z).obj ij :=
  Quot.lift
    (fun r =>
      Quot.lift
        (fun (s : DayRaw X
            (fun x => ((P.comp unitCat).obj x).obj (PUnit.unit, ij.2))
            (fun y => ((Q.comp unitCat).obj y).obj (PUnit.unit, ij.2))
            ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj r.x)) =>
          let g' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.x)) s.f
          let qr : (((dayTensorObj X J Q R).comp unitCat).obj ((X.mcat unitCat).tensorObj s.y r.y)).obj (PUnit.unit, ij.2) :=
            Quot.mk _ ⟨s.y, r.y, s.q, r.q,
              SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y r.y)).symm⟩
          Quot.mk _ ⟨s.x, (X.mcat unitCat).tensorObj s.y r.y, s.p, qr,
            (X.mcat unitCat).comp r.f ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id r.y))
              ((X.mcat unitCat).assoc s.x s.y r.y).inv)⟩)
        (by
          intro a b h
          cases h with
          | @actL x₁ x₂ y α p q g =>
            dsimp only
            have hstep := mon_day_assoc_stepL r.f (SmallCat.eqToHom (X.pb_id_obj unitCat r.x)) g α
            exact (Quot.sound (DayRel.actL
              (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
              (Q0 := fun y' => (((dayTensorObj X J Q R).comp unitCat).obj y').obj (PUnit.unit, ij.2))
              (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
              (Qmap := fun {_ _} m => (((dayTensorObj X J Q R).comp unitCat).map m).app (PUnit.unit, ij.2))
              α p _ _)).trans (dayObj_mk_eq_f hstep.symm)
          | @actR x y₁ y₂ β p q g =>
            dsimp only
            have hstep := mon_day_assoc_stepR r.f (SmallCat.eqToHom (X.pb_id_obj unitCat r.x)) g β
            have hqr : (((dayTensorObj X J Q R).comp unitCat).map
                  ((X.mcat unitCat).tensorHom β ((X.mcat unitCat).id r.y))).app (PUnit.unit, ij.2)
                (Quot.mk _ ⟨y₁, r.y, q, r.q,
                  SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj y₁ r.y)).symm⟩) =
                Quot.mk _ ⟨y₂, r.y, ((Q.comp unitCat).map β).app (PUnit.unit, ij.2) q, r.q,
                  SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj y₂ r.y)).symm⟩ := by
              dsimp only [dayTensorObj, dayTensorComp, dayPost]
              refine Eq.trans ?_ (Quot.sound (DayRel.actL (P0 := fun x' => ((Q.comp unitCat).obj x').obj (PUnit.unit, ij.2))
                (Q0 := fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
                (Pmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, ij.2))
                (Qmap := fun {_ _} m => ((R.comp unitCat).map m).app (PUnit.unit, ij.2))
                β q r.q (SmallCat.eqToHom (X.pb_id_obj unitCat _).symm))).symm
              congr 1; congr 1; exact small_pb_id_map_eq' _
            have hact := Quot.sound (DayRel.actR
              (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
              (Q0 := fun y' => (((dayTensorObj X J Q R).comp unitCat).obj y').obj (PUnit.unit, ij.2))
              (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
              (Qmap := fun {_ _} m => (((dayTensorObj X J Q R).comp unitCat).map m).app (PUnit.unit, ij.2))
              ((X.mcat unitCat).tensorHom β ((X.mcat unitCat).id r.y)) p
              (Quot.mk _ ⟨y₁, r.y, q, r.q, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj y₁ r.y)).symm⟩)
              ((X.mcat unitCat).comp r.f ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.x)) g) ((X.mcat unitCat).id r.y))
                ((X.mcat unitCat).assoc x y₂ r.y).inv)))
            exact (dayObj_mk_eq_q hqr.symm).trans (hact.trans (dayObj_mk_eq_f hstep.symm)))
        r.p)
    (by
      intro a b h
      cases h with
      | @actL w₁ w₂ c γ pq r f =>
        dsimp only [dayTensorObj, dayTensorComp, dayPost] at pq ⊢
        induction pq using Quot.ind with
        | _ s =>
          dsimp only [dayPost]
          have hsub : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂))
              ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map γ) s.f) =
              (X.mcat unitCat).comp γ ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) s.f) :=
            small_pb_id_map_comp_eq X γ s.f
          exact dayObj_mk_eq_f ((congrArg (fun m => (X.mcat unitCat).comp f ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom m ((X.mcat unitCat).id c)) ((X.mcat unitCat).assoc s.x s.y c).inv)) hsub).trans (by
            rw [mon_tensorHom_comp_id γ,
                (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id c)),
                ← (X.mcat unitCat).comp_assoc f]))
      | @actR w c₁ c₂ δ pq r f =>
        dsimp only [dayTensorObj, dayTensorComp] at pq ⊢
        induction pq using Quot.ind with
        | _ s =>
          dsimp only
          let g' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) s.f
          have hnat := mon_assoc_inv_nat ((X.mcat unitCat).id s.x) ((X.mcat unitCat).id s.y) δ
          rw [(X.mcat unitCat).tensor_id] at hnat
          have hstep : (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id w) δ))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c₁))
                ((X.mcat unitCat).assoc s.x s.y c₁).inv) =
              (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c₂))
                ((X.mcat unitCat).assoc s.x s.y c₂).inv))
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id s.x)
                  ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id s.y) δ)) := by
            rw [(X.mcat unitCat).comp_assoc f,
                ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id w) δ),
                mon_tensorHom_swap g' δ,
                (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c₂)),
                ← hnat, ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c₂)),
                ← (X.mcat unitCat).comp_assoc f, ← (X.mcat unitCat).comp_assoc f]
          have hqr : (((dayTensorObj X J Q R).comp unitCat).map
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id s.y) δ)).app (PUnit.unit, ij.2)
              (Quot.mk _ ⟨s.y, c₁, s.q, r,
                SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y c₁)).symm⟩) =
              Quot.mk _ ⟨s.y, c₂, s.q, ((R.comp unitCat).map δ).app (PUnit.unit, ij.2) r,
                SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y c₂)).symm⟩ := by
            dsimp only [dayTensorObj, dayTensorComp, dayPost]
            refine Eq.trans ?_ (Quot.sound (DayRel.actR (P0 := fun x' => ((Q.comp unitCat).obj x').obj (PUnit.unit, ij.2))
              (Q0 := fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
              (Pmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, ij.2))
              (Qmap := fun {_ _} m => ((R.comp unitCat).map m).app (PUnit.unit, ij.2))
              δ s.q r (SmallCat.eqToHom (X.pb_id_obj unitCat _).symm))).symm
            congr 1; congr 1; exact small_pb_id_map_eq' _
          have hact := Quot.sound (DayRel.actR
            (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
            (Q0 := fun y' => (((dayTensorObj X J Q R).comp unitCat).obj y').obj (PUnit.unit, ij.2))
            (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
            (Qmap := fun {_ _} m => (((dayTensorObj X J Q R).comp unitCat).map m).app (PUnit.unit, ij.2))
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id s.y) δ) s.p
            (Quot.mk _ ⟨s.y, c₁, s.q, r, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y c₁)).symm⟩)
            ((X.mcat unitCat).comp f ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c₂))
              ((X.mcat unitCat).assoc s.x s.y c₂).inv)))
          exact (dayObj_mk_eq_q hqr.symm).trans (hact.trans (dayObj_mk_eq_f hstep.symm)))

private def dayAssocInvApp (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj) :
    (((dayTensorObj X J P (dayTensorObj X J Q R)).comp I).obj z).obj ij →
      (((dayTensorObj X J (dayTensorObj X J P Q) R).comp I).obj z).obj ij :=
  Quot.lift
    (fun r =>
      Quot.lift
        (fun (s : DayRaw X
            (fun x => ((Q.comp unitCat).obj x).obj (PUnit.unit, ij.2))
            (fun y => ((R.comp unitCat).obj y).obj (PUnit.unit, ij.2))
            ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj r.y)) =>
          let g' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.y)) s.f
          let pq : (((dayTensorObj X J P Q).comp unitCat).obj ((X.mcat unitCat).tensorObj r.x s.x)).obj (PUnit.unit, ij.2) :=
            Quot.mk _ ⟨r.x, s.x, r.p, s.p,
              SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj r.x s.x)).symm⟩
          Quot.mk _ ⟨(X.mcat unitCat).tensorObj r.x s.x, s.y, pq, s.q,
            (X.mcat unitCat).comp r.f ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id r.x) g')
              ((X.mcat unitCat).assoc r.x s.x s.y).hom)⟩)
        (by
          intro a b h
          cases h with
          | @actL y₁ y₂ c α q rv g =>
            dsimp only
            have hstep := mon_day_assoc_inv_stepL r.f (SmallCat.eqToHom (X.pb_id_obj unitCat r.y)) g α
            have hpq : (((dayTensorObj X J P Q).comp unitCat).map
                  ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id r.x) α)).app (PUnit.unit, ij.2)
                (Quot.mk _ ⟨r.x, y₁, r.p, q,
                  SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj r.x y₁)).symm⟩) =
                Quot.mk _ ⟨r.x, y₂, r.p, ((Q.comp unitCat).map α).app (PUnit.unit, ij.2) q,
                  SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj r.x y₂)).symm⟩ := by
              dsimp only [dayTensorObj, dayTensorComp, dayPost]
              refine Eq.trans ?_ (Quot.sound (DayRel.actR (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
                (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, ij.2))
                (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
                (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, ij.2))
                α r.p q (SmallCat.eqToHom (X.pb_id_obj unitCat _).symm))).symm
              congr 1; congr 1; exact small_pb_id_map_eq' _
            have hact := Quot.sound (DayRel.actL
              (P0 := fun x' => (((dayTensorObj X J P Q).comp unitCat).obj x').obj (PUnit.unit, ij.2))
              (Q0 := fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
              (Pmap := fun {_ _} m => (((dayTensorObj X J P Q).comp unitCat).map m).app (PUnit.unit, ij.2))
              (Qmap := fun {_ _} m => ((R.comp unitCat).map m).app (PUnit.unit, ij.2))
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id r.x) α)
              (Quot.mk _ ⟨r.x, y₁, r.p, q, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj r.x y₁)).symm⟩)
              rv
              ((X.mcat unitCat).comp r.f ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id r.x)
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.y)) g))
                ((X.mcat unitCat).assoc r.x y₂ c).hom)))
            exact (dayObj_mk_eq_p hpq.symm).trans (hact.trans (dayObj_mk_eq_f hstep.symm))
          | @actR y c₁ c₂ β q rv g =>
            dsimp only
            have hstep := mon_day_assoc_inv_stepR r.f (SmallCat.eqToHom (X.pb_id_obj unitCat r.y)) g β
            exact (Quot.sound (DayRel.actR
              (P0 := fun x' => (((dayTensorObj X J P Q).comp unitCat).obj x').obj (PUnit.unit, ij.2))
              (Q0 := fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
              (Pmap := fun {_ _} m => (((dayTensorObj X J P Q).comp unitCat).map m).app (PUnit.unit, ij.2))
              (Qmap := fun {_ _} m => ((R.comp unitCat).map m).app (PUnit.unit, ij.2))
              β _ rv _)).trans (dayObj_mk_eq_f hstep.symm))
        r.q)
    (by
      intro a b h
      cases h with
      | @actL a₁ a₂ w γ p qr f =>
        dsimp only [dayTensorObj, dayTensorComp] at qr ⊢
        induction qr using Quot.ind with
        | _ s =>
          dsimp only
          let g' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) s.f
          have hnat := (X.mcat unitCat).assoc_nat γ ((X.mcat unitCat).id s.x) ((X.mcat unitCat).id s.y)
          rw [(X.mcat unitCat).tensor_id] at hnat
          have hstep : (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id w)))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₁) g')
                ((X.mcat unitCat).assoc a₁ s.x s.y).hom) =
              (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₂) g')
                ((X.mcat unitCat).assoc a₂ s.x s.y).hom))
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id s.x))
                  ((X.mcat unitCat).id s.y)) := by
            rw [(X.mcat unitCat).comp_assoc f,
                ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id w)),
                ← mon_tensorHom_swap γ g',
                (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₂) g'),
                hnat, ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₂) g'),
                ← (X.mcat unitCat).comp_assoc f, ← (X.mcat unitCat).comp_assoc f]
          have hpq : (((dayTensorObj X J P Q).comp unitCat).map
                ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id s.x))).app (PUnit.unit, ij.2)
              (Quot.mk _ ⟨a₁, s.x, p, s.p,
                SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj a₁ s.x)).symm⟩) =
              Quot.mk _ ⟨a₂, s.x, ((P.comp unitCat).map γ).app (PUnit.unit, ij.2) p, s.p,
                SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj a₂ s.x)).symm⟩ := by
            dsimp only [dayTensorObj, dayTensorComp, dayPost]
            refine Eq.trans ?_ (Quot.sound (DayRel.actL (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
              (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, ij.2))
              (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
              (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, ij.2))
              γ p s.p (SmallCat.eqToHom (X.pb_id_obj unitCat _).symm))).symm
            congr 1; congr 1; exact small_pb_id_map_eq' _
          have hact := Quot.sound (DayRel.actL
            (P0 := fun x' => (((dayTensorObj X J P Q).comp unitCat).obj x').obj (PUnit.unit, ij.2))
            (Q0 := fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
            (Pmap := fun {_ _} m => (((dayTensorObj X J P Q).comp unitCat).map m).app (PUnit.unit, ij.2))
            (Qmap := fun {_ _} m => ((R.comp unitCat).map m).app (PUnit.unit, ij.2))
            ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id s.x))
            (Quot.mk _ ⟨a₁, s.x, p, s.p, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj a₁ s.x)).symm⟩)
            s.q
            ((X.mcat unitCat).comp f ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₂) g')
              ((X.mcat unitCat).assoc a₂ s.x s.y).hom)))
          exact (dayObj_mk_eq_p hpq.symm).trans (hact.trans (dayObj_mk_eq_f hstep.symm))
      | @actR a w₁ w₂ δ p qr f =>
        dsimp only [dayTensorObj, dayTensorComp, dayPost] at qr ⊢
        induction qr using Quot.ind with
        | _ s =>
          dsimp only [dayPost]
          have hsub : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂))
              ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map δ) s.f) =
              (X.mcat unitCat).comp δ ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) s.f) :=
            small_pb_id_map_comp_eq X δ s.f
          exact dayObj_mk_eq_f ((congrArg (fun m => (X.mcat unitCat).comp f ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a) m) ((X.mcat unitCat).assoc a s.x s.y).hom)) hsub).trans (by
            rw [mon_tensorHom_id_comp δ,
                (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a) δ),
                ← (X.mcat unitCat).comp_assoc f])))

private theorem dayAssocHomApp_mk (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (w c : (X.mcat unitCat).Obj)
    (s : DayRaw X (fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
      (fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, ij.2))
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj w))
    (rv : ((R.comp unitCat).obj c).obj (PUnit.unit, ij.2))
    (f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj w c) ((X.pb (pointFunctor ij.1)).obj z)) :
    dayAssocHomApp X J P Q R I z ij
      (Quot.mk _ ⟨w, c, (Quot.mk _ s : (((dayTensorObj X J P Q).comp unitCat).obj w).obj (PUnit.unit, ij.2)), rv, f⟩) =
    Quot.mk _ ⟨s.x, (X.mcat unitCat).tensorObj s.y c, s.p,
      (Quot.mk _ ⟨s.y, c, s.q, rv, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y c)).symm⟩ :
        (((dayTensorObj X J Q R).comp unitCat).obj ((X.mcat unitCat).tensorObj s.y c)).obj (PUnit.unit, ij.2)),
      (X.mcat unitCat).comp f ((X.mcat unitCat).comp
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) s.f) ((X.mcat unitCat).id c))
        ((X.mcat unitCat).assoc s.x s.y c).inv)⟩ := rfl

private theorem dayAssocInvApp_mk (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (a w : (X.mcat unitCat).Obj)
    (pv : ((P.comp unitCat).obj a).obj (PUnit.unit, ij.2))
    (s : DayRaw X (fun x' => ((Q.comp unitCat).obj x').obj (PUnit.unit, ij.2))
      (fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj w))
    (f : (X.mcat unitCat).Hom ((X.mcat unitCat).tensorObj a w) ((X.pb (pointFunctor ij.1)).obj z)) :
    dayAssocInvApp X J P Q R I z ij
      (Quot.mk _ ⟨a, w, pv, (Quot.mk _ s : (((dayTensorObj X J Q R).comp unitCat).obj w).obj (PUnit.unit, ij.2)), f⟩) =
    Quot.mk _ ⟨(X.mcat unitCat).tensorObj a s.x, s.y,
      (Quot.mk _ ⟨a, s.x, pv, s.p, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj a s.x)).symm⟩ :
        (((dayTensorObj X J P Q).comp unitCat).obj ((X.mcat unitCat).tensorObj a s.x)).obj (PUnit.unit, ij.2)),
      s.q,
      (X.mcat unitCat).comp f ((X.mcat unitCat).comp
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a) ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) s.f))
        ((X.mcat unitCat).assoc a s.x s.y).hom)⟩ := rfl

private theorem dayAssoc_hom_inv (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J (dayTensorObj X J P Q) R).comp I).obj z).obj ij) :
    dayAssocInvApp X J P Q R I z ij (dayAssocHomApp X J P Q R I z ij d) = d := by
  dsimp only [dayTensorObj, dayTensorComp] at d ⊢
  induction d using Quot.ind with
  | _ r =>
    rcases r with ⟨w, c, pq, rv, f⟩
    induction pq using Quot.ind with
    | _ s =>
      refine Eq.trans (congrArg (dayAssocInvApp X J P Q R I z ij) (dayAssocHomApp_mk X J P Q R I z ij w c s rv f)) ?_
      refine Eq.trans (dayAssocInvApp_mk X J P Q R I z ij s.x ((X.mcat unitCat).tensorObj s.y c) s.p _ _) ?_
      let g' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) s.f
      have h1 : (X.mcat unitCat).comp
          ((X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c))
            ((X.mcat unitCat).assoc s.x s.y c).inv))
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id s.x)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y c)))
              (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.y c)).symm)))
            ((X.mcat unitCat).assoc s.x s.y c).hom) =
          (X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c)) := by
        rw [small_eqToHom_cancel_r, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp,
            (X.mcat unitCat).comp_assoc f,
            (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom g' ((X.mcat unitCat).id c)),
            ((X.mcat unitCat).assoc s.x s.y c).hom_inv, (X.mcat unitCat).comp_id]
      have hpq : (((dayTensorObj X J P Q).comp unitCat).map g').app (PUnit.unit, ij.2)
          (Quot.mk _ ⟨s.x, s.y, s.p, s.q,
            SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.x s.y)).symm⟩) =
          Quot.mk _ s := by
        dsimp only [dayTensorObj, dayTensorComp, dayPost]
        exact dayObj_mk_eq_f (by
          rw [small_pb_id_map_eq' g']
          exact mon_eqToHom_cancel_l_comp (X.pb_id_obj unitCat w) s.f)
      have hact := Quot.sound (DayRel.actL
        (P0 := fun x' => (((dayTensorObj X J P Q).comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => ((R.comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => (((dayTensorObj X J P Q).comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => ((R.comp unitCat).map m).app (PUnit.unit, ij.2))
        g' (Quot.mk _ ⟨s.x, s.y, s.p, s.q,
          SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.x s.y)).symm⟩) rv f)
      exact (dayObj_mk_eq_f h1).trans (hact.symm.trans (dayObj_mk_eq_p hpq))

private theorem dayAssoc_inv_hom (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J P (dayTensorObj X J Q R)).comp I).obj z).obj ij) :
    dayAssocHomApp X J P Q R I z ij (dayAssocInvApp X J P Q R I z ij d) = d := by
  dsimp only [dayTensorObj, dayTensorComp] at d ⊢
  induction d using Quot.ind with
  | _ r =>
    rcases r with ⟨a, w, pv, qr, f⟩
    induction qr using Quot.ind with
    | _ s =>
      refine Eq.trans (congrArg (dayAssocHomApp X J P Q R I z ij) (dayAssocInvApp_mk X J P Q R I z ij a w pv s f)) ?_
      refine Eq.trans (dayAssocHomApp_mk X J P Q R I z ij ((X.mcat unitCat).tensorObj a s.x) s.y _ s.q _) ?_
      let g' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) s.f
      have h1 : (X.mcat unitCat).comp
          ((X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a) g')
            ((X.mcat unitCat).assoc a s.x s.y).hom))
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj a s.x)))
              (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj a s.x)).symm))
            ((X.mcat unitCat).id s.y)) ((X.mcat unitCat).assoc a s.x s.y).inv) =
          (X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a) g') := by
        rw [small_eqToHom_cancel_r, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp,
            (X.mcat unitCat).comp_assoc f,
            (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a) g'),
            ((X.mcat unitCat).assoc a s.x s.y).inv_hom, (X.mcat unitCat).comp_id]
      have hqr : (((dayTensorObj X J Q R).comp unitCat).map g').app (PUnit.unit, ij.2)
          (Quot.mk _ ⟨s.x, s.y, s.p, s.q,
            SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.x s.y)).symm⟩) =
          Quot.mk _ s := by
        dsimp only [dayTensorObj, dayTensorComp, dayPost]
        exact dayObj_mk_eq_f (by
          rw [small_pb_id_map_eq' g']
          exact mon_eqToHom_cancel_l_comp (X.pb_id_obj unitCat w) s.f)
      have hact := Quot.sound (DayRel.actR
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => (((dayTensorObj X J Q R).comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => (((dayTensorObj X J Q R).comp unitCat).map m).app (PUnit.unit, ij.2))
        g' pv (Quot.mk _ ⟨s.x, s.y, s.p, s.q,
          SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj s.x s.y)).symm⟩) f)
      exact (dayObj_mk_eq_f h1).trans (hact.symm.trans (dayObj_mk_eq_q hqr))

private def dayAssocHom (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Modification (dayTensorObj X J (dayTensorObj X J P Q) R)
      (dayTensorObj X J P (dayTensorObj X J Q R)) where
  app := fun I z =>
    { app := fun ij => dayAssocHomApp X J P Q R I z ij
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only [dayTensorObj, dayTensorComp] at d ⊢
        induction d using Quot.ind with
        | _ r =>
          rcases r with ⟨w, c, pq, rv, f⟩
          induction pq using Quot.ind with
          | _ s =>
            refine Eq.trans (congrArg _ (dayAssocHomApp_mk X J P Q R I z ij₁ w c s rv f)) ?_
            refine Eq.trans ?_ (dayAssocHomApp_mk X J P Q R I z ij₂ w c _ _ _).symm
            dsimp only [dayBimap]
            have h1 : pointNatTrans (I := unitCat) PUnit.unit = CatNatTrans.id (pointFunctor PUnit.unit) := rfl
            exact (dayObj_mk_eq_q (dayObj_mk_eq_f (by rw [h1, X.pb2_id, (X.mcat unitCat).id_comp]))).trans
              (dayObj_mk_eq_f (by rw [h1, X.pb2_id, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc])) }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨w, c, pq, rv, f⟩
      induction pq using Quot.ind with
      | _ s =>
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
        refine Eq.trans (congrArg _ (dayAssocHomApp_mk X J P Q R I z₁ ij w c s rv f)) ?_
        refine Eq.trans ?_ (dayAssocHomApp_mk X J P Q R I z₂ ij w c s rv _).symm
        dsimp only [dayPost]
        exact dayObj_mk_eq_f ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨w, c, pq, rv, f⟩
      induction pq using Quot.ind with
      | _ s =>
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, dayPost]
        refine Eq.trans (dayAssocHomApp_mk X J P Q R I ((X.pb u).obj z) ij w c s rv _) ?_
        refine Eq.trans ?_ (congrArg _ (dayAssocHomApp_mk X J P Q R K z (u.obj ij.1, ij.2) w c s rv f)).symm
        dsimp only [dayPost]
        exact dayObj_mk_eq_f ((X.mcat unitCat).comp_assoc _ _ _)

private def dayAssocInv (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Modification (dayTensorObj X J P (dayTensorObj X J Q R))
      (dayTensorObj X J (dayTensorObj X J P Q) R) where
  app := fun I z =>
    { app := fun ij => dayAssocInvApp X J P Q R I z ij
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only [dayTensorObj, dayTensorComp] at d ⊢
        induction d using Quot.ind with
        | _ r =>
          rcases r with ⟨a, w, pv, qr, f⟩
          induction qr using Quot.ind with
          | _ s =>
            refine Eq.trans (congrArg _ (dayAssocInvApp_mk X J P Q R I z ij₁ a w pv s f)) ?_
            refine Eq.trans ?_ (dayAssocInvApp_mk X J P Q R I z ij₂ a w _ _ _).symm
            dsimp only [dayBimap]
            have h1 : pointNatTrans (I := unitCat) PUnit.unit = CatNatTrans.id (pointFunctor PUnit.unit) := rfl
            exact (dayObj_mk_eq_p (dayObj_mk_eq_f (by rw [h1, X.pb2_id, (X.mcat unitCat).id_comp]))).trans
              (dayObj_mk_eq_f (by rw [h1, X.pb2_id, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc])) }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨a, w, pv, qr, f⟩
      induction qr using Quot.ind with
      | _ s =>
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
        refine Eq.trans (congrArg _ (dayAssocInvApp_mk X J P Q R I z₁ ij a w pv s f)) ?_
        refine Eq.trans ?_ (dayAssocInvApp_mk X J P Q R I z₂ ij a w pv s _).symm
        dsimp only [dayPost]
        exact dayObj_mk_eq_f ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨a, w, pv, qr, f⟩
      induction qr using Quot.ind with
      | _ s =>
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, dayPost]
        refine Eq.trans (dayAssocInvApp_mk X J P Q R I ((X.pb u).obj z) ij a w pv s _) ?_
        refine Eq.trans ?_ (congrArg _ (dayAssocInvApp_mk X J P Q R K z (u.obj ij.1, ij.2) a w pv s f)).symm
        dsimp only [dayPost]
        exact dayObj_mk_eq_f ((X.mcat unitCat).comp_assoc _ _ _)

private def dayAssoc (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
      (dayTensorObj X J (dayTensorObj X J P Q) R)
      (dayTensorObj X J P (dayTensorObj X J Q R)) where
  hom := dayAssocHom X J P Q R
  inv := dayAssocInv X J P Q R
  hom_inv := mod_ext fun I z => setDiagHom_ext fun ij d => dayAssoc_hom_inv X J P Q R I z ij d
  inv_hom := mod_ext fun I z => setDiagHom_ext fun ij d => dayAssoc_inv_hom X J P Q R I z ij d

/-! #### Day Left and Right Unitors -/

private def dayLeftUnitorHomApp (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj) :
    (((dayTensorObj X J (dayUnitObj X J) P).comp I).obj z).obj ij →
      ((P.comp I).obj z).obj ij :=
  Quot.lift
    (fun r =>
      let α' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.x)) r.p
      let k := (X.mcat unitCat).comp r.f
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id r.y))
          ((X.mcat unitCat).leftUnitor r.y).inv)
      (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
        (((P.comp unitCat).map k).app (PUnit.unit, ij.2) r.q))
    (by
      intro a b h
      cases h with
      | @actL x₁ x₂ y γ α p f =>
        dsimp only [dayUnitObj, dayUnitComp]
        have hstep : (X.mcat unitCat).comp f ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x₂))
              ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map γ) α))
              ((X.mcat unitCat).id y)) ((X.mcat unitCat).leftUnitor y).inv) =
            (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom γ ((X.mcat unitCat).id y)))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x₁)) α)
                ((X.mcat unitCat).id y)) ((X.mcat unitCat).leftUnitor y).inv) := by
          have hsub : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x₂))
              ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map γ) α) =
              (X.mcat unitCat).comp γ ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x₁)) α) :=
            small_pb_id_map_comp_eq X γ α
          rw [hsub, mon_tensorHom_comp_id γ,
              (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom γ _),
              ← (X.mcat unitCat).comp_assoc f]
        exact congrArg (fun m => (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
          (((P.comp unitCat).map m).app (PUnit.unit, ij.2) p)) hstep
      | @actR x y₁ y₂ β α p f =>
        dsimp only [dayUnitObj, dayUnitComp]
        let α' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α
        have hnat := mon_leftUnitor_inv_nat β
        have h1 : (X.mcat unitCat).comp
            ((X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id y₂))
              ((X.mcat unitCat).leftUnitor y₂).inv)) β =
            (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id y₁))
                ((X.mcat unitCat).leftUnitor y₁).inv) := by
          rw [(X.mcat unitCat).comp_assoc f, (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom α' _),
              hnat, ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom α' _),
              ← mon_tensorHom_swap α' β,
              (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β),
              ← (X.mcat unitCat).comp_assoc f]
        have hmc := congrArg (fun m => m.app (PUnit.unit, ij.2) p)
          ((P.comp unitCat).map_comp ((X.mcat unitCat).comp f ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id y₂)) ((X.mcat unitCat).leftUnitor y₂).inv)) β)
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
        exact congrArg ((P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2))
          (hmc.symm.trans (congrArg (fun m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2) p) h1)))

private def dayLeftUnitorHom (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Modification (dayTensorObj X J (dayUnitObj X J) P) P where
  app := fun I z =>
    { app := fun ij => dayLeftUnitorHomApp X J P I z ij
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only [dayTensorObj, dayTensorComp, dayUnitObj] at d ⊢
        induction d using Quot.ind with
        | _ r =>
          rcases r with ⟨x, y, α, p, f⟩
          dsimp only [dayBimap, dayLeftUnitorHomApp]
          let α' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α
          let k := (X.mcat unitCat).comp f ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id y)) ((X.mcat unitCat).leftUnitor y).inv)
          rw [psdNat_psIso_point_nat2 P z fg]
          have hnat := ((P.comp unitCat).map k).naturality
            (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) p
          rw [hnat]
          have hmc := congrArg (fun m => m.app (PUnit.unit, ij₂.2)
              (((P.comp unitCat).obj y).map (PUnit.unit, fg.2) p))
            ((P.comp unitCat).map_comp ((X.pb2 (pointNatTrans fg.1)).app z) k)
          dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
          rw [← hmc]
          have h1 : pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit =
              CatNatTrans.id (pointFunctor (I := unitCat) PUnit.unit) := rfl
          have hf : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) k =
              (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) f)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x))
                    ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app x) α))
                  ((X.mcat unitCat).id y)) ((X.mcat unitCat).leftUnitor y).inv) := by
            have hα : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app x) α = α := by
              rw [h1, X.pb2_id]; exact (X.mcat unitCat).id_comp α
            exact ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
              (congrArg (fun m => (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) f)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) m)
                  ((X.mcat unitCat).id y)) ((X.mcat unitCat).leftUnitor y).inv)) hα.symm)
          exact congrArg (fun m => (P.psIso (pointFunctor ij₂.1) z).inv.app (PUnit.unit, ij₂.2)
            (((P.comp unitCat).map m).app (PUnit.unit, ij₂.2)
              (((P.comp unitCat).obj y).map (PUnit.unit, fg.2) p))) hf }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij d => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, α, p, f⟩
      dsimp only [dayPost, dayLeftUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      rw [psdNat_psIso_inv_map_point P i j g]
      let k := (X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α) ((X.mcat unitCat).id y))
        ((X.mcat unitCat).leftUnitor y).inv)
      have hmc := congrArg (fun m => m.app (PUnit.unit, j) p)
        ((P.comp unitCat).map_comp ((X.pb (pointFunctor i)).map g) k)
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      rw [← hmc, (X.mcat unitCat).comp_assoc]
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, α, p, f⟩
      dsimp only [dayPost, dayLeftUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      let k := (X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α) ((X.mcat unitCat).id y))
        ((X.mcat unitCat).leftUnitor y).inv)
      have hmc := congrArg (fun m => m.app (PUnit.unit, ij.2) p)
        ((P.comp unitCat).map_comp (pbPointIso X u ij.1 z).hom k)
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      rw [(X.mcat unitCat).comp_assoc, hmc, psdNat_psIso_point_comp P u z ij]

private def dayLeftUnitorInv (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Modification P (dayTensorObj X J (dayUnitObj X J) P) where
  app := fun I z =>
    { app := fun ij q =>
        Quot.mk _ ⟨(X.mcat unitCat).unitObj, (X.pb (pointFunctor ij.1)).obj z,
          SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm,
          (P.psIso (pointFunctor ij.1) z).hom.app (PUnit.unit, ij.2) q,
          ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom⟩
      naturality := fun {ij₁ ij₂} fg q => by
        dsimp only [dayTensorObj, dayTensorComp, dayUnitObj, dayUnitComp, dayBimap]
        have h1 : pointNatTrans (I := unitCat) PUnit.unit = CatNatTrans.id (pointFunctor PUnit.unit) := rfl
        have h2 := psdNat_psIso_point_nat2 P z fg
          ((P.psIso (pointFunctor ij₁.1) z).hom.app (PUnit.unit, ij₁.2) q)
        rw [psdNat_psIso_inv_hom P (pointFunctor ij₁.1) z (PUnit.unit, ij₁.2) q] at h2
        have h3 := congrArg ((P.psIso (pointFunctor ij₂.1) z).hom.app (PUnit.unit, ij₂.2)) h2
        rw [psdNat_psIso_hom_inv P (pointFunctor ij₂.1) z (PUnit.unit, ij₂.2)] at h3
        have hact := (Quot.sound (DayRel.actR
          (P0 := fun x' => (((dayUnitObj X J).comp unitCat).obj x').obj (PUnit.unit, ij₂.2))
          (Q0 := fun y' => ((P.comp unitCat).obj y').obj (PUnit.unit, ij₂.2))
          (Pmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij₂.2))
          (Qmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij₂.2))
          ((X.pb2 (pointNatTrans fg.1)).app z)
          (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
          (((P.comp unitCat).obj ((X.pb (pointFunctor ij₁.1)).obj z)).map (PUnit.unit, fg.2)
            ((P.psIso (pointFunctor ij₁.1) z).hom.app (PUnit.unit, ij₁.2) q))
          ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij₂.1)).obj z)).hom)).symm
        refine Eq.trans ?_ (hact.trans ?_)
        · congr 1; congr 1
          · rw [h1, X.pb2_id, (X.mcat unitCat).id_comp]
          · exact (X.mcat unitCat).leftUnitor_nat ((X.pb2 (pointNatTrans fg.1)).app z)
        · congr 1; congr 1; exact h3.symm }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij q => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp, dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have hact := (Quot.sound (DayRel.actR
      (P0 := fun x' => (((dayUnitObj X J).comp unitCat).obj x').obj (PUnit.unit, j))
      (Q0 := fun y' => ((P.comp unitCat).obj y').obj (PUnit.unit, j))
      (Pmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, j))
      (Qmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
      ((X.pb (pointFunctor i)).map g)
      (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
      ((P.psIso (pointFunctor i) z₁).hom.app (PUnit.unit, j) q)
      ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor i)).obj z₂)).hom)).symm
    refine Eq.trans ?_ (hact.trans ?_)
    · congr 1; congr 1; exact (X.mcat unitCat).leftUnitor_nat ((X.pb (pointFunctor i)).map g)
    · congr 1; congr 1; exact (psdNat_psIso_hom_map_point P i j g q).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij q => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso, dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have hpc := psdNat_psIso_point_comp P u z ij
      ((P.psIso (pointFunctor (u.obj ij.1)) z).hom.app (PUnit.unit, ij.2) q)
    rw [psdNat_psIso_inv_hom P (pointFunctor (u.obj ij.1)) z (PUnit.unit, ij.2) q] at hpc
    have hpc' := congrArg ((P.psIso (pointFunctor ij.1) ((X.pb u).obj z)).hom.app (PUnit.unit, ij.2)) hpc
    rw [psdNat_psIso_hom_inv P (pointFunctor ij.1) ((X.pb u).obj z) (PUnit.unit, ij.2)] at hpc'
    have hact := Quot.sound (DayRel.actR
      (P0 := fun x' => (((dayUnitObj X J).comp unitCat).obj x').obj (PUnit.unit, ij.2))
      (Q0 := fun y' => ((P.comp unitCat).obj y').obj (PUnit.unit, ij.2))
      (Pmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij.2))
      (Qmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
      (pbPointIso X u ij.1 z).hom
      (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
      ((P.psIso (pointFunctor (u.obj ij.1)) z).hom.app (PUnit.unit, ij.2) q)
      ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij.1)).obj ((X.pb u).obj z))).hom)
    exact ((dayObj_mk_eq_f ((X.mcat unitCat).leftUnitor_nat (pbPointIso X u ij.1 z).hom)).trans
      (hact.symm.trans (dayObj_mk_eq_q hpc'))).symm

private def dayLeftUnitor (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
      (dayTensorObj X J (dayUnitObj X J) P) P where
  hom := dayLeftUnitorHom X J P
  inv := dayLeftUnitorInv X J P
  hom_inv := mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayLeftUnitorHom, dayLeftUnitorInv,
      ] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, α, p, f⟩
      dsimp only [dayLeftUnitorHomApp]
      let α' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α
      let k := (X.mcat unitCat).comp f
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id y))
          ((X.mcat unitCat).leftUnitor y).inv)
      have hR := Quot.sound (DayRel.actR
        (P0 := fun x' => (((dayUnitObj X J).comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => ((P.comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        k (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm) p
        ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom)
      have hk : (X.mcat unitCat).comp ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id (X.mcat unitCat).unitObj) k) =
          (X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id y)) := by
        rw [← (X.mcat unitCat).leftUnitor_nat k]
        dsimp only [k]
        rw [(X.mcat unitCat).comp_assoc f, (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom α' _),
            ((X.mcat unitCat).leftUnitor y).hom_inv, (X.mcat unitCat).comp_id]
      have hα : (((dayUnitObj X J).comp unitCat).map α').app (PUnit.unit, ij.2)
          (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm) = α := by
        dsimp only [dayUnitObj, dayUnitComp]
        rw [small_pb_id_map_eq' α']
        exact mon_eqToHom_cancel_l_comp (X.pb_id_obj unitCat x) α
      have hL := Quot.sound (DayRel.actL
        (P0 := fun x' => (((dayUnitObj X J).comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => ((P.comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        α' (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm) p f)
      exact (dayObj_mk_eq_q (psdNat_psIso_hom_inv P (pointFunctor ij.1) z (PUnit.unit, ij.2) _)).trans
        (hR.trans ((dayObj_mk_eq_f hk).trans (hL.symm.trans (dayObj_mk_eq_p hα))))
  inv_hom := mod_ext fun I z => setDiagHom_ext fun ij q => by
    dsimp only [internalHomCat, dayLeftUnitorHom, dayLeftUnitorInv, dayLeftUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have h1 : (X.mcat unitCat).comp ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj))
            (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm))
          ((X.mcat unitCat).id ((X.pb (pointFunctor ij.1)).obj z)))
          ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor ij.1)).obj z)).inv) =
        (X.mcat unitCat).id ((X.pb (pointFunctor ij.1)).obj z) := by
      rw [mon_eqToHom_cancel_r, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp,
          ((X.mcat unitCat).leftUnitor _).inv_hom]
    have h2 := congrArg (fun m => (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
      (((P.comp unitCat).map m).app (PUnit.unit, ij.2)
        ((P.psIso (pointFunctor ij.1) z).hom.app (PUnit.unit, ij.2) q))) h1
    have hid := congrArg (fun u => (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
      (u.app (PUnit.unit, ij.2) ((P.psIso (pointFunctor ij.1) z).hom.app (PUnit.unit, ij.2) q)))
      ((P.comp unitCat).map_id ((X.pb (pointFunctor ij.1)).obj z))
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hid
    exact h2.trans (hid.trans (psdNat_psIso_inv_hom P (pointFunctor ij.1) z (PUnit.unit, ij.2) q))

private def dayRightUnitorHomApp (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj) :
    (((dayTensorObj X J P (dayUnitObj X J)).comp I).obj z).obj ij →
      ((P.comp I).obj z).obj ij :=
  Quot.lift
    (fun r =>
      let β' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.y)) r.q
      let k := (X.mcat unitCat).comp r.f
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id r.x) β')
          ((X.mcat unitCat).rightUnitor r.x).inv)
      (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
        (((P.comp unitCat).map k).app (PUnit.unit, ij.2) r.p))
    (by
      intro a b h
      cases h with
      | @actL x₁ x₂ y α p β f =>
        dsimp only [dayUnitObj, dayUnitComp]
        let β' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β
        have hnat := mon_rightUnitor_inv_nat α
        have h1 : (X.mcat unitCat).comp
            ((X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x₂) β')
              ((X.mcat unitCat).rightUnitor x₂).inv)) α =
            (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom α ((X.mcat unitCat).id y)))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x₁) β')
                ((X.mcat unitCat).rightUnitor x₁).inv) := by
          rw [(X.mcat unitCat).comp_assoc f, (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ β'),
              hnat, ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ β'),
              mon_tensorHom_swap α β',
              (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom α _),
              ← (X.mcat unitCat).comp_assoc f]
        have hmc := congrArg (fun m => m.app (PUnit.unit, ij.2) p)
          ((P.comp unitCat).map_comp ((X.mcat unitCat).comp f ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x₂) β') ((X.mcat unitCat).rightUnitor x₂).inv)) α)
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
        exact congrArg ((P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2))
          (hmc.symm.trans (congrArg (fun m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2) p) h1))
      | @actR x y₁ y₂ γ p β f =>
        dsimp only [dayUnitObj, dayUnitComp]
        have hstep : (X.mcat unitCat).comp f ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x)
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y₂))
                ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map γ) β)))
            ((X.mcat unitCat).rightUnitor x).inv) =
            (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) γ))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x)
                ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y₁)) β))
                ((X.mcat unitCat).rightUnitor x).inv) := by
          have hsub : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y₂))
              ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map γ) β) =
              (X.mcat unitCat).comp γ ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y₁)) β) :=
            small_pb_id_map_comp_eq X γ β
          rw [hsub, mon_tensorHom_id_comp γ,
              (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ γ),
              ← (X.mcat unitCat).comp_assoc f]
        exact congrArg (fun m => (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
          (((P.comp unitCat).map m).app (PUnit.unit, ij.2) p)) hstep)

private def dayRightUnitorHom (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Modification (dayTensorObj X J P (dayUnitObj X J)) P where
  app := fun I z =>
    { app := fun ij => dayRightUnitorHomApp X J P I z ij
      naturality := fun {ij₁ ij₂} fg d => by
        dsimp only [dayTensorObj, dayTensorComp, dayUnitObj] at d ⊢
        induction d using Quot.ind with
        | _ r =>
          rcases r with ⟨x, y, p, β, f⟩
          dsimp only [dayBimap, dayRightUnitorHomApp]
          let β' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β
          let k := (X.mcat unitCat).comp f ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β') ((X.mcat unitCat).rightUnitor x).inv)
          rw [psdNat_psIso_point_nat2 P z fg]
          have hnat := ((P.comp unitCat).map k).naturality
            (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) p
          rw [hnat]
          have hmc := congrArg (fun m => m.app (PUnit.unit, ij₂.2)
              (((P.comp unitCat).obj x).map (PUnit.unit, fg.2) p))
            ((P.comp unitCat).map_comp ((X.pb2 (pointNatTrans fg.1)).app z) k)
          dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
          rw [← hmc]
          have h1 : pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit =
              CatNatTrans.id (pointFunctor (I := unitCat) PUnit.unit) := rfl
          have hf : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) k =
              (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) f)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x)
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y))
                    ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app y) β)))
                  ((X.mcat unitCat).rightUnitor x).inv) := by
            have hβ : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app y) β = β := by
              rw [h1, X.pb2_id]; exact (X.mcat unitCat).id_comp β
            exact ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
              (congrArg (fun m => (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app z) f)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x)
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) m))
                  ((X.mcat unitCat).rightUnitor x).inv)) hβ.symm)
          exact congrArg (fun m => (P.psIso (pointFunctor ij₂.1) z).inv.app (PUnit.unit, ij₂.2)
            (((P.comp unitCat).map m).app (PUnit.unit, ij₂.2)
              (((P.comp unitCat).obj x).map (PUnit.unit, fg.2) p))) hf }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij d => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, β, f⟩
      dsimp only [dayPost, dayRightUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      rw [psdNat_psIso_inv_map_point P i j g]
      let k := (X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
        ((X.mcat unitCat).id x) ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
        ((X.mcat unitCat).rightUnitor x).inv)
      have hmc := congrArg (fun m => m.app (PUnit.unit, j) p)
        ((P.comp unitCat).map_comp ((X.pb (pointFunctor i)).map g) k)
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      rw [← hmc, (X.mcat unitCat).comp_assoc]
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, β, f⟩
      dsimp only [dayPost, dayRightUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      let k := (X.mcat unitCat).comp f ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
        ((X.mcat unitCat).id x) ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
        ((X.mcat unitCat).rightUnitor x).inv)
      have hmc := congrArg (fun m => m.app (PUnit.unit, ij.2) p)
        ((P.comp unitCat).map_comp (pbPointIso X u ij.1 z).hom k)
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      rw [(X.mcat unitCat).comp_assoc, hmc, psdNat_psIso_point_comp P u z ij]

private def dayRightUnitorInv (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Modification P (dayTensorObj X J P (dayUnitObj X J)) where
  app := fun I z =>
    { app := fun ij q =>
        Quot.mk _ ⟨(X.pb (pointFunctor ij.1)).obj z, (X.mcat unitCat).unitObj,
          (P.psIso (pointFunctor ij.1) z).hom.app (PUnit.unit, ij.2) q,
          SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm,
          ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom⟩
      naturality := fun {ij₁ ij₂} fg q => by
        dsimp only [dayTensorObj, dayTensorComp, dayUnitObj, dayUnitComp, dayBimap]
        have h1 : pointNatTrans (I := unitCat) PUnit.unit = CatNatTrans.id (pointFunctor PUnit.unit) := rfl
        have h2 := psdNat_psIso_point_nat2 P z fg
          ((P.psIso (pointFunctor ij₁.1) z).hom.app (PUnit.unit, ij₁.2) q)
        rw [psdNat_psIso_inv_hom P (pointFunctor ij₁.1) z (PUnit.unit, ij₁.2) q] at h2
        have h3 := congrArg ((P.psIso (pointFunctor ij₂.1) z).hom.app (PUnit.unit, ij₂.2)) h2
        rw [psdNat_psIso_hom_inv P (pointFunctor ij₂.1) z (PUnit.unit, ij₂.2)] at h3
        have hact := (Quot.sound (DayRel.actL
          (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij₂.2))
          (Q0 := fun y' => (((dayUnitObj X J).comp unitCat).obj y').obj (PUnit.unit, ij₂.2))
          (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij₂.2))
          (Qmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij₂.2))
          ((X.pb2 (pointNatTrans fg.1)).app z)
          (((P.comp unitCat).obj ((X.pb (pointFunctor ij₁.1)).obj z)).map (PUnit.unit, fg.2)
            ((P.psIso (pointFunctor ij₁.1) z).hom.app (PUnit.unit, ij₁.2) q))
          (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
          ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij₂.1)).obj z)).hom)).symm
        refine Eq.trans ?_ (hact.trans ?_)
        · congr 1; congr 1
          · rw [h1, X.pb2_id, (X.mcat unitCat).id_comp]
          · exact (X.mcat unitCat).rightUnitor_nat ((X.pb2 (pointNatTrans fg.1)).app z)
        · congr 1; congr 1; exact h3.symm }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij q => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp, dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have hact := (Quot.sound (DayRel.actL
      (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
      (Q0 := fun y' => (((dayUnitObj X J).comp unitCat).obj y').obj (PUnit.unit, j))
      (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
      (Qmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, j))
      ((X.pb (pointFunctor i)).map g)
      ((P.psIso (pointFunctor i) z₁).hom.app (PUnit.unit, j) q)
      (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
      ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor i)).obj z₂)).hom)).symm
    refine Eq.trans ?_ (hact.trans ?_)
    · congr 1; congr 1; exact (X.mcat unitCat).rightUnitor_nat ((X.pb (pointFunctor i)).map g)
    · congr 1; congr 1; exact (psdNat_psIso_hom_map_point P i j g q).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij q => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso, dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have hpc := psdNat_psIso_point_comp P u z ij
      ((P.psIso (pointFunctor (u.obj ij.1)) z).hom.app (PUnit.unit, ij.2) q)
    rw [psdNat_psIso_inv_hom P (pointFunctor (u.obj ij.1)) z (PUnit.unit, ij.2) q] at hpc
    have hpc' := congrArg ((P.psIso (pointFunctor ij.1) ((X.pb u).obj z)).hom.app (PUnit.unit, ij.2)) hpc
    rw [psdNat_psIso_hom_inv P (pointFunctor ij.1) ((X.pb u).obj z) (PUnit.unit, ij.2)] at hpc'
    have hact := Quot.sound (DayRel.actL
      (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
      (Q0 := fun y' => (((dayUnitObj X J).comp unitCat).obj y').obj (PUnit.unit, ij.2))
      (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
      (Qmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij.2))
      (pbPointIso X u ij.1 z).hom
      ((P.psIso (pointFunctor (u.obj ij.1)) z).hom.app (PUnit.unit, ij.2) q)
      (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
      ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij.1)).obj ((X.pb u).obj z))).hom)
    exact ((dayObj_mk_eq_f ((X.mcat unitCat).rightUnitor_nat (pbPointIso X u ij.1 z).hom)).trans
      (hact.symm.trans (dayObj_mk_eq_p hpc'))).symm

private def dayRightUnitor (X : SmallMonPrederivator) (J : SmallCat)
    (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
      (dayTensorObj X J P (dayUnitObj X J)) P where
  hom := dayRightUnitorHom X J P
  inv := dayRightUnitorInv X J P
  hom_inv := mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayRightUnitorHom, dayRightUnitorInv,
      ] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, β, f⟩
      dsimp only [dayRightUnitorHomApp]
      let β' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β
      let k := (X.mcat unitCat).comp f
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β')
          ((X.mcat unitCat).rightUnitor x).inv)
      have hL := Quot.sound (DayRel.actL
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => (((dayUnitObj X J).comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij.2))
        k p (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)
        ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom)
      have hk : (X.mcat unitCat).comp ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom
          ((X.mcat unitCat).tensorHom k ((X.mcat unitCat).id (X.mcat unitCat).unitObj)) =
          (X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β') := by
        rw [← (X.mcat unitCat).rightUnitor_nat k]
        dsimp only [k]
        rw [(X.mcat unitCat).comp_assoc f, (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ β'),
            ((X.mcat unitCat).rightUnitor x).hom_inv, (X.mcat unitCat).comp_id]
      have hβ : (((dayUnitObj X J).comp unitCat).map β').app (PUnit.unit, ij.2)
          (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm) = β := by
        dsimp only [dayUnitObj, dayUnitComp]
        rw [small_pb_id_map_eq' β']
        exact mon_eqToHom_cancel_l_comp (X.pb_id_obj unitCat y) β
      have hR := Quot.sound (DayRel.actR
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => (((dayUnitObj X J).comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => (((dayUnitObj X J).comp unitCat).map m).app (PUnit.unit, ij.2))
        β' p (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm) f)
      exact (dayObj_mk_eq_p (psdNat_psIso_hom_inv P (pointFunctor ij.1) z (PUnit.unit, ij.2) _)).trans
        (hL.trans ((dayObj_mk_eq_f hk).trans (hR.symm.trans (dayObj_mk_eq_q hβ))))
  inv_hom := mod_ext fun I z => setDiagHom_ext fun ij q => by
    dsimp only [internalHomCat, dayRightUnitorHom, dayRightUnitorInv, dayRightUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have h1 : (X.mcat unitCat).comp ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij.1)).obj z)).hom
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).id ((X.pb (pointFunctor ij.1)).obj z))
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj))
            (SmallCat.eqToHom (X.pb_id_obj unitCat (X.mcat unitCat).unitObj).symm)))
          ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor ij.1)).obj z)).inv) =
        (X.mcat unitCat).id ((X.pb (pointFunctor ij.1)).obj z) := by
      rw [mon_eqToHom_cancel_r, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp,
          ((X.mcat unitCat).rightUnitor _).inv_hom]
    have h2 := congrArg (fun m => (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
      (((P.comp unitCat).map m).app (PUnit.unit, ij.2)
        ((P.psIso (pointFunctor ij.1) z).hom.app (PUnit.unit, ij.2) q))) h1
    have hid := congrArg (fun u => (P.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
      (u.app (PUnit.unit, ij.2) ((P.psIso (pointFunctor ij.1) z).hom.app (PUnit.unit, ij.2) q)))
      ((P.comp unitCat).map_id ((X.pb (pointFunctor ij.1)).obj z))
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hid
    exact h2.trans (hid.trans (psdNat_psIso_inv_hom P (pointFunctor ij.1) z (PUnit.unit, ij.2) q))

/-! #### Day Monoidal Coherence Lemmas & Monoidal Prederivator -/

private theorem dayMon_assoc_nat (X : SmallMonPrederivator) (J : SmallCat)
    {P₁ P₂ Q₁ Q₂ R₁ R₂ : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (f : Modification P₁ P₂) (g : Modification Q₁ Q₂) (h : Modification R₁ R₂)
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J (dayTensorObj X J P₁ Q₁) R₁).comp I).obj z).obj ij) :
    ((dayTensorHom X J f (dayTensorHom X J g h)).app I z).app ij
      (((dayAssoc X J P₁ Q₁ R₁).hom.app I z).app ij d) =
    ((dayAssoc X J P₂ Q₂ R₂).hom.app I z).app ij
      (((dayTensorHom X J (dayTensorHom X J f g) h).app I z).app ij d) := by
  dsimp only [dayTensorObj, dayTensorComp, dayTensorHom, dayAssoc, dayAssocHom] at d ⊢
  induction d using Quot.ind with
  | _ r =>
    rcases r with ⟨w, c, pq, rv, k⟩
    induction pq using Quot.ind with
    | _ s =>
      refine Eq.trans (congrArg _ (dayAssocHomApp_mk X J P₁ Q₁ R₁ I z ij w c s rv k)) ?_
      dsimp only [dayBimap]
      refine Eq.trans ?_ (dayAssocHomApp_mk X J P₂ Q₂ R₂ I z ij w c _ _ _).symm
      dsimp only [dayBimap]
      exact (dayObj_mk_eq_q (dayObj_mk_eq_f ((X.mcat unitCat).id_comp _))).trans
        (dayObj_mk_eq_f (by rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp]))

private theorem dayMon_leftUnitor_nat (X : SmallMonPrederivator) (J : SmallCat)
    {P₁ P₂ : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (f : Modification P₁ P₂) (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J (dayUnitObj X J) P₁).comp I).obj z).obj ij) :
    (f.app I z).app ij (((dayLeftUnitor X J P₁).hom.app I z).app ij d) =
    ((dayLeftUnitor X J P₂).hom.app I z).app ij
      (((dayTensorHom X J (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) |>.id _) f).app I z).app ij d) := by
  rcases ij with ⟨i, j⟩
  dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayTensorHom, dayLeftUnitor, dayLeftUnitorHom,
    ] at d ⊢
  induction d using Quot.ind with
  | _ r =>
    rcases r with ⟨x, y, α, p, k⟩
    dsimp only [dayBimap, dayLeftUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    rw [(X.mcat unitCat).id_comp]
    let m := (X.mcat unitCat).comp k ((X.mcat unitCat).comp
      ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α)
        ((X.mcat unitCat).id y)) ((X.mcat unitCat).leftUnitor y).inv)
    have hn := congrArg (fun u => u.app (PUnit.unit, j) p) (f.naturality unitCat m)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hn
    rw [hn]
    have hps := congrArg (fun u => u.app (PUnit.unit, j)
        ((P₁.psIso (pointFunctor i) z).inv.app (PUnit.unit, j)
          (((P₁.comp unitCat).map m).app (PUnit.unit, j) p))) (f.ps_compat (pointFunctor i) z)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hps
    rw [psdNat_psIso_hom_inv P₁ (pointFunctor i) z (PUnit.unit, j)] at hps
    have hps' := congrArg ((P₂.psIso (pointFunctor i) z).inv.app (PUnit.unit, j)) hps
    rw [psdNat_psIso_inv_hom P₂ (pointFunctor i) z (PUnit.unit, j)] at hps'
    exact hps'.symm

private theorem dayMon_rightUnitor_nat (X : SmallMonPrederivator) (J : SmallCat)
    {P₁ P₂ : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (f : Modification P₁ P₂) (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J P₁ (dayUnitObj X J)).comp I).obj z).obj ij) :
    (f.app I z).app ij (((dayRightUnitor X J P₁).hom.app I z).app ij d) =
    ((dayRightUnitor X J P₂).hom.app I z).app ij
      (((dayTensorHom X J f (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) |>.id _)).app I z).app ij d) := by
  rcases ij with ⟨i, j⟩
  dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayTensorHom, dayRightUnitor, dayRightUnitorHom,
    ] at d ⊢
  induction d using Quot.ind with
  | _ r =>
    rcases r with ⟨x, y, p, β, k⟩
    dsimp only [dayBimap, dayRightUnitorHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    rw [(X.mcat unitCat).id_comp]
    let m := (X.mcat unitCat).comp k ((X.mcat unitCat).comp
      ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x)
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
      ((X.mcat unitCat).rightUnitor x).inv)
    have hn := congrArg (fun u => u.app (PUnit.unit, j) p) (f.naturality unitCat m)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hn
    rw [hn]
    have hps := congrArg (fun u => u.app (PUnit.unit, j)
        ((P₁.psIso (pointFunctor i) z).inv.app (PUnit.unit, j)
          (((P₁.comp unitCat).map m).app (PUnit.unit, j) p))) (f.ps_compat (pointFunctor i) z)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hps
    rw [psdNat_psIso_hom_inv P₁ (pointFunctor i) z (PUnit.unit, j)] at hps
    have hps' := congrArg ((P₂.psIso (pointFunctor i) z).inv.app (PUnit.unit, j)) hps
    rw [psdNat_psIso_inv_hom P₂ (pointFunctor i) z (PUnit.unit, j)] at hps'
    exact hps'.symm

private theorem dayMon_pentagon (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R S : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J (dayTensorObj X J (dayTensorObj X J P Q) R) S).comp I).obj z).obj ij) :
    ((dayTensorHom X J (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) |>.id P)
        (dayAssoc X J Q R S).hom).app I z).app ij
      (((dayAssoc X J P (dayTensorObj X J Q R) S).hom.app I z).app ij
        (((dayTensorHom X J (dayAssoc X J P Q R).hom
            (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) |>.id S)).app I z).app ij d)) =
    ((dayAssoc X J P Q (dayTensorObj X J R S)).hom.app I z).app ij
      (((dayAssoc X J (dayTensorObj X J P Q) R S).hom.app I z).app ij d) := by
  dsimp only [internalHomCat, dayTensorHom, dayAssoc, dayAssocHom, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
  dsimp only [dayTensorObj, dayTensorComp] at d
  induction d using Quot.ind with
  | _ r₁ =>
    rcases r₁ with ⟨w₁, d₀, pqr, sv, f₁⟩
    induction pqr using Quot.ind with
    | _ r₂ =>
      rcases r₂ with ⟨w₂, c₀, pq, rv, f₂⟩
      induction pq using Quot.ind with
      | _ r₃ =>
        rcases r₃ with ⟨a₀, b₀, pv, qv, f₃⟩
        dsimp only [dayBimap]
        have hL1 := dayAssocHomApp_mk X J P Q R unitCat w₁ (PUnit.unit, ij.2) w₂ c₀ ⟨a₀, b₀, pv, qv, f₃⟩ rv f₂
        have hR1 := dayAssocHomApp_mk X J (dayTensorObj X J P Q) R S I z ij w₁ d₀ ⟨w₂, c₀, Quot.mk _ ⟨a₀, b₀, pv, qv, f₃⟩, rv, f₂⟩ sv f₁
        have hR2 := dayAssocHomApp_mk X J P Q (dayTensorObj X J R S) I z ij w₂ ((X.mcat unitCat).tensorObj c₀ d₀)
          ⟨a₀, b₀, pv, qv, f₃⟩
          (Quot.mk _ ⟨c₀, d₀, rv, sv, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj c₀ d₀)).symm⟩)
          ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) f₂) ((X.mcat unitCat).id d₀))
            ((X.mcat unitCat).assoc w₂ c₀ d₀).inv))
        have hR : dayAssocHomApp X J P Q (dayTensorObj X J R S) I z ij
            (dayAssocHomApp X J (dayTensorObj X J P Q) R S I z ij
              (Quot.mk _ ⟨w₁, d₀, Quot.mk _ ⟨w₂, c₀, Quot.mk _ ⟨a₀, b₀, pv, qv, f₃⟩, rv, f₂⟩, sv, f₁⟩)) = _ :=
          (congrArg (dayAssocHomApp X J P Q (dayTensorObj X J R S) I z ij) hR1).trans hR2
        refine Eq.trans (congrArg _ (congrArg _ (dayObj_mk_eq_p hL1))) ?_
        refine Eq.trans (congrArg _ (dayAssocHomApp_mk X J P (dayTensorObj X J Q R) S I z ij w₁ d₀ _ sv _)) ?_
        dsimp only [dayBimap]
        refine Eq.trans (dayObj_mk_eq_q (dayAssocHomApp_mk X J Q R S unitCat _ (PUnit.unit, ij.2) _ d₀ _ sv _)) ?_
        refine Eq.trans ?_ hR.symm
        have hqrs :
            (Quot.mk _ ⟨b₀, (X.mcat unitCat).tensorObj c₀ d₀, qv,
              Quot.mk _ ⟨c₀, d₀, rv, sv,
                SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj c₀ d₀)).symm⟩,
              (X.mcat unitCat).comp
                (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj b₀ c₀) d₀)).symm)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                  ((X.mcat unitCat).comp
                    (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ c₀)))
                    (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ c₀)).symm))
                  ((X.mcat unitCat).id d₀)) ((X.mcat unitCat).assoc b₀ c₀ d₀).inv)⟩ :
              (((dayTensorObj X J Q (dayTensorObj X J R S)).comp unitCat).obj
                ((X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj b₀ c₀) d₀)).obj (PUnit.unit, ij.2)) =
            (((dayTensorObj X J Q (dayTensorObj X J R S)).comp unitCat).map
              ((X.mcat unitCat).assoc b₀ c₀ d₀).inv).app (PUnit.unit, ij.2)
              (Quot.mk _ ⟨b₀, (X.mcat unitCat).tensorObj c₀ d₀, qv,
                Quot.mk _ ⟨c₀, d₀, rv, sv,
                  SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj c₀ d₀)).symm⟩,
                SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ ((X.mcat unitCat).tensorObj c₀ d₀))).symm⟩) := by
          dsimp only [dayTensorObj, dayTensorComp, dayPost]
          exact dayObj_mk_eq_f (by
            rw [small_pb_id_map_eq', mon_eqToHom_cancel_r, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp]; rfl)
        have hstep := Quot.sound (DayRel.actR
          (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
          (Q0 := fun y' => (((dayTensorObj X J Q (dayTensorObj X J R S)).comp unitCat).obj y').obj (PUnit.unit, ij.2))
          (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
          (Qmap := fun {_ _} m => (((dayTensorObj X J Q (dayTensorObj X J R S)).comp unitCat).map m).app (PUnit.unit, ij.2))
          ((X.mcat unitCat).assoc b₀ c₀ d₀).inv pv
          (Quot.mk _ ⟨b₀, (X.mcat unitCat).tensorObj c₀ d₀, qv,
            Quot.mk _ ⟨c₀, d₀, rv, sv,
              SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj c₀ d₀)).symm⟩,
            SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ ((X.mcat unitCat).tensorObj c₀ d₀))).symm⟩)
          ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁))
              ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃) ((X.mcat unitCat).id c₀))
                ((X.mcat unitCat).assoc a₀ b₀ c₀).inv))) ((X.mcat unitCat).id d₀))
            ((X.mcat unitCat).assoc a₀ ((X.mcat unitCat).tensorObj b₀ c₀) d₀).inv)))

        have hf_id :
            (X.mcat unitCat).comp ((X.mcat unitCat).id _)
              ((X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.mcat unitCat).id _) f₁)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁))
                    ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp
                      ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃) ((X.mcat unitCat).id c₀))
                      ((X.mcat unitCat).assoc a₀ b₀ c₀).inv))) ((X.mcat unitCat).id d₀))
                  ((X.mcat unitCat).assoc a₀ ((X.mcat unitCat).tensorObj b₀ c₀) d₀).inv)) =
            (X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁))
                ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp
                  ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃) ((X.mcat unitCat).id c₀))
                  ((X.mcat unitCat).assoc a₀ b₀ c₀).inv))) ((X.mcat unitCat).id d₀))
              ((X.mcat unitCat).assoc a₀ ((X.mcat unitCat).tensorObj b₀ c₀) d₀).inv) := by
          rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp]
        have hpent :
            (X.mcat unitCat).comp
              ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁))
                  ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp
                    ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃) ((X.mcat unitCat).id c₀))
                    ((X.mcat unitCat).assoc a₀ b₀ c₀).inv))) ((X.mcat unitCat).id d₀))
                ((X.mcat unitCat).assoc a₀ ((X.mcat unitCat).tensorObj b₀ c₀) d₀).inv))
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) ((X.mcat unitCat).assoc b₀ c₀ d₀).inv) =
            (X.mcat unitCat).comp
              ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) f₂) ((X.mcat unitCat).id d₀))
                ((X.mcat unitCat).assoc w₂ c₀ d₀).inv))
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃)
                ((X.mcat unitCat).id ((X.mcat unitCat).tensorObj c₀ d₀)))
                ((X.mcat unitCat).assoc a₀ b₀ ((X.mcat unitCat).tensorObj c₀ d₀)).inv) := by
          have hsub : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁))
              ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃) ((X.mcat unitCat).id c₀))
                ((X.mcat unitCat).assoc a₀ b₀ c₀).inv)) =
              (X.mcat unitCat).comp ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) f₂)
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
                  ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃) ((X.mcat unitCat).id c₀))
                  ((X.mcat unitCat).assoc a₀ b₀ c₀).inv) :=
            ((X.mcat unitCat).comp_assoc _ _ _).symm
          rw [hsub]
          exact mon_pentagon_day_hom f₁
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₁)) f₂)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w₂)) f₃)
        exact (dayObj_mk_eq_f hf_id).trans ((dayObj_mk_eq_q hqrs).trans (hstep.trans (dayObj_mk_eq_f hpent)))

private theorem dayMon_triangle (X : SmallMonPrederivator) (J : SmallCat)
    (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : (((dayTensorObj X J (dayTensorObj X J P (dayUnitObj X J)) Q).comp I).obj z).obj ij) :
    ((dayTensorHom X J (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) |>.id P)
        (dayLeftUnitor X J Q).hom).app I z).app ij
      (((dayAssoc X J P (dayUnitObj X J) Q).hom.app I z).app ij d) =
    ((dayTensorHom X J (dayRightUnitor X J P).hom
        (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) |>.id Q)).app I z).app ij d := by
  dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayTensorHom, dayAssoc, dayAssocHom,
    dayLeftUnitor, dayLeftUnitorHom, dayRightUnitor, dayRightUnitorHom] at d ⊢
  induction d using Quot.ind with
  | _ r₁ =>
    rcases r₁ with ⟨w, b₀, pu, qv, f₁⟩
    induction pu using Quot.ind with
    | _ r₂ =>
      rcases r₂ with ⟨a₀, u₀, pv, α, f₂⟩
      refine Eq.trans (congrArg _ (dayAssocHomApp_mk X J P (dayUnitObj X J) Q I z ij w b₀ ⟨a₀, u₀, pv, α, f₂⟩ qv f₁)) ?_
      dsimp only [dayBimap, dayLeftUnitorHomApp, dayRightUnitorHomApp]
      let g₂ := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) f₂
      let α' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat u₀)) α
      have hq_eq : (Q.psIso (pointFunctor (I := unitCat) PUnit.unit) ((X.mcat unitCat).tensorObj u₀ b₀)).inv.app (PUnit.unit, ij.2)
          (((Q.comp unitCat).map ((X.mcat unitCat).comp
            (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)).symm)
            ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
              ((X.mcat unitCat).leftUnitor b₀).inv))).app (PUnit.unit, ij.2) qv) =
          ((Q.comp unitCat).map ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)))
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)).symm)
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
                ((X.mcat unitCat).leftUnitor b₀).inv)))).app (PUnit.unit, ij.2) qv := by
        have hmcR := congrArg (fun m => m.app (PUnit.unit, ij.2) qv)
          ((Q.comp unitCat).map_comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)))
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)).symm)
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
                ((X.mcat unitCat).leftUnitor b₀).inv)))
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmcR
        exact (psdNat_psIso_unit_id_inv Q ((X.mcat unitCat).tensorObj u₀ b₀) ij.2 _).trans hmcR.symm
      have hp_eq : (P.psIso (pointFunctor (I := unitCat) PUnit.unit) w).inv.app (PUnit.unit, ij.2)
          (((P.comp unitCat).map ((X.mcat unitCat).comp f₂
            ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
              ((X.mcat unitCat).rightUnitor a₀).inv))).app (PUnit.unit, ij.2) pv) =
          ((P.comp unitCat).map ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
            ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
              ((X.mcat unitCat).rightUnitor a₀).inv)))).app (PUnit.unit, ij.2) pv := by
        have hmcL := congrArg (fun m => m.app (PUnit.unit, ij.2) pv)
          ((P.comp unitCat).map_comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
            ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
              ((X.mcat unitCat).rightUnitor a₀).inv)))
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmcL
        exact (psdNat_psIso_unit_id_inv P w ij.2 _).trans hmcL.symm
      have hL := Quot.sound (DayRel.actL
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, ij.2))
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
          ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
            ((X.mcat unitCat).rightUnitor a₀).inv))) pv qv f₁)
      have hR := Quot.sound (DayRel.actR
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, ij.2))
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)))
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)).symm)
            ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
              ((X.mcat unitCat).leftUnitor b₀).inv))) pv qv
        ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom g₂ ((X.mcat unitCat).id b₀))
          ((X.mcat unitCat).assoc a₀ u₀ b₀).inv)))
      have htri :
          (X.mcat unitCat).comp
            ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom g₂ ((X.mcat unitCat).id b₀))
              ((X.mcat unitCat).assoc a₀ u₀ b₀).inv))
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀)
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)))
                ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)).symm)
                  ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
                    ((X.mcat unitCat).leftUnitor b₀).inv)))) =
          (X.mcat unitCat).comp f₁
            ((X.mcat unitCat).tensorHom
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
                ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
                  ((X.mcat unitCat).rightUnitor a₀).inv)))
              ((X.mcat unitCat).id b₀)) := by
        have hsub1 : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)))
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj u₀ b₀)).symm)
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
                ((X.mcat unitCat).leftUnitor b₀).inv)) =
            (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom α' ((X.mcat unitCat).id b₀))
              ((X.mcat unitCat).leftUnitor b₀).inv := by
          rw [← (X.mcat unitCat).comp_assoc, mon_eqToHom_cancel_r, (X.mcat unitCat).id_comp]
        have hsub2 : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
            ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
              ((X.mcat unitCat).rightUnitor a₀).inv)) =
            (X.mcat unitCat).comp g₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id a₀) α')
              ((X.mcat unitCat).rightUnitor a₀).inv) :=
          ((X.mcat unitCat).comp_assoc _ _ _).symm
        rw [hsub1, hsub2]
        exact mon_triangle_day_hom f₁ g₂ α'
      exact (dayObj_mk_eq_f ((X.mcat unitCat).id_comp _)).trans
        ((dayObj_mk_eq_q hq_eq).trans (hR.trans ((dayObj_mk_eq_f htri).trans
          (hL.symm.trans ((dayObj_mk_eq_p hp_eq.symm).trans (dayObj_mk_eq_f ((X.mcat unitCat).id_comp _).symm))))))

private def dayMonStructure (X : SmallMonPrederivator) (J : SmallCat) :
    MonStructureOn (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) where
  tensorObj := dayTensorObj X J
  tensorHom := dayTensorHom X J
  tensor_id := fun P Q => mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayTensorHom] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      dsimp only [dayBimap]; cases r; dsimp only; exact dayObj_mk_eq_f ((X.mcat unitCat).id_comp _)
  tensor_comp := fun g₁ f₁ g₂ f₂ => mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayTensorObj, dayTensorComp, dayTensorHom] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      dsimp only [dayBimap]; cases r; dsimp only; exact dayObj_mk_eq_f (by rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp])
  unitObj := dayUnitObj X J
  assoc := dayAssoc X J
  assoc_nat := fun f g h => mod_ext fun I z => setDiagHom_ext fun ij d => dayMon_assoc_nat X J f g h I z ij d
  leftUnitor := dayLeftUnitor X J
  leftUnitor_nat := fun f => mod_ext fun I z => setDiagHom_ext fun ij d => dayMon_leftUnitor_nat X J f I z ij d
  rightUnitor := dayRightUnitor X J
  rightUnitor_nat := fun f => mod_ext fun I z => setDiagHom_ext fun ij d => dayMon_rightUnitor_nat X J f I z ij d
  pentagon := fun P Q R S => mod_ext fun I z => setDiagHom_ext fun ij d => dayMon_pentagon X J P Q R S I z ij d
  triangle := fun P Q => mod_ext fun I z => setDiagHom_ext fun ij d => dayMon_triangle X J P Q I z ij d

private theorem dayTensorHom_id_app (X : SmallMonPrederivator) (J : SmallCat)
    (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj)
    (d : ((dayTensorComp X J P Q I).obj z).obj ij) :
    ((dayTensorHom X J
      ((internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)).id P)
      ((internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)).id Q)).app I z).app ij d = d := by
  induction d using Quot.ind with
  | _ r =>
    dsimp only [dayTensorHom, dayBimap, internalHomCat, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    cases r
    exact dayObj_mk_eq_f ((X.mcat unitCat).id_comp _)

private theorem mon_pb_leftUnitor_of_rfl {C : LargeCat} {M : MonStructureOn C}
    {P' : C.Obj}
    {f : C.Hom (M.tensorObj M.unitObj P') P'}
    (hf : f = (M.leftUnitor P').hom) :
    C.comp f (C.id _) =
      C.comp (M.leftUnitor P').hom (M.tensorHom (C.id M.unitObj) (C.id P')) := by
  rw [M.tensor_id, C.comp_id, C.comp_id, hf]

private theorem mon_pb_rightUnitor_of_rfl {C : LargeCat} {M : MonStructureOn C}
    {P' : C.Obj}
    {f : C.Hom (M.tensorObj P' M.unitObj) P'}
    (hf : f = (M.rightUnitor P').hom) :
    C.comp f (C.id _) =
      C.comp (M.rightUnitor P').hom (M.tensorHom (C.id P') (C.id M.unitObj)) := by
  rw [M.tensor_id, C.comp_id, C.comp_id, hf]

private theorem dayMonPrederiv_pb2_tensor (X : SmallMonPrederivator)
    {J₁ J₂ : SmallCat} {u v : CatFunctor J₁ J₂} (α : CatNatTrans u v)
    (P Q : ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₂).Obj) :
    ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
      (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb v).obj ((dayMonStructure X J₂).tensorObj P Q) =
        (dayMonStructure X J₁).tensorObj (((internalHomVSetPrederiv X.toSmallPrederivator).pb v).obj P)
          (((internalHomVSetPrederiv X.toSmallPrederivator).pb v).obj Q)))
      ((internalHomVSetPrederiv X.toSmallPrederivator).pb2 α ((dayMonStructure X J₂).tensorObj P Q)) =
      ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
        ((dayMonStructure X J₁).tensorHom
          ((internalHomVSetPrederiv X.toSmallPrederivator).pb2 α P)
          ((internalHomVSetPrederiv X.toSmallPrederivator).pb2 α Q))
        (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj P Q) =
          (dayMonStructure X J₁).tensorObj (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P)
            (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj Q))) :=
  mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomVSetPrederiv, internalHomVSetPb2, internalHomVSetPbObj, internalHomCat,
      dayMonStructure, dayTensorObj, dayTensorComp, dayTensorHom, LargeCat.eqToHom,
      prodNatTrans, CatNatTrans.id] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      dsimp only [dayBimap]; cases r; dsimp only
      have h1 : pointNatTrans (I := I) (I.id ij.1) = CatNatTrans.id (pointFunctor ij.1) := rfl
      exact dayObj_mk_eq_f (by rw [h1, X.pb2_id, (X.mcat unitCat).id_comp])

private theorem dayMonPrederiv_pb2_unit (X : SmallMonPrederivator)
    {J₁ J₂ : SmallCat} {u v : CatFunctor J₁ J₂} (α : CatNatTrans u v) :
    ((internalHomVSetPrederiv X.toSmallPrederivator).pb2 α (dayMonStructure X J₂).unitObj) =
      ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
        (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb v).obj (dayMonStructure X J₂).unitObj =
          (dayMonStructure X J₁).unitObj).symm)
        (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj (dayMonStructure X J₂).unitObj =
          (dayMonStructure X J₁).unitObj)) :=
  mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomVSetPrederiv, internalHomVSetPb2, internalHomVSetPbObj, internalHomCat,
      dayMonStructure, dayUnitObj, dayUnitComp, LargeCat.eqToHom,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodNatTrans, CatNatTrans.id] at d ⊢
    have h1 : pointNatTrans (I := I) (I.id ij.1) = CatNatTrans.id (pointFunctor ij.1) := rfl
    rw [h1, X.pb2_id, (X.mcat unitCat).id_comp]

private theorem dayMonPrederiv_pb_assoc (X : SmallMonPrederivator)
    {J₁ J₂ : SmallCat} (u : CatFunctor J₁ J₂)
    (P Q R : ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₂).Obj) :
    ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
      (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj P ((dayMonStructure X J₂).tensorObj Q R)) = _))
      (((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
        (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).map ((dayMonStructure X J₂).assoc P Q R).hom)
        (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj ((dayMonStructure X J₂).tensorObj P Q) R) = _).symm)) =
      ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
        ((dayMonStructure X J₁).tensorHom
          (((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).id (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P))
          (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj Q R) = _).symm))
        (((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
          ((dayMonStructure X J₁).assoc (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P)
            (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj Q)
            (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj R)).hom
          ((dayMonStructure X J₁).tensorHom
            (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj P Q) = _))
            (((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).id (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj R)))) :=
  mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomVSetPrederiv, internalHomVSetPbMap, internalHomVSetPbObj, internalHomCat,
      dayMonStructure, LargeCat.eqToHom] at d ⊢
    let id₁ := (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J₁)).id
    have h1 := dayTensorHom_id_app X J₁
      (dayTensorObj X J₁ (internalHomVSetPbObj u P) (internalHomVSetPbObj u Q))
      (internalHomVSetPbObj u R) I z ij d
    have h2 := dayTensorHom_id_app X J₁
      (internalHomVSetPbObj u P)
      (dayTensorObj X J₁ (internalHomVSetPbObj u Q) (internalHomVSetPbObj u R)) I z ij
      (((dayAssoc X J₁ (internalHomVSetPbObj u P) (internalHomVSetPbObj u Q) (internalHomVSetPbObj u R)).hom.app I z).app ij d)
    exact ((congrArg (fun x => ((dayTensorHom X J₁ (id₁ (internalHomVSetPbObj u P))
      (id₁ (dayTensorObj X J₁ (internalHomVSetPbObj u Q) (internalHomVSetPbObj u R)))).app I z).app ij
      (((dayAssoc X J₁ (internalHomVSetPbObj u P) (internalHomVSetPbObj u Q) (internalHomVSetPbObj u R)).hom.app I z).app ij x)) h1).trans h2).symm

private theorem dayMonPrederiv_pb_leftUnitor (X : SmallMonPrederivator)
    {J₁ J₂ : SmallCat} (u : CatFunctor J₁ J₂)
    (P : ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₂).Obj) :
    ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
      (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).map ((dayMonStructure X J₂).leftUnitor P).hom)
      (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj (dayMonStructure X J₂).unitObj P) = _).symm) =
      ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
        ((dayMonStructure X J₁).leftUnitor (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P)).hom
        ((dayMonStructure X J₁).tensorHom
          (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj (dayMonStructure X J₂).unitObj = _))
          (((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).id (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P))) :=
  mon_pb_leftUnitor_of_rfl (C := internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J₁))
    (M := dayMonStructure X J₁)
    (P' := internalHomVSetPbObj u P)
    (f := internalHomVSetPbMap u (dayLeftUnitor X J₂ P).hom)
    (mod_ext fun _ _ => setDiagHom_ext fun _ _ => rfl)

private theorem dayMonPrederiv_pb_rightUnitor (X : SmallMonPrederivator)
    {J₁ J₂ : SmallCat} (u : CatFunctor J₁ J₂)
    (P : ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₂).Obj) :
    ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
      (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).map ((dayMonStructure X J₂).rightUnitor P).hom)
      (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj ((dayMonStructure X J₂).tensorObj P (dayMonStructure X J₂).unitObj) = _).symm) =
      ((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).comp
        ((dayMonStructure X J₁).rightUnitor (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P)).hom
        ((dayMonStructure X J₁).tensorHom
          (((internalHomVSetPrederiv X.toSmallPrederivator).cat J₁).id (((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj P))
          (LargeCat.eqToHom (rfl : ((internalHomVSetPrederiv X.toSmallPrederivator).pb u).obj (dayMonStructure X J₂).unitObj = _))) :=
  mon_pb_rightUnitor_of_rfl (C := internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J₁))
    (M := dayMonStructure X J₁)
    (P' := internalHomVSetPbObj u P)
    (f := internalHomVSetPbMap u (dayRightUnitor X J₂ P).hom)
    (mod_ext fun _ _ => setDiagHom_ext fun _ _ => rfl)

private def dayMonPrederiv (X : SmallMonPrederivator) :
    MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator) where
  mon := dayMonStructure X
  pb_tensor_obj := fun _ _ _ => rfl
  pb_tensor_map := fun {_ _} _ {_ _ _ _} _ _ => rfl
  pb_unit_obj := fun _ => rfl
  pb2_tensor := fun {_ _} {_ _} α P Q => dayMonPrederiv_pb2_tensor X α P Q
  pb2_unit := fun {_ _} {_ _} α => dayMonPrederiv_pb2_unit X α
  pb_assoc := fun {_ _} u P Q R => dayMonPrederiv_pb_assoc X u P Q R
  pb_leftUnitor := fun {_ _} u P => dayMonPrederiv_pb_leftUnitor X u P
  pb_rightUnitor := fun {_ _} u P => dayMonPrederiv_pb_rightUnitor X u P


/-! ### Part 2C: Im-Kelly Universal Property of Day Convolution -/

private theorem pbPointIso_tensor_eq (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) (i : I.Obj) (x y : (X.mcat K).Obj) :
    (X.mcat unitCat).comp
      ((X.pb (pointFunctor i)).map (SmallCat.eqToHom (X.pb_tensor_obj u x y)))
      ((X.mcat unitCat).comp (pbPointIso X u i ((X.mcat K).tensorObj x y)).hom
        (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (u.obj i)) x y).symm)) =
    (X.mcat unitCat).comp
      (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) ((X.pb u).obj x) ((X.pb u).obj y)).symm)
      ((X.mcat unitCat).tensorHom (pbPointIso X u i x).hom (pbPointIso X u i y).hom) := by
  dsimp only [pbPointIso]
  have haux : ∀ {a₁ b₁ a₂ b₂ : (X.mcat unitCat).Obj} {c₁ c₂ : (X.mcat I).Obj}
      {t₁ : (X.mcat unitCat).Obj}
      (e₁ : a₁ = b₁) (e₂ : a₂ = b₂) (e₃ : c₁ = c₂)
      (e₄ : t₁ = (X.pb (pointFunctor i)).obj c₁)
      (e₅ : (X.mcat unitCat).tensorObj a₁ a₂ = t₁)
      (e₆ : (X.mcat unitCat).tensorObj b₁ b₂ = (X.pb (pointFunctor i)).obj c₂),
      (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom e₃))
        ((X.mcat unitCat).comp (SmallCat.eqToHom e₄) (SmallCat.eqToHom e₅)) =
      (X.mcat unitCat).comp (SmallCat.eqToHom e₆)
        ((X.mcat unitCat).tensorHom (SmallCat.eqToHom e₁) (SmallCat.eqToHom e₂)) := by
    intro _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆
    cases e₁; cases e₂; cases e₃; cases e₅
    dsimp only [SmallCat.eqToHom]
    rw [(X.pb (pointFunctor i)).map_id, (X.mcat unitCat).tensor_id,
        (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_id]
  exact haux _ _ (X.pb_tensor_obj u x y) _ (X.pb_tensor_obj (pointFunctor (u.obj i)) x y).symm
    (X.pb_tensor_obj (pointFunctor i) ((X.pb u).obj x) ((X.pb u).obj y)).symm

private def dayImKellyToFun (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (φ : Modification (dayTensorObj X J P Q) R) :
    Modification (extProd X J P Q) (precompTensor X J R) where
  app := fun I xy =>
    { app := fun ij pq =>
        (φ.app I ((X.mcat I).tensorObj xy.1 xy.2)).app ij
          (Quot.mk _ ⟨(X.pb (pointFunctor ij.1)).obj xy.1, (X.pb (pointFunctor ij.1)).obj xy.2,
            (P.psIso (pointFunctor ij.1) xy.1).hom.app (PUnit.unit, ij.2) pq.1,
            (Q.psIso (pointFunctor ij.1) xy.2).hom.app (PUnit.unit, ij.2) pq.2,
            SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor ij.1) xy.1 xy.2).symm⟩)
      naturality := fun {ij₁ ij₂} fg pq => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        dsimp only [extProd, precompTensor] at pq ⊢
        have hφ := (φ.app I ((X.mcat I).tensorObj xy.1 xy.2)).naturality (a := (i₁, j₁)) (b := (i₂, j₂)) (f₁, f₂)
          (Quot.mk _ ⟨(X.pb (pointFunctor i₁)).obj xy.1, (X.pb (pointFunctor i₁)).obj xy.2,
            (P.psIso (pointFunctor i₁) xy.1).hom.app (PUnit.unit, j₁) pq.1,
            (Q.psIso (pointFunctor i₁) xy.2).hom.app (PUnit.unit, j₁) pq.2,
            SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i₁) xy.1 xy.2).symm⟩)
        dsimp only [dayTensorObj, dayTensorComp, dayBimap] at hφ
        rw [hφ]
        apply congrArg ((φ.app I ((X.mcat I).tensorObj xy.1 xy.2)).app (i₂, j₂))
        have hp0 := psdNat_psIso_point_nat2 P xy.1 (ij₁ := (i₁, j₁)) (ij₂ := (i₂, j₂)) (f₁, f₂)
          ((P.psIso (pointFunctor i₁) xy.1).hom.app (PUnit.unit, j₁) pq.1)
        have hpinv := psdNat_psIso_inv_hom P (pointFunctor i₁) xy.1 (PUnit.unit, j₁) pq.1
        dsimp only [prodCat] at hp0
        rw [hpinv] at hp0
        have hp := (congrArg ((P.psIso (pointFunctor i₂) xy.1).hom.app (PUnit.unit, j₂)) hp0).trans
          (psdNat_psIso_hom_inv P (pointFunctor i₂) xy.1 (PUnit.unit, j₂) _)
        have hq0 := psdNat_psIso_point_nat2 Q xy.2 (ij₁ := (i₁, j₁)) (ij₂ := (i₂, j₂)) (f₁, f₂)
          ((Q.psIso (pointFunctor i₁) xy.2).hom.app (PUnit.unit, j₁) pq.2)
        have hqinv := psdNat_psIso_inv_hom Q (pointFunctor i₁) xy.2 (PUnit.unit, j₁) pq.2
        dsimp only [prodCat] at hq0
        rw [hqinv] at hq0
        have hq := (congrArg ((Q.psIso (pointFunctor i₂) xy.2).hom.app (PUnit.unit, j₂)) hq0).trans
          (psdNat_psIso_hom_inv Q (pointFunctor i₂) xy.2 (PUnit.unit, j₂) _)
        have hL := Quot.sound (DayRel.actL
          (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j₂))
          (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j₂))
          (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j₂))
          (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j₂))
          ((X.pb2 (pointNatTrans f₁)).app xy.1)
          (((P.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj xy.1)).map (PUnit.unit, f₂)
            ((P.psIso (pointFunctor i₁) xy.1).hom.app (PUnit.unit, j₁) pq.1))
          (((Q.comp unitCat).map ((X.pb2 (pointNatTrans f₁)).app xy.2)).app (PUnit.unit, j₂)
            (((Q.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj xy.2)).map (PUnit.unit, f₂)
              ((Q.psIso (pointFunctor i₁) xy.2).hom.app (PUnit.unit, j₁) pq.2)))
          (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i₂) xy.1 xy.2).symm))
        have hR := Quot.sound (DayRel.actR
          (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j₂))
          (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j₂))
          (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j₂))
          (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j₂))
          ((X.pb2 (pointNatTrans f₁)).app xy.2)
          (((P.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj xy.1)).map (PUnit.unit, f₂)
            ((P.psIso (pointFunctor i₁) xy.1).hom.app (PUnit.unit, j₁) pq.1))
          (((Q.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj xy.2)).map (PUnit.unit, f₂)
            ((Q.psIso (pointFunctor i₁) xy.2).hom.app (PUnit.unit, j₁) pq.2))
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i₂) xy.1 xy.2).symm)
            ((X.mcat unitCat).tensorHom ((X.pb2 (pointNatTrans f₁)).app xy.1)
              ((X.mcat unitCat).id ((X.pb (pointFunctor i₂)).obj xy.2)))))
        have hm : (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app ((X.mcat I).tensorObj xy.1 xy.2))
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i₁) xy.1 xy.2).symm) =
            (X.mcat unitCat).comp
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i₂) xy.1 xy.2).symm)
                ((X.mcat unitCat).tensorHom ((X.pb2 (pointNatTrans f₁)).app xy.1)
                  ((X.mcat unitCat).id ((X.pb (pointFunctor i₂)).obj xy.2))))
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id ((X.pb (pointFunctor i₁)).obj xy.1))
                ((X.pb2 (pointNatTrans f₁)).app xy.2)) := by
          rw [X.pb2_tensor (pointNatTrans f₁) xy.1 xy.2,
              (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
              small_eqToHom_cancel_l, (X.mcat unitCat).comp_id,
              (X.mcat unitCat).comp_assoc,
              ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]
        exact (dayObj_mk_eq_f hm).trans (hR.symm.trans (hL.symm.trans
          ((dayObj_mk_eq_p hp.symm).trans (dayObj_mk_eq_q hq.symm)))) }
  naturality := fun I {xy₁ xy₂} fg => setDiagHom_ext fun ij pq => by
    rcases ij with ⟨i, j⟩
    dsimp only [extProd, precompTensor, prodSmallPrederiv, prodCat, vSetMon,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at xy₁ xy₂ fg pq ⊢
    have hφ := congrArg (fun m => m.app (i, j)
      (Quot.mk _ ⟨(X.pb (pointFunctor i)).obj xy₁.1, (X.pb (pointFunctor i)).obj xy₁.2,
        (P.psIso (pointFunctor i) xy₁.1).hom.app (PUnit.unit, j) pq.1,
        (Q.psIso (pointFunctor i) xy₁.2).hom.app (PUnit.unit, j) pq.2,
        SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy₁.1 xy₁.2).symm⟩))
      (φ.naturality I ((X.mcat I).tensorHom fg.1 fg.2))
    dsimp only [dayTensorObj, dayTensorComp, dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hφ
    rw [hφ]
    apply congrArg ((φ.app I ((X.mcat I).tensorObj xy₂.1 xy₂.2)).app (i, j))
    have hp := psdNat_psIso_hom_map_point P i j fg.1 pq.1
    have hq := psdNat_psIso_hom_map_point Q i j fg.2 pq.2
    have hL := Quot.sound (DayRel.actL
      (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
      (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
      (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
      (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
      ((X.pb (pointFunctor i)).map fg.1)
      ((P.psIso (pointFunctor i) xy₁.1).hom.app (PUnit.unit, j) pq.1)
      (((Q.comp unitCat).map ((X.pb (pointFunctor i)).map fg.2)).app (PUnit.unit, j)
        ((Q.psIso (pointFunctor i) xy₁.2).hom.app (PUnit.unit, j) pq.2))
      (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy₂.1 xy₂.2).symm))
    have hR := Quot.sound (DayRel.actR
      (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
      (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
      (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
      (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
      ((X.pb (pointFunctor i)).map fg.2)
      ((P.psIso (pointFunctor i) xy₁.1).hom.app (PUnit.unit, j) pq.1)
      ((Q.psIso (pointFunctor i) xy₁.2).hom.app (PUnit.unit, j) pq.2)
      ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy₂.1 xy₂.2).symm)
        ((X.mcat unitCat).tensorHom ((X.pb (pointFunctor i)).map fg.1)
          ((X.mcat unitCat).id ((X.pb (pointFunctor i)).obj xy₂.2)))))
    have hm : (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.mcat I).tensorHom fg.1 fg.2))
        (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy₁.1 xy₁.2).symm) =
        (X.mcat unitCat).comp
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy₂.1 xy₂.2).symm)
            ((X.mcat unitCat).tensorHom ((X.pb (pointFunctor i)).map fg.1)
              ((X.mcat unitCat).id ((X.pb (pointFunctor i)).obj xy₂.2))))
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id ((X.pb (pointFunctor i)).obj xy₁.1))
            ((X.pb (pointFunctor i)).map fg.2)) := by
      rw [X.pb_tensor_map (pointFunctor i) fg.1 fg.2,
          (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
          small_eqToHom_cancel_l, (X.mcat unitCat).comp_id,
          (X.mcat unitCat).comp_assoc,
          ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]
    exact (dayObj_mk_eq_f hm).trans (hR.symm.trans (hL.symm.trans
      ((dayObj_mk_eq_p hp.symm).trans (dayObj_mk_eq_q hq.symm))))
  ps_compat := fun {I K} u xy => setDiagHom_ext fun ij pq => by
    rcases ij with ⟨i, j⟩
    dsimp only [extProd, precompTensor, prodSmallPrederiv, prodCat, vSetMon,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at xy pq ⊢
    have hps := congrArg (fun m => m.app (i, j)
      (Quot.mk _ ⟨(X.pb (pointFunctor (u.obj i))).obj xy.1, (X.pb (pointFunctor (u.obj i))).obj xy.2,
        (P.psIso (pointFunctor (u.obj i)) xy.1).hom.app (PUnit.unit, j) pq.1,
        (Q.psIso (pointFunctor (u.obj i)) xy.2).hom.app (PUnit.unit, j) pq.2,
        SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (u.obj i)) xy.1 xy.2).symm⟩))
      (φ.ps_compat u ((X.mcat K).tensorObj xy.1 xy.2))
    have hnat := congrArg (fun m => m.app (i, j)
      (((dayTensorObj X J P Q).psIso u ((X.mcat K).tensorObj xy.1 xy.2)).hom.app (i, j)
        (Quot.mk _ ⟨(X.pb (pointFunctor (u.obj i))).obj xy.1, (X.pb (pointFunctor (u.obj i))).obj xy.2,
          (P.psIso (pointFunctor (u.obj i)) xy.1).hom.app (PUnit.unit, j) pq.1,
          (Q.psIso (pointFunctor (u.obj i)) xy.2).hom.app (PUnit.unit, j) pq.2,
          SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (u.obj i)) xy.1 xy.2).symm⟩)))
      (φ.naturality I (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2)))
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso, dayPost,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hps hnat
    rw [← hps, hnat]
    apply congrArg ((φ.app I ((X.mcat I).tensorObj ((X.pb u).obj xy.1) ((X.pb u).obj xy.2))).app (i, j))
    have hp0 := psdNat_psIso_point_comp P u xy.1 (i, j)
      ((P.psIso (pointFunctor (u.obj i)) xy.1).hom.app (PUnit.unit, j) pq.1)
    have hpinv := psdNat_psIso_inv_hom P (pointFunctor (u.obj i)) xy.1 (PUnit.unit, j) pq.1
    dsimp only [prodCat] at hp0
    rw [hpinv] at hp0
    have hp := (congrArg ((P.psIso (pointFunctor i) ((X.pb u).obj xy.1)).hom.app (PUnit.unit, j)) hp0.symm).trans
      (psdNat_psIso_hom_inv P (pointFunctor i) ((X.pb u).obj xy.1) (PUnit.unit, j) _)
    have hq0 := psdNat_psIso_point_comp Q u xy.2 (i, j)
      ((Q.psIso (pointFunctor (u.obj i)) xy.2).hom.app (PUnit.unit, j) pq.2)
    have hqinv := psdNat_psIso_inv_hom Q (pointFunctor (u.obj i)) xy.2 (PUnit.unit, j) pq.2
    dsimp only [prodCat] at hq0
    rw [hqinv] at hq0
    have hq := (congrArg ((Q.psIso (pointFunctor i) ((X.pb u).obj xy.2)).hom.app (PUnit.unit, j)) hq0.symm).trans
      (psdNat_psIso_hom_inv Q (pointFunctor i) ((X.pb u).obj xy.2) (PUnit.unit, j) _)
    have hL := Quot.sound (DayRel.actL
      (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
      (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
      (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
      (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
      (pbPointIso X u i xy.1).hom
      ((P.psIso (pointFunctor (u.obj i)) xy.1).hom.app (PUnit.unit, j) pq.1)
      (((Q.comp unitCat).map (pbPointIso X u i xy.2).hom).app (PUnit.unit, j)
        ((Q.psIso (pointFunctor (u.obj i)) xy.2).hom.app (PUnit.unit, j) pq.2))
      (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) ((X.pb u).obj xy.1) ((X.pb u).obj xy.2)).symm))
    have hR := Quot.sound (DayRel.actR
      (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
      (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
      (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
      (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
      (pbPointIso X u i xy.2).hom
      ((P.psIso (pointFunctor (u.obj i)) xy.1).hom.app (PUnit.unit, j) pq.1)
      ((Q.psIso (pointFunctor (u.obj i)) xy.2).hom.app (PUnit.unit, j) pq.2)
      ((X.mcat unitCat).comp
        (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) ((X.pb u).obj xy.1) ((X.pb u).obj xy.2)).symm)
        ((X.mcat unitCat).tensorHom (pbPointIso X u i xy.1).hom
          ((X.mcat unitCat).id ((X.pb (pointFunctor i)).obj ((X.pb u).obj xy.2))))))
    have hm : (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2)))
        ((X.mcat unitCat).comp (pbPointIso X u i ((X.mcat K).tensorObj xy.1 xy.2)).hom
          (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (u.obj i)) xy.1 xy.2).symm)) =
        (X.mcat unitCat).comp
          ((X.mcat unitCat).comp
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) ((X.pb u).obj xy.1) ((X.pb u).obj xy.2)).symm)
            ((X.mcat unitCat).tensorHom (pbPointIso X u i xy.1).hom
              ((X.mcat unitCat).id ((X.pb (pointFunctor i)).obj ((X.pb u).obj xy.2)))))
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id ((X.pb (pointFunctor (u.obj i))).obj xy.1))
            (pbPointIso X u i xy.2).hom) := by
      rw [pbPointIso_tensor_eq X u i xy.1 xy.2, (X.mcat unitCat).comp_assoc,
          ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]
    exact ((dayObj_mk_eq_f hm).trans (hR.symm.trans (hL.symm.trans
      ((dayObj_mk_eq_p hp.symm).trans (dayObj_mk_eq_q hq.symm))))).symm

private def dayImKellyInvApp (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (ψ : Modification (extProd X J P Q) (precompTensor X J R))
    (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj) :
    (((dayTensorObj X J P Q).comp I).obj z).obj ij → ((R.comp I).obj z).obj ij :=
  Quot.lift
    (fun r =>
      (R.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
        (((R.comp unitCat).map r.f).app (PUnit.unit, ij.2)
          ((ψ.app unitCat (r.x, r.y)).app (PUnit.unit, ij.2) (r.p, r.q))))
    (by
      intro r₁ r₂ hrel
      cases hrel with
      | @actL x₁ x₂ y α p q f =>
        apply congrArg ((R.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2))
        have hnat : ((R.comp unitCat).map ((X.mcat unitCat).tensorHom α ((X.mcat unitCat).id y))).app (PUnit.unit, ij.2)
            ((ψ.app unitCat (x₁, y)).app (PUnit.unit, ij.2) (p, q)) =
            (ψ.app unitCat (x₂, y)).app (PUnit.unit, ij.2)
              (((P.comp unitCat).map α).app (PUnit.unit, ij.2) p,
               ((Q.comp unitCat).map ((X.mcat unitCat).id y)).app (PUnit.unit, ij.2) q) :=
          congrArg (fun (m : SetDiagramHom _ _) => m.app (PUnit.unit, ij.2) (p, q))
            (ψ.naturality unitCat (x := (x₁, y)) (y := (x₂, y)) (α, (X.mcat unitCat).id y))
        have hqid : ((Q.comp unitCat).map ((X.mcat unitCat).id y)).app (PUnit.unit, ij.2) q = q :=
          congrArg (fun (m : SetDiagramHom _ _) => m.app (PUnit.unit, ij.2) q) ((Q.comp unitCat).map_id y)
        rw [hqid] at hnat
        have hmc : ((R.comp unitCat).map ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom α ((X.mcat unitCat).id y)))).app (PUnit.unit, ij.2)
            ((ψ.app unitCat (x₁, y)).app (PUnit.unit, ij.2) (p, q)) =
            ((R.comp unitCat).map f).app (PUnit.unit, ij.2)
              (((R.comp unitCat).map ((X.mcat unitCat).tensorHom α ((X.mcat unitCat).id y))).app (PUnit.unit, ij.2)
                ((ψ.app unitCat (x₁, y)).app (PUnit.unit, ij.2) (p, q))) :=
          congrArg (fun (m : SetDiagramHom _ _) => m.app (PUnit.unit, ij.2) ((ψ.app unitCat (x₁, y)).app (PUnit.unit, ij.2) (p, q)))
            ((R.comp unitCat).map_comp f ((X.mcat unitCat).tensorHom α ((X.mcat unitCat).id y)))
        exact (congrArg (((R.comp unitCat).map f).app (PUnit.unit, ij.2)) hnat.symm).trans hmc.symm
      | @actR x y₁ y₂ β p q f =>
        apply congrArg ((R.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2))
        have hnat : ((R.comp unitCat).map ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β)).app (PUnit.unit, ij.2)
            ((ψ.app unitCat (x, y₁)).app (PUnit.unit, ij.2) (p, q)) =
            (ψ.app unitCat (x, y₂)).app (PUnit.unit, ij.2)
              (((P.comp unitCat).map ((X.mcat unitCat).id x)).app (PUnit.unit, ij.2) p,
               ((Q.comp unitCat).map β).app (PUnit.unit, ij.2) q) :=
          congrArg (fun (m : SetDiagramHom _ _) => m.app (PUnit.unit, ij.2) (p, q))
            (ψ.naturality unitCat (x := (x, y₁)) (y := (x, y₂)) ((X.mcat unitCat).id x, β))
        have hpid : ((P.comp unitCat).map ((X.mcat unitCat).id x)).app (PUnit.unit, ij.2) p = p :=
          congrArg (fun (m : SetDiagramHom _ _) => m.app (PUnit.unit, ij.2) p) ((P.comp unitCat).map_id x)
        rw [hpid] at hnat
        have hmc : ((R.comp unitCat).map ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β))).app (PUnit.unit, ij.2)
            ((ψ.app unitCat (x, y₁)).app (PUnit.unit, ij.2) (p, q)) =
            ((R.comp unitCat).map f).app (PUnit.unit, ij.2)
              (((R.comp unitCat).map ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β)).app (PUnit.unit, ij.2)
                ((ψ.app unitCat (x, y₁)).app (PUnit.unit, ij.2) (p, q))) :=
          congrArg (fun (m : SetDiagramHom _ _) => m.app (PUnit.unit, ij.2) ((ψ.app unitCat (x, y₁)).app (PUnit.unit, ij.2) (p, q)))
            ((R.comp unitCat).map_comp f ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) β))
        exact (congrArg (((R.comp unitCat).map f).app (PUnit.unit, ij.2)) hnat.symm).trans hmc.symm)

private def dayImKellyInvFun (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (ψ : Modification (extProd X J P Q) (precompTensor X J R)) :
    Modification (dayTensorObj X J P Q) R where
  app := fun I z =>
    { app := fun ij => dayImKellyInvApp X J P Q R ψ I z ij
      naturality := fun {ij₁ ij₂} fg d => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        dsimp only [dayTensorObj, dayTensorComp] at d ⊢
        induction d using Quot.ind with
        | _ r =>
          rcases r with ⟨x, y, p, q, f⟩
          dsimp only [dayBimap, dayImKellyInvApp]
          have hψ := (ψ.app unitCat (x, y)).naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, f₂) (p, q)
          dsimp only [extProd, precompTensor, vSetMon] at hψ
          rw [← hψ]
          have hrf := ((R.comp unitCat).map f).naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, f₂)
            ((ψ.app unitCat (x, y)).app (PUnit.unit, j₁) (p, q))
          have hmc := congrArg (fun m => m.app (PUnit.unit, j₂)
              (((R.comp unitCat).obj ((X.mcat unitCat).tensorObj x y)).map (PUnit.unit, f₂)
                ((ψ.app unitCat (x, y)).app (PUnit.unit, j₁) (p, q))))
            ((R.comp unitCat).map_comp ((X.pb2 (pointNatTrans f₁)).app z) f)
          dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
          rw [hmc, ← hrf]
          exact psdNat_psIso_point_nat2 R z (ij₁ := (i₁, j₁)) (ij₂ := (i₂, j₂)) (f₁, f₂) _ }
  naturality := fun I {z₁ z₂} g => setDiagHom_ext fun ij d => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, q, f⟩
      dsimp only [dayPost, dayImKellyInvApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      have hmc := congrArg (fun m => m.app (PUnit.unit, j) ((ψ.app unitCat (x, y)).app (PUnit.unit, j) (p, q)))
        ((R.comp unitCat).map_comp ((X.pb (pointFunctor i)).map g) f)
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      rw [hmc]
      exact psdNat_psIso_inv_map_point R i j g _
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, q, f⟩
      dsimp only [dayPost, dayImKellyInvApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      have hmc := congrArg (fun m => m.app (PUnit.unit, j) ((ψ.app unitCat (x, y)).app (PUnit.unit, j) (p, q)))
        ((R.comp unitCat).map_comp (pbPointIso X u i z).hom f)
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      rw [hmc]
      exact psdNat_psIso_point_comp R u z (i, j) _

private def dayImKelly (X : SmallMonPrederivator) (J : SmallCat)
    (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Equiv1 (Modification (dayTensorObj X J P Q) R)
      (Modification (extProd X J P Q) (precompTensor X J R)) where
  toFun := dayImKellyToFun X J P Q R
  invFun := dayImKellyInvFun X J P Q R
  left_inv := fun φ => mod_ext fun I z => setDiagHom_ext fun ij d => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, q, f⟩
      dsimp only [dayImKellyInvFun, dayImKellyInvApp, dayImKellyToFun]
      have hp := psdNat_psIso_unit_id P x j p
      have hq := psdNat_psIso_unit_id Q y j q
      have hL := Quot.sound (DayRel.actL
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
        (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
        (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
        (SmallCat.eqToHom (X.pb_id_obj unitCat x))
        ((P.psIso (pointFunctor (I := unitCat) PUnit.unit) x).hom.app (PUnit.unit, j) p)
        ((Q.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) q)
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm)
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) (SmallCat.eqToHom (X.pb_id_obj unitCat y)))))
      have hR := Quot.sound (DayRel.actR
        (P0 := fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
        (Q0 := fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
        (Pmap := fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
        (Qmap := fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
        (SmallCat.eqToHom (X.pb_id_obj unitCat y))
        p ((Q.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) q)
        (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm))
      rw [hp] at hL
      rw [hq] at hR
      have hm : SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := unitCat) PUnit.unit) x y).symm =
          (X.mcat unitCat).comp
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm)
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) (SmallCat.eqToHom (X.pb_id_obj unitCat y))))
            ((X.mcat unitCat).tensorHom (SmallCat.eqToHom (X.pb_id_obj unitCat x))
              ((X.mcat unitCat).id ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj y))) := by
        have haux : ∀ {a₁ b₁ a₂ b₂ t : (X.mcat unitCat).Obj}
            (e₁ : a₁ = b₁) (e₂ : a₂ = b₂)
            (e₃ : (X.mcat unitCat).tensorObj a₁ a₂ = t)
            (e₄ : (X.mcat unitCat).tensorObj b₁ b₂ = t),
            SmallCat.eqToHom e₃ =
              (X.mcat unitCat).comp ((X.mcat unitCat).comp (SmallCat.eqToHom e₄)
                ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id b₁) (SmallCat.eqToHom e₂)))
                ((X.mcat unitCat).tensorHom (SmallCat.eqToHom e₁) ((X.mcat unitCat).id a₂)) := by
          intro _ _ _ _ _ e₁ e₂ e₃ e₄
          cases e₁; cases e₂; cases e₃
          dsimp only [SmallCat.eqToHom]
          rw [(X.mcat unitCat).tensor_id, (X.mcat unitCat).comp_id, (X.mcat unitCat).comp_id]
        exact haux (X.pb_id_obj unitCat x) (X.pb_id_obj unitCat y) _ _
      have hd0 : (Quot.mk (DayRel X
          (fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
          (fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
          (fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
          (fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
          ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj ((X.mcat unitCat).tensorObj x y)))
          ⟨(X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj x, (X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj y,
            (P.psIso (pointFunctor (I := unitCat) PUnit.unit) x).hom.app (PUnit.unit, j) p,
            (Q.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) q,
            SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := unitCat) PUnit.unit) x y).symm⟩) =
          Quot.mk _ ⟨x, y, p, q, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm⟩ :=
        (dayObj_mk_eq_f hm).trans (hL.symm.trans hR.symm)
      rw [hd0]
      have hnat := congrArg (fun m => m.app (PUnit.unit, j)
        (Quot.mk _ ⟨x, y, p, q, SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm⟩))
        (φ.naturality unitCat f)
      dsimp only [dayTensorObj, dayTensorComp, dayPost, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hnat
      rw [hnat]
      have hps := congrArg (fun m => m.app (PUnit.unit, j) (Quot.mk _ ⟨x, y, p, q, f⟩))
        (φ.ps_compat (pointFunctor i) z)
      dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso, dayPost,
        shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hps
      have hf1 : (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f)
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm) =
          (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit z).hom f := by
        rw [small_pb_id_map_eq' f]
        rfl
      have hd1 : (Quot.mk (DayRel X
          (fun x' => ((P.comp unitCat).obj x').obj (PUnit.unit, j))
          (fun y' => ((Q.comp unitCat).obj y').obj (PUnit.unit, j))
          (fun {_ _} m => ((P.comp unitCat).map m).app (PUnit.unit, j))
          (fun {_ _} m => ((Q.comp unitCat).map m).app (PUnit.unit, j))
          ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj ((X.pb (pointFunctor i)).obj z)))
          ⟨x, y, p, q, (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f)
            (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj x y)).symm)⟩) =
          Quot.mk _ ⟨x, y, p, q, (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit z).hom f⟩ :=
        dayObj_mk_eq_f hf1
      rw [hd1, hps]
      exact psdNat_psIso_inv_hom R (pointFunctor i) z (PUnit.unit, j) _
  right_inv := fun ψ => mod_ext fun I xy => setDiagHom_ext fun ij pq => by
    rcases ij with ⟨i, j⟩
    dsimp only [dayImKellyToFun, dayImKellyInvFun, dayImKellyInvApp, prodSmallPrederiv, prodCat] at xy pq ⊢
    have hps := congrArg (fun m => m.app (PUnit.unit, j) pq) (ψ.ps_compat (pointFunctor i) xy)
    dsimp only [extProd, precompTensor, prodSmallPrederiv, prodCat, vSetMon,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hps
    rw [hps]
    have hmc := congrArg (fun m => m.app (PUnit.unit, j)
        ((R.psIso (pointFunctor i) ((X.mcat I).tensorObj xy.1 xy.2)).hom.app (PUnit.unit, j)
          ((ψ.app I xy).app (i, j) pq)))
      ((R.comp unitCat).map_comp
        (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy.1 xy.2).symm)
        (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) xy.1 xy.2)))
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
    refine Eq.trans (congrArg ((R.psIso (pointFunctor i) ((X.mcat I).tensorObj xy.1 xy.2)).inv.app (PUnit.unit, j)) hmc.symm) ?_
    rw [small_eqToHom_cancel_l]
    have hid := congrArg (fun m => m.app (PUnit.unit, j)
        ((R.psIso (pointFunctor i) ((X.mcat I).tensorObj xy.1 xy.2)).hom.app (PUnit.unit, j)
          ((ψ.app I xy).app (i, j) pq)))
      ((R.comp unitCat).map_id ((X.pb (pointFunctor i)).obj ((X.mcat I).tensorObj xy.1 xy.2)))
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hid
    rw [hid]
    exact psdNat_psIso_inv_hom R (pointFunctor i) ((X.mcat I).tensorObj xy.1 xy.2) (PUnit.unit, j) _

/-! ### Part 2D: Strong Monoidality of Yoneda and Prederivator Yoneda Lemma -/

private def termFunctor (C : SmallCat) : CatFunctor C unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem small_pb2_unit (X : SmallMonPrederivator) {I K : SmallCat}
    {u v : CatFunctor I K} (α : CatNatTrans u v) :
    (X.pb2 α).app (X.mcat K).unitObj =
      (X.mcat I).comp (SmallCat.eqToHom (X.pb_unit_obj v).symm) (SmallCat.eqToHom (X.pb_unit_obj u)) := by
  have hw := X.pb2_whiskerL (termFunctor K) α (X.mcat unitCat).unitObj
  have hwl : (X.pb2 (CatNatTrans.whiskerL (termFunctor K) α)).app (X.mcat unitCat).unitObj =
      (X.mcat I).id ((X.pb (termFunctor I)).obj (X.mcat unitCat).unitObj) :=
    X.pb2_id (termFunctor I) (X.mcat unitCat).unitObj
  rw [hwl] at hw
  have hmid : (X.pb2 α).app ((X.pb (termFunctor K)).obj (X.mcat unitCat).unitObj) =
      (X.mcat I).comp (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) v (X.mcat unitCat).unitObj))
        (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) u (X.mcat unitCat).unitObj).symm) := by
    have h1 := congrArg (fun m => (X.mcat I).comp (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) v (X.mcat unitCat).unitObj))
        ((X.mcat I).comp m (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) u (X.mcat unitCat).unitObj).symm))) hw
    have hL : (X.mcat I).comp (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) v (X.mcat unitCat).unitObj))
        ((X.mcat I).comp ((X.mcat I).id ((X.pb (termFunctor I)).obj (X.mcat unitCat).unitObj))
          (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) u (X.mcat unitCat).unitObj).symm)) =
        (X.mcat I).comp (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) v (X.mcat unitCat).unitObj))
          (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) u (X.mcat unitCat).unitObj).symm) :=
      congrArg ((X.mcat I).comp _) ((X.mcat I).id_comp _)
    have hR : (X.mcat I).comp (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) v (X.mcat unitCat).unitObj))
        ((X.mcat I).comp
          ((X.mcat I).comp (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) v (X.mcat unitCat).unitObj).symm)
            ((X.mcat I).comp ((X.pb2 α).app ((X.pb (termFunctor K)).obj (X.mcat unitCat).unitObj))
              (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) u (X.mcat unitCat).unitObj))))
          (SmallCat.eqToHom (X.pb_comp_obj (termFunctor K) u (X.mcat unitCat).unitObj).symm)) =
        (X.pb2 α).app ((X.pb (termFunctor K)).obj (X.mcat unitCat).unitObj) := by
      rw [← (X.mcat I).comp_assoc, ← (X.mcat I).comp_assoc, small_eqToHom_cancel_r, (X.mcat I).id_comp,
          (X.mcat I).comp_assoc, small_eqToHom_cancel_l, (X.mcat I).comp_id]
    exact hR.symm.trans (h1.symm.trans hL)
  have htr : ∀ {y z : (X.mcat K).Obj} (he : y = z),
      (X.pb2 α).app z =
        (X.mcat I).comp (SmallCat.eqToHom (congrArg (X.pb v).obj he))
          ((X.mcat I).comp ((X.pb2 α).app y) (SmallCat.eqToHom (congrArg (X.pb u).obj he).symm)) := by
    intro _ _ he; cases he; dsimp only [SmallCat.eqToHom]; rw [(X.mcat I).id_comp, (X.mcat I).comp_id]
  rw [htr (X.pb_unit_obj (termFunctor K)), hmid]
  have hcat : ∀ {a b c c' d e : (X.mcat I).Obj} (e₁ : a = b) (e₂ : b = c) (e₃ : c = d) (e₄ : d = e)
      (e₅ : a = c') (e₆ : c' = e),
      (X.mcat I).comp (SmallCat.eqToHom e₄)
        ((X.mcat I).comp ((X.mcat I).comp (SmallCat.eqToHom e₃) (SmallCat.eqToHom e₂)) (SmallCat.eqToHom e₁)) =
      (X.mcat I).comp (SmallCat.eqToHom e₆) (SmallCat.eqToHom e₅) := by
    intro _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆
    cases e₁; cases e₂; cases e₃; cases e₄; cases e₅
    dsimp only [SmallCat.eqToHom]
    rw [(X.mcat I).id_comp, (X.mcat I).id_comp, (X.mcat I).id_comp]
  exact hcat _ _ _ _ (X.pb_unit_obj u) (X.pb_unit_obj v).symm

private theorem small_pb_assoc_inv (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) (a b c : (X.mcat K).Obj) :
    (X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u ((X.mcat K).tensorObj a b) c))
      ((X.mcat I).comp ((X.pb u).map ((X.mcat K).assoc a b c).inv)
        (SmallCat.eqToHom (X.pb_tensor_obj u a ((X.mcat K).tensorObj b c)).symm)) =
    (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b).symm)
        ((X.mcat I).id ((X.pb u).obj c)))
      ((X.mcat I).comp ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).inv
        ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a))
          (SmallCat.eqToHom (X.pb_tensor_obj u b c)))) := by
  have h := X.pb_assoc u a b c
  have hL : (X.mcat I).comp
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u ((X.mcat K).tensorObj a b) c))
        ((X.mcat I).comp ((X.pb u).map ((X.mcat K).assoc a b c).inv)
          (SmallCat.eqToHom (X.pb_tensor_obj u a ((X.mcat K).tensorObj b c)).symm)))
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u a ((X.mcat K).tensorObj b c)))
        ((X.mcat I).comp ((X.pb u).map ((X.mcat K).assoc a b c).hom)
          (SmallCat.eqToHom (X.pb_tensor_obj u ((X.mcat K).tensorObj a b) c).symm))) =
      (X.mcat I).id _ := by
    rw [(X.mcat I).comp_assoc, (X.mcat I).comp_assoc,
        ← (X.mcat I).comp_assoc (SmallCat.eqToHom (X.pb_tensor_obj u a ((X.mcat K).tensorObj b c)).symm),
        small_eqToHom_cancel_l, (X.mcat I).id_comp,
        ← (X.mcat I).comp_assoc ((X.pb u).map ((X.mcat K).assoc a b c).inv),
        ← (X.pb u).map_comp, ((X.mcat K).assoc a b c).hom_inv, (X.pb u).map_id,
        (X.mcat I).id_comp, small_eqToHom_cancel_r]
  have hR : (X.mcat I).comp
      ((X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b).symm)
          ((X.mcat I).id ((X.pb u).obj c)))
        ((X.mcat I).comp ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).inv
          ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a))
            (SmallCat.eqToHom (X.pb_tensor_obj u b c)))))
      ((X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a))
          (SmallCat.eqToHom (X.pb_tensor_obj u b c).symm))
        ((X.mcat I).comp ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).hom
          ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b))
            ((X.mcat I).id ((X.pb u).obj c))))) =
      (X.mcat I).id _ := by
    rw [(X.mcat I).comp_assoc, (X.mcat I).comp_assoc,
        ← (X.mcat I).comp_assoc ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a)) (SmallCat.eqToHom (X.pb_tensor_obj u b c))),
        ← (X.mcat I).tensor_comp, (X.mcat I).id_comp, small_eqToHom_cancel_r,
        (X.mcat I).tensor_id, (X.mcat I).id_comp,
        ← (X.mcat I).comp_assoc ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).inv,
        ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).hom_inv,
        (X.mcat I).id_comp, ← (X.mcat I).tensor_comp, small_eqToHom_cancel_l, (X.mcat I).id_comp,
        (X.mcat I).tensor_id]
  have h1 := congrArg (fun m => (X.mcat I).comp
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u ((X.mcat K).tensorObj a b) c))
        ((X.mcat I).comp ((X.pb u).map ((X.mcat K).assoc a b c).inv)
          (SmallCat.eqToHom (X.pb_tensor_obj u a ((X.mcat K).tensorObj b c)).symm))) m) h
  rw [hL] at h1
  have h2 := congrArg (fun m => (X.mcat I).comp m
      ((X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b).symm)
          ((X.mcat I).id ((X.pb u).obj c)))
        ((X.mcat I).comp ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).inv
          ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a))
            (SmallCat.eqToHom (X.pb_tensor_obj u b c)))))) h1
  rw [(X.mcat I).id_comp, (X.mcat I).comp_assoc] at h2
  have hR' : (X.mcat I).comp
      ((X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a))
          (SmallCat.eqToHom (X.pb_tensor_obj u b c).symm))
        ((X.mcat I).comp ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).hom
          ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b))
            ((X.mcat I).id ((X.pb u).obj c)))))
      ((X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b).symm)
          ((X.mcat I).id ((X.pb u).obj c)))
        ((X.mcat I).comp ((X.mcat I).assoc ((X.pb u).obj a) ((X.pb u).obj b) ((X.pb u).obj c)).inv
          ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a))
            (SmallCat.eqToHom (X.pb_tensor_obj u b c))))) =
      (X.mcat I).id _ := by
    rw [(X.mcat I).comp_assoc, (X.mcat I).comp_assoc,
        ← (X.mcat I).comp_assoc ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj u a b)) _),
        ← (X.mcat I).tensor_comp, small_eqToHom_cancel_r, (X.mcat I).id_comp,
        (X.mcat I).tensor_id, (X.mcat I).id_comp,
        ← (X.mcat I).comp_assoc ((X.mcat I).assoc _ _ _).hom,
        ((X.mcat I).assoc _ _ _).inv_hom, (X.mcat I).id_comp,
        ← (X.mcat I).tensor_comp, (X.mcat I).id_comp, small_eqToHom_cancel_l, (X.mcat I).tensor_id]
  rw [hR', (X.mcat I).comp_id] at h2
  exact h2.symm

private theorem small_pb_leftUnitor_inv (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) (a : (X.mcat K).Obj) :
    (X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u (X.mcat K).unitObj a))
      ((X.pb u).map ((X.mcat K).leftUnitor a).inv) =
    (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_unit_obj u).symm) ((X.mcat I).id ((X.pb u).obj a)))
      ((X.mcat I).leftUnitor ((X.pb u).obj a)).inv := by
  have h := X.pb_leftUnitor u a
  have h1 := congrArg (fun m => (X.mcat I).comp
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u (X.mcat K).unitObj a))
        ((X.pb u).map ((X.mcat K).leftUnitor a).inv)) m) h
  rw [(X.mcat I).comp_assoc, ← (X.mcat I).comp_assoc ((X.pb u).map ((X.mcat K).leftUnitor a).inv),
      ← (X.pb u).map_comp, ((X.mcat K).leftUnitor a).hom_inv, (X.pb u).map_id,
      (X.mcat I).id_comp, small_eqToHom_cancel_r] at h1
  have h2 := congrArg (fun m => (X.mcat I).comp m
      ((X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_unit_obj u).symm) ((X.mcat I).id ((X.pb u).obj a)))
        ((X.mcat I).leftUnitor ((X.pb u).obj a)).inv)) h1
  rw [(X.mcat I).id_comp, (X.mcat I).comp_assoc, (X.mcat I).comp_assoc, (X.mcat I).comp_assoc,
      ← (X.mcat I).comp_assoc ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_unit_obj u)) _),
      ← (X.mcat I).tensor_comp, small_eqToHom_cancel_r, (X.mcat I).id_comp,
      (X.mcat I).tensor_id, (X.mcat I).id_comp,
      ((X.mcat I).leftUnitor ((X.pb u).obj a)).inv_hom, (X.mcat I).comp_id] at h2
  exact h2.symm

private theorem small_pb_rightUnitor_inv (X : SmallMonPrederivator) {I K : SmallCat}
    (u : CatFunctor I K) (a : (X.mcat K).Obj) :
    (X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u a (X.mcat K).unitObj))
      ((X.pb u).map ((X.mcat K).rightUnitor a).inv) =
    (X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a)) (SmallCat.eqToHom (X.pb_unit_obj u).symm))
      ((X.mcat I).rightUnitor ((X.pb u).obj a)).inv := by
  have h := X.pb_rightUnitor u a
  have h1 := congrArg (fun m => (X.mcat I).comp
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u a (X.mcat K).unitObj))
        ((X.pb u).map ((X.mcat K).rightUnitor a).inv)) m) h
  rw [(X.mcat I).comp_assoc, ← (X.mcat I).comp_assoc ((X.pb u).map ((X.mcat K).rightUnitor a).inv),
      ← (X.pb u).map_comp, ((X.mcat K).rightUnitor a).hom_inv, (X.pb u).map_id,
      (X.mcat I).id_comp, small_eqToHom_cancel_r] at h1
  have h2 := congrArg (fun m => (X.mcat I).comp m
      ((X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb u).obj a)) (SmallCat.eqToHom (X.pb_unit_obj u).symm))
        ((X.mcat I).rightUnitor ((X.pb u).obj a)).inv)) h1
  rw [(X.mcat I).id_comp, (X.mcat I).comp_assoc, (X.mcat I).comp_assoc, (X.mcat I).comp_assoc,
      ← (X.mcat I).comp_assoc ((X.mcat I).tensorHom _ (SmallCat.eqToHom (X.pb_unit_obj u))),
      ← (X.mcat I).tensor_comp, (X.mcat I).id_comp, small_eqToHom_cancel_r,
      (X.mcat I).tensor_id, (X.mcat I).id_comp,
      ((X.mcat I).rightUnitor ((X.pb u).obj a)).inv_hom, (X.mcat I).comp_id] at h2
  exact h2.symm

private def yonedaMuHomApp (X : SmallMonPrederivator) (J : SmallCat)
    (a b : (X.mcat J.op).Obj) (I : SmallCat) (z : (X.mcat I).Obj) (ij : (prodCat I J).Obj) :
    (((dayTensorObj X J (yonedaObj X J a) (yonedaObj X J b)).comp I).obj z).obj ij →
      (((yonedaObj X J ((X.mcat J.op).tensorObj a b)).comp I).obj z).obj ij :=
  Quot.lift
    (fun r =>
      (X.mcat unitCat).comp r.f
        ((X.mcat unitCat).comp
          ((X.mcat unitCat).tensorHom
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.x)) r.p)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat r.y)) r.q))
          (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b))))
    (by
      intro r₁ r₂ hrel
      cases hrel with
      | actL α p q f =>
        dsimp only [yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at p q ⊢
        have hα : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat _))
            ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map α) p) =
            (X.mcat unitCat).comp α ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat _)) p) :=
          ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
            ((congrArg (fun m => (X.mcat unitCat).comp m p) (small_pb_id_map_eq α)).trans
              ((X.mcat unitCat).comp_assoc _ _ _))
        refine Eq.trans (congrArg (fun m => (X.mcat unitCat).comp f
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom m
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat _)) q))
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b)))) hα) ?_
        rw [(X.mcat unitCat).comp_assoc f,
            ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom α _),
            ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp]
      | actR β p q f =>
        dsimp only [yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at p q ⊢
        have hβ : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat _))
            ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map β) q) =
            (X.mcat unitCat).comp β ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat _)) q) :=
          ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
            ((congrArg (fun m => (X.mcat unitCat).comp m q) (small_pb_id_map_eq β)).trans
              ((X.mcat unitCat).comp_assoc _ _ _))
        refine Eq.trans (congrArg (fun m => (X.mcat unitCat).comp f
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat _)) p) m)
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b)))) hβ) ?_
        rw [(X.mcat unitCat).comp_assoc f,
            ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ β),
            ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp])

private def yonedaMuHom (X : SmallMonPrederivator) (J : SmallCat)
    (a b : (X.mcat J.op).Obj) :
    Modification (dayTensorObj X J (yonedaObj X J a) (yonedaObj X J b))
      (yonedaObj X J ((X.mcat J.op).tensorObj a b)) where
  app := fun I z =>
    { app := fun ij => yonedaMuHomApp X J a b I z ij
      naturality := fun {ij₁ ij₂} fg d => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        dsimp only [dayTensorObj, dayTensorComp, yonedaObj, yonedaComp] at d ⊢
        induction d using Quot.ind with
        | _ r =>
          rcases r with ⟨x, y, p, q, f⟩
          dsimp only [dayBimap, yonedaMuHomApp, yonedaObj, yonedaComp]
          have h1 : pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit =
              CatNatTrans.id (pointFunctor (I := unitCat) PUnit.unit) := rfl
          rw [h1, X.pb2_id, X.pb2_id, (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp]
          rw [X.pb2_tensor (pointNatTrans (I := J.op) f₂) a b]
          rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
              ← (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j₁) a b)),
              small_eqToHom_cancel_r, (X.mcat unitCat).id_comp,
              ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ _),
              ← (X.mcat unitCat).tensor_comp]
          have hp' := (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)
          have hq' := (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_id_obj unitCat y)) q ((X.pb2 (pointNatTrans (I := J.op) f₂)).app b)
          rw [hp', hq']; rfl }
  naturality := fun I {_ _} g => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      dsimp only [dayPost, yonedaMuHomApp, yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      exact ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij d => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      dsimp only [dayPost, yonedaMuHomApp, yonedaObj, yonedaComp, yonedaPsIso,
        shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      exact (X.mcat unitCat).comp_assoc _ _ _

private def yonedaMuInv (X : SmallMonPrederivator) (J : SmallCat)
    (a b : (X.mcat J.op).Obj) :
    Modification (yonedaObj X J ((X.mcat J.op).tensorObj a b))
      (dayTensorObj X J (yonedaObj X J a) (yonedaObj X J b)) where
  app := fun I z =>
    { app := fun ij h =>
        Quot.mk _ ⟨(X.pb (pointFunctor (I := J.op) ij.2)).obj a,
          (X.pb (pointFunctor (I := J.op) ij.2)).obj b,
          SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).symm,
          SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)).symm,
          (X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b).symm)⟩
      naturality := fun {ij₁ ij₂} fg h => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        dsimp only [dayTensorObj, dayTensorComp, dayBimap] at h ⊢
        dsimp only [yonedaObj, yonedaComp] at h
        have h1 : pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit =
            CatNatTrans.id (pointFunctor (I := unitCat) PUnit.unit) := rfl
        have hL := Quot.sound (DayRel.actL
          (P0 := fun x' => (((yonedaObj X J a).comp unitCat).obj x').obj (PUnit.unit, j₂))
          (Q0 := fun y' => (((yonedaObj X J b).comp unitCat).obj y').obj (PUnit.unit, j₂))
          (Pmap := fun {_ _} m => (((yonedaObj X J a).comp unitCat).map m).app (PUnit.unit, j₂))
          (Qmap := fun {_ _} m => (((yonedaObj X J b).comp unitCat).map m).app (PUnit.unit, j₂))
          ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₂)).obj a)).symm)
          ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app ((X.pb (pointFunctor (I := J.op) j₁)).obj b))
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj b)).symm)
              ((X.pb2 (pointNatTrans (I := J.op) f₂)).app b)))
          ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app z)
            ((X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j₁) a b).symm))))
        have hR := Quot.sound (DayRel.actR
          (P0 := fun x' => (((yonedaObj X J a).comp unitCat).obj x').obj (PUnit.unit, j₂))
          (Q0 := fun y' => (((yonedaObj X J b).comp unitCat).obj y').obj (PUnit.unit, j₂))
          (Pmap := fun {_ _} m => (((yonedaObj X J a).comp unitCat).map m).app (PUnit.unit, j₂))
          (Qmap := fun {_ _} m => (((yonedaObj X J b).comp unitCat).map m).app (PUnit.unit, j₂))
          ((X.pb2 (pointNatTrans (I := J.op) f₂)).app b)
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₂)).obj a)).symm)
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₂)).obj b)).symm)
          ((X.mcat unitCat).comp
            ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app z)
              ((X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j₁) a b).symm)))
            ((X.mcat unitCat).tensorHom ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)
              ((X.mcat unitCat).id ((X.pb (pointFunctor (I := J.op) j₁)).obj b)))))
        have hp : (((yonedaObj X J a).comp unitCat).map ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)).app (PUnit.unit, j₂)
            (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₂)).obj a)).symm) =
            (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app ((X.pb (pointFunctor (I := J.op) j₁)).obj a))
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj a)).symm)
                ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)) := by
          dsimp only [yonedaObj, yonedaComp]
          rw [h1, X.pb2_id, (X.mcat unitCat).id_comp, small_pb_id_map_eq']; rfl
        have hq : (((yonedaObj X J b).comp unitCat).map ((X.pb2 (pointNatTrans (I := J.op) f₂)).app b)).app (PUnit.unit, j₂)
            (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₂)).obj b)).symm) =
            (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app ((X.pb (pointFunctor (I := J.op) j₁)).obj b))
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj b)).symm)
                ((X.pb2 (pointNatTrans (I := J.op) f₂)).app b)) := by
          dsimp only [yonedaObj, yonedaComp]
          rw [h1, X.pb2_id, (X.mcat unitCat).id_comp, small_pb_id_map_eq']; rfl
        rw [hp] at hL
        rw [hq] at hR
        have hf : (X.mcat unitCat).comp
            ((X.mcat unitCat).comp
              ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app z)
                ((X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j₁) a b).symm)))
              ((X.mcat unitCat).tensorHom ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)
                ((X.mcat unitCat).id ((X.pb (pointFunctor (I := J.op) j₁)).obj b))))
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id ((X.pb (pointFunctor (I := J.op) j₂)).obj a))
              ((X.pb2 (pointNatTrans (I := J.op) f₂)).app b)) =
            (X.mcat unitCat).comp
              ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app z)
                ((X.mcat unitCat).comp h ((X.pb2 (pointNatTrans (I := J.op) f₂)).app ((X.mcat J.op).tensorObj a b))))
              (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j₂) a b).symm) := by
          rw [X.pb2_tensor (pointNatTrans (I := J.op) f₂) a b]
          rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
              ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp,
              (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
              (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_r, (X.mcat unitCat).comp_id]
        exact hL.trans (hR.trans (dayObj_mk_eq_f hf)) }
  naturality := fun I {_ _} g => setDiagHom_ext fun ij h => by
    dsimp only [dayTensorObj, dayTensorComp, dayPost, yonedaObj, yonedaComp,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact dayObj_mk_eq_f ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij h => by
    dsimp only [dayTensorObj, dayTensorComp, dayTensorPsIso, dayPost, yonedaObj, yonedaComp, yonedaPsIso,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact dayObj_mk_eq_f ((X.mcat unitCat).comp_assoc _ _ _)

private def yonedaMu (X : SmallMonPrederivator) (J : SmallCat)
    (a b : (X.mcat J.op).Obj) :
    @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
      (dayTensorObj X J (yonedaObj X J a) (yonedaObj X J b))
      (yonedaObj X J ((X.mcat J.op).tensorObj a b)) where
  hom := yonedaMuHom X J a b
  inv := yonedaMuInv X J a b
  hom_inv := mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayTensorObj, dayTensorComp, yonedaMuHom, yonedaMuInv] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, q, f⟩
      dsimp only [yonedaMuHomApp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      let p' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p
      let q' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) q
      have hL := Quot.sound (DayRel.actL
        (P0 := fun x' => (((yonedaObj X J a).comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => (((yonedaObj X J b).comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => (((yonedaObj X J a).comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => (((yonedaObj X J b).comp unitCat).map m).app (PUnit.unit, ij.2))
        p' (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).symm) q f)
      have hR := Quot.sound (DayRel.actR
        (P0 := fun x' => (((yonedaObj X J a).comp unitCat).obj x').obj (PUnit.unit, ij.2))
        (Q0 := fun y' => (((yonedaObj X J b).comp unitCat).obj y').obj (PUnit.unit, ij.2))
        (Pmap := fun {_ _} m => (((yonedaObj X J a).comp unitCat).map m).app (PUnit.unit, ij.2))
        (Qmap := fun {_ _} m => (((yonedaObj X J b).comp unitCat).map m).app (PUnit.unit, ij.2))
        q' (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).symm)
        (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)).symm)
        ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom p' ((X.mcat unitCat).id y))))
      have hp : (((yonedaObj X J a).comp unitCat).map p').app (PUnit.unit, ij.2)
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).symm) = p := by
        dsimp only [yonedaObj, yonedaComp] at p ⊢
        rw [small_pb_id_map_eq' p']
        dsimp only [p']
        exact mon_eqToHom_cancel_l_comp (X.pb_id_obj unitCat x) p
      have hq : (((yonedaObj X J b).comp unitCat).map q').app (PUnit.unit, ij.2)
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)).symm) = q := by
        dsimp only [yonedaObj, yonedaComp] at q ⊢
        rw [small_pb_id_map_eq' q']
        dsimp only [q']
        exact mon_eqToHom_cancel_l_comp (X.pb_id_obj unitCat y) q
      rw [hp] at hL
      rw [hq] at hR
      have hf : (X.mcat unitCat).comp
          ((X.mcat unitCat).comp f
            ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom p' q')
              (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b))))
          (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b).symm) =
          (X.mcat unitCat).comp ((X.mcat unitCat).comp f ((X.mcat unitCat).tensorHom p' ((X.mcat unitCat).id y)))
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)) q') := by
        rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
            small_eqToHom_cancel_r, (X.mcat unitCat).comp_id,
            (X.mcat unitCat).comp_assoc,
            ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]
      exact (dayObj_mk_eq_f hf).trans (hR.symm.trans hL.symm)
  inv_hom := mod_ext fun I z => setDiagHom_ext fun ij h => by
    dsimp only [internalHomCat, yonedaMuHom, yonedaMuInv, yonedaMuHomApp, yonedaObj, yonedaComp,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    have ha : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)))
        (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).symm) =
        (X.mcat unitCat).id _ := small_eqToHom_cancel_r _
    have hb : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)))
        (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)).symm) =
        (X.mcat unitCat).id _ := small_eqToHom_cancel_r _
    have hab : (X.mcat unitCat).tensorHom
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)))
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).symm))
        ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)))
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) ij.2)).obj b)).symm)) =
        (X.mcat unitCat).id _ :=
      ((congrArg (fun m => (X.mcat unitCat).tensorHom m _) ha).trans
        (congrArg ((X.mcat unitCat).tensorHom _) hb)).trans ((X.mcat unitCat).tensor_id _ _)
    refine Eq.trans (congrArg (fun m => (X.mcat unitCat).comp
        ((X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b).symm))
        ((X.mcat unitCat).comp m (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b)))) hab) ?_
    rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_l, (X.mcat unitCat).comp_id]

private def yonedaEpsHom (X : SmallMonPrederivator) (J : SmallCat) :
    Modification (dayUnitObj X J) (yonedaObj X J (X.mcat J.op).unitObj) where
  app := fun I z =>
    { app := fun ij h =>
        (X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij.2)))
      naturality := fun {ij₁ ij₂} fg h => by
        dsimp only [dayUnitObj, dayUnitComp, yonedaObj, yonedaComp] at h ⊢
        rw [small_pb2_unit X (pointNatTrans (I := J.op) fg.2),
            (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
            ← (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij₁.2))),
            small_eqToHom_cancel_r, (X.mcat unitCat).id_comp] }
  naturality := fun I {_ _} g => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitObj, dayUnitComp, yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitObj, dayUnitComp, dayUnitPsIso, yonedaObj, yonedaComp, yonedaPsIso,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact (X.mcat unitCat).comp_assoc _ _ _

private def yonedaEpsInv (X : SmallMonPrederivator) (J : SmallCat) :
    Modification (yonedaObj X J (X.mcat J.op).unitObj) (dayUnitObj X J) where
  app := fun I z =>
    { app := fun ij h =>
        (X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij.2)).symm)
      naturality := fun {ij₁ ij₂} fg h => by
        dsimp only [dayUnitObj, dayUnitComp, yonedaObj, yonedaComp] at h ⊢
        rw [small_pb2_unit X (pointNatTrans (I := J.op) fg.2),
            (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
            (X.mcat unitCat).comp_assoc, small_eqToHom_cancel_l, (X.mcat unitCat).comp_id] }
  naturality := fun I {_ _} g => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitObj, dayUnitComp, yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij h => by
    dsimp only [dayUnitObj, dayUnitComp, dayUnitPsIso, yonedaObj, yonedaComp, yonedaPsIso,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    exact (X.mcat unitCat).comp_assoc _ _ _

private def yonedaEps (X : SmallMonPrederivator) (J : SmallCat) :
    @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
      (dayUnitObj X J) (yonedaObj X J (X.mcat J.op).unitObj) where
  hom := yonedaEpsHom X J
  inv := yonedaEpsInv X J
  hom_inv := mod_ext fun I z => setDiagHom_ext fun ij h => by
    dsimp only [internalHomCat, yonedaEpsHom, yonedaEpsInv, dayUnitObj, dayUnitComp, yonedaObj, yonedaComp,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    rw [(X.mcat unitCat).comp_assoc, small_eqToHom_cancel_l, (X.mcat unitCat).comp_id]
  inv_hom := mod_ext fun I z => setDiagHom_ext fun ij h => by
    dsimp only [internalHomCat, yonedaEpsHom, yonedaEpsInv, dayUnitObj, dayUnitComp, yonedaObj, yonedaComp,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    rw [(X.mcat unitCat).comp_assoc, small_eqToHom_cancel_r, (X.mcat unitCat).comp_id]

private def yonedaStrongMon (X : SmallMonPrederivator) (J : SmallCat) :
    StrongMonFunctorOn (X.mcat J.op).op (dayMonStructure X J) (yonedaFunctor X J) where
  mu := yonedaMu X J
  mu_nat := fun {a₁ b₁ a₂ b₂} f g => mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayMonStructure, dayTensorObj, dayTensorComp, dayTensorHom,
      yonedaFunctor, yonedaMu, yonedaMuHom] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, q, k⟩
      dsimp only [dayBimap, yonedaMuHomApp, yonedaObj, yonedaComp, MonSmallCat.op,
        shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at p q ⊢
      rw [(X.mcat unitCat).id_comp, X.pb_tensor_map (pointFunctor (I := J.op) ij.2) f g]
      rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
          ← (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a₁ a₂)),
          small_eqToHom_cancel_r, (X.mcat unitCat).id_comp,
          ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ _),
          ← (X.mcat unitCat).tensor_comp]
      have hp' := (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p ((X.pb (pointFunctor (I := J.op) ij.2)).map f)
      have hq' := (X.mcat unitCat).comp_assoc (SmallCat.eqToHom (X.pb_id_obj unitCat y)) q ((X.pb (pointFunctor (I := J.op) ij.2)).map g)
      rw [hp', hq']; rfl
  eps := yonedaEps X J
  assoc_coh := fun a b c => mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayMonStructure, dayTensorObj, dayTensorComp, dayTensorHom,
      dayAssoc, dayAssocHom, yonedaFunctor, yonedaMu, yonedaMuHom] at d ⊢
    induction d using Quot.ind with
    | _ r₁ =>
      rcases r₁ with ⟨w, c₀, pq, rv, f₁⟩
      induction pq using Quot.ind with
      | _ r₂ =>
        rcases r₂ with ⟨a₀, b₀, pv, qv, f₂⟩
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
        refine Eq.trans ?_ (congrArg (yonedaMuHomApp X J a ((X.mcat J.op).tensorObj b c) I z ij)
          (congrArg _ (dayAssocHomApp_mk X J (yonedaObj X J a) (yonedaObj X J b) (yonedaObj X J c) I z ij w c₀ ⟨a₀, b₀, pv, qv, f₂⟩ rv f₁))).symm
        dsimp only [dayBimap, yonedaMuHomApp, MonSmallCat.op]
        rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp]
        let p' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat a₀)) pv
        let q' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b₀)) qv
        let r' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat c₀)) rv
        let f₂' := (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)) f₂
        have h1 : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ c₀)))
            (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ c₀)).symm) =
            (X.mcat unitCat).id _ := small_eqToHom_cancel_r _
        have hpb := small_pb_assoc_inv X (pointFunctor (I := J.op) ij.2) a b c
        have hpb' : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) ((X.mcat J.op).tensorObj a b) c))
            ((X.pb (pointFunctor (I := J.op) ij.2)).map ((X.mcat J.op).assoc a b c).inv) =
            (X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b).symm)
                ((X.mcat unitCat).id ((X.pb (pointFunctor (I := J.op) ij.2)).obj c)))
              ((X.mcat unitCat).comp ((X.mcat unitCat).assoc _ _ _).inv
                ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _)
                  (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c)))
                  (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a ((X.mcat J.op).tensorObj b c))))) := by
          have h2 := congrArg (fun m => (X.mcat unitCat).comp m
              (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a ((X.mcat J.op).tensorObj b c)))) hpb
          rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
              small_eqToHom_cancel_l, (X.mcat unitCat).comp_id] at h2
          rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc] at h2
          exact h2
        dsimp only [yonedaObj, yonedaComp] at pv qv rv ⊢
        have hbc : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ c₀)))
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.mcat unitCat).tensorObj b₀ c₀)).symm)
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom q' r')
                (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c)))) =
            (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom q' r')
              (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c)) := by
          rw [← (X.mcat unitCat).comp_assoc, h1, (X.mcat unitCat).id_comp]
        refine Eq.trans ?_ (congrArg (fun m => (X.mcat unitCat).comp
          ((X.mcat unitCat).comp f₁ ((X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom f₂' ((X.mcat unitCat).id c₀))
            ((X.mcat unitCat).assoc a₀ b₀ c₀).inv))
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom p' m)
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a ((X.mcat J.op).tensorObj b c))))) hbc.symm)
        rw [(X.mcat unitCat).comp_assoc f₁, (X.mcat unitCat).comp_assoc f₁,
            (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ _),
            hpb']
        rw [← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ _)]
        have hstep1a : (X.mcat unitCat).comp
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
              ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom p' q')
                (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b)))))
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b).symm) =
            (X.mcat unitCat).comp f₂' ((X.mcat unitCat).tensorHom p' q') :=
          ((X.mcat unitCat).comp_assoc _ _ _).trans
            ((congrArg ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w)))
              (((X.mcat unitCat).comp_assoc _ _ _).trans
                (congrArg ((X.mcat unitCat).comp f₂)
                  (((X.mcat unitCat).comp_assoc _ _ _).trans
                    ((congrArg ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom p' q'))
                      (small_eqToHom_cancel_r _)).trans
                      ((X.mcat unitCat).comp_id _)))))).trans
              ((X.mcat unitCat).comp_assoc _ _ _).symm)
        have hstep1 : (X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom
              ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat w))
                ((X.mcat unitCat).comp f₂ ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom p' q')
                  (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b)))))
              r')
            ((X.mcat unitCat).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a b).symm)
              ((X.mcat unitCat).id _)) =
            (X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom f₂' ((X.mcat unitCat).id c₀))
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).tensorHom p' q') r') :=
          ((X.mcat unitCat).tensor_comp _ _ _ _).symm.trans
            ((congr (congrArg (X.mcat unitCat).tensorHom hstep1a)
                (((X.mcat unitCat).comp_id r').trans ((X.mcat unitCat).id_comp r').symm)).trans
              ((X.mcat unitCat).tensor_comp _ _ _ _))
        refine congrArg ((X.mcat unitCat).comp f₁) ?_
        refine Eq.trans (congrArg (fun m => (X.mcat unitCat).comp m _) hstep1) ?_
        have hnat := mon_assoc_inv_nat p' q' r'
        have hmid : (X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom p' ((X.mcat unitCat).tensorHom q' r'))
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _)
              (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c))) =
            (X.mcat unitCat).tensorHom p'
              ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom q' r')
                (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c))) :=
          ((X.mcat unitCat).tensor_comp _ _ _ _).symm.trans
            (congrArg (fun m => (X.mcat unitCat).tensorHom m _) ((X.mcat unitCat).comp_id p'))
        let tail := (X.mcat unitCat).comp
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id ((X.pb (pointFunctor (I := J.op) ij.2)).obj a))
            (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c)))
          (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a ((X.mcat J.op).tensorObj b c)))
        have hstep2 : (X.mcat unitCat).comp
            ((X.mcat unitCat).tensorHom ((X.mcat unitCat).tensorHom p' q') r')
            ((X.mcat unitCat).comp ((X.mcat unitCat).assoc _ _ _).inv tail) =
            (X.mcat unitCat).comp ((X.mcat unitCat).assoc a₀ b₀ c₀).inv
              ((X.mcat unitCat).comp
                ((X.mcat unitCat).tensorHom p'
                  ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom q' r')
                    (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) b c))))
                (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a ((X.mcat J.op).tensorObj b c)))) :=
          ((X.mcat unitCat).comp_assoc _ _ tail).symm.trans
            ((congrArg (fun m => (X.mcat unitCat).comp m tail) hnat.symm).trans
              (((X.mcat unitCat).comp_assoc _ _ tail).trans
                (congrArg ((X.mcat unitCat).comp ((X.mcat unitCat).assoc a₀ b₀ c₀).inv)
                  (((X.mcat unitCat).comp_assoc _ _ _).symm.trans
                    (congrArg (fun m => (X.mcat unitCat).comp m
                      (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) ij.2) a ((X.mcat J.op).tensorObj b c)))) hmid)))))
        exact ((X.mcat unitCat).comp_assoc _ _ _).trans
          ((congrArg ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom f₂' ((X.mcat unitCat).id c₀))) hstep2).trans
            ((X.mcat unitCat).comp_assoc _ _ _).symm)
  leftUnit_coh := fun a => mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayMonStructure, dayTensorObj, dayTensorComp, dayTensorHom,
      dayLeftUnitor, dayLeftUnitorHom, yonedaFunctor, yonedaMu, yonedaMuHom, yonedaEps, yonedaEpsHom] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, α, p, k⟩
      dsimp only [dayBimap, yonedaMuHomApp, dayLeftUnitorHomApp, dayUnitObj, dayUnitComp,
        yonedaObj, yonedaComp, yonedaPsIso, MonSmallCat.op, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at α p ⊢
      rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
          small_pb_leftUnitor_inv X (pointFunctor (I := J.op) ij.2) a]
      rw [← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ _),
          ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id]
      have hα : (X.mcat unitCat).comp
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x))
            ((X.mcat unitCat).comp α (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij.2)))))
          (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij.2)).symm) =
          (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α :=
        ((X.mcat unitCat).comp_assoc _ _ _).trans
          (congrArg ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)))
            (((X.mcat unitCat).comp_assoc _ _ _).trans
              ((congrArg ((X.mcat unitCat).comp α) (small_eqToHom_cancel_r _)).trans
                ((X.mcat unitCat).comp_id _))))
      refine Eq.trans (congrArg (fun m => (X.mcat unitCat).comp k
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom m
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p))
          ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).inv)) hα) ?_
      have hlu := mon_leftUnitor_inv_nat ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p)
      have h1 : (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p))
          ((X.mcat unitCat).leftUnitor ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).inv =
          (X.mcat unitCat).comp
            ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α) ((X.mcat unitCat).id y))
              ((X.mcat unitCat).leftUnitor y).inv)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p) := by
        rw [(X.mcat unitCat).comp_assoc, hlu, ← (X.mcat unitCat).comp_assoc,
            ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]
      rw [h1]
      let g := (X.mcat unitCat).comp k
        ((X.mcat unitCat).comp
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α) ((X.mcat unitCat).id y))
          ((X.mcat unitCat).leftUnitor y).inv)
      have hlhs : (X.mcat unitCat).comp k
          ((X.mcat unitCat).comp
            ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) α) ((X.mcat unitCat).id y))
              ((X.mcat unitCat).leftUnitor y).inv)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p)) =
          (X.mcat unitCat).comp g ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p) :=
        ((X.mcat unitCat).comp_assoc k _ _).symm
      have hrhs : (X.mcat unitCat).comp (pbPointIso X (pointFunctor ij.1) PUnit.unit z).inv
          ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map g) p) =
          (X.mcat unitCat).comp g ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p) :=
        ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
          ((congrArg (fun m => (X.mcat unitCat).comp m p) (small_pb_id_map_eq g)).trans
            ((X.mcat unitCat).comp_assoc g _ p))
      exact hlhs.trans hrhs.symm
  rightUnit_coh := fun a => mod_ext fun I z => setDiagHom_ext fun ij d => by
    dsimp only [internalHomCat, dayMonStructure, dayTensorObj, dayTensorComp, dayTensorHom,
      dayRightUnitor, dayRightUnitorHom, yonedaFunctor, yonedaMu, yonedaMuHom, yonedaEps, yonedaEpsHom] at d ⊢
    induction d using Quot.ind with
    | _ r =>
      rcases r with ⟨x, y, p, β, k⟩
      dsimp only [dayBimap, yonedaMuHomApp, dayRightUnitorHomApp, dayUnitObj, dayUnitComp,
        yonedaObj, yonedaComp, yonedaPsIso, MonSmallCat.op, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at p β ⊢
      rw [(X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
          small_pb_rightUnitor_inv X (pointFunctor (I := J.op) ij.2) a]
      rw [← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ _),
          ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id]
      have hβ : (X.mcat unitCat).comp
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y))
            ((X.mcat unitCat).comp β (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij.2)))))
          (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) ij.2)).symm) =
          (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β :=
        ((X.mcat unitCat).comp_assoc _ _ _).trans
          (congrArg ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)))
            (((X.mcat unitCat).comp_assoc _ _ _).trans
              ((congrArg ((X.mcat unitCat).comp β) (small_eqToHom_cancel_r _)).trans
                ((X.mcat unitCat).comp_id _))))
      refine Eq.trans (congrArg (fun m => (X.mcat unitCat).comp k
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p) m)
          ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).inv)) hβ) ?_
      have hru := mon_rightUnitor_inv_nat ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p)
      have h1 : (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
          ((X.mcat unitCat).rightUnitor ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)).inv =
          (X.mcat unitCat).comp
            ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
              ((X.mcat unitCat).rightUnitor x).inv)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p) := by
        rw [(X.mcat unitCat).comp_assoc, hru, ← (X.mcat unitCat).comp_assoc,
            ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_id]
      rw [h1]
      let g := (X.mcat unitCat).comp k
        ((X.mcat unitCat).comp
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
          ((X.mcat unitCat).rightUnitor x).inv)
      have hlhs : (X.mcat unitCat).comp k
          ((X.mcat unitCat).comp
            ((X.mcat unitCat).comp
              ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id x) ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) β))
              ((X.mcat unitCat).rightUnitor x).inv)
            ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p)) =
          (X.mcat unitCat).comp g ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p) :=
        ((X.mcat unitCat).comp_assoc k _ _).symm
      have hrhs : (X.mcat unitCat).comp (pbPointIso X (pointFunctor ij.1) PUnit.unit z).inv
          ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map g) p) =
          (X.mcat unitCat).comp g ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat x)) p) :=
        ((X.mcat unitCat).comp_assoc _ _ _).symm.trans
          ((congrArg (fun m => (X.mcat unitCat).comp m p) (small_pb_id_map_eq g)).trans
            ((X.mcat unitCat).comp_assoc g _ p))
      exact hlhs.trans hrhs.symm

private def prederivYonedaToFun (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
    (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (φ : Modification (yonedaObj X J a) R) : YonedaEnd X J a R where
  val := fun j =>
    (φ.app unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).app (PUnit.unit, j)
      (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).symm)
  dinat := fun {j₁ j₂} g => by
    have hnat1 := (φ.app unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj a)).naturality
      (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g)
      (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj a)).symm)
    have hnat2 := congrArg (fun m => m.app (PUnit.unit, j₂)
      (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j₂)).obj a)).symm))
      (φ.naturality unitCat ((X.pb2 (pointNatTrans (I := J.op) g)).app a))
    dsimp only [yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hnat1 hnat2
    rw [hnat1, hnat2]
    apply congrArg ((φ.app unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj a)).app (PUnit.unit, j₂))
    have h1 : pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit =
        CatNatTrans.id (pointFunctor (I := unitCat) PUnit.unit) := rfl
    rw [h1, X.pb2_id, (X.mcat unitCat).id_comp, small_pb_id_map_eq']; rfl

private def prederivYonedaInvFun (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
    (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (e : YonedaEnd X J a R) : Modification (yonedaObj X J a) R where
  app := fun I z =>
    { app := fun ij h =>
        (R.psIso (pointFunctor ij.1) z).inv.app (PUnit.unit, ij.2)
          (((R.comp unitCat).map h).app (PUnit.unit, ij.2) (e.val ij.2))
      naturality := fun {ij₁ ij₂} fg h => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        dsimp only [yonedaObj, yonedaComp] at h ⊢
        have hmc1 := congrArg (fun m => m.app (PUnit.unit, j₂) (e.val j₂))
          ((R.comp unitCat).map_comp ((X.pb2 (pointNatTrans f₁)).app z)
            ((X.mcat unitCat).comp h ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a)))
        have hmc2 := congrArg (fun m => m.app (PUnit.unit, j₂) (e.val j₂))
          ((R.comp unitCat).map_comp h ((X.pb2 (pointNatTrans (I := J.op) f₂)).app a))
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc1 hmc2
        rw [hmc1, hmc2, ← e.dinat f₂]
        have hrf := ((R.comp unitCat).map h).naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, f₂) (e.val j₁)
        rw [← hrf]
        exact psdNat_psIso_point_nat2 R z (ij₁ := (i₁, j₁)) (ij₂ := (i₂, j₂)) (f₁, f₂) _ }
  naturality := fun I {_ _} g => setDiagHom_ext fun ij h => by
    rcases ij with ⟨i, j⟩
    dsimp only [yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have hmc := congrArg (fun m => m.app (PUnit.unit, j) (e.val j))
      ((R.comp unitCat).map_comp ((X.pb (pointFunctor i)).map g) h)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
    rw [hmc]
    exact psdNat_psIso_inv_map_point R i j g _
  ps_compat := fun {I K} u z => setDiagHom_ext fun ij h => by
    rcases ij with ⟨i, j⟩
    dsimp only [yonedaObj, yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    have hmc := congrArg (fun m => m.app (PUnit.unit, j) (e.val j))
      ((R.comp unitCat).map_comp (pbPointIso X u i z).hom h)
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
    rw [hmc]
    exact psdNat_psIso_point_comp R u z (i, j) _

private def prederivYonedaEquiv (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
    (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    Equiv1 (Modification (yonedaObj X J a) R) (YonedaEnd X J a R) where
  toFun := prederivYonedaToFun X J a R
  invFun := prederivYonedaInvFun X J a R
  left_inv := fun φ => mod_ext fun I z => setDiagHom_ext fun ij h => by
    rcases ij with ⟨i, j⟩
    dsimp only [prederivYonedaInvFun, prederivYonedaToFun, yonedaObj, yonedaComp] at h ⊢
    have hnat := congrArg (fun m => m.app (PUnit.unit, j)
      (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).symm))
      (φ.naturality unitCat h)
    dsimp only [yonedaObj, yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hnat
    rw [hnat]
    have hps := congrArg (fun m => m.app (PUnit.unit, j) h) (φ.ps_compat (pointFunctor i) z)
    dsimp only [yonedaObj, yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hps
    have hf : (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map h)
        (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).symm) =
        (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit z).hom h := by
      rw [small_pb_id_map_eq' h]; rfl
    rw [hf, hps]
    exact psdNat_psIso_inv_hom R (pointFunctor i) z (PUnit.unit, j) _
  right_inv := fun e => by
    cases e with
    | mk val dinat =>
      dsimp only [prederivYonedaToFun, prederivYonedaInvFun, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
      congr 1; funext j
      rw [psdNat_psIso_unit_id_inv R ((X.pb (pointFunctor (I := J.op) j)).obj a) j]
      have hmc := congrArg (fun m => m.app (PUnit.unit, j) (val j))
        ((R.comp unitCat).map_comp
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)))
          (SmallCat.eqToHom (X.pb_id_obj unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).symm))
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hmc
      refine Eq.trans hmc.symm ?_
      rw [small_eqToHom_cancel_r]
      have hid := congrArg (fun m => m.app (PUnit.unit, j) (val j))
        ((R.comp unitCat).map_id ((X.pb (pointFunctor (I := J.op) j)).obj a))
      dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hid
      exact hid

private theorem part2 (X : SmallMonPrederivator) :
    Nonempty { D : MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator) //
      (∀ (J : SmallCat)
          (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)),
        Nonempty (Equiv1
          (Modification ((D.mon J).tensorObj P Q) R)
          (Modification (extProd X J P Q) (precompTensor X J R)))) ∧
      (∀ J : SmallCat,
        Nonempty (StrongMonFunctorOn (X.mcat J.op).op (D.mon J) (yonedaFunctor X J))) ∧
      (∀ (J : SmallCat) (a : (X.mcat J.op).Obj)
          (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)),
        Nonempty (Equiv1 (Modification (yonedaObj X J a) R) (YonedaEnd X J a R))) } :=
  ⟨⟨dayMonPrederiv X,
    fun J P Q R => ⟨dayImKelly X J P Q R⟩,
    fun J => ⟨yonedaStrongMon X J⟩,
    fun J a R => ⟨prederivYonedaEquiv X J a R⟩⟩⟩

/-! ### Part 3: Concrete Separation Benchmark (Constant `Z/2Z` Monoidal Prederivator) -/

private def z2MonCat : MonSmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  tensorObj := xor
  tensorHom := fun f g => ⟨by rw [f.down, g.down]⟩
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unitObj := false
  assoc := fun a b c =>
    { hom := ⟨by cases a <;> cases b <;> cases c <;> rfl⟩
      inv := ⟨by cases a <;> cases b <;> cases c <;> rfl⟩
      hom_inv := rfl
      inv_hom := rfl }
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun a =>
    { hom := ⟨by cases a <;> rfl⟩
      inv := ⟨by cases a <;> rfl⟩
      hom_inv := rfl
      inv_hom := rfl }
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun a =>
    { hom := ⟨by cases a <;> rfl⟩
      inv := ⟨by cases a <;> rfl⟩
      hom_inv := rfl
      inv_hom := rfl }
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private def z2Prederiv : SmallMonPrederivator where
  mcat := fun _ => z2MonCat
  pb := fun _ => CatFunctor.id z2MonCat.toSmallCat
  pb_id_obj := fun _ _ => rfl
  pb_id_map := fun {_} {_ _} _ => rfl
  pb_comp_obj := fun _ _ _ => rfl
  pb_comp_map := fun {_ _ _} _ _ {_ _} _ => rfl
  pb2 := fun _ => CatNatTrans.id (CatFunctor.id z2MonCat.toSmallCat)
  pb2_id := fun _ _ => rfl
  pb2_vcomp := fun _ _ _ => rfl
  pb2_whiskerL := fun {_ _ _} _ {_ _} _ _ => rfl
  pb2_whiskerR := fun {_ _ _} {_ _} _ _ _ => rfl
  pb_tensor_obj := fun _ _ _ => rfl
  pb_tensor_map := fun {_ _} _ {_ _ _ _} _ _ => rfl
  pb_unit_obj := fun _ => rfl
  pb_assoc := fun _ _ _ _ => rfl
  pb_leftUnitor := fun _ _ => rfl
  pb_rightUnitor := fun _ _ => rfl
  pb2_tensor := fun _ _ _ => rfl

private theorem part3 :
    ∃ (X : SmallMonPrederivator) (a b c : (X.mcat unitCat.op).Obj),
      (∀ (D : MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator)),
        (∀ P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv unitCat),
          Nonempty (Equiv1
            (Modification ((D.mon unitCat).tensorObj P Q) R)
            (Modification (extProd X unitCat P Q) (precompTensor X unitCat R)))) →
        Nonempty ((((D.mon unitCat).tensorObj (yonedaObj X unitCat a) (yonedaObj X unitCat b)).comp
          unitCat).obj c |>.obj (PUnit.unit, PUnit.unit))) ∧
      ((((vSetMon (prodCat unitCat unitCat)).tensorObj
          (((yonedaObj X unitCat a).comp unitCat).obj c)
          (((yonedaObj X unitCat b).comp unitCat).obj c))).obj (PUnit.unit, PUnit.unit) → False) := by
  refine ⟨z2Prederiv, false, true, true, ?_, ?_⟩
  · intro D hUniv
    let P := yonedaObj z2Prederiv unitCat false
    let Q := yonedaObj z2Prederiv unitCat true
    let R := (D.mon unitCat).tensorObj P Q
    rcases hUniv P Q R with ⟨e⟩
    let φ := e.toFun ((internalHomCat z2Prederiv.toSmallPrederivator
      (shiftPrederiv vSetLargePrederiv unitCat)).id R)
    exact ⟨(φ.app unitCat (false, true)).app (PUnit.unit, PUnit.unit) (⟨rfl⟩, ⟨rfl⟩)⟩
  · intro p
    exact Bool.noConfusion p.1.down

end OMA.S_mo_290023

theorem OMA.solution : type_of% @OMA.S_mo_290023.main :=
  ⟨OMA.S_mo_290023.part1, OMA.S_mo_290023.part2, OMA.S_mo_290023.part3⟩
