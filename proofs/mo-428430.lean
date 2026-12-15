import OMAStatements.S_mo_428430

open OMA.S_mo_428430

namespace OMA.S_mo_428430.Proof

universe u

/-! ## Section 1: Category and isomorphism utilities -/

private theorem iso_cancel_right {C : Cat.{u}} {X Y Z : C.Obj}
    (e : Iso C X Y) {f g : C.Hom Y Z}
    (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  have h1 := congrArg (fun t => C.comp t e.inv) h
  rw [C.comp_assoc, C.comp_assoc, e.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

private theorem iso_cancel_left {C : Cat.{u}} {X Y Z : C.Obj}
    (e : Iso C Y Z) {f g : C.Hom X Y}
    (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  have h1 := congrArg (fun t => C.comp e.inv t) h
  rw [← C.comp_assoc, ← C.comp_assoc, e.inv_hom, C.id_comp, C.id_comp] at h1
  exact h1

private def isoComp {C : Cat.{u}} {X Y Z : C.Obj}
    (e₂ : Iso C Y Z) (e₁ : Iso C X Y) : Iso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.inv e₂.hom, e₂.inv_hom, C.id_comp, e₁.inv_hom]
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.hom e₁.inv, e₁.hom_inv, C.id_comp, e₂.hom_inv]

private def isoMap {C D : Cat.{u}} (F : CatFunctor C D) {X Y : C.Obj}
    (e : Iso C X Y) : Iso D (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]

private def isoTensor {C : Cat.{u}} (M : SymMonoidalStruct C)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (e₁ : Iso C X₁ X₂) (e₂ : Iso C Y₁ Y₂) :
    Iso C (M.tensorObj X₁ Y₁) (M.tensorObj X₂ Y₂) where
  hom := M.tensorMap e₁.hom e₂.hom
  inv := M.tensorMap e₁.inv e₂.inv
  inv_hom := by rw [← M.tensor_comp, e₁.inv_hom, e₂.inv_hom, M.tensor_id]
  hom_inv := by rw [← M.tensor_comp, e₁.hom_inv, e₂.hom_inv, M.tensor_id]

private def isoSymm {C : Cat.{u}} {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

private def isoRefl {C : Cat.{u}} (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  inv_hom := C.id_comp (C.id X)
  hom_inv := C.id_comp (C.id X)

/-! ## Section 2: Part 1 — Day's Reflection Theorem (localization compatibility) -/

private def dayLeftIso {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y : C.Obj) :
    Iso D (A.obj (M.tensorObj X Y)) (A.obj (M.tensorObj (B.obj (A.obj X)) Y)) where
  hom := A.map (M.tensorMap (adj.unit X) (C.id Y))
  inv := dc.leftInv X Y
  inv_hom := dc.left_inv_comp X Y
  hom_inv := dc.left_comp_inv X Y

private def dayRightIso {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y : C.Obj) :
    Iso D (A.obj (M.tensorObj X Y)) (A.obj (M.tensorObj X (B.obj (A.obj Y)))) where
  hom := A.map (M.tensorMap (C.id X) (adj.unit Y))
  inv := dc.rightInv X Y
  inv_hom := dc.right_inv_comp X Y
  hom_inv := dc.right_comp_inv X Y

private theorem day_left_nat {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} (adj : Adjunction A B)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) :
    D.comp (A.map (M.tensorMap (B.map (A.map f)) g))
      (A.map (M.tensorMap (adj.unit X₁) (C.id Y₁))) =
    D.comp (A.map (M.tensorMap (adj.unit X₂) (C.id Y₂)))
      (A.map (M.tensorMap f g)) := by
  rw [← A.map_comp, ← A.map_comp, ← M.tensor_comp, ← M.tensor_comp,
      adj.unit_nat f, C.comp_id, C.id_comp]

private theorem day_right_nat {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} (adj : Adjunction A B)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) :
    D.comp (A.map (M.tensorMap f (B.map (A.map g))))
      (A.map (M.tensorMap (C.id X₁) (adj.unit Y₁))) =
    D.comp (A.map (M.tensorMap (C.id X₂) (adj.unit Y₂)))
      (A.map (M.tensorMap f g)) := by
  rw [← A.map_comp, ← A.map_comp, ← M.tensor_comp, ← M.tensor_comp,
      adj.unit_nat g, C.comp_id, C.id_comp]

private def dayTensorLeftIso {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) {X₁ X₂ : C.Obj} (f : C.Hom X₁ X₂) (Y : C.Obj)
    (eAf : Iso D (A.obj X₁) (A.obj X₂)) (heAf : eAf.hom = A.map f) :
    Iso D (A.obj (M.tensorObj X₁ Y)) (A.obj (M.tensorObj X₂ Y)) :=
  let eMid : Iso D (A.obj (M.tensorObj (B.obj (A.obj X₁)) Y))
      (A.obj (M.tensorObj (B.obj (A.obj X₂)) Y)) :=
    isoMap A (isoTensor M (isoMap B eAf) (isoRefl Y))
  let eComp : Iso D (A.obj (M.tensorObj X₁ Y)) (A.obj (M.tensorObj X₂ Y)) :=
    isoComp (isoSymm (dayLeftIso dc X₂ Y)) (isoComp eMid (dayLeftIso dc X₁ Y))
  have hhom : eComp.hom = A.map (M.tensorMap f (C.id Y)) := by
    apply iso_cancel_left (dayLeftIso dc X₂ Y)
    change D.comp (A.map (M.tensorMap (adj.unit X₂) (C.id Y)))
      (D.comp (dc.leftInv X₂ Y)
        (D.comp (A.map (M.tensorMap (B.map eAf.hom) (C.id Y)))
          (A.map (M.tensorMap (adj.unit X₁) (C.id Y))))) = _
    rw [← D.comp_assoc, dc.left_comp_inv, D.id_comp, heAf]
    exact day_left_nat adj f (C.id Y)
  ⟨A.map (M.tensorMap f (C.id Y)), eComp.inv,
    by rw [← hhom]; exact eComp.inv_hom,
    by rw [← hhom]; exact eComp.hom_inv⟩

private def dayAssoc {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y Z : D.Obj) :
    Iso D
      (A.obj (M.tensorObj (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y)))) (B.obj Z)))
      (A.obj (M.tensorObj (B.obj X) (B.obj (A.obj (M.tensorObj (B.obj Y) (B.obj Z)))))) :=
  isoComp (dayRightIso dc (B.obj X) (M.tensorObj (B.obj Y) (B.obj Z)))
    (isoComp (isoMap A (M.assoc (B.obj X) (B.obj Y) (B.obj Z)))
      (isoSymm (dayLeftIso dc (M.tensorObj (B.obj X) (B.obj Y)) (B.obj Z))))

private theorem dayAssoc_hom_char {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y Z : D.Obj) :
    D.comp (dayAssoc dc X Y Z).hom
      (A.map (M.tensorMap (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) (C.id (B.obj Z)))) =
    D.comp (A.map (M.tensorMap (C.id (B.obj X)) (adj.unit (M.tensorObj (B.obj Y) (B.obj Z)))))
      (A.map (M.assoc (B.obj X) (B.obj Y) (B.obj Z)).hom) := by
  change D.comp
    (D.comp (A.map (M.tensorMap (C.id (B.obj X)) (adj.unit (M.tensorObj (B.obj Y) (B.obj Z)))))
      (D.comp (A.map (M.assoc (B.obj X) (B.obj Y) (B.obj Z)).hom)
        (dc.leftInv (M.tensorObj (B.obj X) (B.obj Y)) (B.obj Z))))
    (A.map (M.tensorMap (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) (C.id (B.obj Z)))) = _
  rw [D.comp_assoc, D.comp_assoc, dc.left_inv_comp, D.comp_id]

private theorem dayAssoc_inv_char {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y Z : D.Obj) :
    D.comp (dayAssoc dc X Y Z).inv
      (A.map (M.tensorMap (C.id (B.obj X)) (adj.unit (M.tensorObj (B.obj Y) (B.obj Z))))) =
    D.comp (A.map (M.tensorMap (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) (C.id (B.obj Z))))
      (A.map (M.assoc (B.obj X) (B.obj Y) (B.obj Z)).inv) := by
  change D.comp
    (D.comp
      (D.comp (A.map (M.tensorMap (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) (C.id (B.obj Z))))
        (A.map (M.assoc (B.obj X) (B.obj Y) (B.obj Z)).inv))
      (dc.rightInv (B.obj X) (M.tensorObj (B.obj Y) (B.obj Z))))
    (A.map (M.tensorMap (C.id (B.obj X)) (adj.unit (M.tensorObj (B.obj Y) (B.obj Z))))) = _
  rw [D.comp_assoc, dc.right_inv_comp, D.comp_id]

private def dayLeftUnitor {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (dc : DayCompat M adj) (X : D.Obj) :
    Iso D (A.obj (M.tensorObj (B.obj (A.obj M.unitObj)) (B.obj X))) X :=
  isoComp ⟨adj.counit X, refl.counitInv X, refl.inv_counit X, refl.counit_inv X⟩
    (isoComp (isoMap A (M.leftUnitor (B.obj X)))
      (isoSymm (dayLeftIso dc M.unitObj (B.obj X))))

private theorem dayLeftUnitor_hom_char {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (dc : DayCompat M adj) (X : D.Obj) :
    D.comp (dayLeftUnitor refl dc X).hom
      (A.map (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X)))) =
    D.comp (adj.counit X) (A.map (M.leftUnitor (B.obj X)).hom) := by
  change D.comp
    (D.comp (adj.counit X)
      (D.comp (A.map (M.leftUnitor (B.obj X)).hom) (dc.leftInv M.unitObj (B.obj X))))
    (A.map (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X)))) = _
  rw [D.comp_assoc, D.comp_assoc, dc.left_inv_comp, D.comp_id]

private def dayRightUnitor {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (dc : DayCompat M adj) (X : D.Obj) :
    Iso D (A.obj (M.tensorObj (B.obj X) (B.obj (A.obj M.unitObj)))) X :=
  isoComp ⟨adj.counit X, refl.counitInv X, refl.inv_counit X, refl.counit_inv X⟩
    (isoComp (isoMap A (M.rightUnitor (B.obj X)))
      (isoSymm (dayRightIso dc (B.obj X) M.unitObj)))

private theorem dayRightUnitor_hom_char {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (dc : DayCompat M adj) (X : D.Obj) :
    D.comp (dayRightUnitor refl dc X).hom
      (A.map (M.tensorMap (C.id (B.obj X)) (adj.unit M.unitObj))) =
    D.comp (adj.counit X) (A.map (M.rightUnitor (B.obj X)).hom) := by
  change D.comp
    (D.comp (adj.counit X)
      (D.comp (A.map (M.rightUnitor (B.obj X)).hom) (dc.rightInv (B.obj X) M.unitObj)))
    (A.map (M.tensorMap (C.id (B.obj X)) (adj.unit M.unitObj))) = _
  rw [D.comp_assoc, D.comp_assoc, dc.right_inv_comp, D.comp_id]

private theorem day_B_assoc_unit {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (W X Y : D.Obj) :
    C.comp (B.map (dayAssoc dc W X Y).hom)
      (C.comp (adj.unit (M.tensorObj (B.obj (A.obj (M.tensorObj (B.obj W) (B.obj X)))) (B.obj Y)))
        (M.tensorMap (adj.unit (M.tensorObj (B.obj W) (B.obj X))) (C.id (B.obj Y)))) =
    C.comp (adj.unit (M.tensorObj (B.obj W) (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y))))))
      (C.comp (M.tensorMap (C.id (B.obj W)) (adj.unit (M.tensorObj (B.obj X) (B.obj Y))))
        (M.assoc (B.obj W) (B.obj X) (B.obj Y)).hom) := by
  rw [← adj.unit_nat (M.tensorMap (adj.unit (M.tensorObj (B.obj W) (B.obj X))) (C.id (B.obj Y))),
      ← C.comp_assoc, ← B.map_comp, dayAssoc_hom_char, ← A.map_comp, adj.unit_nat]

private theorem day_B_leftUnitor_unit {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (dc : DayCompat M adj) (X : D.Obj) :
    C.comp (B.map (dayLeftUnitor refl dc X).hom)
      (C.comp (adj.unit (M.tensorObj (B.obj (A.obj M.unitObj)) (B.obj X)))
        (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X)))) =
    (M.leftUnitor (B.obj X)).hom := by
  rw [← adj.unit_nat (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X))),
      ← C.comp_assoc, ← B.map_comp, dayLeftUnitor_hom_char, B.map_comp,
      C.comp_assoc, adj.unit_nat, ← C.comp_assoc, adj.right_triangle X, C.id_comp]

private theorem day_B_rightUnitor_unit {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (dc : DayCompat M adj) (X : D.Obj) :
    C.comp (B.map (dayRightUnitor refl dc X).hom)
      (C.comp (adj.unit (M.tensorObj (B.obj X) (B.obj (A.obj M.unitObj))))
        (M.tensorMap (C.id (B.obj X)) (adj.unit M.unitObj))) =
    (M.rightUnitor (B.obj X)).hom := by
  rw [← adj.unit_nat (M.tensorMap (C.id (B.obj X)) (adj.unit M.unitObj)),
      ← C.comp_assoc, ← B.map_comp, dayRightUnitor_hom_char, B.map_comp,
      C.comp_assoc, adj.unit_nat, ← C.comp_assoc, adj.right_triangle X, C.id_comp]

private def daySymMon {C D : Cat.{u}} (M : SymMonoidalStruct C)
    (A : CatFunctor C D) (B : CatFunctor D C)
    (adj : Adjunction A B) (refl : IsReflective adj) (dc : DayCompat M adj) :
    SymMonoidalStruct D where
  tensorObj := fun X Y => A.obj (M.tensorObj (B.obj X) (B.obj Y))
  tensorMap := fun f g => A.map (M.tensorMap (B.map f) (B.map g))
  tensor_id := fun X Y => by rw [B.map_id, B.map_id, M.tensor_id, A.map_id]
  tensor_comp := fun f₂ f₁ g₂ g₁ => by
    rw [B.map_comp, B.map_comp, M.tensor_comp, A.map_comp]
  unitObj := A.obj M.unitObj
  assoc := dayAssoc dc
  assoc_nat := fun {X₁ X₂ Y₁ Y₂ Z₁ Z₂} f g h => by
    apply iso_cancel_right (dayLeftIso dc (M.tensorObj (B.obj X₁) (B.obj Y₁)) (B.obj Z₁))
    change D.comp (D.comp (dayAssoc dc X₂ Y₂ Z₂).hom
        (A.map (M.tensorMap (B.map (A.map (M.tensorMap (B.map f) (B.map g)))) (B.map h))))
        (A.map (M.tensorMap (adj.unit (M.tensorObj (B.obj X₁) (B.obj Y₁))) (C.id (B.obj Z₁)))) =
      D.comp (D.comp (A.map (M.tensorMap (B.map f) (B.map (A.map (M.tensorMap (B.map g) (B.map h))))))
        (dayAssoc dc X₁ Y₁ Z₁).hom)
        (A.map (M.tensorMap (adj.unit (M.tensorObj (B.obj X₁) (B.obj Y₁))) (C.id (B.obj Z₁))))
    rw [D.comp_assoc, day_left_nat adj, ← D.comp_assoc, dayAssoc_hom_char,
        D.comp_assoc (A.map (M.tensorMap (B.map f) _)), dayAssoc_hom_char,
        ← D.comp_assoc (A.map (M.tensorMap (B.map f) _)), day_right_nat adj,
        D.comp_assoc, D.comp_assoc, ← A.map_comp, ← A.map_comp, M.assoc_nat,
        A.map_comp, A.map_comp]
  leftUnitor := dayLeftUnitor refl dc
  leftUnitor_nat := fun {X₁ X₂} f => by
    apply iso_cancel_right (dayLeftIso dc M.unitObj (B.obj X₁))
    change D.comp (D.comp (dayLeftUnitor refl dc X₂).hom
        (A.map (M.tensorMap (B.map (D.id (A.obj M.unitObj))) (B.map f))))
        (A.map (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X₁)))) =
      D.comp (D.comp f (dayLeftUnitor refl dc X₁).hom)
        (A.map (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X₁))))
    rw [D.comp_assoc, ← A.map_id M.unitObj, day_left_nat adj,
        ← D.comp_assoc, dayLeftUnitor_hom_char, D.comp_assoc f, dayLeftUnitor_hom_char,
        D.comp_assoc, ← A.map_comp, M.leftUnitor_nat, A.map_comp,
        ← D.comp_assoc, adj.counit_nat f, D.comp_assoc]
  rightUnitor := dayRightUnitor refl dc
  rightUnitor_nat := fun {X₁ X₂} f => by
    apply iso_cancel_right (dayRightIso dc (B.obj X₁) M.unitObj)
    change D.comp (D.comp (dayRightUnitor refl dc X₂).hom
        (A.map (M.tensorMap (B.map f) (B.map (D.id (A.obj M.unitObj))))))
        (A.map (M.tensorMap (C.id (B.obj X₁)) (adj.unit M.unitObj))) =
      D.comp (D.comp f (dayRightUnitor refl dc X₁).hom)
        (A.map (M.tensorMap (C.id (B.obj X₁)) (adj.unit M.unitObj)))
    rw [D.comp_assoc, ← A.map_id M.unitObj, day_right_nat adj,
        ← D.comp_assoc, dayRightUnitor_hom_char, D.comp_assoc f, dayRightUnitor_hom_char,
        D.comp_assoc, ← A.map_comp, M.rightUnitor_nat, A.map_comp,
        ← D.comp_assoc, adj.counit_nat f, D.comp_assoc]
  pentagon := fun W X Y Z => by
    let W' := B.obj W; let X' := B.obj X; let Y' := B.obj Y; let Z' := B.obj Z
    let e1 : Iso D (A.obj (M.tensorObj (M.tensorObj (M.tensorObj W' X') Y') Z'))
        (A.obj (M.tensorObj (M.tensorObj (B.obj (A.obj (M.tensorObj W' X'))) Y') Z')) :=
      dayTensorLeftIso dc (M.tensorMap (adj.unit (M.tensorObj W' X')) (C.id Y')) Z'
        (dayLeftIso dc (M.tensorObj W' X') Y') rfl
    let e2 := dayLeftIso dc (M.tensorObj (B.obj (A.obj (M.tensorObj W' X'))) Y') Z'
    apply iso_cancel_right (isoComp e2 e1)
    show D.comp
        (D.comp (A.map (M.tensorMap (B.map (D.id W)) (B.map (dayAssoc dc X Y Z).hom)))
          (D.comp (dayAssoc dc W (A.obj (M.tensorObj X' Y')) Z).hom
            (A.map (M.tensorMap (B.map (dayAssoc dc W X Y).hom) (B.map (D.id Z))))))
        (D.comp e2.hom e1.hom) =
      D.comp
        (D.comp (dayAssoc dc W X (A.obj (M.tensorObj Y' Z'))).hom
          (dayAssoc dc (A.obj (M.tensorObj W' X')) Y Z).hom)
        (D.comp e2.hom e1.hom)
    rw [B.map_id, B.map_id]
    -- Reduce LHS
    have hL :
        D.comp
          (D.comp (A.map (M.tensorMap (C.id W') (B.map (dayAssoc dc X Y Z).hom)))
            (D.comp (dayAssoc dc W (A.obj (M.tensorObj X' Y')) Z).hom
              (A.map (M.tensorMap (B.map (dayAssoc dc W X Y).hom) (C.id Z')))))
          (D.comp e2.hom e1.hom) =
        D.comp (A.map (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z')))))))
          (D.comp (A.map (M.tensorMap (C.id W') (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))))
            (A.map (C.comp (M.tensorMap (C.id W') (M.assoc X' Y' Z').hom)
              (C.comp (M.assoc W' (M.tensorObj X' Y') Z').hom
                (M.tensorMap (M.assoc W' X' Y').hom (C.id Z')))))) := by
      have h1 : D.comp (A.map (M.tensorMap (B.map (dayAssoc dc W X Y).hom) (C.id Z'))) (D.comp e2.hom e1.hom) =
          D.comp (A.map (M.tensorMap (adj.unit (M.tensorObj W' (B.obj (A.obj (M.tensorObj X' Y'))))) (C.id Z')))
            (D.comp (A.map (M.tensorMap (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' Y'))) (C.id Z')))
              (A.map (M.tensorMap (M.assoc W' X' Y').hom (C.id Z')))) := by
        change D.comp (A.map (M.tensorMap (B.map (dayAssoc dc W X Y).hom) (C.id Z')))
          (D.comp (A.map (M.tensorMap (adj.unit _) (C.id Z')))
            (A.map (M.tensorMap (M.tensorMap (adj.unit _) (C.id Y')) (C.id Z')))) = _
        rw [← A.map_comp, ← A.map_comp, ← A.map_comp, ← A.map_comp,
            ← M.tensor_comp, ← M.tensor_comp, ← M.tensor_comp, ← M.tensor_comp,
            C.id_comp, C.id_comp, day_B_assoc_unit dc W X Y]
      rw [D.comp_assoc, D.comp_assoc, h1, ← D.comp_assoc (dayAssoc dc W (A.obj (M.tensorObj X' Y')) Z).hom,
          dayAssoc_hom_char, D.comp_assoc, ← D.comp_assoc (A.map (M.assoc W' _ Z').hom),
          ← A.map_comp (M.assoc W' _ Z').hom, M.assoc_nat (C.id W') (adj.unit (M.tensorObj X' Y')) (C.id Z'),
          A.map_comp, ← D.comp_assoc (A.map (M.tensorMap (C.id W') (adj.unit _))),
          ← D.comp_assoc (A.map (M.tensorMap (C.id W') (B.map (dayAssoc dc X Y Z).hom))),
          ← D.comp_assoc (A.map (M.tensorMap (C.id W') (B.map (dayAssoc dc X Y Z).hom)))]
      have h2 : D.comp (A.map (M.tensorMap (C.id W') (B.map (dayAssoc dc X Y Z).hom)))
          (D.comp (A.map (M.tensorMap (C.id W') (adj.unit (M.tensorObj (B.obj (A.obj (M.tensorObj X' Y'))) Z'))))
            (A.map (M.tensorMap (C.id W') (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z'))))) =
          D.comp (A.map (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z')))))))
            (D.comp (A.map (M.tensorMap (C.id W') (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))))
              (A.map (M.tensorMap (C.id W') (M.assoc X' Y' Z').hom))) := by
        rw [← A.map_comp, ← A.map_comp, ← A.map_comp, ← A.map_comp,
            ← M.tensor_comp, ← M.tensor_comp, ← M.tensor_comp, ← M.tensor_comp,
            C.id_comp, C.id_comp, day_B_assoc_unit dc X Y Z]
      rw [D.comp_assoc, D.comp_assoc, D.comp_assoc,
          ← D.comp_assoc (A.map (M.tensorMap (C.id W') (adj.unit _)))
            (A.map (M.tensorMap (C.id W') (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')))),
          ← D.comp_assoc (A.map (M.tensorMap (C.id W') (B.map (dayAssoc dc X Y Z).hom))),
          h2, D.comp_assoc, D.comp_assoc,
          ← A.map_comp (M.assoc W' (M.tensorObj X' Y') Z').hom,
          ← A.map_comp (M.tensorMap (C.id W') (M.assoc X' Y' Z').hom)]
    -- Reduce RHS
    have hR :
        D.comp
          (D.comp (dayAssoc dc W X (A.obj (M.tensorObj Y' Z'))).hom
            (dayAssoc dc (A.obj (M.tensorObj W' X')) Y Z).hom)
          (D.comp e2.hom e1.hom) =
        D.comp (A.map (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z')))))))
          (D.comp (A.map (M.tensorMap (C.id W') (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))))
            (A.map (C.comp (M.assoc W' X' (M.tensorObj Y' Z')).hom
              (M.assoc (M.tensorObj W' X') Y' Z').hom))) := by
      dsimp only [e1, e2, dayLeftIso, dayTensorLeftIso]
      rw [D.comp_assoc, ← D.comp_assoc (dayAssoc dc (A.obj (M.tensorObj W' X')) Y Z).hom,
          dayAssoc_hom_char, D.comp_assoc,
          ← A.map_comp (M.assoc _ Y' Z').hom,
          M.assoc_nat (adj.unit (M.tensorObj W' X')) (C.id Y') (C.id Z'),
          M.tensor_id Y' Z', A.map_comp,
          ← D.comp_assoc (A.map (M.tensorMap (C.id _) (adj.unit (M.tensorObj Y' Z')))),
          ← A.map_comp, ← M.tensor_comp, C.id_comp, C.comp_id]
      have hcomm : M.tensorMap (adj.unit (M.tensorObj W' X')) (adj.unit (M.tensorObj Y' Z')) =
          C.comp (M.tensorMap (adj.unit (M.tensorObj W' X')) (C.id (B.obj (A.obj (M.tensorObj Y' Z')))))
            (M.tensorMap (C.id (M.tensorObj W' X')) (adj.unit (M.tensorObj Y' Z'))) := by
        rw [← M.tensor_comp, C.comp_id, C.id_comp]
      rw [hcomm, A.map_comp, ← D.comp_assoc (dayAssoc dc W X (A.obj (M.tensorObj Y' Z'))).hom,
          ← D.comp_assoc (dayAssoc dc W X (A.obj (M.tensorObj Y' Z'))).hom,
          dayAssoc_hom_char, D.comp_assoc, D.comp_assoc,
          ← D.comp_assoc (A.map (M.assoc W' X' _).hom),
          ← A.map_comp (M.assoc W' X' _).hom,
          ← M.tensor_id W' X',
          M.assoc_nat (C.id W') (C.id X') (adj.unit (M.tensorObj Y' Z')),
          A.map_comp, D.comp_assoc, ← A.map_comp]
    rw [hL, hR, M.pentagon W' X' Y' Z']
  triangle := fun X Y => by
    let X' := B.obj X; let Y' := B.obj Y
    let e1 : Iso D (A.obj (M.tensorObj (M.tensorObj X' M.unitObj) Y'))
        (A.obj (M.tensorObj (M.tensorObj X' (B.obj (A.obj M.unitObj))) Y')) :=
      dayTensorLeftIso dc (M.tensorMap (C.id X') (adj.unit M.unitObj)) Y'
        (dayRightIso dc X' M.unitObj) rfl
    let e2 := dayLeftIso dc (M.tensorObj X' (B.obj (A.obj M.unitObj))) Y'
    apply iso_cancel_right (isoComp e2 e1)
    show D.comp
        (D.comp (A.map (M.tensorMap (B.map (D.id X)) (B.map (dayLeftUnitor refl dc Y).hom)))
          (dayAssoc dc X (A.obj M.unitObj) Y).hom)
        (D.comp e2.hom e1.hom) =
      D.comp (A.map (M.tensorMap (B.map (dayRightUnitor refl dc X).hom) (B.map (D.id Y))))
        (D.comp e2.hom e1.hom)
    rw [B.map_id, B.map_id]
    dsimp only [e1, e2, dayLeftIso, dayTensorLeftIso]
    -- LHS
    rw [D.comp_assoc, ← D.comp_assoc (dayAssoc dc X (A.obj M.unitObj) Y).hom,
        dayAssoc_hom_char, D.comp_assoc,
        ← A.map_comp (M.assoc X' _ Y').hom,
        M.assoc_nat (C.id X') (adj.unit M.unitObj) (C.id Y'), A.map_comp,
        ← D.comp_assoc (A.map (M.tensorMap (C.id X') (adj.unit _))),
        ← A.map_comp (M.tensorMap (C.id X') (adj.unit _)),
        ← D.comp_assoc (A.map (M.tensorMap (C.id X') (B.map (dayLeftUnitor refl dc Y).hom))),
        ← A.map_comp (M.tensorMap (C.id X') (B.map (dayLeftUnitor refl dc Y).hom)),
        ← M.tensor_comp, ← M.tensor_comp,
        C.id_comp, C.id_comp, day_B_leftUnitor_unit refl dc Y, ← A.map_comp]
    -- RHS
    change A.map (C.comp (M.tensorMap (C.id X') (M.leftUnitor Y').hom) (M.assoc X' M.unitObj Y').hom) =
      D.comp (A.map (M.tensorMap (B.map (dayRightUnitor refl dc X).hom) (C.id Y')))
        (D.comp (A.map (M.tensorMap (adj.unit _) (C.id Y')))
          (A.map (M.tensorMap (M.tensorMap (C.id X') (adj.unit M.unitObj)) (C.id Y'))))
    rw [← A.map_comp, ← A.map_comp, ← M.tensor_comp, ← M.tensor_comp,
        C.id_comp, C.id_comp, day_B_rightUnitor_unit refl dc X, M.triangle X' Y']
  braiding := fun X Y => isoMap A (M.braiding (B.obj X) (B.obj Y))
  braiding_nat := fun f g => by
    dsimp only [isoMap]
    rw [← A.map_comp, ← A.map_comp, M.braiding_nat]
  hexagon1 := fun X Y Z => by
    let X' := B.obj X; let Y' := B.obj Y; let Z' := B.obj Z
    apply iso_cancel_right (dayLeftIso dc (M.tensorObj X' Y') Z')
    show D.comp
        (D.comp (dayAssoc dc Y Z X).hom
          (D.comp (A.map (M.braiding X' (B.obj (A.obj (M.tensorObj Y' Z')))).hom)
            (dayAssoc dc X Y Z).hom))
        (A.map (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z'))) =
      D.comp
        (D.comp (A.map (M.tensorMap (B.map (D.id Y)) (B.map (A.map (M.braiding X' Z').hom))))
          (D.comp (dayAssoc dc Y X Z).hom
            (A.map (M.tensorMap (B.map (A.map (M.braiding X' Y').hom)) (B.map (D.id Z))))))
        (A.map (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')))
    rw [B.map_id, B.map_id]
    -- LHS
    rw [D.comp_assoc, D.comp_assoc, dayAssoc_hom_char,
        ← D.comp_assoc (A.map (M.braiding X' _).hom),
        ← A.map_comp, M.braiding_nat (C.id X') (adj.unit (M.tensorObj Y' Z')),
        A.map_comp, D.comp_assoc, ← D.comp_assoc (dayAssoc dc Y Z X).hom (A.map (M.tensorMap (adj.unit (M.tensorObj Y' Z')) (C.id X'))),
        dayAssoc_hom_char, D.comp_assoc, D.comp_assoc, ← A.map_comp, ← A.map_comp]
    -- RHS
    rw [D.comp_assoc (dayAssoc dc Y X Z).hom, day_left_nat adj (M.braiding X' Y').hom (C.id Z'),
        ← D.comp_assoc (dayAssoc dc Y X Z).hom, dayAssoc_hom_char,
        D.comp_assoc, ← D.comp_assoc (A.map (M.tensorMap (C.id Y') (B.map (A.map (M.braiding X' Z').hom)))),
        day_right_nat adj (C.id Y') (M.braiding X' Z').hom,
        D.comp_assoc, ← A.map_comp (M.assoc Y' X' Z').hom,
        ← A.map_comp (M.tensorMap (C.id Y') (M.braiding X' Z').hom), M.hexagon1 X' Y' Z']
  hexagon2 := fun X Y Z => by
    let X' := B.obj X; let Y' := B.obj Y; let Z' := B.obj Z
    apply iso_cancel_right (dayRightIso dc X' (M.tensorObj Y' Z'))
    show D.comp
        (D.comp (dayAssoc dc Z X Y).inv
          (D.comp (A.map (M.braiding (B.obj (A.obj (M.tensorObj X' Y'))) Z').hom)
            (dayAssoc dc X Y Z).inv))
        (A.map (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))) =
      D.comp
        (D.comp (A.map (M.tensorMap (B.map (A.map (M.braiding X' Z').hom)) (B.map (D.id Y))))
          (D.comp (dayAssoc dc X Z Y).inv
            (A.map (M.tensorMap (B.map (D.id X)) (B.map (A.map (M.braiding Y' Z').hom))))))
        (A.map (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))))
    rw [B.map_id, B.map_id]
    -- LHS
    rw [D.comp_assoc, D.comp_assoc, dayAssoc_inv_char,
        ← D.comp_assoc (A.map (M.braiding _ Z').hom),
        ← A.map_comp, M.braiding_nat (adj.unit (M.tensorObj X' Y')) (C.id Z'),
        A.map_comp, D.comp_assoc, ← D.comp_assoc (dayAssoc dc Z X Y).inv (A.map (M.tensorMap (C.id Z') (adj.unit (M.tensorObj X' Y')))),
        dayAssoc_inv_char, D.comp_assoc, D.comp_assoc, ← A.map_comp, ← A.map_comp]
    -- RHS
    rw [D.comp_assoc (dayAssoc dc X Z Y).inv, day_right_nat adj (C.id X') (M.braiding Y' Z').hom,
        ← D.comp_assoc (dayAssoc dc X Z Y).inv, dayAssoc_inv_char,
        D.comp_assoc, ← D.comp_assoc (A.map (M.tensorMap (B.map (A.map (M.braiding X' Z').hom)) (C.id Y'))),
        day_left_nat adj (M.braiding X' Z').hom (C.id Y'),
        D.comp_assoc, ← A.map_comp (M.assoc X' Z' Y').inv,
        ← A.map_comp (M.tensorMap (M.braiding X' Z').hom (C.id Y')), M.hexagon2 X' Y' Z']
  braiding_symm := fun X Y => by
    dsimp only [isoMap]
    rw [← A.map_comp, M.braiding_symm, A.map_id]

private def dayMulIso {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y : C.Obj) :
    Iso D (A.obj (M.tensorObj (B.obj (A.obj X)) (B.obj (A.obj Y)))) (A.obj (M.tensorObj X Y)) :=
  let e := isoComp (dayLeftIso dc X (B.obj (A.obj Y))) (dayRightIso dc X Y)
  have he : e.hom = A.map (M.tensorMap (adj.unit X) (adj.unit Y)) := by
    change D.comp (A.map (M.tensorMap (adj.unit X) (C.id (B.obj (A.obj Y)))))
      (A.map (M.tensorMap (C.id X) (adj.unit Y))) = _
    rw [← A.map_comp, ← M.tensor_comp, C.comp_id, C.id_comp]
  ⟨e.inv, A.map (M.tensorMap (adj.unit X) (adj.unit Y)),
    by rw [← he]; exact e.hom_inv,
    by rw [← he]; exact e.inv_hom⟩

private theorem dayMulIso_hom_unit {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (dc : DayCompat M adj) (X Y : C.Obj) :
    D.comp (dayMulIso dc X Y).hom (A.map (M.tensorMap (adj.unit X) (adj.unit Y))) =
      D.id (A.obj (M.tensorObj X Y)) :=
  (dayMulIso dc X Y).hom_inv

private def dayStrongFunctor {C D : Cat.{u}} (M : SymMonoidalStruct C)
    (A : CatFunctor C D) (B : CatFunctor D C)
    (adj : Adjunction A B) (refl : IsReflective adj) (dc : DayCompat M adj) :
    StrongSymMonoidalFunctor M (daySymMon M A B adj refl dc) A where
  mulIso := dayMulIso dc
  mulIso_nat := fun {X₁ X₂ Y₁ Y₂} f g => by
    apply iso_cancel_right (isoSymm (dayMulIso dc X₁ Y₁))
    change D.comp (D.comp (dayMulIso dc X₂ Y₂).hom
        (A.map (M.tensorMap (B.map (A.map f)) (B.map (A.map g)))))
        (A.map (M.tensorMap (adj.unit X₁) (adj.unit Y₁))) =
      D.comp (D.comp (A.map (M.tensorMap f g)) (dayMulIso dc X₁ Y₁).hom)
        (A.map (M.tensorMap (adj.unit X₁) (adj.unit Y₁)))
    rw [D.comp_assoc (A.map (M.tensorMap f g)), dayMulIso_hom_unit dc X₁ Y₁, D.comp_id,
        D.comp_assoc, ← A.map_comp, ← M.tensor_comp, adj.unit_nat f, adj.unit_nat g,
        M.tensor_comp, A.map_comp, ← D.comp_assoc, dayMulIso_hom_unit dc X₂ Y₂, D.id_comp]
  unitIso := isoRefl (A.obj M.unitObj)
  assoc_coh := fun X Y Z => by
    let X' := B.obj (A.obj X); let Y' := B.obj (A.obj Y); let Z' := B.obj (A.obj Z)
    let e1 : Iso D (A.obj (M.tensorObj (M.tensorObj X Y) Z))
        (A.obj (M.tensorObj (M.tensorObj X' Y') Z)) :=
      dayTensorLeftIso dc (M.tensorMap (adj.unit X) (adj.unit Y)) Z
        (isoSymm (dayMulIso dc X Y)) rfl
    let e2 : Iso D (A.obj (M.tensorObj (M.tensorObj X' Y') Z))
        (A.obj (M.tensorObj (M.tensorObj X' Y') Z')) :=
      dayRightIso dc (M.tensorObj X' Y') Z
    let e3 := dayLeftIso dc (M.tensorObj X' Y') Z'
    apply iso_cancel_right (isoComp e3 (isoComp e2 e1))
    show D.comp
        (D.comp (A.map (M.assoc X Y Z).hom)
          (D.comp (dayMulIso dc (M.tensorObj X Y) Z).hom
            (A.map (M.tensorMap (B.map (dayMulIso dc X Y).hom) (B.map (D.id (A.obj Z)))))))
        (D.comp e3.hom (D.comp e2.hom e1.hom)) =
      D.comp
        (D.comp (dayMulIso dc X (M.tensorObj Y Z)).hom
          (D.comp (A.map (M.tensorMap (B.map (D.id (A.obj X))) (B.map (dayMulIso dc Y Z).hom)))
            (dayAssoc dc (A.obj X) (A.obj Y) (A.obj Z)).hom))
        (D.comp e3.hom (D.comp e2.hom e1.hom))
    rw [B.map_id, B.map_id]
    -- LHS reduces to A(M.assoc X Y Z)
    have hL :
        D.comp
          (D.comp (A.map (M.assoc X Y Z).hom)
            (D.comp (dayMulIso dc (M.tensorObj X Y) Z).hom
              (A.map (M.tensorMap (B.map (dayMulIso dc X Y).hom) (C.id Z')))))
          (D.comp e3.hom (D.comp e2.hom e1.hom)) =
        A.map (M.assoc X Y Z).hom := by
      have h1 : D.comp (A.map (M.tensorMap (B.map (dayMulIso dc X Y).hom) (C.id Z')))
          (D.comp e3.hom (D.comp e2.hom e1.hom)) =
          A.map (M.tensorMap (adj.unit (M.tensorObj X Y)) (adj.unit Z)) := by
        change D.comp (A.map (M.tensorMap (B.map (dayMulIso dc X Y).hom) (C.id Z')))
          (D.comp (A.map (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')))
            (D.comp (A.map (M.tensorMap (C.id (M.tensorObj X' Y')) (adj.unit Z)))
              (A.map (M.tensorMap (M.tensorMap (adj.unit X) (adj.unit Y)) (C.id Z))))) = _
        rw [← A.map_comp, ← A.map_comp, ← A.map_comp,
            ← M.tensor_comp, ← M.tensor_comp, ← M.tensor_comp,
            C.id_comp, C.comp_id, C.id_comp,
            ← adj.unit_nat (M.tensorMap (adj.unit X) (adj.unit Y)),
            ← C.comp_assoc, ← B.map_comp, dayMulIso_hom_unit dc X Y, B.map_id, C.id_comp, C.id_comp]
      rw [D.comp_assoc, D.comp_assoc, h1,
          dayMulIso_hom_unit dc (M.tensorObj X Y) Z, D.comp_id]
    -- RHS reduces to A(M.assoc X Y Z)
    have hR :
        D.comp
          (D.comp (dayMulIso dc X (M.tensorObj Y Z)).hom
            (D.comp (A.map (M.tensorMap (C.id X') (B.map (dayMulIso dc Y Z).hom)))
              (dayAssoc dc (A.obj X) (A.obj Y) (A.obj Z)).hom))
          (D.comp e3.hom (D.comp e2.hom e1.hom)) =
        A.map (M.assoc X Y Z).hom := by
      dsimp only [e1, e2, e3, dayLeftIso, dayRightIso, dayTensorLeftIso]
      rw [D.comp_assoc, D.comp_assoc,
          ← D.comp_assoc (dayAssoc dc (A.obj X) (A.obj Y) (A.obj Z)).hom,
          dayAssoc_hom_char, D.comp_assoc,
          ← A.map_comp (M.tensorMap (C.id (M.tensorObj X' Y')) (adj.unit Z)),
          ← A.map_comp (M.assoc X' Y' Z').hom,
          ← M.tensor_comp, C.id_comp, C.comp_id,
          M.assoc_nat (adj.unit X) (adj.unit Y) (adj.unit Z), A.map_comp,
          ← D.comp_assoc (A.map (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))),
          ← D.comp_assoc (A.map (M.tensorMap (C.id X') (B.map (dayMulIso dc Y Z).hom))),
          ← D.comp_assoc (A.map (M.tensorMap (C.id X') (B.map (dayMulIso dc Y Z).hom)))]
      have h2 : D.comp (A.map (M.tensorMap (C.id X') (B.map (dayMulIso dc Y Z).hom)))
          (D.comp (A.map (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))))
            (A.map (M.tensorMap (adj.unit X) (M.tensorMap (adj.unit Y) (adj.unit Z))))) =
          A.map (M.tensorMap (adj.unit X) (adj.unit (M.tensorObj Y Z))) := by
        rw [← A.map_comp, ← A.map_comp, ← M.tensor_comp, ← M.tensor_comp,
            C.id_comp, C.id_comp, ← adj.unit_nat (M.tensorMap (adj.unit Y) (adj.unit Z)),
            ← C.comp_assoc, ← B.map_comp, dayMulIso_hom_unit dc Y Z, B.map_id, C.id_comp]
      rw [D.comp_assoc (A.map (M.tensorMap (C.id X') (B.map (dayMulIso dc Y Z).hom))),
          h2, ← D.comp_assoc (dayMulIso dc X (M.tensorObj Y Z)).hom,
          dayMulIso_hom_unit dc X (M.tensorObj Y Z), D.id_comp]
    rw [hL, hR]
  leftUnitor_coh := fun X => by
    apply iso_cancel_right (isoSymm (dayMulIso dc M.unitObj X))
    show D.comp
        (D.comp (A.map (M.leftUnitor X).hom)
          (D.comp (dayMulIso dc M.unitObj X).hom
            (A.map (M.tensorMap (B.map (D.id (A.obj M.unitObj))) (B.map (D.id (A.obj X)))))))
        (A.map (M.tensorMap (adj.unit M.unitObj) (adj.unit X))) =
      D.comp (dayLeftUnitor refl dc (A.obj X)).hom
        (A.map (M.tensorMap (adj.unit M.unitObj) (adj.unit X)))
    rw [B.map_id, B.map_id, M.tensor_id, A.map_id, D.comp_id,
        D.comp_assoc, dayMulIso_hom_unit dc M.unitObj X, D.comp_id]
    have hsplit : A.map (M.tensorMap (adj.unit M.unitObj) (adj.unit X)) =
        D.comp (A.map (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj (A.obj X)))))
          (A.map (M.tensorMap (C.id M.unitObj) (adj.unit X))) := by
      rw [← A.map_comp, ← M.tensor_comp, C.comp_id, C.id_comp]
    rw [hsplit, ← D.comp_assoc (dayLeftUnitor refl dc (A.obj X)).hom,
        dayLeftUnitor_hom_char, D.comp_assoc, ← A.map_comp,
        M.leftUnitor_nat (adj.unit X), A.map_comp, ← D.comp_assoc,
        adj.left_triangle X, D.id_comp]
  rightUnitor_coh := fun X => by
    apply iso_cancel_right (isoSymm (dayMulIso dc X M.unitObj))
    show D.comp
        (D.comp (A.map (M.rightUnitor X).hom)
          (D.comp (dayMulIso dc X M.unitObj).hom
            (A.map (M.tensorMap (B.map (D.id (A.obj X))) (B.map (D.id (A.obj M.unitObj)))))))
        (A.map (M.tensorMap (adj.unit X) (adj.unit M.unitObj))) =
      D.comp (dayRightUnitor refl dc (A.obj X)).hom
        (A.map (M.tensorMap (adj.unit X) (adj.unit M.unitObj)))
    rw [B.map_id, B.map_id, M.tensor_id, A.map_id, D.comp_id,
        D.comp_assoc, dayMulIso_hom_unit dc X M.unitObj, D.comp_id]
    have hsplit : A.map (M.tensorMap (adj.unit X) (adj.unit M.unitObj)) =
        D.comp (A.map (M.tensorMap (C.id (B.obj (A.obj X))) (adj.unit M.unitObj)))
          (A.map (M.tensorMap (adj.unit X) (C.id M.unitObj))) := by
      rw [← A.map_comp, ← M.tensor_comp, C.id_comp, C.comp_id]
    rw [hsplit, ← D.comp_assoc (dayRightUnitor refl dc (A.obj X)).hom,
        dayRightUnitor_hom_char, D.comp_assoc, ← A.map_comp,
        M.rightUnitor_nat (adj.unit X), A.map_comp, ← D.comp_assoc,
        adj.left_triangle X, D.id_comp]
  braiding_coh := fun X Y => by
    apply iso_cancel_right (isoSymm (dayMulIso dc X Y))
    show D.comp (D.comp (A.map (M.braiding X Y).hom) (dayMulIso dc X Y).hom)
        (A.map (M.tensorMap (adj.unit X) (adj.unit Y))) =
      D.comp (D.comp (dayMulIso dc Y X).hom (A.map (M.braiding (B.obj (A.obj X)) (B.obj (A.obj Y))).hom))
        (A.map (M.tensorMap (adj.unit X) (adj.unit Y)))
    rw [D.comp_assoc (A.map (M.braiding X Y).hom), dayMulIso_hom_unit dc X Y, D.comp_id,
        D.comp_assoc, ← A.map_comp, M.braiding_nat (adj.unit X) (adj.unit Y), A.map_comp,
        ← D.comp_assoc, dayMulIso_hom_unit dc Y X, D.id_comp]

/-! ## Section 3: Part 2 — Tensor-closure transport (reflective subcategory closed under ⊗) -/

private def tcTensorIso {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (tc : TensorClosed M adj) (X Y : D.Obj) :
    Iso C (M.tensorObj (B.obj X) (B.obj Y)) (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y)))) where
  hom := adj.unit (M.tensorObj (B.obj X) (B.obj Y))
  inv := tc.tensorInv X Y
  inv_hom := tc.tensor_inv_comp X Y
  hom_inv := tc.tensor_comp_inv X Y

private def tcUnitIso {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (tc : TensorClosed M adj) :
    Iso C M.unitObj (B.obj (A.obj M.unitObj)) where
  hom := adj.unit M.unitObj
  inv := tc.unitInv
  inv_hom := tc.unit_inv_comp
  hom_inv := tc.unit_comp_inv

private def tcAssoc {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (tc : TensorClosed M adj) (X Y Z : D.Obj) :
    Iso D
      (A.obj (M.tensorObj (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y)))) (B.obj Z)))
      (A.obj (M.tensorObj (B.obj X) (B.obj (A.obj (M.tensorObj (B.obj Y) (B.obj Z)))))) :=
  isoMap A
    (isoComp (isoTensor M (isoRefl (B.obj X)) (tcTensorIso tc Y Z))
      (isoComp (M.assoc (B.obj X) (B.obj Y) (B.obj Z))
        (isoTensor M (isoSymm (tcTensorIso tc X Y)) (isoRefl (B.obj Z)))))

private def tcLeftUnitor {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (tc : TensorClosed M adj) (X : D.Obj) :
    Iso D (A.obj (M.tensorObj (B.obj (A.obj M.unitObj)) (B.obj X))) X :=
  isoComp ⟨adj.counit X, refl.counitInv X, refl.inv_counit X, refl.counit_inv X⟩
    (isoMap A (isoComp (M.leftUnitor (B.obj X))
      (isoTensor M (isoSymm (tcUnitIso tc)) (isoRefl (B.obj X)))))

private def tcRightUnitor {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (tc : TensorClosed M adj) (X : D.Obj) :
    Iso D (A.obj (M.tensorObj (B.obj X) (B.obj (A.obj M.unitObj)))) X :=
  isoComp ⟨adj.counit X, refl.counitInv X, refl.inv_counit X, refl.counit_inv X⟩
    (isoMap A (isoComp (M.rightUnitor (B.obj X))
      (isoTensor M (isoRefl (B.obj X)) (isoSymm (tcUnitIso tc)))))

private theorem tc_tensorInv_nat {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (tc : TensorClosed M adj) {X₁ X₂ Y₁ Y₂ : D.Obj}
    (f : D.Hom X₁ X₂) (g : D.Hom Y₁ Y₂) :
    C.comp (tc.tensorInv X₂ Y₂) (B.map (A.map (M.tensorMap (B.map f) (B.map g)))) =
      C.comp (M.tensorMap (B.map f) (B.map g)) (tc.tensorInv X₁ Y₁) := by
  apply iso_cancel_right (tcTensorIso tc X₁ Y₁)
  change C.comp (C.comp (tc.tensorInv X₂ Y₂) (B.map (A.map (M.tensorMap (B.map f) (B.map g)))))
      (adj.unit (M.tensorObj (B.obj X₁) (B.obj Y₁))) =
    C.comp (C.comp (M.tensorMap (B.map f) (B.map g)) (tc.tensorInv X₁ Y₁))
      (adj.unit (M.tensorObj (B.obj X₁) (B.obj Y₁)))
  rw [C.comp_assoc, adj.unit_nat, ← C.comp_assoc, tc.tensor_inv_comp, C.id_comp,
      C.comp_assoc, tc.tensor_inv_comp, C.comp_id]

private theorem tc_B_assoc {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (tc : TensorClosed M adj) (X Y Z : D.Obj) :
    C.comp (B.map (tcAssoc tc X Y Z).hom)
      (adj.unit (M.tensorObj (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y)))) (B.obj Z))) =
    C.comp (adj.unit (M.tensorObj (B.obj X) (B.obj (A.obj (M.tensorObj (B.obj Y) (B.obj Z))))))
      (C.comp (M.tensorMap (C.id (B.obj X)) (adj.unit (M.tensorObj (B.obj Y) (B.obj Z))))
        (C.comp (M.assoc (B.obj X) (B.obj Y) (B.obj Z)).hom
          (M.tensorMap (tc.tensorInv X Y) (C.id (B.obj Z))))) :=
  adj.unit_nat _

private theorem tc_B_leftUnitor {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (tc : TensorClosed M adj) (X : D.Obj) :
    C.comp (B.map (tcLeftUnitor refl tc X).hom)
      (adj.unit (M.tensorObj (B.obj (A.obj M.unitObj)) (B.obj X))) =
    C.comp (M.leftUnitor (B.obj X)).hom (M.tensorMap tc.unitInv (C.id (B.obj X))) := by
  change C.comp (B.map (D.comp (adj.counit X) _)) _ = _
  dsimp only [isoMap, isoComp, isoTensor, isoRefl, isoSymm, tcUnitIso]
  rw [B.map_comp, C.comp_assoc, adj.unit_nat, ← C.comp_assoc, adj.right_triangle X, C.id_comp]

private theorem tc_B_rightUnitor {C D : Cat.{u}} {M : SymMonoidalStruct C}
    {A : CatFunctor C D} {B : CatFunctor D C} {adj : Adjunction A B}
    (refl : IsReflective adj) (tc : TensorClosed M adj) (X : D.Obj) :
    C.comp (B.map (tcRightUnitor refl tc X).hom)
      (adj.unit (M.tensorObj (B.obj X) (B.obj (A.obj M.unitObj)))) =
    C.comp (M.rightUnitor (B.obj X)).hom (M.tensorMap (C.id (B.obj X)) tc.unitInv) := by
  change C.comp (B.map (D.comp (adj.counit X) _)) _ = _
  dsimp only [isoMap, isoComp, isoTensor, isoRefl, isoSymm, tcUnitIso]
  rw [B.map_comp, C.comp_assoc, adj.unit_nat, ← C.comp_assoc, adj.right_triangle X, C.id_comp]

private def tcSymMon {C D : Cat.{u}} (M : SymMonoidalStruct C)
    (A : CatFunctor C D) (B : CatFunctor D C)
    (adj : Adjunction A B) (refl : IsReflective adj) (tc : TensorClosed M adj) :
    SymMonoidalStruct D where
  tensorObj := fun X Y => A.obj (M.tensorObj (B.obj X) (B.obj Y))
  tensorMap := fun f g => A.map (M.tensorMap (B.map f) (B.map g))
  tensor_id := fun X Y => by rw [B.map_id, B.map_id, M.tensor_id, A.map_id]
  tensor_comp := fun f₂ f₁ g₂ g₁ => by
    rw [B.map_comp, B.map_comp, M.tensor_comp, A.map_comp]
  unitObj := A.obj M.unitObj
  assoc := tcAssoc tc
  assoc_nat := fun {X₁ X₂ Y₁ Y₂ Z₁ Z₂} f g h => by
    change D.comp (A.map _) (A.map _) = D.comp (A.map _) (A.map _)
    rw [← A.map_comp, ← A.map_comp]
    apply congrArg A.map
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcTensorIso]
    have hsplitL :
        M.tensorMap (C.comp (M.tensorMap (B.map f) (B.map g)) (tc.tensorInv X₁ Y₁)) (B.map h) =
        C.comp (M.tensorMap (M.tensorMap (B.map f) (B.map g)) (B.map h))
          (M.tensorMap (tc.tensorInv X₁ Y₁) (C.id (B.obj Z₁))) := by
      rw [← M.tensor_comp, C.comp_id]
    have hsplitR :
        M.tensorMap (B.map f)
          (C.comp (B.map (A.map (M.tensorMap (B.map g) (B.map h))))
            (adj.unit (M.tensorObj (B.obj Y₁) (B.obj Z₁)))) =
        C.comp (M.tensorMap (B.map f) (B.map (A.map (M.tensorMap (B.map g) (B.map h)))))
          (M.tensorMap (C.id (B.obj X₁)) (adj.unit (M.tensorObj (B.obj Y₁) (B.obj Z₁)))) := by
      rw [← M.tensor_comp, C.comp_id]
    rw [C.comp_assoc, C.comp_assoc, ← M.tensor_comp, C.id_comp,
        tc_tensorInv_nat tc f g, hsplitL,
        ← C.comp_assoc (M.assoc (B.obj X₂) (B.obj Y₂) (B.obj Z₂)).hom,
        M.assoc_nat (B.map f) (B.map g) (B.map h),
        C.comp_assoc (M.tensorMap (B.map f) _),
        ← C.comp_assoc (M.tensorMap (C.id (B.obj X₂)) _),
        ← M.tensor_comp, C.id_comp, ← adj.unit_nat, hsplitR,
        C.comp_assoc]
  leftUnitor := tcLeftUnitor refl tc
  leftUnitor_nat := fun {X₁ X₂} f => by
    change D.comp (D.comp (adj.counit X₂) (A.map _))
        (A.map (M.tensorMap (B.map (D.id (A.obj M.unitObj))) (B.map f))) =
      D.comp f (D.comp (adj.counit X₁) (A.map _))
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcUnitIso]
    rw [B.map_id, D.comp_assoc, ← A.map_comp, C.comp_assoc,
        ← M.tensor_comp, C.comp_id, C.id_comp,
        ← C.id_comp tc.unitInv, ← C.comp_id (B.map f), M.tensor_comp,
        ← C.comp_assoc (M.leftUnitor (B.obj X₂)).hom, M.leftUnitor_nat (B.map f),
        C.comp_assoc, A.map_comp, ← D.comp_assoc, adj.counit_nat f, D.comp_assoc, C.id_comp]
  rightUnitor := tcRightUnitor refl tc
  rightUnitor_nat := fun {X₁ X₂} f => by
    change D.comp (D.comp (adj.counit X₂) (A.map _))
        (A.map (M.tensorMap (B.map f) (B.map (D.id (A.obj M.unitObj))))) =
      D.comp f (D.comp (adj.counit X₁) (A.map _))
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcUnitIso]
    rw [B.map_id, D.comp_assoc, ← A.map_comp, C.comp_assoc,
        ← M.tensor_comp, C.id_comp, C.comp_id,
        ← C.comp_id (B.map f), ← C.id_comp tc.unitInv, M.tensor_comp,
        ← C.comp_assoc (M.rightUnitor (B.obj X₂)).hom, M.rightUnitor_nat (B.map f),
        C.comp_assoc, A.map_comp, ← D.comp_assoc, adj.counit_nat f, D.comp_assoc, C.id_comp]
  pentagon := fun W X Y Z => by
    let W' := B.obj W; let X' := B.obj X; let Y' := B.obj Y; let Z' := B.obj Z
    show D.comp (A.map (M.tensorMap (B.map (D.id W)) (B.map (tcAssoc tc X Y Z).hom)))
        (D.comp (tcAssoc tc W (A.obj (M.tensorObj X' Y')) Z).hom
          (A.map (M.tensorMap (B.map (tcAssoc tc W X Y).hom) (B.map (D.id Z))))) =
      D.comp (tcAssoc tc W X (A.obj (M.tensorObj Y' Z'))).hom
        (tcAssoc tc (A.obj (M.tensorObj W' X')) Y Z).hom
    rw [B.map_id, B.map_id]
    change D.comp (A.map _) (D.comp (A.map _) (A.map _)) = D.comp (A.map _) (A.map _)
    rw [← A.map_comp, ← A.map_comp, ← A.map_comp]
    apply congrArg A.map
    apply iso_cancel_right (isoTensor M (isoComp (tcTensorIso tc (A.obj (M.tensorObj W' X')) Y)
      (isoTensor M (tcTensorIso tc W X) (isoRefl Y'))) (isoRefl Z'))
    -- Push the isomorphism through LHS
    have hL :
        C.comp
          (C.comp (M.tensorMap (C.id W') (B.map (tcAssoc tc X Y Z).hom))
            (C.comp
              (C.comp (M.tensorMap (C.id W') (adj.unit (M.tensorObj (B.obj (A.obj (M.tensorObj X' Y'))) Z')))
                (C.comp (M.assoc W' (B.obj (A.obj (M.tensorObj X' Y'))) Z').hom
                  (M.tensorMap (tc.tensorInv W (A.obj (M.tensorObj X' Y'))) (C.id Z'))))
              (M.tensorMap (B.map (tcAssoc tc W X Y).hom) (C.id Z'))))
          (M.tensorMap
            (C.comp (adj.unit (M.tensorObj (B.obj (A.obj (M.tensorObj W' X'))) Y'))
              (M.tensorMap (adj.unit (M.tensorObj W' X')) (C.id Y')))
            (C.id Z')) =
        C.comp (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z'))))))
          (C.comp (M.tensorMap (C.id W') (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))))
            (C.comp (M.tensorMap (C.id W') (M.assoc X' Y' Z').hom)
              (C.comp (M.assoc W' (M.tensorObj X' Y') Z').hom
                (M.tensorMap (M.assoc W' X' Y').hom (C.id Z'))))) := by
      have hsplit1 :
          M.tensorMap (C.comp (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' Y')))
            (M.assoc W' X' Y').hom) (C.id Z') =
          C.comp (M.tensorMap (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' Y'))) (C.id Z'))
            (M.tensorMap (M.assoc W' X' Y').hom (C.id Z')) := by
        rw [← M.tensor_comp, C.id_comp]
      have hsplit2 :
          M.tensorMap (C.id W')
            (C.comp (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z')))))
              (C.comp (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))
                (M.assoc X' Y' Z').hom)) =
          C.comp (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z'))))))
            (C.comp (M.tensorMap (C.id W') (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))))
              (M.tensorMap (C.id W') (M.assoc X' Y' Z').hom)) := by
        rw [← M.tensor_comp, C.id_comp, ← M.tensor_comp, C.id_comp]
      have hcancelWX :
          C.comp (M.tensorMap (tc.tensorInv W X) (C.id Y'))
            (M.tensorMap (adj.unit (M.tensorObj W' X')) (C.id Y')) =
          C.id (M.tensorObj (M.tensorObj W' X') Y') := by
        rw [← M.tensor_comp, tc.tensor_inv_comp W X, C.id_comp, M.tensor_id]
      have hcancelXY :
          C.comp (M.tensorMap (tc.tensorInv X Y) (C.id Z'))
            (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')) =
          C.id (M.tensorObj (M.tensorObj X' Y') Z') := by
        rw [← M.tensor_comp, tc.tensor_inv_comp X Y, C.id_comp, M.tensor_id]
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          ← M.tensor_comp, C.id_comp, ← C.comp_assoc (B.map (tcAssoc tc W X Y).hom),
          tc_B_assoc tc W X Y, C.comp_assoc (adj.unit _), C.comp_assoc (M.tensorMap (C.id W') _),
          C.comp_assoc (M.assoc W' X' Y').hom, hcancelWX, C.comp_id,
          ← M.tensor_comp, C.id_comp, ← C.comp_assoc (tc.tensorInv W _),
          tc.tensor_inv_comp, C.id_comp,
          hsplit1, ← C.comp_assoc (M.assoc W' _ Z').hom,
          M.assoc_nat (C.id W') (adj.unit (M.tensorObj X' Y')) (C.id Z'),
          C.comp_assoc (M.tensorMap (C.id W') _),
          ← C.comp_assoc (M.tensorMap (C.id W') (adj.unit _)),
          ← M.tensor_comp, C.id_comp,
          ← C.comp_assoc (M.tensorMap (C.id W') (B.map (tcAssoc tc X Y Z).hom)),
          ← M.tensor_comp, C.id_comp,
          ← C.comp_assoc (B.map (tcAssoc tc X Y Z).hom), tc_B_assoc tc X Y Z,
          C.comp_assoc (adj.unit _), C.comp_assoc (M.tensorMap (C.id X') _),
          C.comp_assoc (M.assoc X' Y' Z').hom, hcancelXY, C.comp_id,
          hsplit2, C.comp_assoc, C.comp_assoc]
    -- Push the isomorphism through RHS
    have hR :
        C.comp
          (C.comp
            (C.comp (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z'))))))
              (C.comp (M.assoc W' X' (B.obj (A.obj (M.tensorObj Y' Z')))).hom
                (M.tensorMap (tc.tensorInv W X) (C.id (B.obj (A.obj (M.tensorObj Y' Z')))))))
            (C.comp (M.tensorMap (C.id (B.obj (A.obj (M.tensorObj W' X')))) (adj.unit (M.tensorObj Y' Z')))
              (C.comp (M.assoc (B.obj (A.obj (M.tensorObj W' X'))) Y' Z').hom
                (M.tensorMap (tc.tensorInv (A.obj (M.tensorObj W' X')) Y) (C.id Z')))))
          (M.tensorMap
            (C.comp (adj.unit (M.tensorObj (B.obj (A.obj (M.tensorObj W' X'))) Y'))
              (M.tensorMap (adj.unit (M.tensorObj W' X')) (C.id Y')))
            (C.id Z')) =
        C.comp (M.tensorMap (C.id W') (adj.unit (M.tensorObj X' (B.obj (A.obj (M.tensorObj Y' Z'))))))
          (C.comp (M.tensorMap (C.id W') (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))))
            (C.comp (M.assoc W' X' (M.tensorObj Y' Z')).hom
              (M.assoc (M.tensorObj W' X') Y' Z').hom)) := by
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          ← M.tensor_comp, C.id_comp, ← C.comp_assoc (tc.tensorInv (A.obj (M.tensorObj W' X')) Y),
          tc.tensor_inv_comp, C.id_comp,
          M.assoc_nat (adj.unit (M.tensorObj W' X')) (C.id Y') (C.id Z'),
          M.tensor_id Y' Z',
          ← C.comp_assoc (M.tensorMap (C.id _) (adj.unit (M.tensorObj Y' Z'))),
          ← M.tensor_comp, C.id_comp, C.comp_id,
          ← C.comp_assoc (M.tensorMap (tc.tensorInv W X) _),
          ← M.tensor_comp, tc.tensor_inv_comp W X, C.id_comp,
          ← C.comp_assoc (M.assoc W' X' _).hom,
          ← M.tensor_id W' X',
          M.assoc_nat (C.id W') (C.id X') (adj.unit (M.tensorObj Y' Z')),
          C.comp_assoc]
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcTensorIso]
    rw [hL, hR, M.pentagon W' X' Y' Z']
  triangle := fun X Y => by
    let X' := B.obj X; let Y' := B.obj Y
    show D.comp (A.map (M.tensorMap (B.map (D.id X)) (B.map (tcLeftUnitor refl tc Y).hom)))
        (tcAssoc tc X (A.obj M.unitObj) Y).hom =
      A.map (M.tensorMap (B.map (tcRightUnitor refl tc X).hom) (B.map (D.id Y)))
    rw [B.map_id, B.map_id]
    change D.comp (A.map _) (A.map _) = A.map _
    rw [← A.map_comp]
    apply congrArg A.map
    apply iso_cancel_right (isoTensor M (isoComp (tcTensorIso tc X (A.obj M.unitObj))
      (isoTensor M (isoRefl X') (tcUnitIso tc))) (isoRefl Y'))
    -- LHS
    have hL :
        C.comp
          (C.comp (M.tensorMap (C.id X') (B.map (tcLeftUnitor refl tc Y).hom))
            (C.comp (M.tensorMap (C.id X') (adj.unit (M.tensorObj (B.obj (A.obj M.unitObj)) Y')))
              (C.comp (M.assoc X' (B.obj (A.obj M.unitObj)) Y').hom
                (M.tensorMap (tc.tensorInv X (A.obj M.unitObj)) (C.id Y')))))
          (M.tensorMap
            (C.comp (adj.unit (M.tensorObj X' (B.obj (A.obj M.unitObj))))
              (M.tensorMap (C.id X') (adj.unit M.unitObj)))
            (C.id Y')) =
        C.comp (M.tensorMap (C.id X') (M.leftUnitor Y').hom) (M.assoc X' M.unitObj Y').hom := by
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, ← M.tensor_comp, C.id_comp,
          ← C.comp_assoc (tc.tensorInv X (A.obj M.unitObj)), tc.tensor_inv_comp, C.id_comp,
          M.assoc_nat (C.id X') (adj.unit M.unitObj) (C.id Y'),
          ← C.comp_assoc (M.tensorMap (C.id X') (adj.unit _)),
          ← M.tensor_comp, C.id_comp,
          ← C.comp_assoc (M.tensorMap (C.id X') (B.map (tcLeftUnitor refl tc Y).hom)),
          ← M.tensor_comp, C.id_comp,
          ← C.comp_assoc (B.map (tcLeftUnitor refl tc Y).hom), tc_B_leftUnitor refl tc Y,
          C.comp_assoc (M.leftUnitor Y').hom, ← M.tensor_comp, tc.unit_inv_comp, C.id_comp,
          M.tensor_id, C.comp_id]
    -- RHS
    have hR :
        C.comp (M.tensorMap (B.map (tcRightUnitor refl tc X).hom) (C.id Y'))
          (M.tensorMap
            (C.comp (adj.unit (M.tensorObj X' (B.obj (A.obj M.unitObj))))
              (M.tensorMap (C.id X') (adj.unit M.unitObj)))
            (C.id Y')) =
        M.tensorMap (M.rightUnitor X').hom (C.id Y') := by
      rw [← M.tensor_comp, C.id_comp, ← C.comp_assoc (B.map (tcRightUnitor refl tc X).hom),
          tc_B_rightUnitor refl tc X, C.comp_assoc, ← M.tensor_comp, C.id_comp,
          tc.unit_inv_comp, M.tensor_id, C.comp_id]
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcTensorIso, tcUnitIso]
    rw [hL, hR, M.triangle X' Y']
  braiding := fun X Y => isoMap A (M.braiding (B.obj X) (B.obj Y))
  braiding_nat := fun f g => by
    dsimp only [isoMap]
    rw [← A.map_comp, ← A.map_comp, M.braiding_nat]
  hexagon1 := fun X Y Z => by
    let X' := B.obj X; let Y' := B.obj Y; let Z' := B.obj Z
    show D.comp (tcAssoc tc Y Z X).hom
        (D.comp (A.map (M.braiding X' (B.obj (A.obj (M.tensorObj Y' Z')))).hom)
          (tcAssoc tc X Y Z).hom) =
      D.comp (A.map (M.tensorMap (B.map (D.id Y)) (B.map (A.map (M.braiding X' Z').hom))))
        (D.comp (tcAssoc tc Y X Z).hom
          (A.map (M.tensorMap (B.map (A.map (M.braiding X' Y').hom)) (B.map (D.id Z)))))
    rw [B.map_id, B.map_id]
    change D.comp (A.map _) (D.comp (A.map _) (A.map _)) =
      D.comp (A.map _) (D.comp (A.map _) (A.map _))
    rw [← A.map_comp, ← A.map_comp, ← A.map_comp, ← A.map_comp]
    apply congrArg A.map
    apply iso_cancel_right (isoTensor M (tcTensorIso tc X Y) (isoRefl Z'))
    -- LHS
    have hL :
        C.comp
          (C.comp
            (C.comp (M.tensorMap (C.id Y') (adj.unit (M.tensorObj Z' X')))
              (C.comp (M.assoc Y' Z' X').hom (M.tensorMap (tc.tensorInv Y Z) (C.id X'))))
            (C.comp (M.braiding X' (B.obj (A.obj (M.tensorObj Y' Z')))).hom
              (C.comp (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z')))
                (C.comp (M.assoc X' Y' Z').hom (M.tensorMap (tc.tensorInv X Y) (C.id Z'))))))
          (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')) =
        C.comp (M.tensorMap (C.id Y') (adj.unit (M.tensorObj Z' X')))
          (C.comp (M.assoc Y' Z' X').hom
            (C.comp (M.braiding X' (M.tensorObj Y' Z')).hom (M.assoc X' Y' Z').hom)) := by
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          ← M.tensor_comp, C.id_comp, tc.tensor_inv_comp X Y, M.tensor_id, C.comp_id,
          ← C.comp_assoc (M.braiding X' _).hom,
          M.braiding_nat (C.id X') (adj.unit (M.tensorObj Y' Z')),
          C.comp_assoc (M.tensorMap (adj.unit _) (C.id X')),
          ← C.comp_assoc (M.tensorMap (tc.tensorInv Y Z) (C.id X')),
          ← M.tensor_comp, C.id_comp, tc.tensor_inv_comp Y Z, M.tensor_id, C.id_comp]
    -- RHS
    have hR :
        C.comp
          (C.comp (M.tensorMap (C.id Y') (B.map (A.map (M.braiding X' Z').hom)))
            (C.comp
              (C.comp (M.tensorMap (C.id Y') (adj.unit (M.tensorObj X' Z')))
                (C.comp (M.assoc Y' X' Z').hom (M.tensorMap (tc.tensorInv Y X) (C.id Z'))))
              (M.tensorMap (B.map (A.map (M.braiding X' Y').hom)) (C.id Z'))))
          (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')) =
        C.comp (M.tensorMap (C.id Y') (adj.unit (M.tensorObj Z' X')))
          (C.comp (M.tensorMap (C.id Y') (M.braiding X' Z').hom)
            (C.comp (M.assoc Y' X' Z').hom (M.tensorMap (M.braiding X' Y').hom (C.id Z')))) := by
      have hsplit :
          M.tensorMap (C.id Y') (C.comp (adj.unit (M.tensorObj Z' X')) (M.braiding X' Z').hom) =
          C.comp (M.tensorMap (C.id Y') (adj.unit (M.tensorObj Z' X')))
            (M.tensorMap (C.id Y') (M.braiding X' Z').hom) := by
        rw [← M.tensor_comp, C.id_comp]
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          ← M.tensor_comp, C.id_comp, adj.unit_nat (M.braiding X' Y').hom,
          ← M.tensor_comp, C.id_comp, ← C.comp_assoc (tc.tensorInv Y X),
          tc.tensor_inv_comp Y X, C.id_comp,
          ← C.comp_assoc (M.tensorMap (C.id Y') (B.map (A.map (M.braiding X' Z').hom))),
          ← M.tensor_comp, C.id_comp, adj.unit_nat (M.braiding X' Z').hom,
          hsplit, C.comp_assoc]
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcTensorIso]
    rw [hL, hR, M.hexagon1 X' Y' Z']
  hexagon2 := fun X Y Z => by
    let X' := B.obj X; let Y' := B.obj Y; let Z' := B.obj Z
    show D.comp (tcAssoc tc Z X Y).inv
        (D.comp (A.map (M.braiding (B.obj (A.obj (M.tensorObj X' Y'))) Z').hom)
          (tcAssoc tc X Y Z).inv) =
      D.comp (A.map (M.tensorMap (B.map (A.map (M.braiding X' Z').hom)) (B.map (D.id Y))))
        (D.comp (tcAssoc tc X Z Y).inv
          (A.map (M.tensorMap (B.map (D.id X)) (B.map (A.map (M.braiding Y' Z').hom)))))
    rw [B.map_id, B.map_id]
    change D.comp (A.map _) (D.comp (A.map _) (A.map _)) =
      D.comp (A.map _) (D.comp (A.map _) (A.map _))
    rw [← A.map_comp, ← A.map_comp, ← A.map_comp, ← A.map_comp]
    apply congrArg A.map
    apply iso_cancel_right (isoTensor M (isoRefl X') (tcTensorIso tc Y Z))
    -- LHS
    have hL :
        C.comp
          (C.comp
            (C.comp (M.tensorMap (adj.unit (M.tensorObj Z' X')) (C.id Y'))
              (C.comp (M.assoc Z' X' Y').inv (M.tensorMap (C.id Z') (tc.tensorInv X Y))))
            (C.comp (M.braiding (B.obj (A.obj (M.tensorObj X' Y'))) Z').hom
              (C.comp (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z'))
                (C.comp (M.assoc X' Y' Z').inv (M.tensorMap (C.id X') (tc.tensorInv Y Z))))))
          (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))) =
        C.comp (M.tensorMap (adj.unit (M.tensorObj Z' X')) (C.id Y'))
          (C.comp (M.assoc Z' X' Y').inv
            (C.comp (M.braiding (M.tensorObj X' Y') Z').hom (M.assoc X' Y' Z').inv)) := by
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          ← M.tensor_comp, C.id_comp, tc.tensor_inv_comp Y Z, M.tensor_id, C.comp_id,
          ← C.comp_assoc (M.braiding _ Z').hom,
          M.braiding_nat (adj.unit (M.tensorObj X' Y')) (C.id Z'),
          C.comp_assoc (M.tensorMap (C.id Z') (adj.unit _)),
          ← C.comp_assoc (M.tensorMap (C.id Z') (tc.tensorInv X Y)),
          ← M.tensor_comp, C.id_comp, tc.tensor_inv_comp X Y, M.tensor_id, C.id_comp]
    -- RHS
    have hR :
        C.comp
          (C.comp (M.tensorMap (B.map (A.map (M.braiding X' Z').hom)) (C.id Y'))
            (C.comp
              (C.comp (M.tensorMap (adj.unit (M.tensorObj X' Z')) (C.id Y'))
                (C.comp (M.assoc X' Z' Y').inv (M.tensorMap (C.id X') (tc.tensorInv Z Y))))
              (M.tensorMap (C.id X') (B.map (A.map (M.braiding Y' Z').hom)))))
          (M.tensorMap (C.id X') (adj.unit (M.tensorObj Y' Z'))) =
        C.comp (M.tensorMap (adj.unit (M.tensorObj Z' X')) (C.id Y'))
          (C.comp (M.tensorMap (M.braiding X' Z').hom (C.id Y'))
            (C.comp (M.assoc X' Z' Y').inv (M.tensorMap (C.id X') (M.braiding Y' Z').hom))) := by
      have hsplit :
          M.tensorMap (C.comp (adj.unit (M.tensorObj Z' X')) (M.braiding X' Z').hom) (C.id Y') =
          C.comp (M.tensorMap (adj.unit (M.tensorObj Z' X')) (C.id Y'))
            (M.tensorMap (M.braiding X' Z').hom (C.id Y')) := by
        rw [← M.tensor_comp, C.id_comp]
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          ← M.tensor_comp, C.id_comp, adj.unit_nat (M.braiding Y' Z').hom,
          ← M.tensor_comp, C.id_comp, ← C.comp_assoc (tc.tensorInv Z Y),
          tc.tensor_inv_comp Z Y, C.id_comp,
          ← C.comp_assoc (M.tensorMap (B.map (A.map (M.braiding X' Z').hom)) (C.id Y')),
          ← M.tensor_comp, C.id_comp, adj.unit_nat (M.braiding X' Z').hom,
          hsplit, C.comp_assoc]
    dsimp only [isoComp, isoTensor, isoRefl, isoSymm, tcTensorIso]
    rw [C.comp_assoc (M.tensorMap (adj.unit (M.tensorObj Z' X')) (C.id Y')),
        C.comp_assoc (M.tensorMap (adj.unit (M.tensorObj X' Y')) (C.id Z')),
        C.comp_assoc (M.tensorMap (adj.unit (M.tensorObj X' Z')) (C.id Y'))]
    rw [hL, hR, M.hexagon2 X' Y' Z']
  braiding_symm := fun X Y => by
    dsimp only [isoMap]
    rw [← A.map_comp, M.braiding_symm, A.map_id]

private def tcStrongFunctor {C D : Cat.{u}} (M : SymMonoidalStruct C)
    (A : CatFunctor C D) (B : CatFunctor D C)
    (adj : Adjunction A B) (refl : IsReflective adj) (tc : TensorClosed M adj) :
    StrongSymMonoidalFunctor (tcSymMon M A B adj refl tc) M B where
  mulIso := tcTensorIso tc
  mulIso_nat := fun f g => (adj.unit_nat (M.tensorMap (B.map f) (B.map g))).symm
  unitIso := tcUnitIso tc
  assoc_coh := fun X Y Z => by
    change C.comp (B.map (tcAssoc tc X Y Z).hom)
        (C.comp (adj.unit _) (M.tensorMap (adj.unit _) (C.id (B.obj Z)))) =
      C.comp (adj.unit _) (C.comp (M.tensorMap (C.id (B.obj X)) (adj.unit _))
        (M.assoc (B.obj X) (B.obj Y) (B.obj Z)).hom)
    rw [← C.comp_assoc, tc_B_assoc tc X Y Z, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        ← M.tensor_comp, C.id_comp, tc.tensor_inv_comp X Y, M.tensor_id, C.comp_id]
  leftUnitor_coh := fun X => by
    change C.comp (B.map (tcLeftUnitor refl tc X).hom)
        (C.comp (adj.unit _) (M.tensorMap (adj.unit M.unitObj) (C.id (B.obj X)))) =
      (M.leftUnitor (B.obj X)).hom
    rw [← C.comp_assoc, tc_B_leftUnitor refl tc X, C.comp_assoc,
        ← M.tensor_comp, tc.unit_inv_comp, C.id_comp, M.tensor_id, C.comp_id]
  rightUnitor_coh := fun X => by
    change C.comp (B.map (tcRightUnitor refl tc X).hom)
        (C.comp (adj.unit _) (M.tensorMap (C.id (B.obj X)) (adj.unit M.unitObj))) =
      (M.rightUnitor (B.obj X)).hom
    rw [← C.comp_assoc, tc_B_rightUnitor refl tc X, C.comp_assoc,
        ← M.tensor_comp, C.id_comp, tc.unit_inv_comp, M.tensor_id, C.comp_id]
  braiding_coh := fun X Y => by
    change C.comp (B.map (A.map (M.braiding (B.obj X) (B.obj Y)).hom))
        (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) =
      C.comp (adj.unit (M.tensorObj (B.obj Y) (B.obj X))) (M.braiding (B.obj X) (B.obj Y)).hom
    exact adj.unit_nat (M.braiding (B.obj X) (B.obj Y)).hom

/-! ## Section 4: Part 3 — Concrete counterexample on `Fin 3` -/

private theorem retract_obj_id (k : Fin 3) : retractA.obj (retractB.obj k) = k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem retract_map_id {k₁ k₂ : Fin 3} (h : fin3Cat.Hom k₁ k₂) :
    HEq (retractA.map (retractB.map h)) h := by
  cases h with
  | up heq =>
    subst heq
    have hobj := retract_obj_id k₁
    match k₁ with
    | ⟨0, _⟩ => exact HEq.rfl
    | ⟨1, _⟩ => exact HEq.rfl
    | ⟨2, _⟩ => exact HEq.rfl

private theorem retract_no_assoc :
    ¬ Nonempty (Iso fin3Cat
      (retractA.obj (natAddSymMon.tensorObj
        (retractB.obj (retractA.obj (natAddSymMon.tensorObj
          (retractB.obj ⟨1, by decide⟩) (retractB.obj ⟨2, by decide⟩))))
        (retractB.obj ⟨2, by decide⟩)))
      (retractA.obj (natAddSymMon.tensorObj
        (retractB.obj ⟨1, by decide⟩)
        (retractB.obj (retractA.obj (natAddSymMon.tensorObj
          (retractB.obj ⟨2, by decide⟩) (retractB.obj ⟨2, by decide⟩))))))) := by
  rintro ⟨e⟩
  have h : (⟨2, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := e.hom.down
  exact absurd (congrArg Fin.val h) (by decide)

end OMA.S_mo_428430.Proof

theorem OMA.solution : type_of% @OMA.S_mo_428430.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D M A B adj refl dc
    exact ⟨OMA.S_mo_428430.Proof.daySymMon M A B adj refl dc,
      fun _ _ => rfl, fun _ _ => HEq.rfl, rfl,
      ⟨OMA.S_mo_428430.Proof.dayStrongFunctor M A B adj refl dc⟩⟩
  · intro C D M A B adj refl tc
    exact ⟨OMA.S_mo_428430.Proof.tcSymMon M A B adj refl tc,
      fun _ _ => rfl, fun _ _ => HEq.rfl, rfl,
      ⟨OMA.S_mo_428430.Proof.tcStrongFunctor M A B adj refl tc⟩⟩
  · exact ⟨OMA.S_mo_428430.Proof.retract_obj_id,
      OMA.S_mo_428430.Proof.retract_map_id,
      OMA.S_mo_428430.Proof.retract_no_assoc⟩
