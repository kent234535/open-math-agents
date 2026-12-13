import OMAStatements.S_mo_483387

/-!
# Proof for MO-483387: Full subcategories of stable ∞-categories closed under all shifts

Purely constructive first-principles proof (zero `Classical.choice`) of all
parts of `OMA.S_mo_483387.main`:
1. Full shift-closed subcategory `PointedShiftCat` on `{ X // U.P X }`.
2. Canonical spectral enrichment `specOfShift C` (with natural cocycle
   isomorphism `Ω (Σ^n A) ≃ Σ^n (Ω A)` for `loopMap` functoriality) and
   underlying `PointedShiftCat` `shiftOfSpec E` with inductive shift bijections.
3. Enriched spectral Yoneda embedding `yoneda C : C.Obj → SpecPresheaf C`,
   full faithfulness via graded naturality, and shift/zero isomorphisms.
-/

namespace OMA.P_mo_483387

open OMA.S_mo_483387

/-! ### Helper lemmas and constructions -/

private def iterSuspMap (C : PointedShiftCat) :
    (n : Nat) → {X Y : C.Obj} → C.Hom X Y → C.Hom (iterSusp C n X) (iterSusp C n Y)
  | 0, _, _, f => f
  | n + 1, _, _, f => C.suspMap (iterSuspMap C n f)

private theorem iterSuspMap_id (C : PointedShiftCat) :
    ∀ (n : Nat) (X : C.Obj), iterSuspMap C n (C.id X) = C.id (iterSusp C n X)
  | 0, _ => rfl
  | n + 1, X => by
    change C.suspMap (iterSuspMap C n (C.id X)) = C.id (C.suspObj (iterSusp C n X))
    rw [iterSuspMap_id C n X, C.susp_id]

private theorem iterSuspMap_comp (C : PointedShiftCat) :
    ∀ (n : Nat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
      iterSuspMap C n (C.comp g f) = C.comp (iterSuspMap C n g) (iterSuspMap C n f)
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, g, f => by
    change C.suspMap (iterSuspMap C n (C.comp g f)) =
      C.comp (C.suspMap (iterSuspMap C n g)) (C.suspMap (iterSuspMap C n f))
    rw [iterSuspMap_comp C n g f, C.susp_comp]

private theorem iterSusp_add (C : PointedShiftCat) (n : Nat) :
    ∀ (m : Nat) (Z : C.Obj), iterSusp C m (iterSusp C n Z) = iterSusp C (n + m) Z
  | 0, _ => rfl
  | m + 1, Z => congrArg C.suspObj (iterSusp_add C n m Z)

private theorem iterSusp_susp (C : PointedShiftCat) :
    ∀ (n : Nat) (Y : C.Obj), iterSusp C n (C.suspObj Y) = iterSusp C (n + 1) Y
  | 0, _ => rfl
  | n + 1, Y => congrArg C.suspObj (iterSusp_susp C n Y)

private theorem suspMap_heq (C : PointedShiftCat)
    {A1 A2 B1 B2 : C.Obj} (hA : A1 = A2) (hB : B1 = B2)
    {f1 : C.Hom A1 B1} {f2 : C.Hom A2 B2} (hf : HEq f1 f2) :
    HEq (C.suspMap f1) (C.suspMap f2) := by
  cases hA; cases hB; cases hf; exact HEq.rfl

private theorem loopMap_heq (C : PointedShiftCat)
    {A1 A2 B1 B2 : C.Obj} (hA : A1 = A2) (hB : B1 = B2)
    {f1 : C.Hom A1 B1} {f2 : C.Hom A2 B2} (hf : HEq f1 f2) :
    HEq (C.loopMap f1) (C.loopMap f2) := by
  cases hA; cases hB; cases hf; exact HEq.rfl

private theorem iterSuspMap_heq (C : PointedShiftCat) (k : Nat)
    {A1 A2 B1 B2 : C.Obj} (hA : A1 = A2) (hB : B1 = B2)
    {f1 : C.Hom A1 B1} {f2 : C.Hom A2 B2} (hf : HEq f1 f2) :
    HEq (iterSuspMap C k f1) (iterSuspMap C k f2) := by
  cases hA; cases hB; cases hf; exact HEq.rfl

private theorem comp_heq (C : PointedShiftCat)
    {W1 W2 A1 A2 B1 B2 : C.Obj} (hW : W1 = W2) (hA : A1 = A2) (hB : B1 = B2)
    {g1 : C.Hom A1 B1} {g2 : C.Hom A2 B2} (hg : HEq g1 g2)
    {f1 : C.Hom W1 A1} {f2 : C.Hom W2 A2} (hf : HEq f1 f2) :
    HEq (C.comp g1 f1) (C.comp g2 f2) := by
  cases hW; cases hA; cases hB; cases hg; cases hf; exact HEq.rfl

private theorem iterSuspMap_add_heq (C : PointedShiftCat) (n : Nat) :
    ∀ (m : Nat) {A B : C.Obj} (φ : C.Hom A B),
      HEq (iterSuspMap C m (iterSuspMap C n φ)) (iterSuspMap C (n + m) φ)
  | 0, _, _, _ => HEq.rfl
  | m + 1, A, B, φ =>
    suspMap_heq C (iterSusp_add C n m A) (iterSusp_add C n m B)
      (iterSuspMap_add_heq C n m φ)

private theorem suspMap_iterSuspMap_heq (C : PointedShiftCat) :
    ∀ (m : Nat) {A B : C.Obj} (φ : C.Hom A B),
      HEq (C.suspMap (iterSuspMap C m φ)) (iterSuspMap C m (C.suspMap φ))
  | 0, _, _, _ => HEq.rfl
  | m + 1, A, B, φ =>
    suspMap_heq C (iterSusp_susp C m A).symm (iterSusp_susp C m B).symm
      (suspMap_iterSuspMap_heq C m φ)

/-! ### Zero morphisms and preservation of zero objects under `Σ` -/

private def zeroHom (C : PointedShiftCat) (X Y : C.Obj) : C.Hom X Y :=
  C.comp (C.fromZero Y) (C.toZero X)

private theorem comp_zeroHom_left (C : PointedShiftCat)
    {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (zeroHom C Y Z) f = zeroHom C X Z := by
  unfold zeroHom
  rw [← C.comp_assoc, C.toZero_unique (C.comp (C.toZero Y) f)]

private theorem comp_zeroHom_right (C : PointedShiftCat)
    {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (zeroHom C X Y) = zeroHom C X Z := by
  unfold zeroHom
  rw [C.comp_assoc, C.fromZero_unique (C.comp g (C.fromZero Y))]

private theorem susp_terminal (C : PointedShiftCat) {T : C.Obj}
    (hT : ∀ {X : C.Obj} (f g : C.Hom X T), f = g) :
    ∀ {X : C.Obj} (f g : C.Hom X (C.suspObj T)), f = g := by
  intro X f g
  have h1 : C.comp (C.unitInv T) (C.loopMap f) = C.comp (C.unitInv T) (C.loopMap g) :=
    hT _ _
  have h2 : C.loopMap f = C.loopMap g := by
    have h := congrArg (C.comp (C.unit T)) h1
    rw [C.comp_assoc, C.comp_assoc, C.inv_unit, C.id_comp, C.id_comp] at h
    exact h
  have h3 : C.comp f (C.counit X) = C.comp g (C.counit X) := by
    rw [C.counit_nat f, C.counit_nat g, h2]
  have h4 := congrArg (fun k => C.comp k (C.counitInv X)) h3
  rw [← C.comp_assoc, ← C.comp_assoc, C.counit_inv, C.comp_id, C.comp_id] at h4
  exact h4

private theorem iterSusp_zero_terminal (C : PointedShiftCat) :
    ∀ (n : Nat) {X : C.Obj} (f g : C.Hom X (iterSusp C n C.zero)), f = g
  | 0, _, f, g => by rw [C.toZero_unique f, C.toZero_unique g]
  | n + 1, _, f, g => susp_terminal C (iterSusp_zero_terminal C n) f g

private theorem iterSuspMap_zeroHom (C : PointedShiftCat) (m : Nat) (Y Z : C.Obj) :
    iterSuspMap C m (zeroHom C Y Z) = zeroHom C (iterSusp C m Y) (iterSusp C m Z) := by
  unfold zeroHom
  rw [iterSuspMap_comp]
  have h : iterSuspMap C m (C.toZero Y) = zeroHom C (iterSusp C m Y) (iterSusp C m C.zero) :=
    iterSusp_zero_terminal C m _ _
  rw [h]
  exact comp_zeroHom_right C (iterSuspMap C m (C.fromZero Z))

/-! ### Canonical natural isomorphism `Ω (Σ^n A) ≃ Σ^n (Ω A)` with cocycle law -/

private def loopSuspSwap (C : PointedShiftCat) (A : C.Obj) :
    C.Hom (C.loopObj (C.suspObj A)) (C.suspObj (C.loopObj A)) :=
  C.comp (C.counitInv A) (C.unitInv A)

private theorem unitInv_nat (C : PointedShiftCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (C.unitInv B) (C.loopMap (C.suspMap f)) = C.comp f (C.unitInv A) := by
  have h := congrArg (fun k => C.comp (C.unitInv B) (C.comp k (C.unitInv A))) (C.unit_nat f)
  simp only [C.comp_assoc] at h
  rw [← C.comp_assoc (C.comp (C.unitInv B) (C.loopMap (C.suspMap f))),
      C.inv_unit, C.comp_id, C.unit_inv, C.id_comp] at h
  exact h

private theorem counitInv_nat (C : PointedShiftCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (C.counitInv B) f = C.comp (C.suspMap (C.loopMap f)) (C.counitInv A) := by
  have h := congrArg (fun k => C.comp (C.counitInv B) (C.comp k (C.counitInv A))) (C.counit_nat f)
  simp only [C.comp_assoc] at h
  rw [← C.comp_assoc (C.comp (C.counitInv B) f),
      C.counit_inv, C.comp_id, C.inv_counit, C.id_comp] at h
  exact h

private theorem loopSuspSwap_nat (C : PointedShiftCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (loopSuspSwap C B) (C.loopMap (C.suspMap f)) =
      C.comp (C.suspMap (C.loopMap f)) (loopSuspSwap C A) := by
  unfold loopSuspSwap
  rw [← C.comp_assoc, unitInv_nat, C.comp_assoc, counitInv_nat, ← C.comp_assoc]

private def loopIterSuspIso (C : PointedShiftCat) :
    (n : Nat) → (A : C.Obj) → C.Hom (C.loopObj (iterSusp C n A)) (iterSusp C n (C.loopObj A))
  | 0, A => C.id (C.loopObj A)
  | n + 1, A => C.comp (C.suspMap (loopIterSuspIso C n A)) (loopSuspSwap C (iterSusp C n A))

private theorem loopIterSuspIso_nat (C : PointedShiftCat) :
    ∀ (n : Nat) {A B : C.Obj} (f : C.Hom A B),
      C.comp (loopIterSuspIso C n B) (C.loopMap (iterSuspMap C n f)) =
        C.comp (iterSuspMap C n (C.loopMap f)) (loopIterSuspIso C n A)
  | 0, _, _, f => by
    change C.comp (C.id _) (C.loopMap f) = C.comp (C.loopMap f) (C.id _)
    rw [C.id_comp, C.comp_id]
  | n + 1, A, B, f => by
    change C.comp (C.comp (C.suspMap (loopIterSuspIso C n B)) (loopSuspSwap C (iterSusp C n B)))
        (C.loopMap (C.suspMap (iterSuspMap C n f))) =
      C.comp (C.suspMap (iterSuspMap C n (C.loopMap f)))
        (C.comp (C.suspMap (loopIterSuspIso C n A)) (loopSuspSwap C (iterSusp C n A)))
    rw [← C.comp_assoc, loopSuspSwap_nat, C.comp_assoc, ← C.susp_comp,
        loopIterSuspIso_nat C n f, C.susp_comp, ← C.comp_assoc]

private theorem loopIterSuspIso_add_heq (C : PointedShiftCat) (n : Nat) :
    ∀ (m : Nat) (A : C.Obj),
      HEq (loopIterSuspIso C (n + m) A)
        (C.comp (iterSuspMap C m (loopIterSuspIso C n A))
          (loopIterSuspIso C m (iterSusp C n A)))
  | 0, A => by
    change HEq (loopIterSuspIso C n A)
      (C.comp (loopIterSuspIso C n A) (C.id (C.loopObj (iterSusp C n A))))
    rw [C.comp_id]
  | m + 1, A => by
    have ih := loopIterSuspIso_add_heq C n m A
    have hSusp := suspMap_heq C
      (congrArg C.loopObj (iterSusp_add C n m A).symm)
      (iterSusp_add C n m (C.loopObj A)).symm ih
    have hSwap : HEq (loopSuspSwap C (iterSusp C (n + m) A))
        (loopSuspSwap C (iterSusp C m (iterSusp C n A))) := by
      have hObj := (iterSusp_add C n m A).symm
      generalize iterSusp C (n + m) A = X at hObj ⊢
      generalize iterSusp C m (iterSusp C n A) = Y at hObj ⊢
      cases hObj
      exact HEq.rfl
    have hComp := comp_heq C
      (congrArg C.loopObj (congrArg C.suspObj (iterSusp_add C n m A).symm))
      (congrArg C.suspObj (congrArg C.loopObj (iterSusp_add C n m A).symm))
      (congrArg C.suspObj (iterSusp_add C n m (C.loopObj A)).symm)
      hSusp hSwap
    refine hComp.trans ?_
    rw [C.susp_comp, ← C.comp_assoc]
    exact HEq.rfl

/-! ### Part 1: Full shift-closed subcategories -/

private def fullSubcat (S : PointedShiftCat) (U : FullShiftSubcat S) : PointedShiftCat where
  Obj := { X : S.Obj // U.P X }
  Hom := fun X Y => S.Hom X.1 Y.1
  id := fun X => S.id X.1
  comp := fun g f => S.comp g f
  id_comp := fun f => S.id_comp f
  comp_id := fun f => S.comp_id f
  comp_assoc := fun h g f => S.comp_assoc h g f
  zero := ⟨S.zero, U.zero_mem⟩
  toZero := fun X => S.toZero X.1
  fromZero := fun X => S.fromZero X.1
  toZero_unique := fun f => S.toZero_unique f
  fromZero_unique := fun f => S.fromZero_unique f
  suspObj := fun X => ⟨S.suspObj X.1, U.susp_mem X.2⟩
  suspMap := fun f => S.suspMap f
  susp_id := fun X => S.susp_id X.1
  susp_comp := fun g f => S.susp_comp g f
  loopObj := fun X => ⟨S.loopObj X.1, U.loop_mem X.2⟩
  loopMap := fun f => S.loopMap f
  loop_id := fun X => S.loop_id X.1
  loop_comp := fun g f => S.loop_comp g f
  unit := fun X => S.unit X.1
  unitInv := fun X => S.unitInv X.1
  unit_inv := fun X => S.unit_inv X.1
  inv_unit := fun X => S.inv_unit X.1
  unit_nat := fun f => S.unit_nat f
  counit := fun X => S.counit X.1
  counitInv := fun X => S.counitInv X.1
  counit_inv := fun X => S.counit_inv X.1
  inv_counit := fun X => S.inv_counit X.1
  counit_nat := fun f => S.counit_nat f

/-! ### Part 2(a): Canonical spectral enrichment `specOfShift C` -/

private def specOfShift (C : PointedShiftCat) : SpecEnrichedCat where
  Obj := C.Obj
  Map := fun X Y n => C.Hom X (iterSusp C n Y)
  pt := fun X Y n => zeroHom C X (iterSusp C n Y)
  id := fun X => C.id X
  comp := fun {X _ Z m n} g f =>
    cast (congrArg (C.Hom X) (iterSusp_add C n m Z)) (C.comp (iterSuspMap C m g) f)
  id_comp := fun {X Y m} f => by
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    dsimp only [iterSusp]
    rw [iterSuspMap_id, C.id_comp]
  comp_id := fun {_ _ _} f => C.comp_id f
  comp_assoc := fun {W X Y Z m n k} h g f => by
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    refine (comp_heq C rfl (iterSusp_add C n m Y).symm
      (iterSusp_add C n m (iterSusp C k Z)).symm
      (iterSuspMap_add_heq C n m h).symm (cast_heq _ _)).trans ?_
    rw [C.comp_assoc, ← iterSuspMap_comp]
    have hMid : HEq (C.comp (iterSuspMap C n h) g)
        (cast (congrArg (C.Hom X) (iterSusp_add C k n Z)) (C.comp (iterSuspMap C n h) g)) :=
      (cast_heq (congrArg (C.Hom X) (iterSusp_add C k n Z)) (C.comp (iterSuspMap C n h) g)).symm
    refine (comp_heq C rfl rfl (congrArg (iterSusp C m) (iterSusp_add C k n Z))
      (iterSuspMap_heq C m rfl (iterSusp_add C k n Z) hMid) (HEq.refl f)).trans ?_
    exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
  comp_pt_left := fun {X Y Z m n} f => by
    rw [iterSuspMap_zeroHom, comp_zeroHom_left]
    exact (fun {A B : C.Obj} (h : A = B) => by cases h; rfl :
      ∀ {A B : C.Obj} (h : A = B),
        cast (congrArg (C.Hom X) h) (zeroHom C X A) = zeroHom C X B)
      (iterSusp_add C n m Z)
  comp_pt_right := fun {X _ Z m n} g => by
    rw [comp_zeroHom_right]
    exact (fun {A B : C.Obj} (h : A = B) => by cases h; rfl :
      ∀ {A B : C.Obj} (h : A = B),
        cast (congrArg (C.Hom X) h) (zeroHom C X A) = zeroHom C X B)
      (iterSusp_add C n m Z)
  zero := C.zero
  toZero_unique := fun {_ n} f => iterSusp_zero_terminal C n f _
  fromZero_unique := fun {X n} f => by
    rw [C.fromZero_unique f, C.fromZero_unique (zeroHom C C.zero (iterSusp C n X))]
  suspObj := C.suspObj
  suspMap := fun {X Y n} f =>
    cast (congrArg (C.Hom (C.suspObj X)) (iterSusp_susp C n Y).symm) (C.suspMap f)
  susp_id := fun X => C.susp_id X
  susp_comp := fun {X Y Z m n} g f => by
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    refine (suspMap_heq C rfl (iterSusp_add C n m Z).symm (cast_heq _ _)).trans ?_
    rw [C.susp_comp]
    have hf : HEq (C.suspMap f)
        (cast (congrArg (C.Hom (C.suspObj X)) (iterSusp_susp C m Y).symm) (C.suspMap f)) :=
      (cast_heq (congrArg (C.Hom (C.suspObj X)) (iterSusp_susp C m Y).symm) (C.suspMap f)).symm
    have hg : HEq (C.suspMap g)
        (cast (congrArg (C.Hom (C.suspObj Y)) (iterSusp_susp C n Z).symm) (C.suspMap g)) :=
      (cast_heq (congrArg (C.Hom (C.suspObj Y)) (iterSusp_susp C n Z).symm) (C.suspMap g)).symm
    have h1 := comp_heq C rfl (iterSusp_susp C m Y).symm (iterSusp_susp C m (iterSusp C n Z)).symm
      (suspMap_iterSuspMap_heq C m g) hf
    have h2 := comp_heq C rfl rfl (congrArg (iterSusp C m) (iterSusp_susp C n Z).symm)
      (iterSuspMap_heq C m rfl (iterSusp_susp C n Z).symm hg)
      (HEq.refl (cast (congrArg (C.Hom (C.suspObj X)) (iterSusp_susp C m Y).symm) (C.suspMap f)))
    exact h1.trans (h2.trans (cast_heq _ _).symm)
  loopObj := C.loopObj
  loopMap := fun {_ Y n} f => C.comp (loopIterSuspIso C n Y) (C.loopMap f)
  loop_id := fun X => by
    change C.comp (C.id (C.loopObj X)) (C.loopMap (C.id X)) = C.id (C.loopObj X)
    rw [C.id_comp, C.loop_id]
  loop_comp := fun {X Y Z m n} g f => by
    apply eq_of_heq
    refine (comp_heq C rfl (congrArg C.loopObj (iterSusp_add C n m Z).symm)
      (iterSusp_add C n m (C.loopObj Z)).symm
      (loopIterSuspIso_add_heq C n m Z)
      (loopMap_heq C rfl (iterSusp_add C n m Z).symm (cast_heq _ _))).trans ?_
    rw [C.loop_comp, ← C.comp_assoc, C.comp_assoc (loopIterSuspIso C m (iterSusp C n Z)),
        loopIterSuspIso_nat, ← C.comp_assoc, C.comp_assoc (iterSuspMap C m (loopIterSuspIso C n Z)),
        ← iterSuspMap_comp]
    exact (cast_heq _ _).symm
  unit := C.unit
  unitInv := C.unitInv
  unit_inv := C.unit_inv
  inv_unit := C.inv_unit
  unit_nat := fun f => by
    change C.comp (C.comp (C.id _) (C.loopMap (C.suspMap f))) (C.unit _) = C.comp (C.unit _) f
    rw [C.id_comp, C.unit_nat]
  counit := C.counit
  counitInv := C.counitInv
  counit_inv := C.counit_inv
  inv_counit := C.inv_counit
  counit_nat := fun f => by
    change C.comp f (C.counit _) =
      C.comp (C.counit _) (C.suspMap (C.comp (C.id _) (C.loopMap f)))
    rw [C.id_comp, C.counit_nat]
  shiftFwd := fun {X Y n} f => cast (congrArg (C.Hom X) (iterSusp_susp C n Y)) f
  shiftBwd := fun {X Y n} f => cast (congrArg (C.Hom X) (iterSusp_susp C n Y).symm) f
  shift_bwd_fwd := fun f => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  shift_fwd_bwd := fun f => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  shift_nat_left := fun {W X Y m n} g f => by
    apply eq_of_heq
    have hg : HEq g (cast (congrArg (C.Hom X) (iterSusp_susp C n Y)) g) :=
      (cast_heq (congrArg (C.Hom X) (iterSusp_susp C n Y)) g).symm
    have hMid := comp_heq C rfl rfl (congrArg (iterSusp C m) (iterSusp_susp C n Y))
      (iterSuspMap_heq C m rfl (iterSusp_susp C n Y) hg) (HEq.refl f)
    exact (cast_heq _ _).trans ((cast_heq _ _).trans
      (hMid.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))

/-! ### Part 2(b): Underlying `PointedShiftCat` of a `SpecEnrichedCat` -/

private def shiftOfSpec (E : SpecEnrichedCat) : PointedShiftCat where
  Obj := E.Obj
  Hom := fun X Y => E.Map X Y 0
  id := E.id
  comp := fun g f => E.comp g f
  id_comp := fun f => E.id_comp f
  comp_id := fun f => E.comp_id f
  comp_assoc := fun h g f => E.comp_assoc h g f
  zero := E.zero
  toZero := fun X => E.pt X E.zero 0
  fromZero := fun X => E.pt E.zero X 0
  toZero_unique := fun f => E.toZero_unique f
  fromZero_unique := fun f => E.fromZero_unique f
  suspObj := E.suspObj
  suspMap := fun f => E.suspMap f
  susp_id := E.susp_id
  susp_comp := fun g f => E.susp_comp g f
  loopObj := E.loopObj
  loopMap := fun f => E.loopMap f
  loop_id := E.loop_id
  loop_comp := fun g f => E.loop_comp g f
  unit := E.unit
  unitInv := E.unitInv
  unit_inv := E.unit_inv
  inv_unit := E.inv_unit
  unit_nat := fun f => E.unit_nat f
  counit := E.counit
  counitInv := E.counitInv
  counit_inv := E.counit_inv
  inv_counit := E.inv_counit
  counit_nat := fun f => E.counit_nat f

private def toSpecAux (E : SpecEnrichedCat) :
    (n : Nat) → (X Y : E.Obj) → (k : Nat) → E.Map X (specIterSusp E n Y) k → E.Map X Y (k + n)
  | 0, _, _, _, f => f
  | n + 1, X, Y, k, f =>
    cast (congrArg (E.Map X Y) (Nat.succ_add k n)) (toSpecAux E n X Y (k + 1) (E.shiftFwd f))

private def ofSpecAux (E : SpecEnrichedCat) :
    (n : Nat) → (X Y : E.Obj) → (k : Nat) → E.Map X Y (k + n) → E.Map X (specIterSusp E n Y) k
  | 0, _, _, _, g => g
  | n + 1, X, Y, k, g =>
    E.shiftBwd (ofSpecAux E n X Y (k + 1) (cast (congrArg (E.Map X Y) (Nat.succ_add k n).symm) g))

private theorem ofSpecAux_toSpecAux (E : SpecEnrichedCat) :
    ∀ (n : Nat) (X Y : E.Obj) (k : Nat) (f : E.Map X (specIterSusp E n Y) k),
      ofSpecAux E n X Y k (toSpecAux E n X Y k f) = f
  | 0, _, _, _, _ => rfl
  | n + 1, X, Y, k, f => by
    dsimp only [specIterSusp] at f
    change E.shiftBwd (ofSpecAux E n X Y (k + 1)
      (cast (congrArg (E.Map X Y) (Nat.succ_add k n).symm)
        (cast (congrArg (E.Map X Y) (Nat.succ_add k n))
          (toSpecAux E n X Y (k + 1) (E.shiftFwd f))))) = f
    have hCast : cast (congrArg (E.Map X Y) (Nat.succ_add k n).symm)
        (cast (congrArg (E.Map X Y) (Nat.succ_add k n))
          (toSpecAux E n X Y (k + 1) (E.shiftFwd f))) =
        toSpecAux E n X Y (k + 1) (E.shiftFwd f) :=
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    rw [hCast, ofSpecAux_toSpecAux E n X Y (k + 1), E.shift_bwd_fwd]

private theorem toSpecAux_ofSpecAux (E : SpecEnrichedCat) :
    ∀ (n : Nat) (X Y : E.Obj) (k : Nat) (g : E.Map X Y (k + n)),
      toSpecAux E n X Y k (ofSpecAux E n X Y k g) = g
  | 0, _, _, _, _ => rfl
  | n + 1, X, Y, k, g => by
    change cast (congrArg (E.Map X Y) (Nat.succ_add k n))
      (toSpecAux E n X Y (k + 1)
        (E.shiftFwd (E.shiftBwd (ofSpecAux E n X Y (k + 1)
          (cast (congrArg (E.Map X Y) (Nat.succ_add k n).symm) g))))) = g
    rw [E.shift_fwd_bwd, toSpecAux_ofSpecAux E n X Y (k + 1)]
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-! ### Part 3: Spectral Yoneda embedding `yoneda : C ↪ PSh^Sp(C)` -/

private def yoneda (C : PointedShiftCat) (X : C.Obj) : SpecPresheaf C where
  val := fun A n => C.Hom A (iterSusp C n X)
  pt := fun A n => zeroHom C A (iterSusp C n X)
  gmap := fun {A _ m n} f x =>
    cast (congrArg (C.Hom A) (iterSusp_add C n m X)) (C.comp (iterSuspMap C m x) f)
  gmap_id := fun _ _ x => C.comp_id x
  gmap_comp := fun g f x => C.comp_assoc x g f
  gmap_pt := fun {A _ m n} f => by
    rw [iterSuspMap_zeroHom, comp_zeroHom_left]
    exact (fun {U V : C.Obj} (h : U = V) => by cases h; rfl :
      ∀ {U V : C.Obj} (h : U = V),
        cast (congrArg (C.Hom A) h) (zeroHom C A U) = zeroHom C A V)
      (iterSusp_add C n m X)

private def yonedaToHom (C : PointedShiftCat) {X Y : C.Obj}
    (α : SpecPresheafHom (yoneda C X) (yoneda C Y)) : C.Hom X Y :=
  α.app X 0 (C.id X)

private def yonedaOfHom (C : PointedShiftCat) {X Y : C.Obj}
    (f : C.Hom X Y) : SpecPresheafHom (yoneda C X) (yoneda C Y) where
  app := fun _ n x => C.comp (iterSuspMap C n f) x
  nat := fun {A _ m n} g x => by
    dsimp only [yoneda] at x ⊢
    apply eq_of_heq
    refine (comp_heq C rfl (iterSusp_add C n m X).symm (iterSusp_add C n m Y).symm
      (iterSuspMap_add_heq C n m f).symm (cast_heq _ _)).trans ?_
    rw [C.comp_assoc, ← iterSuspMap_comp]
    exact (cast_heq _ _).symm
  pres_pt := fun _ n => by
    dsimp only [yoneda]
    exact comp_zeroHom_right C (iterSuspMap C n f)

private theorem app_cast_heq {C : PointedShiftCat} {F G : SpecPresheaf C}
    (α : SpecPresheafHom F G) {A : C.Obj} {n1 n2 : Nat} (hn : n1 = n2)
    {x1 : F.val A n1} {x2 : F.val A n2} (hx : HEq x1 x2) :
    HEq (α.app A n1 x1) (α.app A n2 x2) := by
  cases hn; cases hx; exact HEq.rfl

private theorem yoneda_ofHom_toHom (C : PointedShiftCat) {X Y : C.Obj}
    (α : SpecPresheafHom (yoneda C X) (yoneda C Y)) :
    yonedaOfHom C (yonedaToHom C α) = α := by
  cases α with
  | mk app nat pres_pt =>
    dsimp only [yonedaOfHom, yonedaToHom]
    congr 1
    funext A m f
    have hNat := nat (A := A) (B := X) (m := m) (n := 0) f (C.id X)
    have hLhs : (yoneda C X).gmap (m := m) (n := 0) f (C.id X) =
        cast (congrArg (C.Hom A) (iterSusp_add C 0 m X)) f :=
      congrArg (cast (congrArg (C.Hom A) (iterSusp_add C 0 m X)))
        (by dsimp only [yoneda] at f; dsimp only [iterSusp]; rw [iterSuspMap_id, C.id_comp])
    have h1 : HEq (C.comp (iterSuspMap C m (app X 0 (C.id X))) f)
        ((yoneda C Y).gmap (m := m) (n := 0) f (app X 0 (C.id X))) :=
      (cast_heq _ _).symm
    have h2 : HEq ((yoneda C Y).gmap (m := m) (n := 0) f (app X 0 (C.id X)))
        (app A (0 + m) ((yoneda C X).gmap (m := m) (n := 0) f (C.id X))) :=
      hNat.symm ▸ HEq.rfl
    have h3 : HEq (app A (0 + m) ((yoneda C X).gmap (m := m) (n := 0) f (C.id X)))
        (app A m f) := by
      rw [hLhs]
      exact app_cast_heq ⟨app, nat, pres_pt⟩ (Nat.zero_add m) (cast_heq _ _)
    exact eq_of_heq (h1.trans (h2.trans h3))

private theorem yoneda_zero_iso (C : PointedShiftCat) :
    SpecPresheafIso (yoneda C C.zero) (zeroPresheaf C) := by
  refine ⟨
    { app := fun _ _ _ => PUnit.unit
      nat := fun _ _ => rfl
      pres_pt := fun _ _ => rfl },
    { app := fun A n _ => zeroHom C A (iterSusp C n C.zero)
      nat := fun {A _ m n} f _ => by
        change zeroHom C A (iterSusp C (n + m) C.zero) =
          (yoneda C C.zero).gmap f (zeroHom C _ (iterSusp C n C.zero))
        exact (yoneda C C.zero).gmap_pt f |>.symm
      pres_pt := fun _ _ => rfl },
    fun A n x => iterSusp_zero_terminal C n _ x,
    fun _ _ y => by cases y; rfl⟩

private theorem yoneda_susp_iso (C : PointedShiftCat) (X : C.Obj) :
    SpecPresheafIso (yoneda C (C.suspObj X)) (shiftPresheaf (yoneda C X)) := by
  refine ⟨
    { app := fun A n x => cast (congrArg (C.Hom A) (iterSusp_susp C n X)) x
      nat := fun {A B m n} f x => by
        dsimp only [yoneda, shiftPresheaf] at x ⊢
        apply eq_of_heq
        have hx : HEq x (cast (congrArg (C.Hom B) (iterSusp_susp C n X)) x) :=
          (cast_heq (congrArg (C.Hom B) (iterSusp_susp C n X)) x).symm
        have hMid := comp_heq C rfl rfl (congrArg (iterSusp C m) (iterSusp_susp C n X))
          (iterSuspMap_heq C m rfl (iterSusp_susp C n X) hx) (HEq.refl f)
        exact (cast_heq _ _).trans ((cast_heq _ _).trans
          (hMid.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
      pres_pt := fun A n => by
        dsimp only [yoneda, shiftPresheaf]
        exact (fun {U V : C.Obj} (h : U = V) => by cases h; rfl :
          ∀ {U V : C.Obj} (h : U = V),
            cast (congrArg (C.Hom A) h) (zeroHom C A U) = zeroHom C A V)
          (iterSusp_susp C n X) },
    { app := fun A n y => cast (congrArg (C.Hom A) (iterSusp_susp C n X).symm) y
      nat := fun {A B m n} f y => by
        dsimp only [yoneda, shiftPresheaf] at y ⊢
        apply eq_of_heq
        have hy : HEq y (cast (congrArg (C.Hom B) (iterSusp_susp C n X).symm) y) :=
          (cast_heq (congrArg (C.Hom B) (iterSusp_susp C n X).symm) y).symm
        have hMid := comp_heq C rfl rfl (congrArg (iterSusp C m) (iterSusp_susp C n X).symm)
          (iterSuspMap_heq C m rfl (iterSusp_susp C n X).symm hy) (HEq.refl f)
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
          (hMid.trans (cast_heq _ _).symm)))
      pres_pt := fun A n => by
        dsimp only [yoneda, shiftPresheaf]
        exact (fun {U V : C.Obj} (h : U = V) => by cases h; rfl :
          ∀ {U V : C.Obj} (h : U = V),
            cast (congrArg (C.Hom A) h) (zeroHom C A U) = zeroHom C A V)
          (iterSusp_susp C n X).symm },
    fun _ _ _ => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)),
    fun _ _ _ => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))⟩

private theorem yoneda_loop_iso (C : PointedShiftCat) (X : C.Obj) :
    SpecPresheafIso (shiftPresheaf (yoneda C (C.loopObj X))) (yoneda C X) := by
  refine ⟨
    { app := fun A n x =>
        C.comp (iterSuspMap C n (C.counit X))
          (cast (congrArg (C.Hom A) (iterSusp_susp C n (C.loopObj X)).symm) x)
      nat := fun {A B m n} f x => by
        dsimp only [yoneda, shiftPresheaf] at x ⊢
        apply eq_of_heq
        have hx : HEq x (cast (congrArg (C.Hom B) (iterSusp_susp C n (C.loopObj X)).symm) x) :=
          (cast_heq (congrArg (C.Hom B) (iterSusp_susp C n (C.loopObj X)).symm) x).symm
        have h1 : HEq
            (cast (congrArg (C.Hom A) (iterSusp_susp C (n + m) (C.loopObj X)).symm)
              (cast (congrArg (fun k => C.Hom A (iterSusp C k (C.loopObj X))) (Nat.succ_add n m))
                (cast (congrArg (C.Hom A) (iterSusp_add C (n + 1) m (C.loopObj X)))
                  (C.comp (iterSuspMap C m x) f))))
            (C.comp (iterSuspMap C m (cast (congrArg (C.Hom B) (iterSusp_susp C n (C.loopObj X)).symm) x)) f) :=
          (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
            (comp_heq C rfl rfl (congrArg (iterSusp C m) (iterSusp_susp C n (C.loopObj X)).symm)
              (iterSuspMap_heq C m rfl (iterSusp_susp C n (C.loopObj X)).symm hx) (HEq.refl f))))
        have h2 := comp_heq C rfl
          (iterSusp_add C n m (C.suspObj (C.loopObj X))).symm
          (iterSusp_add C n m X).symm
          (iterSuspMap_add_heq C n m (C.counit X)).symm h1
        refine h2.trans ?_
        rw [C.comp_assoc, ← iterSuspMap_comp]
        exact (cast_heq _ _).symm
      pres_pt := fun A n => by
        dsimp only [yoneda, shiftPresheaf]
        have h : cast (congrArg (C.Hom A) (iterSusp_susp C n (C.loopObj X)).symm)
            (zeroHom C A (iterSusp C (n + 1) (C.loopObj X))) =
            zeroHom C A (iterSusp C n (C.suspObj (C.loopObj X))) :=
          (fun {U V : C.Obj} (heq : U = V) => by cases heq; rfl :
            ∀ {U V : C.Obj} (heq : U = V),
              cast (congrArg (C.Hom A) heq) (zeroHom C A U) = zeroHom C A V)
            (iterSusp_susp C n (C.loopObj X)).symm
        rw [h, comp_zeroHom_right] },
    { app := fun A n y =>
        cast (congrArg (C.Hom A) (iterSusp_susp C n (C.loopObj X)))
          (C.comp (iterSuspMap C n (C.counitInv X)) y)
      nat := fun {A B m n} f y => by
        dsimp only [yoneda, shiftPresheaf] at y ⊢
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        refine (comp_heq C rfl (iterSusp_add C n m X).symm
          (iterSusp_add C n m (C.suspObj (C.loopObj X))).symm
          (iterSuspMap_add_heq C n m (C.counitInv X)).symm (cast_heq _ _)).trans ?_
        rw [C.comp_assoc, ← iterSuspMap_comp]
        have hy : HEq (C.comp (iterSuspMap C n (C.counitInv X)) y)
            (cast (congrArg (C.Hom B) (iterSusp_susp C n (C.loopObj X)))
              (C.comp (iterSuspMap C n (C.counitInv X)) y)) :=
          (cast_heq (congrArg (C.Hom B) (iterSusp_susp C n (C.loopObj X)))
            (C.comp (iterSuspMap C n (C.counitInv X)) y)).symm
        have hMid := comp_heq C rfl rfl
          (congrArg (iterSusp C m) (iterSusp_susp C n (C.loopObj X)))
          (iterSuspMap_heq C m rfl (iterSusp_susp C n (C.loopObj X)) hy) (HEq.refl f)
        exact hMid.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
      pres_pt := fun A n => by
        dsimp only [yoneda, shiftPresheaf]
        rw [comp_zeroHom_right]
        exact (fun {U V : C.Obj} (heq : U = V) => by cases heq; rfl :
          ∀ {U V : C.Obj} (heq : U = V),
            cast (congrArg (C.Hom A) heq) (zeroHom C A U) = zeroHom C A V)
          (iterSusp_susp C n (C.loopObj X)) },
    fun A n x => by
      dsimp only [yoneda, shiftPresheaf] at x ⊢
      rw [C.comp_assoc, ← iterSuspMap_comp, C.inv_counit, iterSuspMap_id, C.id_comp]
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)),
    fun A n y => by
      dsimp only [yoneda, shiftPresheaf] at y ⊢
      have h : cast (congrArg (C.Hom A) (iterSusp_susp C n (C.loopObj X)).symm)
          (cast (congrArg (C.Hom A) (iterSusp_susp C n (C.loopObj X)))
            (C.comp (iterSuspMap C n (C.counitInv X)) y)) =
          C.comp (iterSuspMap C n (C.counitInv X)) y :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
      rw [h, C.comp_assoc, ← iterSuspMap_comp, C.counit_inv, iterSuspMap_id, C.id_comp]⟩

end OMA.P_mo_483387

theorem OMA.solution : type_of% @OMA.S_mo_483387.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S U
    exact ⟨OMA.P_mo_483387.fullSubcat S U, rfl,
      fun _ _ => ⟨fun f => f, fun g => g, fun _ => rfl, fun _ => rfl⟩⟩
  · intro C
    exact ⟨OMA.P_mo_483387.specOfShift C, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  · intro E
    refine ⟨OMA.P_mo_483387.shiftOfSpec E, rfl,
      fun X Y n f =>
        cast (congrArg (E.Map X Y) (Nat.zero_add n))
          (OMA.P_mo_483387.toSpecAux E n X Y 0 f),
      fun X Y n g =>
        OMA.P_mo_483387.ofSpecAux E n X Y 0
          (cast (congrArg (E.Map X Y) (Nat.zero_add n).symm) g),
      fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro X Y n f
      dsimp only
      have h : cast (congrArg (E.Map X Y) (Nat.zero_add n).symm)
          (cast (congrArg (E.Map X Y) (Nat.zero_add n))
            (OMA.P_mo_483387.toSpecAux E n X Y 0 f)) =
          OMA.P_mo_483387.toSpecAux E n X Y 0 f :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
      rw [h, OMA.P_mo_483387.ofSpecAux_toSpecAux]
    · intro X Y n g
      dsimp only
      rw [OMA.P_mo_483387.toSpecAux_ofSpecAux]
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  · intro C
    refine ⟨OMA.P_mo_483387.yoneda C,
      OMA.P_mo_483387.yonedaToHom C,
      OMA.P_mo_483387.yonedaOfHom C,
      OMA.P_mo_483387.yoneda_ofHom_toHom C,
      fun f => C.comp_id f,
      fun X _ n x => by
        dsimp only [OMA.P_mo_483387.yoneda, OMA.P_mo_483387.yonedaOfHom] at x ⊢
        rw [OMA.P_mo_483387.iterSuspMap_id, C.id_comp],
      fun g f _ n x => by
        dsimp only [OMA.P_mo_483387.yoneda, OMA.P_mo_483387.yonedaOfHom] at x ⊢
        rw [OMA.P_mo_483387.iterSuspMap_comp, ← C.comp_assoc],
      OMA.P_mo_483387.yoneda_zero_iso C,
      OMA.P_mo_483387.yoneda_susp_iso C,
      OMA.P_mo_483387.yoneda_loop_iso C⟩
