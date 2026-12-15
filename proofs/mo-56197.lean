import OMAStatements.S_mo_56197

open OMA.S_mo_56197

/-! ## Section 1: Cartesian closed category and convolution algebra lemmas -/

private theorem pair_comp {C : CartClosedEqCat} {V W X Y : C.Obj}
    (f : C.Hom W X) (g : C.Hom W Y) (h : C.Hom V W) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  rw [← C.pair_unique (C.comp (C.pair f g) h)]
  rw [← C.comp_assoc, C.fst_pair, ← C.comp_assoc, C.snd_pair]

private theorem prodMap_pair {C : CartClosedEqCat} {W X₁ X₂ Y₁ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (a : C.Hom W X₁) (b : C.Hom W X₂) :
    C.comp (prodMap f g) (C.pair a b) = C.pair (C.comp f a) (C.comp g b) := by
  unfold prodMap
  rw [pair_comp, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair]

private theorem prodMap_comp {C : CartClosedEqCat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (f₂ : C.Hom Y₁ Z₁) (g₂ : C.Hom Y₂ Z₂) (f₁ : C.Hom X₁ Y₁) (g₁ : C.Hom X₂ Y₂) :
    C.comp (prodMap f₂ g₂) (prodMap f₁ g₁) = prodMap (C.comp f₂ f₁) (C.comp g₂ g₁) := by
  unfold prodMap
  rw [pair_comp, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair,
      ← C.comp_assoc, ← C.comp_assoc]

private theorem convMor_comp {C : CartClosedEqCat} {W X : C.Obj} (B : AbObj C)
    (f g : C.Hom X B.carrier) (h : C.Hom W X) :
    C.comp (convMor B f g) h = convMor B (C.comp f h) (C.comp g h) := by
  unfold convMor
  rw [C.comp_assoc, pair_comp]

private theorem convMor_assoc {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (f g h : C.Hom X B.carrier) :
    convMor B (convMor B f g) h = convMor B f (convMor B g h) := by
  have hL : convMor B (convMor B f g) h =
      C.comp (C.comp B.mul (prodMap B.mul (C.id B.carrier))) (C.pair (C.pair f g) h) := by
    rw [C.comp_assoc, prodMap_pair, C.id_comp]
    rfl
  have hR : convMor B f (convMor B g h) =
      C.comp (C.comp B.mul (C.comp (prodMap (C.id B.carrier) B.mul)
        (assocProd B.carrier B.carrier B.carrier))) (C.pair (C.pair f g) h) := by
    rw [C.comp_assoc, C.comp_assoc]
    unfold assocProd
    rw [pair_comp, C.comp_assoc, C.fst_pair, C.fst_pair,
        pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.snd_pair,
        prodMap_pair, C.id_comp]
    rfl
  rw [hL, B.mul_assoc, ← hR]

private theorem convMor_comm {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (f g : C.Hom X B.carrier) :
    convMor B f g = convMor B g f := by
  have h1 : convMor B g f = C.comp (C.comp B.mul (swap B.carrier B.carrier)) (C.pair f g) := by
    rw [C.comp_assoc]
    unfold swap
    rw [pair_comp, C.snd_pair, C.fst_pair]
    rfl
  rw [h1, B.mul_comm]
  rfl

private theorem convMor_interchange {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (a b c d : C.Hom X B.carrier) :
    convMor B (convMor B a b) (convMor B c d) = convMor B (convMor B a c) (convMor B b d) := by
  rw [convMor_assoc, ← convMor_assoc B b c d, convMor_comm B b c,
      convMor_assoc, ← convMor_assoc]

private theorem convMor_unit_left {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (f : C.Hom X B.carrier) :
    convMor B (C.comp B.unit (C.toTerm X)) f = f := by
  have h1 : C.comp (C.comp B.mul (C.pair (C.comp B.unit (C.toTerm B.carrier)) (C.id B.carrier))) f =
      convMor B (C.comp B.unit (C.toTerm X)) f := by
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.id_comp,
        C.toTerm_unique (C.comp (C.toTerm B.carrier) f) (C.toTerm X)]
    rfl
  rw [← h1, B.mul_unit_left, C.id_comp]

private theorem convMor_inv_left {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (f : C.Hom X B.carrier) :
    convMor B (C.comp B.inv f) f = C.comp B.unit (C.toTerm X) := by
  have h1 : C.comp (C.comp B.mul (C.pair B.inv (C.id B.carrier))) f =
      convMor B (C.comp B.inv f) f := by
    rw [C.comp_assoc, pair_comp, C.id_comp]
    rfl
  rw [← h1, B.mul_inv_left, C.comp_assoc,
      C.toTerm_unique (C.comp (C.toTerm B.carrier) f) (C.toTerm X)]

private theorem convMor_cancel_left {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    {a b c : C.Hom X B.carrier} (h : convMor B a b = convMor B a c) : b = c := by
  have h1 := congrArg (convMor B (C.comp B.inv a)) h
  rw [← convMor_assoc, ← convMor_assoc, convMor_inv_left, convMor_unit_left, convMor_unit_left] at h1
  exact h1

private theorem convMor_inv_mul {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (f g : C.Hom X B.carrier) :
    C.comp B.inv (convMor B f g) = convMor B (C.comp B.inv f) (C.comp B.inv g) := by
  apply convMor_cancel_left B (a := convMor B f g)
  rw [convMor_comm B (convMor B f g) (C.comp B.inv (convMor B f g)), convMor_inv_left]
  rw [convMor_interchange, convMor_comm B f (C.comp B.inv f), convMor_inv_left,
      convMor_comm B g (C.comp B.inv g), convMor_inv_left, convMor_unit_left]

/-! ## Section 2: Exponential / currying helpers and multiplicativity characterization -/

private def uncurry {C : CartClosedEqCat} {Z X Y : C.Obj}
    (g : C.Hom Z (C.exp X Y)) : C.Hom (C.prod Z X) Y :=
  C.comp C.eval (prodMap g (C.id X))

private theorem uncurry_curry {C : CartClosedEqCat} {Z X Y : C.Obj}
    (f : C.Hom (C.prod Z X) Y) : uncurry (C.curry f) = f := by
  unfold uncurry prodMap
  rw [C.id_comp]
  exact C.eval_curry f

private theorem curry_uncurry {C : CartClosedEqCat} {Z X Y : C.Obj}
    (g : C.Hom Z (C.exp X Y)) : C.curry (uncurry g) = g := by
  unfold uncurry prodMap
  rw [C.id_comp]
  exact C.curry_unique g

private theorem uncurry_comp {C : CartClosedEqCat} {W Z X Y : C.Obj}
    (g : C.Hom Z (C.exp X Y)) (h : C.Hom W Z) :
    uncurry (C.comp g h) = C.comp (uncurry g) (prodMap h (C.id X)) := by
  unfold uncurry
  rw [C.comp_assoc, prodMap_comp, C.id_comp]

private theorem curry_eq_of_uncurry {C : CartClosedEqCat} {Z X Y : C.Obj}
    {g₁ g₂ : C.Hom Z (C.exp X Y)} (h : uncurry g₁ = uncurry g₂) : g₁ = g₂ := by
  rw [← curry_uncurry g₁, ← curry_uncurry g₂, h]

private theorem uncurry_comp_mulPresLhs {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (g : C.Hom W (C.exp A.carrier B.carrier)) :
    uncurry (C.comp (mulPresLhs A B) g) =
      C.comp (uncurry g) (prodMap (C.id W) A.mul) := by
  rw [uncurry_comp]
  unfold mulPresLhs
  rw [uncurry_curry, C.comp_assoc, prodMap_comp, C.id_comp, C.comp_id]
  unfold uncurry
  rw [C.comp_assoc, prodMap_comp, C.comp_id, C.id_comp]

private theorem uncurry_comp_mulPresRhs {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (g : C.Hom W (C.exp A.carrier B.carrier)) :
    uncurry (C.comp (mulPresRhs A B) g) =
      convMor B
        (C.comp (uncurry g) (C.pair C.fst (C.comp C.fst C.snd)))
        (C.comp (uncurry g) (C.pair C.fst (C.comp C.snd C.snd))) := by
  rw [uncurry_comp]
  unfold mulPresRhs
  rw [uncurry_curry, convMor_comp]
  have h1 : C.comp (C.comp C.eval (C.pair C.fst (C.comp C.fst C.snd)))
      (prodMap g (C.id (C.prod A.carrier A.carrier))) =
      C.comp (uncurry g) (C.pair C.fst (C.comp C.fst C.snd)) := by
    unfold uncurry
    rw [C.comp_assoc, C.comp_assoc, pair_comp, prodMap_pair, C.id_comp]
    unfold prodMap
    rw [C.fst_pair, C.comp_assoc, C.snd_pair, C.id_comp]
  have h2 : C.comp (C.comp C.eval (C.pair C.fst (C.comp C.snd C.snd)))
      (prodMap g (C.id (C.prod A.carrier A.carrier))) =
      C.comp (uncurry g) (C.pair C.fst (C.comp C.snd C.snd)) := by
    unfold uncurry
    rw [C.comp_assoc, C.comp_assoc, pair_comp, prodMap_pair, C.id_comp]
    unfold prodMap
    rw [C.fst_pair, C.comp_assoc, C.snd_pair, C.id_comp]
  rw [h1, h2]

private theorem mulPres_eq_iff {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (g : C.Hom W (C.exp A.carrier B.carrier)) :
    C.comp (mulPresLhs A B) g = C.comp (mulPresRhs A B) g ↔
      C.comp (uncurry g) (prodMap (C.id W) A.mul) =
        convMor B
          (C.comp (uncurry g) (C.pair C.fst (C.comp C.fst C.snd)))
          (C.comp (uncurry g) (C.pair C.fst (C.comp C.snd C.snd))) := by
  constructor
  · intro h
    rw [← uncurry_comp_mulPresLhs A B g, ← uncurry_comp_mulPresRhs A B g, h]
  · intro h
    apply curry_eq_of_uncurry
    rw [uncurry_comp_mulPresLhs A B g, uncurry_comp_mulPresRhs A B g]
    exact h

/-! ## Section 3: Explicit construction of the internal hom object `internalHom A B` -/

private def mulExp {C : CartClosedEqCat} (A B : AbObj C) :
    C.Hom (C.prod (C.exp A.carrier B.carrier) (C.exp A.carrier B.carrier))
      (C.exp A.carrier B.carrier) :=
  C.curry (convMor B
    (C.comp C.eval (C.pair (C.comp C.fst C.fst) C.snd))
    (C.comp C.eval (C.pair (C.comp C.snd C.fst) C.snd)))

private def unitExp {C : CartClosedEqCat} (A B : AbObj C) :
    C.Hom C.term (C.exp A.carrier B.carrier) :=
  C.curry (C.comp B.unit (C.toTerm (C.prod C.term A.carrier)))

private def invExp {C : CartClosedEqCat} (A B : AbObj C) :
    C.Hom (C.exp A.carrier B.carrier) (C.exp A.carrier B.carrier) :=
  C.curry (C.comp B.inv C.eval)

private theorem uncurry_mulExp_pair {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (f g : C.Hom W (C.exp A.carrier B.carrier)) :
    uncurry (C.comp (mulExp A B) (C.pair f g)) = convMor B (uncurry f) (uncurry g) := by
  rw [uncurry_comp]
  unfold mulExp
  rw [uncurry_curry, convMor_comp]
  have h1 : C.comp (C.comp C.eval (C.pair (C.comp C.fst C.fst) C.snd))
      (prodMap (C.pair f g) (C.id A.carrier)) = uncurry f := by
    unfold uncurry prodMap
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, ← C.comp_assoc, C.fst_pair, C.snd_pair, C.id_comp]
  have h2 : C.comp (C.comp C.eval (C.pair (C.comp C.snd C.fst) C.snd))
      (prodMap (C.pair f g) (C.id A.carrier)) = uncurry g := by
    unfold uncurry prodMap
    rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, ← C.comp_assoc, C.snd_pair, C.snd_pair, C.id_comp]
  rw [h1, h2]

private theorem uncurry_unitExp_comp {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (h : C.Hom W C.term) :
    uncurry (C.comp (unitExp A B) h) = C.comp B.unit (C.toTerm (C.prod W A.carrier)) := by
  rw [uncurry_comp]
  unfold unitExp
  rw [uncurry_curry, C.comp_assoc,
      C.toTerm_unique (C.comp (C.toTerm (C.prod C.term A.carrier)) (prodMap h (C.id A.carrier)))
        (C.toTerm (C.prod W A.carrier))]

private theorem uncurry_invExp_comp {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (f : C.Hom W (C.exp A.carrier B.carrier)) :
    uncurry (C.comp (invExp A B) f) = C.comp B.inv (uncurry f) := by
  rw [uncurry_comp]
  unfold invExp
  rw [uncurry_curry, C.comp_assoc]
  rfl

private theorem mulExp_eq_cond {C : CartClosedEqCat} (A B : AbObj C) :
    let ι := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
    C.comp (mulPresLhs A B) (C.comp (mulExp A B) (prodMap ι ι)) =
      C.comp (mulPresRhs A B) (C.comp (mulExp A B) (prodMap ι ι)) := by
  intro ι
  rw [mulPres_eq_iff A B]
  have hp : prodMap ι ι = C.pair (C.comp ι C.fst) (C.comp ι C.snd) := rfl
  rw [hp, uncurry_mulExp_pair A B, convMor_comp, convMor_comp, convMor_comp]
  have hL1 := (mulPres_eq_iff A B (C.comp ι (C.fst (X := C.eqObj (mulPresLhs A B) (mulPresRhs A B))
      (Y := C.eqObj (mulPresLhs A B) (mulPresRhs A B))))).mp
    (by rw [← C.comp_assoc, ← C.comp_assoc, C.eq_cond])
  have hL2 := (mulPres_eq_iff A B (C.comp ι (C.snd (X := C.eqObj (mulPresLhs A B) (mulPresRhs A B))
      (Y := C.eqObj (mulPresLhs A B) (mulPresRhs A B))))).mp
    (by rw [← C.comp_assoc, ← C.comp_assoc, C.eq_cond])
  rw [hL1, hL2]
  exact convMor_interchange B _ _ _ _

private theorem unitExp_eq_cond {C : CartClosedEqCat} (A B : AbObj C) :
    C.comp (mulPresLhs A B) (unitExp A B) = C.comp (mulPresRhs A B) (unitExp A B) := by
  rw [mulPres_eq_iff A B]
  have hu : uncurry (unitExp A B) = C.comp B.unit (C.toTerm (C.prod C.term A.carrier)) :=
    uncurry_curry _
  rw [hu, C.comp_assoc, C.comp_assoc, C.comp_assoc]
  rw [C.toTerm_unique (C.comp (C.toTerm (C.prod C.term A.carrier)) (prodMap (C.id C.term) A.mul))
        (C.toTerm (C.prod C.term (C.prod A.carrier A.carrier)))]
  rw [C.toTerm_unique (C.comp (C.toTerm (C.prod C.term A.carrier)) (C.pair C.fst (C.comp C.fst C.snd)))
        (C.toTerm (C.prod C.term (C.prod A.carrier A.carrier)))]
  rw [C.toTerm_unique (C.comp (C.toTerm (C.prod C.term A.carrier)) (C.pair C.fst (C.comp C.snd C.snd)))
        (C.toTerm (C.prod C.term (C.prod A.carrier A.carrier)))]
  exact (convMor_unit_left B _).symm

private theorem invExp_eq_cond {C : CartClosedEqCat} (A B : AbObj C) :
    let ι := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
    C.comp (mulPresLhs A B) (C.comp (invExp A B) ι) =
      C.comp (mulPresRhs A B) (C.comp (invExp A B) ι) := by
  intro ι
  rw [mulPres_eq_iff A B, uncurry_invExp_comp A B, C.comp_assoc, C.comp_assoc, C.comp_assoc]
  have hcond : C.comp (uncurry ι) (prodMap (C.id (C.eqObj (mulPresLhs A B) (mulPresRhs A B))) A.mul) =
      convMor B
        (C.comp (uncurry ι) (C.pair C.fst (C.comp C.fst C.snd)))
        (C.comp (uncurry ι) (C.pair C.fst (C.comp C.snd C.snd))) :=
    (mulPres_eq_iff A B ι).mp (C.eq_cond (mulPresLhs A B) (mulPresRhs A B))
  rw [hcond]
  exact convMor_inv_mul B _ _

private def internalHom {C : CartClosedEqCat} (A B : AbObj C) : AbObj C where
  carrier := C.eqObj (mulPresLhs A B) (mulPresRhs A B)
  mul := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
    (C.comp (mulExp A B) (prodMap (C.eqIncl (mulPresLhs A B) (mulPresRhs A B))
      (C.eqIncl (mulPresLhs A B) (mulPresRhs A B))))
    (mulExp_eq_cond A B)
  unit := C.eqLift (mulPresLhs A B) (mulPresRhs A B) (unitExp A B) (unitExp_eq_cond A B)
  inv := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
    (C.comp (invExp A B) (C.eqIncl (mulPresLhs A B) (mulPresRhs A B)))
    (invExp_eq_cond A B)
  mul_assoc := by
    let ι := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
    let m := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
      (C.comp (mulExp A B) (prodMap ι ι)) (mulExp_eq_cond A B)
    have hm : C.comp ι m = C.comp (mulExp A B) (prodMap ι ι) := C.eqIncl_eqLift _ _ _ _
    apply C.eqLift_unique (mulPresLhs A B) (mulPresRhs A B)
    apply curry_eq_of_uncurry
    have hL : uncurry (C.comp ι (C.comp m (prodMap m (C.id _)))) =
        convMor B (convMor B (uncurry (C.comp ι (C.comp C.fst C.fst)))
          (uncurry (C.comp ι (C.comp C.snd C.fst)))) (uncurry (C.comp ι C.snd)) := by
      rw [← C.comp_assoc, hm, C.comp_assoc, prodMap_comp, hm, C.comp_id]
      have hp : prodMap (C.comp (mulExp A B) (prodMap ι ι)) ι =
          C.pair (C.comp (mulExp A B) (C.pair (C.comp ι (C.comp C.fst C.fst))
            (C.comp ι (C.comp C.snd C.fst)))) (C.comp ι C.snd) := by
        unfold prodMap
        rw [C.comp_assoc, pair_comp, C.comp_assoc, C.comp_assoc]
      rw [hp, uncurry_mulExp_pair A B, uncurry_mulExp_pair A B]
    have hR : uncurry (C.comp ι (C.comp m (C.comp (prodMap (C.id _) m) (assocProd _ _ _)))) =
        convMor B (uncurry (C.comp ι (C.comp C.fst C.fst)))
          (convMor B (uncurry (C.comp ι (C.comp C.snd C.fst))) (uncurry (C.comp ι C.snd))) := by
      rw [← C.comp_assoc, hm, C.comp_assoc, ← C.comp_assoc (prodMap ι ι), prodMap_comp, C.comp_id, hm]
      have hp : C.comp (prodMap ι (C.comp (mulExp A B) (prodMap ι ι))) (assocProd _ _ _) =
          C.pair (C.comp ι (C.comp C.fst C.fst))
            (C.comp (mulExp A B) (C.pair (C.comp ι (C.comp C.snd C.fst)) (C.comp ι C.snd))) := by
        unfold assocProd
        rw [prodMap_pair, C.comp_assoc, prodMap_pair]
      rw [hp, uncurry_mulExp_pair A B, uncurry_mulExp_pair A B]
    exact hL.trans ((convMor_assoc B _ _ _).trans hR.symm)
  mul_comm := by
    let ι := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
    let m := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
      (C.comp (mulExp A B) (prodMap ι ι)) (mulExp_eq_cond A B)
    have hm : C.comp ι m = C.comp (mulExp A B) (prodMap ι ι) := C.eqIncl_eqLift _ _ _ _
    apply C.eqLift_unique (mulPresLhs A B) (mulPresRhs A B)
    apply curry_eq_of_uncurry
    rw [← C.comp_assoc, hm, C.comp_assoc]
    have hp1 : C.comp (prodMap ι ι) (swap _ _) = C.pair (C.comp ι C.snd) (C.comp ι C.fst) := by
      unfold swap
      exact prodMap_pair ι ι C.snd C.fst
    have hp2 : prodMap ι ι = C.pair (C.comp ι C.fst) (C.comp ι C.snd) := rfl
    rw [hp1, hp2, uncurry_mulExp_pair A B, uncurry_mulExp_pair A B]
    exact convMor_comm B _ _
  mul_unit_left := by
    let ι := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
    let m := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
      (C.comp (mulExp A B) (prodMap ι ι)) (mulExp_eq_cond A B)
    let u := C.eqLift (mulPresLhs A B) (mulPresRhs A B) (unitExp A B) (unitExp_eq_cond A B)
    have hm : C.comp ι m = C.comp (mulExp A B) (prodMap ι ι) := C.eqIncl_eqLift _ _ _ _
    have hu : C.comp ι u = unitExp A B := C.eqIncl_eqLift _ _ _ _
    apply C.eqLift_unique (mulPresLhs A B) (mulPresRhs A B)
    apply curry_eq_of_uncurry
    rw [← C.comp_assoc, hm, C.comp_assoc, prodMap_pair, ← C.comp_assoc, hu, C.comp_id]
    exact (uncurry_mulExp_pair A B (C.comp (unitExp A B) (C.toTerm _)) ι).trans
      ((congrArg (fun k => convMor B k (uncurry ι)) (uncurry_unitExp_comp A B _)).trans
        (convMor_unit_left B (uncurry ι)))
  mul_inv_left := by
    let ι := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)
    let m := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
      (C.comp (mulExp A B) (prodMap ι ι)) (mulExp_eq_cond A B)
    let u := C.eqLift (mulPresLhs A B) (mulPresRhs A B) (unitExp A B) (unitExp_eq_cond A B)
    let iv := C.eqLift (mulPresLhs A B) (mulPresRhs A B)
      (C.comp (invExp A B) ι) (invExp_eq_cond A B)
    have hm : C.comp ι m = C.comp (mulExp A B) (prodMap ι ι) := C.eqIncl_eqLift _ _ _ _
    have hu : C.comp ι u = unitExp A B := C.eqIncl_eqLift _ _ _ _
    have hiv : C.comp ι iv = C.comp (invExp A B) ι := C.eqIncl_eqLift _ _ _ _
    apply C.eqLift_unique (mulPresLhs A B) (mulPresRhs A B)
    apply curry_eq_of_uncurry
    rw [← C.comp_assoc, hm, C.comp_assoc, prodMap_pair, hiv, C.comp_id,
        ← C.comp_assoc, hu]
    rw [uncurry_mulExp_pair A B, uncurry_invExp_comp A B, uncurry_unitExp_comp A B]
    exact convMor_inv_left B _

private def ihIncl {C : CartClosedEqCat} (A B : AbObj C) :
    C.Hom (internalHom A B).carrier (C.exp A.carrier B.carrier) :=
  C.eqIncl (mulPresLhs A B) (mulPresRhs A B)

private theorem ihCond {C : CartClosedEqCat} (A B : AbObj C) :
    C.comp (mulPresLhs A B) (ihIncl A B) = C.comp (mulPresRhs A B) (ihIncl A B) :=
  C.eq_cond (mulPresLhs A B) (mulPresRhs A B)

private def ihLift {C : CartClosedEqCat} {W : C.Obj} (A B : AbObj C)
    (h : C.Hom W (C.exp A.carrier B.carrier))
    (heq : C.comp (mulPresLhs A B) h = C.comp (mulPresRhs A B) h) :
    C.Hom W (internalHom A B).carrier :=
  C.eqLift (mulPresLhs A B) (mulPresRhs A B) h heq

private theorem ihIncl_lift {C : CartClosedEqCat} {W : C.Obj} (A B : AbObj C)
    (h : C.Hom W (C.exp A.carrier B.carrier))
    (heq : C.comp (mulPresLhs A B) h = C.comp (mulPresRhs A B) h) :
    C.comp (ihIncl A B) (ihLift A B h heq) = h :=
  C.eqIncl_eqLift (mulPresLhs A B) (mulPresRhs A B) h heq

private theorem ihLift_unique {C : CartClosedEqCat} {W : C.Obj} (A B : AbObj C)
    {u v : C.Hom W (internalHom A B).carrier}
    (h : C.comp (ihIncl A B) u = C.comp (ihIncl A B) v) : u = v :=
  C.eqLift_unique (mulPresLhs A B) (mulPresRhs A B) u v h

private theorem ihIncl_mul {C : CartClosedEqCat} (A B : AbObj C) :
    C.comp (ihIncl A B) (internalHom A B).mul =
      C.comp (mulExp A B) (prodMap (ihIncl A B) (ihIncl A B)) :=
  C.eqIncl_eqLift (mulPresLhs A B) (mulPresRhs A B) _ (mulExp_eq_cond A B)

private theorem uncurry_incl_conv {C : CartClosedEqCat} {W : C.Obj}
    (A B : AbObj C) (f g : C.Hom W (internalHom A B).carrier) :
    uncurry (C.comp (ihIncl A B) (convMor (internalHom A B) f g)) =
      convMor B
        (uncurry (C.comp (ihIncl A B) f))
        (uncurry (C.comp (ihIncl A B) g)) := by
  unfold convMor
  rw [← C.comp_assoc, ihIncl_mul A B, C.comp_assoc, prodMap_pair]
  exact uncurry_mulExp_pair A B _ _

/-! ## Section 4: Goerss tensor-hom adjunction, grouplikes, and `k[ℤ]` unit -/

private theorem abHom_ext {C : CartClosedEqCat} {A B : AbObj C}
    {f g : AbHom A B} (h : f.toHom = g.toHom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem bilinMap_ext {C : CartClosedEqCat} {A B D : AbObj C}
    {φ ψ : BilinMap A B D} (h : φ.toHom = ψ.toHom) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

private def toBilinHom {C : CartClosedEqCat} (A B D : AbObj C)
    (f : AbHom D (internalHom A B)) : BilinMap D A B where
  toHom := uncurry (C.comp (ihIncl A B) f.toHom)
  bilin_left := by
    rw [← uncurry_comp, C.comp_assoc, f.map_mul]
    have hm : C.comp (ihIncl A B) (C.comp (internalHom A B).mul (prodMap f.toHom f.toHom)) =
        C.comp (mulExp A B) (C.pair (C.comp (ihIncl A B) (C.comp f.toHom C.fst))
          (C.comp (ihIncl A B) (C.comp f.toHom C.snd))) := by
      rw [← C.comp_assoc, ihIncl_mul A B, C.comp_assoc, prodMap_comp]
      unfold prodMap
      rw [C.comp_assoc, C.comp_assoc]
    rw [hm, uncurry_mulExp_pair A B]
    have h1 : uncurry (C.comp (ihIncl A B) (C.comp f.toHom (C.fst (X := D.carrier) (Y := D.carrier)))) =
        C.comp (uncurry (C.comp (ihIncl A B) f.toHom)) (C.pair (C.comp C.fst C.fst) C.snd) := by
      rw [← C.comp_assoc, uncurry_comp]
      unfold prodMap
      rw [C.id_comp]
    have h2 : uncurry (C.comp (ihIncl A B) (C.comp f.toHom (C.snd (X := D.carrier) (Y := D.carrier)))) =
        C.comp (uncurry (C.comp (ihIncl A B) f.toHom)) (C.pair (C.comp C.snd C.fst) C.snd) := by
      rw [← C.comp_assoc, uncurry_comp]
      unfold prodMap
      rw [C.id_comp]
    rw [h1, h2]
  bilin_right := by
    have heq : C.comp (mulPresLhs A B) (C.comp (ihIncl A B) f.toHom) =
        C.comp (mulPresRhs A B) (C.comp (ihIncl A B) f.toHom) := by
      rw [← C.comp_assoc, ← C.comp_assoc, ihCond A B]
    exact (mulPres_eq_iff A B (C.comp (ihIncl A B) f.toHom)).mp heq

private def ofBilinHom {C : CartClosedEqCat} (A B D : AbObj C)
    (φ : BilinMap D A B) : AbHom D (internalHom A B) where
  toHom := ihLift A B (C.curry φ.toHom)
    ((mulPres_eq_iff A B (C.curry φ.toHom)).mpr (by rw [uncurry_curry]; exact φ.bilin_right))
  map_mul := by
    apply ihLift_unique A B
    apply curry_eq_of_uncurry
    rw [← C.comp_assoc, ihIncl_lift, ← C.comp_assoc, ihIncl_mul A B, C.comp_assoc,
        prodMap_comp, ihIncl_lift, uncurry_comp, uncurry_curry, φ.bilin_left]
    have hp : prodMap (C.curry φ.toHom) (C.curry φ.toHom) =
        C.pair (C.comp (C.curry φ.toHom) C.fst) (C.comp (C.curry φ.toHom) C.snd) := rfl
    rw [hp, uncurry_mulExp_pair A B]
    have h1 : uncurry (C.comp (C.curry φ.toHom) (C.fst (X := D.carrier) (Y := D.carrier))) =
        C.comp φ.toHom (C.pair (C.comp C.fst C.fst) C.snd) := by
      rw [uncurry_comp, uncurry_curry]
      unfold prodMap
      rw [C.id_comp]
    have h2 : uncurry (C.comp (C.curry φ.toHom) (C.snd (X := D.carrier) (Y := D.carrier))) =
        C.comp φ.toHom (C.pair (C.comp C.snd C.fst) C.snd) := by
      rw [uncurry_comp, uncurry_curry]
      unfold prodMap
      rw [C.id_comp]
    rw [h1, h2]

private theorem ofBilin_toBilin {C : CartClosedEqCat} (A B D : AbObj C)
    (f : AbHom D (internalHom A B)) :
    ofBilinHom A B D (toBilinHom A B D f) = f := by
  apply abHom_ext
  apply ihLift_unique A B
  exact (ihIncl_lift A B (C.curry (toBilinHom A B D f).toHom) _).trans
    (curry_uncurry (C.comp (ihIncl A B) f.toHom))

private theorem toBilin_ofBilin {C : CartClosedEqCat} (A B D : AbObj C)
    (φ : BilinMap D A B) :
    toBilinHom A B D (ofBilinHom A B D φ) = φ := by
  apply bilinMap_ext
  change uncurry (C.comp (ihIncl A B) (ihLift A B (C.curry φ.toHom) _)) = φ.toHom
  rw [ihIncl_lift, uncurry_curry]

private theorem toBilin_conv {C : CartClosedEqCat} (A B D : AbObj C)
    (f₁ f₂ f₁₂ : AbHom D (internalHom A B))
    (h12 : f₁₂.toHom = convMor (internalHom A B) f₁.toHom f₂.toHom) :
    (toBilinHom A B D f₁₂).toHom =
      convMor B (toBilinHom A B D f₁).toHom (toBilinHom A B D f₂).toHom := by
  change uncurry (C.comp (ihIncl A B) f₁₂.toHom) = _
  rw [h12]
  exact uncurry_incl_conv A B f₁.toHom f₂.toHom

private def glToHomMap {C : CartClosedEqCat} (A B : AbObj C)
    (g : Grouplike (internalHom A B)) : AbHom A B where
  toHom := C.comp (uncurry (C.comp (ihIncl A B) g))
    (C.pair (C.toTerm A.carrier) (C.id A.carrier))
  map_mul := by
    have hcond : C.comp (uncurry (C.comp (ihIncl A B) g)) (prodMap (C.id C.term) A.mul) =
        convMor B
          (C.comp (uncurry (C.comp (ihIncl A B) g)) (C.pair C.fst (C.comp C.fst C.snd)))
          (C.comp (uncurry (C.comp (ihIncl A B) g)) (C.pair C.fst (C.comp C.snd C.snd))) := by
      apply (mulPres_eq_iff A B (C.comp (ihIncl A B) g)).mp
      rw [← C.comp_assoc, ← C.comp_assoc, ihCond A B]
    have hL : C.comp (C.pair (C.toTerm A.carrier) (C.id A.carrier)) A.mul =
        C.comp (prodMap (C.id C.term) A.mul)
          (C.pair (C.toTerm (C.prod A.carrier A.carrier)) (C.id (C.prod A.carrier A.carrier))) := by
      rw [pair_comp, prodMap_pair, C.id_comp, C.id_comp, C.comp_id,
          C.toTerm_unique (C.comp (C.toTerm A.carrier) A.mul) (C.toTerm (C.prod A.carrier A.carrier))]
    rw [C.comp_assoc, hL, ← C.comp_assoc, hcond, convMor_comp]
    have h1 : C.comp (C.comp (uncurry (C.comp (ihIncl A B) g)) (C.pair C.fst (C.comp C.fst C.snd)))
        (C.pair (C.toTerm (C.prod A.carrier A.carrier)) (C.id (C.prod A.carrier A.carrier))) =
        C.comp (C.comp (uncurry (C.comp (ihIncl A B) g)) (C.pair (C.toTerm A.carrier) (C.id A.carrier))) C.fst := by
      rw [C.comp_assoc, C.comp_assoc, pair_comp, C.fst_pair, C.comp_assoc, C.snd_pair, C.comp_id,
          pair_comp, C.id_comp,
          C.toTerm_unique (C.comp (C.toTerm A.carrier) C.fst) (C.toTerm (C.prod A.carrier A.carrier))]
    have h2 : C.comp (C.comp (uncurry (C.comp (ihIncl A B) g)) (C.pair C.fst (C.comp C.snd C.snd)))
        (C.pair (C.toTerm (C.prod A.carrier A.carrier)) (C.id (C.prod A.carrier A.carrier))) =
        C.comp (C.comp (uncurry (C.comp (ihIncl A B) g)) (C.pair (C.toTerm A.carrier) (C.id A.carrier))) C.snd := by
      rw [C.comp_assoc, C.comp_assoc, pair_comp, C.fst_pair, C.comp_assoc, C.snd_pair, C.comp_id,
          pair_comp, C.id_comp,
          C.toTerm_unique (C.comp (C.toTerm A.carrier) C.snd) (C.toTerm (C.prod A.carrier A.carrier))]
    rw [h1, h2]
    rfl

private def homToGlMap {C : CartClosedEqCat} (A B : AbObj C)
    (f : AbHom A B) : Grouplike (internalHom A B) :=
  ihLift A B (C.curry (C.comp f.toHom C.snd))
    ((mulPres_eq_iff A B (C.curry (C.comp f.toHom C.snd))).mpr (by
      rw [uncurry_curry, C.comp_assoc]
      have hs : C.comp C.snd (prodMap (C.id C.term) A.mul) = C.comp A.mul C.snd := by
        unfold prodMap; rw [C.snd_pair]
      rw [hs, ← C.comp_assoc, f.map_mul, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          C.snd_pair, C.snd_pair]
      unfold convMor prodMap
      rw [pair_comp, C.comp_assoc, C.comp_assoc]))

private theorem homToGl_glToHom {C : CartClosedEqCat} (A B : AbObj C)
    (g : Grouplike (internalHom A B)) :
    homToGlMap A B (glToHomMap A B g) = g := by
  apply ihLift_unique A B
  unfold homToGlMap
  rw [ihIncl_lift]
  apply curry_eq_of_uncurry
  rw [uncurry_curry]
  change C.comp (C.comp (uncurry (C.comp (ihIncl A B) g))
      (C.pair (C.toTerm A.carrier) (C.id A.carrier))) C.snd = _
  have hid : C.pair (C.fst (X := C.term) (Y := A.carrier)) C.snd =
      C.id (C.prod C.term A.carrier) := by
    have h1 := C.pair_unique (C.id (C.prod C.term A.carrier))
    rw [C.comp_id, C.comp_id] at h1
    exact h1
  rw [C.comp_assoc, pair_comp, C.id_comp,
      C.toTerm_unique (C.comp (C.toTerm A.carrier) C.snd) C.fst,
      hid, C.comp_id]

private theorem glToHom_homToGl {C : CartClosedEqCat} (A B : AbObj C)
    (f : AbHom A B) :
    glToHomMap A B (homToGlMap A B f) = f := by
  apply abHom_ext
  change C.comp (uncurry (C.comp (ihIncl A B) (ihLift A B (C.curry (C.comp f.toHom C.snd)) _)))
      (C.pair (C.toTerm A.carrier) (C.id A.carrier)) = f.toHom
  rw [ihIncl_lift, uncurry_curry, C.comp_assoc, C.snd_pair, C.comp_id]

private theorem glToHom_mul {C : CartClosedEqCat} (A B : AbObj C)
    (g₁ g₂ : Grouplike (internalHom A B)) :
    (glToHomMap A B (grouplikeMul (internalHom A B) g₁ g₂)).toHom =
      convMor B (glToHomMap A B g₁).toHom (glToHomMap A B g₂).toHom := by
  change C.comp (uncurry (C.comp (ihIncl A B) (convMor (internalHom A B) g₁ g₂)))
      (C.pair (C.toTerm A.carrier) (C.id A.carrier)) = _
  rw [uncurry_incl_conv A B g₁ g₂, convMor_comp]
  rfl

private theorem groupRing_hom_bij {C : CartClosedEqCat} (A B : AbObj C) (U : GroupRingUnit C) :
    ∃ (uHToHom : AbHom U.obj (internalHom A B) → AbHom A B)
      (homToUH : AbHom A B → AbHom U.obj (internalHom A B)),
      (∀ u : AbHom U.obj (internalHom A B), homToUH (uHToHom u) = u) ∧
      (∀ f : AbHom A B, uHToHom (homToUH f) = f) ∧
      (∀ (u₁ u₂ u₁₂ : AbHom U.obj (internalHom A B)),
        u₁₂.toHom = convMor (internalHom A B) u₁.toHom u₂.toHom →
        (uHToHom u₁₂).toHom = convMor B (uHToHom u₁).toHom (uHToHom u₂).toHom) := by
  refine ⟨fun u => glToHomMap A B (U.toGrouplike u),
          fun f => U.fromGrouplike (homToGlMap A B f), ?_, ?_, ?_⟩
  · intro u
    dsimp only
    rw [homToGl_glToHom, U.left_inv]
  · intro f
    dsimp only
    rw [U.right_inv, glToHom_homToGl]
  · intro u₁ u₂ u₁₂ h12
    have hgl : U.toGrouplike u₁₂ = grouplikeMul (internalHom A B) (U.toGrouplike u₁) (U.toGrouplike u₂) := by
      rw [U.toGrouplike_def, U.toGrouplike_def, U.toGrouplike_def, h12, convMor_comp]
      rfl
    dsimp only
    rw [hgl]
    exact glToHom_mul A B (U.toGrouplike u₁) (U.toGrouplike u₂)

private theorem groupRing_bilin_bij {C : CartClosedEqCat} (A B : AbObj C) (U : GroupRingUnit C) :
    ∃ (uToHom : BilinMap U.obj A B → AbHom A B)
      (homToU : AbHom A B → BilinMap U.obj A B),
      (∀ φ : BilinMap U.obj A B, homToU (uToHom φ) = φ) ∧
      (∀ f : AbHom A B, uToHom (homToU f) = f) ∧
      (∀ (φ₁ φ₂ φ₁₂ : BilinMap U.obj A B),
        φ₁₂.toHom = convMor B φ₁.toHom φ₂.toHom →
        (uToHom φ₁₂).toHom = convMor B (uToHom φ₁).toHom (uToHom φ₂).toHom) := by
  refine ⟨fun φ => glToHomMap A B (U.toGrouplike (ofBilinHom A B U.obj φ)),
          fun f => toBilinHom A B U.obj (U.fromGrouplike (homToGlMap A B f)), ?_, ?_, ?_⟩
  · intro φ
    dsimp only
    rw [homToGl_glToHom, U.left_inv, toBilin_ofBilin]
  · intro f
    dsimp only
    rw [ofBilin_toBilin, U.right_inv, glToHom_homToGl]
  · intro φ₁ φ₂ φ₁₂ h12
    have hoff : (ofBilinHom A B U.obj φ₁₂).toHom =
        convMor (internalHom A B) (ofBilinHom A B U.obj φ₁).toHom (ofBilinHom A B U.obj φ₂).toHom := by
      apply ihLift_unique A B
      apply curry_eq_of_uncurry
      rw [uncurry_incl_conv A B]
      change uncurry (C.comp (ihIncl A B) (ihLift A B (C.curry φ₁₂.toHom) _)) =
        convMor B (uncurry (C.comp (ihIncl A B) (ihLift A B (C.curry φ₁.toHom) _)))
          (uncurry (C.comp (ihIncl A B) (ihLift A B (C.curry φ₂.toHom) _)))
      rw [ihIncl_lift, ihIncl_lift, ihIncl_lift,
          uncurry_curry, uncurry_curry, uncurry_curry]
      exact h12
    have hgl : U.toGrouplike (ofBilinHom A B U.obj φ₁₂) =
        grouplikeMul (internalHom A B)
          (U.toGrouplike (ofBilinHom A B U.obj φ₁))
          (U.toGrouplike (ofBilinHom A B U.obj φ₂)) := by
      rw [U.toGrouplike_def, U.toGrouplike_def, U.toGrouplike_def, hoff, convMor_comp]
      rfl
    dsimp only
    rw [hgl]
    exact glToHom_mul A B _ _

/-! ## Section 5: Final solution -/

theorem OMA.solution : type_of% @OMA.S_mo_56197.main :=
  fun _ A B =>
    ⟨internalHom A B, rfl,
     fun D => ⟨toBilinHom A B D, ofBilinHom A B D,
       ofBilin_toBilin A B D, toBilin_ofBilin A B D, toBilin_conv A B D⟩,
     ⟨glToHomMap A B, homToGlMap A B,
       homToGl_glToHom A B, glToHom_homToGl A B, glToHom_mul A B⟩,
     fun U => ⟨groupRing_bilin_bij A B U, groupRing_hom_bij A B U⟩⟩
