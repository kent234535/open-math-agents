import OMAStatements.S_mo_272765

open OMA.S_mo_272765

/-! ### Part 1: Transport & Coherence Helpers for `IndexedSheaves` -/

private theorem eqHom_rfl {C : Cat} {A B : C.Obj} (f : C.Hom A B) :
    eqHom (rfl : A = A) (rfl : B = B) f = f := rfl

private theorem inv_of_eqHom_id {C : Cat} {A B M : C.Obj} (h : B = A)
    (a : C.Hom M B) (ai : C.Hom B M) (g : C.Hom A M) (gi : C.Hom M A)
    (hai : C.comp ai a = C.id M) (hgi : C.comp gi g = C.id A)
    (hag : C.comp a g = eqHom h rfl (C.id B)) :
    C.comp gi ai = eqHom rfl h (C.id B) := by
  subst h
  rw [eqHom_rfl] at hag ⊢
  calc
    C.comp gi ai
        = C.comp (C.comp gi ai) (C.comp a g) := by rw [hag, C.comp_id]
    _   = C.comp gi (C.comp (C.comp ai a) g) := by
          rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc ai]
    _   = C.id B := by rw [hai, C.id_comp, hgi]

private theorem inv_of_eqHom_assoc {C : Cat} {A1 A2 M1 M2 D : C.Obj} (h : A2 = A1)
    (a1 : C.Hom M1 D) (a1i : C.Hom D M1)
    (a2 : C.Hom A2 M1) (a2i : C.Hom M1 A2)
    (b1 : C.Hom M2 D) (b1i : C.Hom D M2)
    (b2 : C.Hom A1 M2) (b2i : C.Hom M2 A1)
    (ha1 : C.comp a1 a1i = C.id D) (ha2 : C.comp a2 a2i = C.id M1)
    (hb1 : C.comp b1i b1 = C.id M2) (hb2 : C.comp b2i b2 = C.id A1)
    (hcomm : C.comp a1 a2 = C.comp b1 (C.comp b2 (eqHom h.symm rfl (C.id A1)))) :
    C.comp b2i b1i = C.comp (eqHom rfl h (C.id A2)) (C.comp a2i a1i) := by
  subst h
  rw [eqHom_rfl, C.comp_id] at hcomm
  rw [eqHom_rfl, C.id_comp]
  calc
    C.comp b2i b1i
        = C.comp (C.comp b2i b1i) (C.comp (C.comp a1 a2) (C.comp a2i a1i)) := by
          rw [C.comp_assoc a1, ← C.comp_assoc a2, ha2, C.id_comp, ha1, C.comp_id]
    _   = C.comp (C.comp b2i b1i) (C.comp (C.comp b1 b2) (C.comp a2i a1i)) := by
          rw [hcomm]
    _   = C.comp (C.comp b2i (C.comp (C.comp b1i b1) b2)) (C.comp a2i a1i) := by
          rw [← C.comp_assoc, C.comp_assoc b2i, ← C.comp_assoc b1i]
    _   = C.comp a2i a1i := by
          rw [hb1, C.id_comp, hb2, C.id_comp]

private theorem eqHom_cancel_right {C : Cat} {A B B' : C.Obj} (h : B = B')
    (u : C.Hom B' B) (f : C.Hom A B')
    (hu : u = eqHom rfl h.symm (C.id B')) :
    eqHom rfl h (C.comp u f) = f := by
  subst h
  rw [eqHom_rfl] at hu ⊢
  rw [hu, C.id_comp]

private theorem eqHom_cancel_left {C : Cat} {A A' B : C.Obj} (h : A = A')
    (u : C.Hom A A') (f : C.Hom A' B)
    (hu : u = eqHom h.symm rfl (C.id A')) :
    eqHom h rfl (C.comp f u) = f := by
  subst h
  rw [eqHom_rfl] at hu ⊢
  rw [hu, C.comp_id]

private theorem eqHom_eq_of_comp_id_right {C : Cat} {A B B' : C.Obj} (h : B = B')
    (u : C.Hom A B) (v : C.Hom A B')
    (huv : u = C.comp (eqHom rfl h.symm (C.id B')) v) :
    eqHom rfl h u = v := by
  subst h
  rw [eqHom_rfl, C.id_comp] at huv
  rw [eqHom_rfl, huv]

private theorem eqHom_eq_of_comp_id_left {C : Cat} {A A' B : C.Obj} (h : A = A')
    (u : C.Hom A B) (v : C.Hom A' B)
    (huv : v = C.comp u (eqHom h rfl (C.id A))) :
    eqHom h rfl u = v := by
  subst h
  rw [eqHom_rfl, C.comp_id] at huv
  rw [eqHom_rfl, huv]

private theorem pullIdInv_nat {B : Cat} (S : IndexedSheaves B) (X : B.Obj)
    {E F : (S.fiber X).Obj} (u : (S.fiber X).Hom E F) :
    (S.fiber X).comp (S.pullMap (B.id X) u) (S.pullIdInv X E) =
      (S.fiber X).comp (S.pullIdInv X F) u := by
  let C := S.fiber X
  calc
    C.comp (S.pullMap (B.id X) u) (S.pullIdInv X E)
        = C.comp (C.id _) (C.comp (S.pullMap (B.id X) u) (S.pullIdInv X E)) :=
          (C.id_comp _).symm
    _   = C.comp (C.comp (S.pullIdInv X F) (S.pullIdHom X F))
            (C.comp (S.pullMap (B.id X) u) (S.pullIdInv X E)) := by
          rw [S.pullId_inv_hom X F]
    _   = C.comp (S.pullIdInv X F)
            (C.comp (C.comp (S.pullIdHom X F) (S.pullMap (B.id X) u)) (S.pullIdInv X E)) := by
          rw [C.comp_assoc, C.comp_assoc]
    _   = C.comp (S.pullIdInv X F)
            (C.comp (C.comp u (S.pullIdHom X E)) (S.pullIdInv X E)) := by
          rw [← S.pullId_nat X u]
    _   = C.comp (S.pullIdInv X F) u := by
          rw [C.comp_assoc u, S.pullId_hom_inv X E, C.comp_id]

private theorem pullCompInv_nat {B : Cat} (S : IndexedSheaves B)
    {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y)
    {E F : (S.fiber Z).Obj} (u : (S.fiber Z).Hom E F) :
    (S.fiber X).comp (S.pullMap (B.comp g f) u) (S.pullCompInv g f E) =
      (S.fiber X).comp (S.pullCompInv g f F) (S.pullMap f (S.pullMap g u)) := by
  let C := S.fiber X
  calc
    C.comp (S.pullMap (B.comp g f) u) (S.pullCompInv g f E)
        = C.comp (C.id _) (C.comp (S.pullMap (B.comp g f) u) (S.pullCompInv g f E)) :=
          (C.id_comp _).symm
    _   = C.comp (C.comp (S.pullCompInv g f F) (S.pullCompHom g f F))
            (C.comp (S.pullMap (B.comp g f) u) (S.pullCompInv g f E)) := by
          rw [S.pullComp_inv_hom g f F]
    _   = C.comp (S.pullCompInv g f F)
            (C.comp (C.comp (S.pullCompHom g f F) (S.pullMap (B.comp g f) u))
              (S.pullCompInv g f E)) := by
          rw [C.comp_assoc, C.comp_assoc]
    _   = C.comp (S.pullCompInv g f F)
            (C.comp (C.comp (S.pullMap f (S.pullMap g u)) (S.pullCompHom g f E))
              (S.pullCompInv g f E)) := by
          rw [← S.pullComp_nat g f u]
    _   = C.comp (S.pullCompInv g f F) (S.pullMap f (S.pullMap g u)) := by
          rw [C.comp_assoc (S.pullMap f (S.pullMap g u)), S.pullComp_hom_inv g f E, C.comp_id]

private theorem pull_left_unit_inv {B : Cat} (S : IndexedSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj) :
    (S.fiber X).comp (S.pullCompInv (B.id Y) f F) (S.pullMap f (S.pullIdInv Y F)) =
      eqHom rfl (congrArg (fun k => S.pullObj k F) (B.id_comp f).symm)
        ((S.fiber X).id (S.pullObj f F)) :=
  inv_of_eqHom_id
    (congrArg (fun k => S.pullObj k F) (B.id_comp f).symm)
    (S.pullMap f (S.pullIdHom Y F))
    (S.pullMap f (S.pullIdInv Y F))
    (S.pullCompHom (B.id Y) f F)
    (S.pullCompInv (B.id Y) f F)
    (by rw [← S.pullMap_comp, S.pullId_inv_hom Y F, S.pullMap_id])
    (S.pullComp_inv_hom (B.id Y) f F)
    (S.pull_left_unit f F)

private theorem pull_right_unit_inv {B : Cat} (S : IndexedSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj) :
    (S.fiber X).comp (S.pullCompInv f (B.id X) F) (S.pullIdInv X (S.pullObj f F)) =
      eqHom rfl (congrArg (fun k => S.pullObj k F) (B.comp_id f).symm)
        ((S.fiber X).id (S.pullObj f F)) :=
  inv_of_eqHom_id
    (congrArg (fun k => S.pullObj k F) (B.comp_id f).symm)
    (S.pullIdHom X (S.pullObj f F))
    (S.pullIdInv X (S.pullObj f F))
    (S.pullCompHom f (B.id X) F)
    (S.pullCompInv f (B.id X) F)
    (S.pullId_inv_hom X (S.pullObj f F))
    (S.pullComp_inv_hom f (B.id X) F)
    (S.pull_right_unit f F)

private theorem pull_assoc_inv {B : Cat} (S : IndexedSheaves B)
    {W X Y Z : B.Obj} (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X) (E : (S.fiber Z).Obj) :
    (S.fiber W).comp (S.pullCompInv (B.comp h g) f E) (S.pullMap f (S.pullCompInv h g E)) =
      (S.fiber W).comp
        (eqHom rfl (congrArg (fun k => S.pullObj k E) (B.comp_assoc h g f).symm)
          ((S.fiber W).id (S.pullObj (B.comp h (B.comp g f)) E)))
        ((S.fiber W).comp (S.pullCompInv h (B.comp g f) E) (S.pullCompInv g f (S.pullObj h E))) :=
  inv_of_eqHom_assoc
    (congrArg (fun k => S.pullObj k E) (B.comp_assoc h g f).symm)
    (S.pullCompHom g f (S.pullObj h E))
    (S.pullCompInv g f (S.pullObj h E))
    (S.pullCompHom h (B.comp g f) E)
    (S.pullCompInv h (B.comp g f) E)
    (S.pullMap f (S.pullCompHom h g E))
    (S.pullMap f (S.pullCompInv h g E))
    (S.pullCompHom (B.comp h g) f E)
    (S.pullCompInv (B.comp h g) f E)
    (S.pullComp_hom_inv g f (S.pullObj h E))
    (S.pullComp_hom_inv h (B.comp g f) E)
    (by rw [← S.pullMap_comp, S.pullComp_inv_hom h g E, S.pullMap_id])
    (S.pullComp_inv_hom (B.comp h g) f E)
    (S.pull_assoc h g f E)

private theorem bunHom_ext {B : Cat} {S : IndexedSheaves B} {P Q : TotObj S}
    {m1 m2 : BunHom S P Q} (hf : m1.baseMap = m2.baseMap)
    (hfib : eqHom rfl (congrArg (fun k => S.pullObj k Q.sheaf) hf) m1.fiberMap = m2.fiberMap) :
    m1 = m2 := by
  cases m1 with
  | mk f1 θ1 =>
    cases m2 with
    | mk f2 θ2 =>
      dsimp only at hf hfib
      subst hf
      dsimp only [eqHom] at hfib
      subst hfib
      rfl

private theorem covPullHom_ext {B : Cat} {S : IndexedSheaves B} {P Q : TotObj S}
    {n1 n2 : CovPullHom S P Q} (hf : n1.baseMap = n2.baseMap)
    (hfib : eqHom (congrArg (fun k => S.pullObj k Q.sheaf) hf) rfl n1.pullMap = n2.pullMap) :
    n1 = n2 := by
  cases n1 with
  | mk f1 φ1 =>
    cases n2 with
    | mk f2 φ2 =>
      dsimp only at hf hfib
      subst hf
      dsimp only [eqHom] at hfib
      subst hfib
      rfl

/-! ### Part 2: Pillar 2 — Category `catBun` and Grothendieck Fibration -/

private def catBun {B : Cat} (S : IndexedSheaves B) : CatOn (TotObj S) (BunHom S) where
  id := fun P => ⟨B.id P.base, S.pullIdInv P.base P.sheaf⟩
  comp := fun {P Q R} m2 m1 =>
    ⟨B.comp m2.baseMap m1.baseMap,
      (S.fiber P.base).comp (S.pullCompInv m2.baseMap m1.baseMap R.sheaf)
        ((S.fiber P.base).comp (S.pullMap m1.baseMap m2.fiberMap) m1.fiberMap)⟩
  id_comp := fun {P Q} m => by
    apply bunHom_ext (B.id_comp m.baseMap)
    dsimp only
    rw [← (S.fiber P.base).comp_assoc]
    exact eqHom_cancel_right
      (congrArg (fun k => S.pullObj k Q.sheaf) (B.id_comp m.baseMap))
      ((S.fiber P.base).comp (S.pullCompInv (B.id Q.base) m.baseMap Q.sheaf)
        (S.pullMap m.baseMap (S.pullIdInv Q.base Q.sheaf)))
      m.fiberMap
      (pull_left_unit_inv S m.baseMap Q.sheaf)
  comp_id := fun {P Q} m => by
    apply bunHom_ext (B.comp_id m.baseMap)
    dsimp only
    rw [pullIdInv_nat S P.base m.fiberMap, ← (S.fiber P.base).comp_assoc]
    exact eqHom_cancel_right
      (congrArg (fun k => S.pullObj k Q.sheaf) (B.comp_id m.baseMap))
      ((S.fiber P.base).comp (S.pullCompInv m.baseMap (B.id P.base) Q.sheaf)
        (S.pullIdInv P.base (S.pullObj m.baseMap Q.sheaf)))
      m.fiberMap
      (pull_right_unit_inv S m.baseMap Q.sheaf)
  comp_assoc := fun {W X Y Z} m3 m2 m1 => by
    apply bunHom_ext (B.comp_assoc m3.baseMap m2.baseMap m1.baseMap)
    dsimp only
    let C := S.fiber W.base
    apply eqHom_eq_of_comp_id_right
      (congrArg (fun k => S.pullObj k Z.sheaf) (B.comp_assoc m3.baseMap m2.baseMap m1.baseMap))
    calc
      C.comp (S.pullCompInv (B.comp m3.baseMap m2.baseMap) m1.baseMap Z.sheaf)
          (C.comp (S.pullMap m1.baseMap
            ((S.fiber X.base).comp (S.pullCompInv m3.baseMap m2.baseMap Z.sheaf)
              ((S.fiber X.base).comp (S.pullMap m2.baseMap m3.fiberMap) m2.fiberMap)))
            m1.fiberMap)
          = C.comp
              (C.comp (S.pullCompInv (B.comp m3.baseMap m2.baseMap) m1.baseMap Z.sheaf)
                (S.pullMap m1.baseMap (S.pullCompInv m3.baseMap m2.baseMap Z.sheaf)))
              (C.comp (S.pullMap m1.baseMap (S.pullMap m2.baseMap m3.fiberMap))
                (C.comp (S.pullMap m1.baseMap m2.fiberMap) m1.fiberMap)) := by
            rw [S.pullMap_comp, S.pullMap_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
              ← C.comp_assoc (S.pullCompInv (B.comp m3.baseMap m2.baseMap) m1.baseMap Z.sheaf)]
      _   = C.comp
              (eqHom rfl (congrArg (fun k => S.pullObj k Z.sheaf)
                (B.comp_assoc m3.baseMap m2.baseMap m1.baseMap).symm)
                (C.id (S.pullObj (B.comp m3.baseMap (B.comp m2.baseMap m1.baseMap)) Z.sheaf)))
              (C.comp (S.pullCompInv m3.baseMap (B.comp m2.baseMap m1.baseMap) Z.sheaf)
                (C.comp (S.pullMap (B.comp m2.baseMap m1.baseMap) m3.fiberMap)
                  (C.comp (S.pullCompInv m2.baseMap m1.baseMap Y.sheaf)
                    (C.comp (S.pullMap m1.baseMap m2.fiberMap) m1.fiberMap)))) := by
            rw [pull_assoc_inv S m3.baseMap m2.baseMap m1.baseMap Z.sheaf,
              C.comp_assoc, C.comp_assoc,
              ← C.comp_assoc (S.pullCompInv m2.baseMap m1.baseMap (S.pullObj m3.baseMap Z.sheaf)),
              ← pullCompInv_nat S m2.baseMap m1.baseMap m3.fiberMap,
              C.comp_assoc (S.pullMap (B.comp m2.baseMap m1.baseMap) m3.fiberMap)]

private theorem bun_cartesian {B : Cat} (S : IndexedSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj) :
    IsCartesian (catBun S) TotObj.base (fun u => u.baseMap)
      (⟨f, (S.fiber X).id (S.pullObj f F)⟩ : BunHom S ⟨X, S.pullObj f F⟩ ⟨Y, F⟩) := by
  intro R k h hk
  dsimp only at hk
  let C := S.fiber R.base
  let m0 : BunHom S ⟨X, S.pullObj f F⟩ ⟨Y, F⟩ := ⟨f, (S.fiber X).id (S.pullObj f F)⟩
  let u : BunHom S R ⟨X, S.pullObj f F⟩ :=
    ⟨h, C.comp (S.pullCompHom f h F)
      (eqHom rfl (congrArg (fun a => S.pullObj a F) hk) k.fiberMap)⟩
  refine ⟨u, rfl, ?_, ?_⟩
  · apply bunHom_ext hk.symm
    cases k with
    | mk fk θk =>
      dsimp only [catBun, m0, u] at hk ⊢
      subst hk
      rw [eqHom_rfl, eqHom_rfl, S.pullMap_id, C.id_comp, ← C.comp_assoc,
        S.pullComp_inv_hom f h F, C.id_comp]
  · intro u' hu' hcomp
    dsimp only at hu'
    apply bunHom_ext hu'
    have hcomp_fib : eqHom rfl (congrArg (fun a => S.pullObj a F)
        ((congrArg (B.comp f) hu').trans hk.symm))
        ((catBun S).comp m0 u').fiberMap = k.fiberMap := by
      cases hcomp
      rfl
    cases u' with
    | mk fu' θu' =>
      dsimp only at hu' hcomp_fib ⊢
      subst hu'
      cases k with
      | mk fk θk =>
        dsimp only [catBun, m0, u] at hk hcomp_fib ⊢
        subst hk
        rw [eqHom_rfl, S.pullMap_id, C.id_comp] at hcomp_fib
        rw [eqHom_rfl, eqHom_rfl, ← hcomp_fib, ← C.comp_assoc,
          S.pullComp_hom_inv f fu' F, C.id_comp]

/-! ### Part 3: Pillar 1 — Category `catCov`, Adjunction Isomorphism `catCom ≅ catCov`, and Bifibration -/

private def catCov {B : Cat} (S : IndexedSheaves B) : CatOn (TotObj S) (CovPullHom S) where
  id := fun P => ⟨B.id P.base, S.pullIdHom P.base P.sheaf⟩
  comp := fun {P Q R} n2 n1 =>
    ⟨B.comp n2.baseMap n1.baseMap,
      (S.fiber P.base).comp n1.pullMap
        ((S.fiber P.base).comp (S.pullMap n1.baseMap n2.pullMap)
          (S.pullCompHom n2.baseMap n1.baseMap R.sheaf))⟩
  id_comp := fun {P Q} n => by
    apply covPullHom_ext (B.id_comp n.baseMap)
    dsimp only
    exact eqHom_cancel_left
      (congrArg (fun k => S.pullObj k Q.sheaf) (B.id_comp n.baseMap))
      ((S.fiber P.base).comp (S.pullMap n.baseMap (S.pullIdHom Q.base Q.sheaf))
        (S.pullCompHom (B.id Q.base) n.baseMap Q.sheaf))
      n.pullMap
      (S.pull_left_unit n.baseMap Q.sheaf)
  comp_id := fun {P Q} n => by
    apply covPullHom_ext (B.comp_id n.baseMap)
    dsimp only
    rw [← (S.fiber P.base).comp_assoc, ← S.pullId_nat P.base n.pullMap,
      (S.fiber P.base).comp_assoc]
    exact eqHom_cancel_left
      (congrArg (fun k => S.pullObj k Q.sheaf) (B.comp_id n.baseMap))
      ((S.fiber P.base).comp (S.pullIdHom P.base (S.pullObj n.baseMap Q.sheaf))
        (S.pullCompHom n.baseMap (B.id P.base) Q.sheaf))
      n.pullMap
      (S.pull_right_unit n.baseMap Q.sheaf)
  comp_assoc := fun {W X Y Z} n3 n2 n1 => by
    apply covPullHom_ext (B.comp_assoc n3.baseMap n2.baseMap n1.baseMap)
    dsimp only
    let C := S.fiber W.base
    apply eqHom_eq_of_comp_id_left
      (congrArg (fun k => S.pullObj k Z.sheaf) (B.comp_assoc n3.baseMap n2.baseMap n1.baseMap))
    rw [C.comp_assoc n1.pullMap, C.comp_assoc (S.pullMap n1.baseMap n2.pullMap)]
    calc
      C.comp n1.pullMap
          (C.comp (S.pullMap n1.baseMap n2.pullMap)
            (C.comp (S.pullCompHom n2.baseMap n1.baseMap Y.sheaf)
              (C.comp (S.pullMap (B.comp n2.baseMap n1.baseMap) n3.pullMap)
                (S.pullCompHom n3.baseMap (B.comp n2.baseMap n1.baseMap) Z.sheaf))))
          = C.comp n1.pullMap
              (C.comp (S.pullMap n1.baseMap n2.pullMap)
                (C.comp (S.pullMap n1.baseMap (S.pullMap n2.baseMap n3.pullMap))
                  (C.comp (S.pullCompHom n2.baseMap n1.baseMap (S.pullObj n3.baseMap Z.sheaf))
                    (S.pullCompHom n3.baseMap (B.comp n2.baseMap n1.baseMap) Z.sheaf)))) := by
            rw [← C.comp_assoc (S.pullCompHom n2.baseMap n1.baseMap Y.sheaf),
              ← S.pullComp_nat n2.baseMap n1.baseMap n3.pullMap, C.comp_assoc]
      _   = C.comp n1.pullMap
              (C.comp (S.pullMap n1.baseMap n2.pullMap)
                (C.comp (S.pullMap n1.baseMap (S.pullMap n2.baseMap n3.pullMap))
                  (C.comp (S.pullMap n1.baseMap (S.pullCompHom n3.baseMap n2.baseMap Z.sheaf))
                    (C.comp (S.pullCompHom (B.comp n3.baseMap n2.baseMap) n1.baseMap Z.sheaf)
                      (eqHom (congrArg (fun k => S.pullObj k Z.sheaf)
                        (B.comp_assoc n3.baseMap n2.baseMap n1.baseMap)) rfl
                        (C.id (S.pullObj (B.comp (B.comp n3.baseMap n2.baseMap) n1.baseMap) Z.sheaf))))))) := by
            rw [S.pull_assoc n3.baseMap n2.baseMap n1.baseMap Z.sheaf]
      _   = C.comp
              (C.comp n1.pullMap
                (C.comp (S.pullMap n1.baseMap
                  ((S.fiber X.base).comp n2.pullMap
                    ((S.fiber X.base).comp (S.pullMap n2.baseMap n3.pullMap)
                      (S.pullCompHom n3.baseMap n2.baseMap Z.sheaf))))
                  (S.pullCompHom (B.comp n3.baseMap n2.baseMap) n1.baseMap Z.sheaf)))
              (eqHom (congrArg (fun k => S.pullObj k Z.sheaf)
                (B.comp_assoc n3.baseMap n2.baseMap n1.baseMap)) rfl
                (C.id (S.pullObj (B.comp (B.comp n3.baseMap n2.baseMap) n1.baseMap) Z.sheaf))) := by
            simp only [C, S.pullMap_comp, (S.fiber W.base).comp_assoc]

private def comToCov {B : Cat} (S : IndexedAdjointSheaves B)
    {P Q : TotObj S.toIndexedSheaves} (m : ComHom S P Q) :
    CovPullHom S.toIndexedSheaves P Q :=
  ⟨m.baseMap, (S.fiber P.base).comp (S.adjCounit m.baseMap P.sheaf) (S.pullMap m.baseMap m.coMap)⟩

private def covToCom {B : Cat} (S : IndexedAdjointSheaves B)
    {P Q : TotObj S.toIndexedSheaves} (n : CovPullHom S.toIndexedSheaves P Q) :
    ComHom S P Q :=
  ⟨n.baseMap, (S.fiber Q.base).comp (S.pushMap n.baseMap n.pullMap) (S.adjUnit n.baseMap Q.sheaf)⟩

private theorem covToCom_comToCov {B : Cat} (S : IndexedAdjointSheaves B)
    {P Q : TotObj S.toIndexedSheaves} (m : ComHom S P Q) :
    covToCom S (comToCov S m) = m := by
  cases m with
  | mk f ψ =>
    dsimp only [covToCom, comToCov]
    congr 1
    rw [S.pushMap_comp, (S.fiber Q.base).comp_assoc, S.adjUnit_nat f ψ,
      ← (S.fiber Q.base).comp_assoc, S.adj_right_tri f P.sheaf, (S.fiber Q.base).id_comp]

private theorem comToCov_covToCom {B : Cat} (S : IndexedAdjointSheaves B)
    {P Q : TotObj S.toIndexedSheaves} (n : CovPullHom S.toIndexedSheaves P Q) :
    comToCov S (covToCom S n) = n := by
  cases n with
  | mk f φ =>
    dsimp only [covToCom, comToCov]
    congr 1
    rw [S.pullMap_comp, ← (S.fiber P.base).comp_assoc, ← S.adjCounit_nat f φ,
      (S.fiber P.base).comp_assoc, S.adj_left_tri f Q.sheaf, (S.fiber P.base).comp_id]

private def catCom {B : Cat} (S : IndexedAdjointSheaves B) :
    CatOn (TotObj S.toIndexedSheaves) (ComHom S) where
  id := fun P => covToCom S ((catCov S.toIndexedSheaves).id P)
  comp := fun m2 m1 =>
    covToCom S ((catCov S.toIndexedSheaves).comp (comToCov S m2) (comToCov S m1))
  id_comp := fun m => by
    rw [comToCov_covToCom, (catCov S.toIndexedSheaves).id_comp, covToCom_comToCov]
  comp_id := fun m => by
    rw [comToCov_covToCom, (catCov S.toIndexedSheaves).comp_id, covToCom_comToCov]
  comp_assoc := fun m3 m2 m1 => by
    rw [comToCov_covToCom, comToCov_covToCom, (catCov S.toIndexedSheaves).comp_assoc]

private theorem cov_cartesian {B : Cat} (S : IndexedSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj) :
    IsCartesian (catCov S) TotObj.base (fun u => u.baseMap)
      (⟨f, (S.fiber X).id (S.pullObj f F)⟩ : CovPullHom S ⟨X, S.pullObj f F⟩ ⟨Y, F⟩) := by
  intro R k h hk
  dsimp only at hk
  let C := S.fiber R.base
  let m0 : CovPullHom S ⟨X, S.pullObj f F⟩ ⟨Y, F⟩ := ⟨f, (S.fiber X).id (S.pullObj f F)⟩
  let u : CovPullHom S R ⟨X, S.pullObj f F⟩ :=
    ⟨h, C.comp (eqHom (congrArg (fun a => S.pullObj a F) hk) rfl k.pullMap)
      (S.pullCompInv f h F)⟩
  refine ⟨u, rfl, ?_, ?_⟩
  · apply covPullHom_ext hk.symm
    cases k with
    | mk fk φk =>
      dsimp only [catCov, m0, u] at hk ⊢
      subst hk
      rw [eqHom_rfl, eqHom_rfl, S.pullMap_id, C.id_comp, C.comp_assoc,
        S.pullComp_inv_hom f h F, C.comp_id]
  · intro u' hu' hcomp
    dsimp only at hu'
    apply covPullHom_ext hu'
    have hcomp_fib : eqHom (congrArg (fun a => S.pullObj a F)
        ((congrArg (B.comp f) hu').trans hk.symm)) rfl
        ((catCov S).comp m0 u').pullMap = k.pullMap := by
      cases hcomp
      rfl
    cases u' with
    | mk fu' φu' =>
      dsimp only at hu' hcomp_fib ⊢
      subst hu'
      cases k with
      | mk fk φk =>
        dsimp only [catCov, m0, u] at hk hcomp_fib ⊢
        subst hk
        rw [eqHom_rfl, S.pullMap_id, C.id_comp] at hcomp_fib
        rw [eqHom_rfl, eqHom_rfl, ← hcomp_fib, C.comp_assoc,
          S.pullComp_hom_inv f fu' F, C.comp_id]

private theorem cov_cocartesian {B : Cat} (S : IndexedAdjointSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (E : (S.fiber X).Obj) :
    IsCocartesian (catCov S.toIndexedSheaves) TotObj.base (fun u => u.baseMap)
      (⟨f, S.adjCounit f E⟩ : CovPullHom S.toIndexedSheaves ⟨X, E⟩ ⟨Y, S.pushObj f E⟩) := by
  intro R k h hk
  dsimp only at hk
  let CX := S.fiber X
  let CY := S.fiber Y
  let m0 : CovPullHom S.toIndexedSheaves ⟨X, E⟩ ⟨Y, S.pushObj f E⟩ := ⟨f, S.adjCounit f E⟩
  let kφ : CX.Hom (S.pullObj (B.comp h f) R.sheaf) E :=
    eqHom (congrArg (fun a => S.pullObj a R.sheaf) hk) rfl k.pullMap
  let u : CovPullHom S.toIndexedSheaves ⟨Y, S.pushObj f E⟩ R :=
    ⟨h, CY.comp (S.pushMap f (CX.comp kφ (S.pullCompInv h f R.sheaf)))
      (S.adjUnit f (S.pullObj h R.sheaf))⟩
  refine ⟨u, rfl, ?_, ?_⟩
  · apply covPullHom_ext hk.symm
    cases k with
    | mk fk φk =>
      dsimp only [catCov, m0, u, kφ] at hk ⊢
      subst hk
      rw [eqHom_rfl, eqHom_rfl, S.pullMap_comp]
      calc
        CX.comp (S.adjCounit f E)
            (CX.comp
              (CX.comp (S.pullMap f (S.pushMap f (CX.comp φk (S.pullCompInv h f R.sheaf))))
                (S.pullMap f (S.adjUnit f (S.pullObj h R.sheaf))))
              (S.pullCompHom h f R.sheaf))
            = CX.comp
                (CX.comp (CX.comp (S.adjCounit f E)
                  (S.pullMap f (S.pushMap f (CX.comp φk (S.pullCompInv h f R.sheaf)))))
                  (S.pullMap f (S.adjUnit f (S.pullObj h R.sheaf))))
                (S.pullCompHom h f R.sheaf) := by
              rw [← CX.comp_assoc (S.adjCounit f E), ← CX.comp_assoc (S.adjCounit f E)]
        _   = CX.comp
                (CX.comp (CX.comp (CX.comp φk (S.pullCompInv h f R.sheaf))
                  (S.adjCounit f (S.pullObj f (S.pullObj h R.sheaf))))
                  (S.pullMap f (S.adjUnit f (S.pullObj h R.sheaf))))
                (S.pullCompHom h f R.sheaf) := by
              rw [← S.adjCounit_nat f (CX.comp φk (S.pullCompInv h f R.sheaf))]
        _   = CX.comp
                (CX.comp (CX.comp φk (S.pullCompInv h f R.sheaf))
                  (CX.comp (S.adjCounit f (S.pullObj f (S.pullObj h R.sheaf)))
                    (S.pullMap f (S.adjUnit f (S.pullObj h R.sheaf)))))
                (S.pullCompHom h f R.sheaf) := by
              rw [CX.comp_assoc (CX.comp φk (S.pullCompInv h f R.sheaf))]
        _   = φk := by
              rw [S.adj_left_tri f (S.pullObj h R.sheaf), CX.comp_id,
                CX.comp_assoc φk, S.pullComp_inv_hom h f R.sheaf, CX.comp_id]
  · intro u' hu' hcomp
    dsimp only at hu'
    apply covPullHom_ext hu'
    have hcomp_fib : eqHom (congrArg (fun a => S.pullObj a R.sheaf)
        ((congrArg (fun a => B.comp a f) hu').trans hk.symm)) rfl
        ((catCov S.toIndexedSheaves).comp u' m0).pullMap = k.pullMap := by
      cases hcomp
      rfl
    cases u' with
    | mk fu' φu' =>
      dsimp only at hu' hcomp_fib ⊢
      subst hu'
      cases k with
      | mk fk φk =>
        dsimp only [catCov, m0, u, kφ] at hk hcomp_fib ⊢
        subst hk
        rw [eqHom_rfl] at hcomp_fib ⊢
        rw [eqHom_rfl, ← hcomp_fib, CX.comp_assoc (S.adjCounit f E),
          CX.comp_assoc (S.pullMap f φu'), S.pullComp_hom_inv fu' f R.sheaf, CX.comp_id,
          S.pushMap_comp, CY.comp_assoc, S.adjUnit_nat f φu',
          ← CY.comp_assoc, S.adj_right_tri f E, CY.id_comp]

private theorem com_cartesian {B : Cat} (S : IndexedAdjointSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj) :
    IsCartesian (catCom S) TotObj.base (fun u => u.baseMap)
      (covToCom S (⟨f, (S.fiber X).id (S.pullObj f F)⟩ :
        CovPullHom S.toIndexedSheaves ⟨X, S.pullObj f F⟩ ⟨Y, F⟩)) := by
  intro R k h hk
  have hcov := cov_cartesian S.toIndexedSheaves f F (comToCov S k) h hk
  rcases hcov with ⟨u, hub, huc, huniq⟩
  refine ⟨covToCom S u, hub, ?_, ?_⟩
  · dsimp only [catCom]
    rw [comToCov_covToCom, comToCov_covToCom, huc, covToCom_comToCov]
  · intro u' hu' hcomp
    have h1 : comToCov S u' = u := huniq (comToCov S u') hu' (by
      have h2 := congrArg (comToCov S) hcomp
      dsimp only [catCom] at h2
      rw [comToCov_covToCom, comToCov_covToCom] at h2
      exact h2)
    rw [← covToCom_comToCov S u', h1]

private theorem com_cocartesian {B : Cat} (S : IndexedAdjointSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (E : (S.fiber X).Obj) :
    IsCocartesian (catCom S) TotObj.base (fun u => u.baseMap)
      (covToCom S (⟨f, S.adjCounit f E⟩ :
        CovPullHom S.toIndexedSheaves ⟨X, E⟩ ⟨Y, S.pushObj f E⟩)) := by
  intro R k h hk
  have hcov := cov_cocartesian S f E (comToCov S k) h hk
  rcases hcov with ⟨u, hub, huc, huniq⟩
  refine ⟨covToCom S u, hub, ?_, ?_⟩
  · dsimp only [catCom]
    rw [comToCov_covToCom, comToCov_covToCom, huc, covToCom_comToCov]
  · intro u' hu' hcomp
    have h1 : comToCov S u' = u := huniq (comToCov S u') hu' (by
      have h2 := congrArg (comToCov S) hcomp
      dsimp only [catCom] at h2
      rw [comToCov_covToCom, comToCov_covToCom] at h2
      exact h2)
    rw [← covToCom_comToCov S u', h1]

/-! ### Part 4: Pillar 3 — Representability Criterion & Stalk-at-`∞` Counterexample -/

private theorem cocartesian_iff_rep {B : Cat} (S : IndexedSheaves B)
    {X Y : B.Obj} (f : B.Hom X Y) (E : (S.fiber X).Obj) :
    (∃ (L : (S.fiber Y).Obj) (η : (S.fiber X).Hom E (S.pullObj f L)),
      ∀ (F : (S.fiber Y).Obj) (θ : (S.fiber X).Hom E (S.pullObj f F)),
        ∃ (u : (S.fiber Y).Hom L F),
          (S.fiber X).comp (S.pullMap f u) η = θ ∧
          ∀ (u' : (S.fiber Y).Hom L F),
            (S.fiber X).comp (S.pullMap f u') η = θ → u' = u) ↔
    (∃ (L : (S.fiber Y).Obj) (η : (S.fiber X).Hom E (S.pullObj f L)),
      ∀ (Z : B.Obj) (F : (S.fiber Z).Obj) (h : B.Hom Y Z)
        (τ : (S.fiber X).Hom E (S.pullObj (B.comp h f) F)),
        ∃ (u : (S.fiber Y).Hom L (S.pullObj h F)),
          (S.fiber X).comp (S.pullCompInv h f F)
            ((S.fiber X).comp (S.pullMap f u) η) = τ ∧
          ∀ (u' : (S.fiber Y).Hom L (S.pullObj h F)),
            (S.fiber X).comp (S.pullCompInv h f F)
              ((S.fiber X).comp (S.pullMap f u') η) = τ → u' = u) := by
  let CX := S.fiber X
  let CY := S.fiber Y
  constructor
  · rintro ⟨L, η, hrep⟩
    refine ⟨L, η, fun Z F h τ => ?_⟩
    rcases hrep (S.pullObj h F) (CX.comp (S.pullCompHom h f F) τ) with ⟨u, hu, huniq⟩
    refine ⟨u, ?_, ?_⟩
    · rw [hu, ← CX.comp_assoc, S.pullComp_inv_hom h f F, CX.id_comp]
    · intro u' hu'
      apply huniq u'
      rw [← hu', ← CX.comp_assoc, S.pullComp_hom_inv h f F, CX.id_comp]
  · rintro ⟨L, η, hcoc⟩
    refine ⟨L, η, fun F θ => ?_⟩
    let τ : CX.Hom E (S.pullObj (B.comp (B.id Y) f) F) :=
      CX.comp (S.pullCompInv (B.id Y) f F) (CX.comp (S.pullMap f (S.pullIdInv Y F)) θ)
    rcases hcoc Y F (B.id Y) τ with ⟨u0, hu0, huniq0⟩
    refine ⟨CY.comp (S.pullIdHom Y F) u0, ?_, ?_⟩
    · have h1 : CX.comp (S.pullCompHom (B.id Y) f F)
          (CX.comp (S.pullCompInv (B.id Y) f F) (CX.comp (S.pullMap f u0) η)) =
          CX.comp (S.pullCompHom (B.id Y) f F) τ :=
        congrArg (CX.comp (S.pullCompHom (B.id Y) f F)) hu0
      rw [← CX.comp_assoc, S.pullComp_hom_inv (B.id Y) f F, CX.id_comp] at h1
      dsimp only [τ] at h1
      rw [← CX.comp_assoc, S.pullComp_hom_inv (B.id Y) f F, CX.id_comp] at h1
      rw [S.pullMap_comp, CX.comp_assoc, h1, ← CX.comp_assoc, ← S.pullMap_comp,
        S.pullId_hom_inv Y F, S.pullMap_id, CX.id_comp]
    · intro u' hu'
      have hu0' : CY.comp (S.pullIdInv Y F) u' = u0 := by
        apply huniq0 (CY.comp (S.pullIdInv Y F) u')
        dsimp only [τ]
        rw [S.pullMap_comp, CX.comp_assoc (S.pullMap f (S.pullIdInv Y F)), hu']
      calc
        u' = CY.comp (CY.id F) u' := (CY.id_comp u').symm
        _  = CY.comp (CY.comp (S.pullIdHom Y F) (S.pullIdInv Y F)) u' := by
              rw [S.pullId_hom_inv Y F]
        _  = CY.comp (S.pullIdHom Y F) (CY.comp (S.pullIdInv Y F) u') := CY.comp_assoc _ _ _
        _  = CY.comp (S.pullIdHom Y F) u0 := by rw [hu0']

private theorem mp_mpr_eq {α β : Type} (h : α = β) (x : β) : h.mp (h.mpr x) = x := by
  cases h; rfl

private def evalTestLevel (k n : Nat) (y : (testGermSys k).level n) : Bool :=
  if h : n < k then
    false
  else
    (if_neg h : (if n < k then PUnit else Bool) = Bool).mp y

private theorem evalTestLevel_step (k n : Nat) (y : (testGermSys k).level n) :
    evalTestLevel k (n + 1) ((testGermSys k).step n y) = evalTestLevel k n y := by
  unfold evalTestLevel
  dsimp only [testGermSys]
  by_cases h1 : n + 1 < k
  · have h0 : n < k := Nat.lt_trans (Nat.lt_succ_self n) h1
    rw [dif_pos h1, dif_pos h0]
  · rw [dif_neg h1]
    by_cases h0 : n < k
    · rw [dif_pos h0]
      simp only [dif_neg h1, dif_pos h0]
      exact mp_mpr_eq (if_neg h1) false
    · rw [dif_neg h0]
      simp only [dif_neg h1, dif_neg h0]
      exact mp_mpr_eq (if_neg h1) ((if_neg h0 : (if n < k then PUnit else Bool) = Bool).mp y)

private theorem evalTestLevel_shift (k n r : Nat) (y : (testGermSys k).level n) :
    evalTestLevel k (n + r) ((testGermSys k).shift n r y) = evalTestLevel k n y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change evalTestLevel k ((n + r) + 1) ((testGermSys k).step (n + r) ((testGermSys k).shift n r y)) = _
    rw [evalTestLevel_step, ih]

private def evalTestStalk (k : Nat) : stalkInf (testGermSys k) → Bool :=
  Quot.lift (fun p => evalTestLevel k p.1 p.2) (fun p q hpq => by
    rcases hpq with ⟨k1, k2, h, hshift⟩
    rw [← evalTestLevel_shift k p.1 k1 p.2, ← evalTestLevel_shift k q.1 k2 q.2, ← hshift]
    have htr : ∀ {m1 m2 : Nat} (hm : m1 = m2) (y : (testGermSys k).level m1),
        evalTestLevel k m1 y = evalTestLevel k m2 (hm ▸ y) := by
      intro m1 m2 hm y; subst hm; rfl
    exact htr h ((testGermSys k).shift p.1 k1 p.2))

private theorem stalk_prod_counterexample :
    ¬ ∃ (x : stalkInf (prodGermSys testGermSys)),
      ∀ k : Nat,
        stalkMap (prodGermProj testGermSys k) x =
          Quot.mk (GermRel (testGermSys k))
            ⟨k, by dsimp [testGermSys]; rw [if_neg (Nat.lt_irrefl k)]; exact true⟩ := by
  rintro ⟨x, hx⟩
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n, s⟩
    have h := congrArg (evalTestStalk (n + 1)) (hx (n + 1))
    have hL : evalTestStalk (n + 1)
        (stalkMap (prodGermProj testGermSys (n + 1)) (Quot.mk (GermRel (prodGermSys testGermSys)) ⟨n, s⟩)) =
        false := by
      change evalTestLevel (n + 1) n (s (n + 1)) = false
      unfold evalTestLevel
      rw [dif_pos (Nat.lt_succ_self n)]
    have hR : evalTestStalk (n + 1)
        (Quot.mk (GermRel (testGermSys (n + 1)))
          ⟨n + 1, by dsimp [testGermSys]; rw [if_neg (Nat.lt_irrefl (n + 1))]; exact true⟩) =
        true := by
      change evalTestLevel (n + 1) (n + 1) _ = true
      unfold evalTestLevel
      rw [dif_neg (Nat.lt_irrefl (n + 1))]
      exact mp_mpr_eq (if_neg (Nat.lt_irrefl (n + 1))) true
    rw [hL, hR] at h
    cases h

/-! ### Part 5: Pillar 4 — Strict Isomorphism of Bundle Categories -/

private def catSqBundle : CatOn TypeBundle BundleSquareHom where
  id := fun E => ⟨fun x => x, fun e => e, fun _ => rfl⟩
  comp := fun n2 n1 =>
    ⟨fun x => n2.baseMap (n1.baseMap x),
     fun e => n2.totalMap (n1.totalMap e),
     fun e => by rw [n2.comm, n1.comm]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def pullToSq {E F : TypeBundle} (m : PullbackBundleHom E F) : BundleSquareHom E F where
  baseMap := m.baseMap
  totalMap := fun e => (m.fiberMap e).1.2
  comm := fun e => by
    rw [← (m.fiberMap e).2, m.coversId e]

private def sqToPull {E F : TypeBundle} (n : BundleSquareHom E F) : PullbackBundleHom E F where
  baseMap := n.baseMap
  fiberMap := fun e => ⟨(E.proj e, n.totalMap e), (n.comm e).symm⟩
  coversId := fun _ => rfl

private theorem sqToPull_pullToSq {E F : TypeBundle} (m : PullbackBundleHom E F) :
    sqToPull (pullToSq m) = m := by
  cases m with
  | mk bm fm cov =>
    dsimp only [sqToPull, pullToSq]
    congr 1
    funext e
    apply Subtype.ext
    dsimp only
    cases h : fm e with
    | mk p hp =>
      cases p with
      | mk x y =>
        have hx : x = E.proj e := by
          have := cov e
          rw [h] at this
          exact this
        subst hx
        rfl

private theorem pullToSq_sqToPull {E F : TypeBundle} (n : BundleSquareHom E F) :
    pullToSq (sqToPull n) = n := by
  cases n
  rfl

private def catPullBundle : CatOn TypeBundle PullbackBundleHom where
  id := fun E => sqToPull (catSqBundle.id E)
  comp := fun m2 m1 => sqToPull (catSqBundle.comp (pullToSq m2) (pullToSq m1))
  id_comp := fun m => by rw [pullToSq_sqToPull, catSqBundle.id_comp, sqToPull_pullToSq]
  comp_id := fun m => by rw [pullToSq_sqToPull, catSqBundle.comp_id, sqToPull_pullToSq]
  comp_assoc := fun m3 m2 m1 => by
    rw [pullToSq_sqToPull, pullToSq_sqToPull, catSqBundle.comp_assoc]

/-! ### Final Proof of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_272765.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Pillar 1
    intro B S
    exact ⟨catCom S, catCov S.toIndexedSheaves, comToCov S, covToCom S,
      fun _ => rfl,
      fun m => covToCom_comToCov S m,
      fun n => comToCov_covToCom S n,
      fun P => comToCov_covToCom S ((catCov S.toIndexedSheaves).id P),
      fun m2 m1 => comToCov_covToCom S ((catCov S.toIndexedSheaves).comp (comToCov S m2) (comToCov S m1)),
      fun _ => rfl,
      fun _ _ => rfl,
      fun f F => ⟨covToCom S (⟨f, (S.fiber _).id (S.pullObj f F)⟩ :
        CovPullHom S.toIndexedSheaves ⟨_, S.pullObj f F⟩ ⟨_, F⟩), rfl, com_cartesian S f F⟩,
      fun f E => ⟨covToCom S (⟨f, S.adjCounit f E⟩ :
        CovPullHom S.toIndexedSheaves ⟨_, E⟩ ⟨_, S.pushObj f E⟩), rfl, com_cocartesian S f E⟩⟩
  · -- Pillar 2
    intro B S
    exact ⟨catBun S, fun _ => rfl, fun _ _ => rfl,
      fun f F => ⟨⟨f, (S.fiber _).id (S.pullObj f F)⟩, rfl, bun_cartesian S f F⟩⟩
  · -- Pillar 3
    exact ⟨fun {_} S {_ _} f E => cocartesian_iff_rep S f E, stalk_prod_counterexample⟩
  · -- Pillar 4
    exact ⟨catPullBundle, catSqBundle, pullToSq, sqToPull,
      fun _ => rfl,
      fun m => sqToPull_pullToSq m,
      fun n => pullToSq_sqToPull n,
      fun E => pullToSq_sqToPull (catSqBundle.id E),
      fun m2 m1 => pullToSq_sqToPull (catSqBundle.comp (pullToSq m2) (pullToSq m1))⟩
