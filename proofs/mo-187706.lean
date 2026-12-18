import OMAStatements.S_mo_187706

/-!
# Proof of MathOverflow 187706: Straightening Functor for Right Fibrations
-/

namespace OMA.S_mo_187706

/-! ## 1. Basic `eqToHom` and Extensionality Utilities -/

private theorem eqToHom_refl (C : SmallCat) (a : C.Obj) :
    eqToHom C (rfl : a = a) = C.id a := rfl

private theorem eqToHom_self (C : SmallCat) {a : C.Obj} (h : a = a) :
    eqToHom C h = C.id a := rfl

private theorem eqToHom_comp (C : SmallCat) {a b c : C.Obj} (h1 : a = b) (h2 : b = c) :
    C.comp (eqToHom C h2) (eqToHom C h1) = eqToHom C (h1.trans h2) := by
  cases h1
  cases h2
  exact C.id_comp (C.id a)

private theorem fiberHom_ext {X S : SmallCat} {p : CatFunctor X S} {s : S.Obj}
    {a b : FiberObj p s} {u v : FiberHom p s a b} (h : u.hom = v.hom) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem stHom_ext {X S : SmallCat} {p : CatFunctor X S} {s : S.Obj}
    {a b : StObj p s} {u v : StHom p s a b} (h : u.hom = v.hom) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem catFunctor_ext {C D : SmallCat} (F G : CatFunctor C D)
    (hObj : F.obj = G.obj)
    (hMap : ∀ {x y : C.Obj} (f : C.Hom x y),
      D.comp (eqToHom D (congrFun hObj y)) (F.map f) =
      D.comp (G.map f) (eqToHom D (congrFun hObj x))) : F = G := by
  rcases F with ⟨Fo, Fm, Fmi, Fmc⟩
  rcases G with ⟨Go, Gm, Gmi, Gmc⟩
  dsimp only at hObj hMap
  subst hObj
  have hEq : @Fm = @Gm := by
    funext x y f
    have h := hMap f
    rw [eqToHom_refl, eqToHom_refl, D.id_comp, D.comp_id] at h
    exact h
  subst hEq
  rfl

private theorem st_eqToHom_hom {X S : SmallCat} {p : CatFunctor X S} {s : S.Obj}
    {a b : StObj p s} (h : a = b) :
    (eqToHom (StCat p s) h).hom = eqToHom X (congrArg StObj.obj h) := by
  cases h
  rfl

private theorem liftMap_alt {X S : SmallCat} (rf : RightFib X S)
    (x : X.Obj) (s : S.Obj) (g : S.Hom s (rf.proj.obj x)) :
    rf.proj.map (rf.liftHom x s g) = S.comp g (eqToHom S (rf.liftOver x s g)) := by
  have h := congrArg (fun k => S.comp k (eqToHom S (rf.liftOver x s g))) (rf.liftMap x s g)
  rw [S.comp_assoc, eqToHom_comp, eqToHom_self, S.comp_id] at h
  exact h

/-! ## 2. Part 1: Every Fiber of a Right Fibration is a Groupoid -/

private theorem fiber_isGroupoid (X S : SmallCat) (rf : RightFib X S) (s : S.Obj) :
    IsGroupoid (FiberCat rf.proj s) := by
  intro a b u
  have hc : S.comp (rf.proj.map u.hom) (eqToHom S (b.over.trans a.over.symm)) =
      rf.proj.map (X.id b.obj) := by
    rw [u.over_eq, eqToHom_comp, eqToHom_self, rf.proj.map_id]
  let invHom : X.Hom b.obj a.obj :=
    rf.cartHom u.hom (X.id b.obj) (eqToHom S (b.over.trans a.over.symm)) hc
  let v : FiberHom rf.proj s b a :=
    ⟨invHom, rf.cartMap u.hom (X.id b.obj) (eqToHom S (b.over.trans a.over.symm)) hc⟩
  refine ⟨v, ?_, ?_⟩
  · apply fiberHom_ext
    apply rf.cartUniq u.hom (X.comp invHom u.hom) (X.id a.obj)
    · rw [← X.comp_assoc, rf.cartComp, X.id_comp, X.comp_id]
    · rw [rf.proj.map_comp, rf.cartMap, u.over_eq, eqToHom_comp, eqToHom_self, rf.proj.map_id]
  · apply fiberHom_ext
    exact rf.cartComp u.hom (X.id b.obj) (eqToHom S (b.over.trans a.over.symm)) hc

/-! ## 3. Part 2: Strict Straightening Functor & Coreflective Adjunction -/

private theorem stPullback_id (X S : SmallCat) (p : CatFunctor X S) (s : S.Obj) :
    stPullback p (S.id s) = idFunctor (StCat p s) := by
  have hObj : (stPullback p (S.id s)).obj = (idFunctor (StCat p s)).obj := by
    funext a
    rcases a with ⟨x, g⟩
    change StObj.mk x (S.comp g (S.id s)) = StObj.mk x g
    rw [S.comp_id]
  refine catFunctor_ext _ _ hObj ?_
  intro a b u
  rcases a with ⟨xa, ga⟩
  rcases b with ⟨xb, gb⟩
  rcases u with ⟨uh, _⟩
  apply stHom_ext
  have h1 : (eqToHom (StCat p s) (congrFun hObj ⟨xb, gb⟩)).hom = X.id xb :=
    (st_eqToHom_hom (congrFun hObj ⟨xb, gb⟩)).trans (eqToHom_refl X xb)
  have h2 : (eqToHom (StCat p s) (congrFun hObj ⟨xa, ga⟩)).hom = X.id xa :=
    (st_eqToHom_hom (congrFun hObj ⟨xa, ga⟩)).trans (eqToHom_refl X xa)
  change X.comp (eqToHom (StCat p s) (congrFun hObj ⟨xb, gb⟩)).hom uh =
    X.comp uh (eqToHom (StCat p s) (congrFun hObj ⟨xa, ga⟩)).hom
  rw [h1, h2]
  exact (X.id_comp uh).trans (X.comp_id uh).symm

private theorem stPullback_comp (X S : SmallCat) (p : CatFunctor X S)
    (s₁ s₂ s₃ : S.Obj) (f : S.Hom s₁ s₂) (g : S.Hom s₂ s₃) :
    stPullback p (S.comp g f) = compFunctor (stPullback p f) (stPullback p g) := by
  have hObj : (stPullback p (S.comp g f)).obj =
      (compFunctor (stPullback p f) (stPullback p g)).obj := by
    funext a
    rcases a with ⟨x, k⟩
    change StObj.mk x (S.comp k (S.comp g f)) = StObj.mk x (S.comp (S.comp k g) f)
    rw [S.comp_assoc]
  refine catFunctor_ext _ _ hObj ?_
  intro a b u
  rcases a with ⟨xa, ga⟩
  rcases b with ⟨xb, gb⟩
  rcases u with ⟨uh, _⟩
  apply stHom_ext
  have h1 : (eqToHom (StCat p s₁) (congrFun hObj ⟨xb, gb⟩)).hom = X.id xb :=
    (st_eqToHom_hom (congrFun hObj ⟨xb, gb⟩)).trans (eqToHom_refl X xb)
  have h2 : (eqToHom (StCat p s₁) (congrFun hObj ⟨xa, ga⟩)).hom = X.id xa :=
    (st_eqToHom_hom (congrFun hObj ⟨xa, ga⟩)).trans (eqToHom_refl X xa)
  change X.comp (eqToHom (StCat p s₁) (congrFun hObj ⟨xb, gb⟩)).hom uh =
    X.comp uh (eqToHom (StCat p s₁) (congrFun hObj ⟨xa, ga⟩)).hom
  rw [h1, h2]
  exact (X.id_comp uh).trans (X.comp_id uh).symm

private def stRectObj {X S : SmallCat} (rf : RightFib X S) (s : S.Obj)
    (a : StObj rf.proj s) : FiberObj rf.proj s :=
  ⟨rf.liftObj a.obj s a.mor, rf.liftOver a.obj s a.mor⟩

private theorem stRectMap_compat {X S : SmallCat} (rf : RightFib X S) (s : S.Obj)
    {a b : StObj rf.proj s} (u : StHom rf.proj s a b) :
    S.comp (rf.proj.map (rf.liftHom b.obj s b.mor))
      (eqToHom S ((rf.liftOver a.obj s a.mor).trans (rf.liftOver b.obj s b.mor).symm)) =
    rf.proj.map (X.comp u.hom (rf.liftHom a.obj s a.mor)) := by
  rw [← eqToHom_comp S (rf.liftOver a.obj s a.mor) (rf.liftOver b.obj s b.mor).symm]
  rw [← S.comp_assoc, rf.liftMap b.obj s b.mor]
  rw [rf.proj.map_comp, liftMap_alt rf a.obj s a.mor, ← S.comp_assoc, u.comm]

private def stRectMap {X S : SmallCat} (rf : RightFib X S) (s : S.Obj)
    {a b : StObj rf.proj s} (u : StHom rf.proj s a b) :
    FiberHom rf.proj s (stRectObj rf s a) (stRectObj rf s b) :=
  ⟨rf.cartHom (rf.liftHom b.obj s b.mor) (X.comp u.hom (rf.liftHom a.obj s a.mor))
      (eqToHom S ((rf.liftOver a.obj s a.mor).trans (rf.liftOver b.obj s b.mor).symm))
      (stRectMap_compat rf s u),
    rf.cartMap _ _ _ (stRectMap_compat rf s u)⟩

private def stRect {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    CatFunctor (StCat rf.proj s) (FiberCat rf.proj s) where
  obj := stRectObj rf s
  map := stRectMap rf s
  map_id := fun a => by
    rcases a with ⟨xa, ga⟩
    apply fiberHom_ext
    apply rf.cartUniq (rf.liftHom xa s ga)
    · have h1 : X.comp (rf.liftHom xa s ga) (stRectMap rf s ((StCat rf.proj s).id ⟨xa, ga⟩)).hom =
          X.comp (X.id xa) (rf.liftHom xa s ga) := rf.cartComp _ _ _ _
      exact h1.trans ((X.id_comp _).trans (X.comp_id _).symm)
    · have h1 : rf.proj.map (stRectMap rf s ((StCat rf.proj s).id ⟨xa, ga⟩)).hom =
          eqToHom S ((rf.liftOver xa s ga).trans (rf.liftOver xa s ga).symm) := rf.cartMap _ _ _ _
      exact h1.trans ((eqToHom_self S _).trans (rf.proj.map_id _).symm)
  map_comp := fun {a b c} v u => by
    rcases a with ⟨xa, ga⟩
    rcases b with ⟨xb, gb⟩
    rcases c with ⟨xc, gc⟩
    apply fiberHom_ext
    apply rf.cartUniq (rf.liftHom xc s gc)
    · rcases v with ⟨vh, vc⟩
      rcases u with ⟨uh, uc⟩
      let mv : X.Hom (rf.liftObj xb s gb) (rf.liftObj xc s gc) := (stRectMap rf s ⟨vh, vc⟩).hom
      let mu : X.Hom (rf.liftObj xa s ga) (rf.liftObj xb s gb) := (stRectMap rf s ⟨uh, uc⟩).hom
      have hvu : X.comp (rf.liftHom xc s gc) (stRectMap rf s ((StCat rf.proj s).comp ⟨vh, vc⟩ ⟨uh, uc⟩)).hom =
          X.comp (X.comp vh uh) (rf.liftHom xa s ga) := rf.cartComp _ _ _ _
      have hv : X.comp (rf.liftHom xc s gc) mv = X.comp vh (rf.liftHom xb s gb) :=
        rf.cartComp _ _ _ _
      have hu : X.comp (rf.liftHom xb s gb) mu = X.comp uh (rf.liftHom xa s ga) :=
        rf.cartComp _ _ _ _
      change X.comp (rf.liftHom xc s gc) (stRectMap rf s ((StCat rf.proj s).comp ⟨vh, vc⟩ ⟨uh, uc⟩)).hom =
        X.comp (rf.liftHom xc s gc) (X.comp mv mu)
      rw [hvu, X.comp_assoc, ← X.comp_assoc (rf.liftHom xc s gc) mv mu, hv, X.comp_assoc, hu]
    · let mv : X.Hom (rf.liftObj xb s gb) (rf.liftObj xc s gc) := (stRectMap rf s v).hom
      let mu : X.Hom (rf.liftObj xa s ga) (rf.liftObj xb s gb) := (stRectMap rf s u).hom
      have hvu : rf.proj.map (stRectMap rf s ((StCat rf.proj s).comp v u)).hom =
          eqToHom S ((rf.liftOver xa s ga).trans (rf.liftOver xc s gc).symm) := rf.cartMap _ _ _ _
      have hmv : rf.proj.map mv =
          eqToHom S ((rf.liftOver xb s gb).trans (rf.liftOver xc s gc).symm) :=
        (stRectMap rf s v).over_eq
      have hmu : rf.proj.map mu =
          eqToHom S ((rf.liftOver xa s ga).trans (rf.liftOver xb s gb).symm) :=
        (stRectMap rf s u).over_eq
      change rf.proj.map (stRectMap rf s ((StCat rf.proj s).comp v u)).hom =
        rf.proj.map (X.comp mv mu)
      rw [hvu, rf.proj.map_comp, hmv, hmu, eqToHom_comp]

private theorem stUnit_compat {X S : SmallCat} (rf : RightFib X S) (s : S.Obj)
    (a : FiberObj rf.proj s) :
    S.comp (rf.proj.map (rf.liftHom a.obj s (eqToHom S a.over.symm)))
      (eqToHom S (a.over.trans (rf.liftOver a.obj s (eqToHom S a.over.symm)).symm)) =
    rf.proj.map (X.id a.obj) := by
  rw [← eqToHom_comp S a.over (rf.liftOver a.obj s (eqToHom S a.over.symm)).symm]
  rw [← S.comp_assoc, rf.liftMap, eqToHom_comp, eqToHom_self, rf.proj.map_id]

private def stUnit {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatTrans (idFunctor (FiberCat rf.proj s)) (compFunctor (stRect rf s) (fiberIncl rf.proj s)) where
  app := fun a =>
    ⟨rf.cartHom (rf.liftHom a.obj s (eqToHom S a.over.symm)) (X.id a.obj)
        (eqToHom S (a.over.trans (rf.liftOver a.obj s (eqToHom S a.over.symm)).symm))
        (stUnit_compat rf s a),
      rf.cartMap _ _ _ (stUnit_compat rf s a)⟩
  nat := fun {a b} u => by
    rcases a with ⟨xa, ha⟩
    rcases b with ⟨xb, hb⟩
    apply fiberHom_ext
    apply rf.cartUniq (rf.liftHom xb s (eqToHom S hb.symm))
    · let m1 : X.Hom (rf.liftObj xa s (eqToHom S ha.symm)) (rf.liftObj xb s (eqToHom S hb.symm)) :=
        (stRectMap rf s ((fiberIncl rf.proj s).map u)).hom
      let m2 : X.Hom xa (rf.liftObj xa s (eqToHom S ha.symm)) :=
        rf.cartHom (rf.liftHom xa s (eqToHom S ha.symm)) (X.id xa)
          (eqToHom S (ha.trans (rf.liftOver xa s (eqToHom S ha.symm)).symm))
          (stUnit_compat rf s ⟨xa, ha⟩)
      let m3 : X.Hom xb (rf.liftObj xb s (eqToHom S hb.symm)) :=
        rf.cartHom (rf.liftHom xb s (eqToHom S hb.symm)) (X.id xb)
          (eqToHom S (hb.trans (rf.liftOver xb s (eqToHom S hb.symm)).symm))
          (stUnit_compat rf s ⟨xb, hb⟩)
      have hm1 : X.comp (rf.liftHom xb s (eqToHom S hb.symm)) m1 =
          X.comp u.hom (rf.liftHom xa s (eqToHom S ha.symm)) := rf.cartComp _ _ _ _
      have hm2 : X.comp (rf.liftHom xa s (eqToHom S ha.symm)) m2 = X.id xa := rf.cartComp _ _ _ _
      have hm3 : X.comp (rf.liftHom xb s (eqToHom S hb.symm)) m3 = X.id xb := rf.cartComp _ _ _ _
      change X.comp (rf.liftHom xb s (eqToHom S hb.symm)) (X.comp m1 m2) =
        X.comp (rf.liftHom xb s (eqToHom S hb.symm)) (X.comp m3 u.hom)
      rw [← X.comp_assoc, hm1, X.comp_assoc, hm2, X.comp_id, ← X.comp_assoc, hm3, X.id_comp]
    · let m1 : X.Hom (rf.liftObj xa s (eqToHom S ha.symm)) (rf.liftObj xb s (eqToHom S hb.symm)) :=
        (stRectMap rf s ((fiberIncl rf.proj s).map u)).hom
      let m2 : X.Hom xa (rf.liftObj xa s (eqToHom S ha.symm)) :=
        rf.cartHom (rf.liftHom xa s (eqToHom S ha.symm)) (X.id xa)
          (eqToHom S (ha.trans (rf.liftOver xa s (eqToHom S ha.symm)).symm))
          (stUnit_compat rf s ⟨xa, ha⟩)
      let m3 : X.Hom xb (rf.liftObj xb s (eqToHom S hb.symm)) :=
        rf.cartHom (rf.liftHom xb s (eqToHom S hb.symm)) (X.id xb)
          (eqToHom S (hb.trans (rf.liftOver xb s (eqToHom S hb.symm)).symm))
          (stUnit_compat rf s ⟨xb, hb⟩)
      have hm1 : rf.proj.map m1 =
          eqToHom S ((rf.liftOver xa s (eqToHom S ha.symm)).trans
            (rf.liftOver xb s (eqToHom S hb.symm)).symm) :=
        (stRectMap rf s ((fiberIncl rf.proj s).map u)).over_eq
      have hm2 : rf.proj.map m2 =
          eqToHom S (ha.trans (rf.liftOver xa s (eqToHom S ha.symm)).symm) :=
        rf.cartMap _ _ _ _
      have hm3 : rf.proj.map m3 =
          eqToHom S (hb.trans (rf.liftOver xb s (eqToHom S hb.symm)).symm) :=
        rf.cartMap _ _ _ _
      change rf.proj.map (X.comp m1 m2) = rf.proj.map (X.comp m3 u.hom)
      rw [rf.proj.map_comp, rf.proj.map_comp, hm1, hm2, hm3, u.over_eq, eqToHom_comp, eqToHom_comp]

private def stUnitInv {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatTrans (compFunctor (stRect rf s) (fiberIncl rf.proj s)) (idFunctor (FiberCat rf.proj s)) where
  app := fun a =>
    ⟨rf.liftHom a.obj s (eqToHom S a.over.symm),
      (liftMap_alt rf a.obj s (eqToHom S a.over.symm)).trans (eqToHom_comp S _ _)⟩
  nat := fun {a b} u => by
    apply fiberHom_ext
    change X.comp u.hom (rf.liftHom a.obj s (eqToHom S a.over.symm)) =
      X.comp (rf.liftHom b.obj s (eqToHom S b.over.symm))
        (stRectMap rf s ((fiberIncl rf.proj s).map u)).hom
    exact (rf.cartComp _ _ _ _).symm

private def stUnitIso {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatIso (idFunctor (FiberCat rf.proj s))
      (compFunctor (stRect rf s) (fiberIncl rf.proj s)) where
  hom := stUnit rf s
  inv := stUnitInv rf s
  hom_inv := fun a => by
    rcases a with ⟨xa, ha⟩
    apply fiberHom_ext
    apply rf.cartUniq (rf.liftHom xa s (eqToHom S ha.symm))
    · let v : X.Hom (rf.liftObj xa s (eqToHom S ha.symm)) xa :=
        rf.liftHom xa s (eqToHom S ha.symm)
      let u : X.Hom xa (rf.liftObj xa s (eqToHom S ha.symm)) :=
        ((stUnit rf s).app ⟨xa, ha⟩).hom
      have hvu : X.comp v u = X.id xa := rf.cartComp _ _ _ _
      change X.comp v (X.comp u v) = X.comp v (X.id (rf.liftObj xa s (eqToHom S ha.symm)))
      rw [← X.comp_assoc, hvu, X.id_comp, X.comp_id]
    · let v : X.Hom (rf.liftObj xa s (eqToHom S ha.symm)) xa :=
        rf.liftHom xa s (eqToHom S ha.symm)
      let u : X.Hom xa (rf.liftObj xa s (eqToHom S ha.symm)) :=
        ((stUnit rf s).app ⟨xa, ha⟩).hom
      have hmu : rf.proj.map u =
          eqToHom S (ha.trans (rf.liftOver xa s (eqToHom S ha.symm)).symm) :=
        rf.cartMap _ _ _ _
      have hmv : rf.proj.map v =
          eqToHom S ((rf.liftOver xa s (eqToHom S ha.symm)).trans ha.symm) :=
        (liftMap_alt rf xa s (eqToHom S ha.symm)).trans (eqToHom_comp S _ _)
      change rf.proj.map (X.comp u v) = rf.proj.map (X.id (rf.liftObj xa s (eqToHom S ha.symm)))
      rw [rf.proj.map_comp, rf.proj.map_id, hmu, hmv, eqToHom_comp, eqToHom_self]
  inv_hom := fun a => by
    apply fiberHom_ext
    exact rf.cartComp _ _ _ _

private def stCounit {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatTrans (compFunctor (fiberIncl rf.proj s) (stRect rf s)) (idFunctor (StCat rf.proj s)) where
  app := fun b => ⟨rf.liftHom b.obj s b.mor, rf.liftMap b.obj s b.mor⟩
  nat := fun {a b} u => by
    apply stHom_ext
    change X.comp u.hom (rf.liftHom a.obj s a.mor) =
      X.comp (rf.liftHom b.obj s b.mor) (stRectMap rf s u).hom
    exact (rf.cartComp _ _ _ _).symm

private def stAdjunction {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    CatAdjunction (fiberIncl rf.proj s) (stRect rf s) where
  unit := stUnit rf s
  counit := stCounit rf s
  left_triangle := fun a => by
    apply stHom_ext
    exact rf.cartComp _ _ _ _
  right_triangle := fun b => by
    rcases b with ⟨xb, gb⟩
    apply fiberHom_ext
    apply rf.cartUniq (rf.liftHom xb s gb)
    · let u1 : X.Hom (rf.liftObj (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm))
          (rf.liftObj xb s gb) :=
        (stRectMap rf s ((stCounit rf s).app ⟨xb, gb⟩)).hom
      let u2 : X.Hom (rf.liftObj xb s gb)
          (rf.liftObj (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm)) :=
        ((stUnit rf s).app (stRectObj rf s ⟨xb, gb⟩)).hom
      have h1 : X.comp (rf.liftHom xb s gb) u1 =
          X.comp (rf.liftHom xb s gb) (rf.liftHom (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm)) :=
        rf.cartComp _ _ _ _
      have h2 : X.comp (rf.liftHom (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm)) u2 =
          X.id (rf.liftObj xb s gb) :=
        rf.cartComp _ _ _ _
      change X.comp (rf.liftHom xb s gb) (X.comp u1 u2) =
        X.comp (rf.liftHom xb s gb) (X.id (rf.liftObj xb s gb))
      rw [← X.comp_assoc, h1, X.comp_assoc, h2, X.comp_id]
    · let u1 : X.Hom (rf.liftObj (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm))
          (rf.liftObj xb s gb) :=
        (stRectMap rf s ((stCounit rf s).app ⟨xb, gb⟩)).hom
      let u2 : X.Hom (rf.liftObj xb s gb)
          (rf.liftObj (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm)) :=
        ((stUnit rf s).app (stRectObj rf s ⟨xb, gb⟩)).hom
      have hm1 : rf.proj.map u1 =
          eqToHom S ((rf.liftOver (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm)).trans
            (rf.liftOver xb s gb).symm) :=
        (stRectMap rf s ((stCounit rf s).app ⟨xb, gb⟩)).over_eq
      have hm2 : rf.proj.map u2 =
          eqToHom S ((rf.liftOver xb s gb).trans
            (rf.liftOver (rf.liftObj xb s gb) s (eqToHom S (rf.liftOver xb s gb).symm)).symm) :=
        ((stUnit rf s).app (stRectObj rf s ⟨xb, gb⟩)).over_eq
      change rf.proj.map (X.comp u1 u2) = rf.proj.map (X.id (rf.liftObj xb s gb))
      rw [rf.proj.map_comp, rf.proj.map_id, hm1, hm2, eqToHom_comp, eqToHom_self]

private theorem st_rect_pi0_left {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    ∀ c : Pi0 (FiberCat rf.proj s),
      pi0Map (stRect rf s) (pi0Map (fiberIncl rf.proj s) c) = c := by
  intro c
  induction c using Quot.ind with
  | _ a => exact (Quot.sound (r := Pi0Rel _) ⟨(stUnit rf s).app a⟩).symm

private theorem st_rect_pi0_right {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    ∀ d : Pi0 (StCat rf.proj s),
      pi0Map (fiberIncl rf.proj s) (pi0Map (stRect rf s) d) = d := by
  intro d
  induction d using Quot.ind with
  | _ b => exact Quot.sound (r := Pi0Rel _) ⟨(stCounit rf s).app b⟩

/-! ## 4. Part 3: Unstraightening (Category of Elements) of a Presheaf -/

private def unstRightFib {S : SmallCat} (Phi : Presheaf S) :
    RightFib (UnStCat Phi) S where
  proj := unstProj Phi
  liftObj := fun x s g => ⟨s, Phi.map g x.elem⟩
  liftOver := fun _ _ _ => rfl
  liftHom := fun _ _ g => ⟨g, rfl⟩
  liftMap := fun _ _ g => S.comp_id g
  cartHom := fun {x y z} u v h hc => ⟨h, by
    rcases x with ⟨sx, ex⟩
    rcases y with ⟨sy, ey⟩
    rcases z with ⟨sz, ez⟩
    rcases u with ⟨bu, pu⟩
    rcases v with ⟨bv, pv⟩
    let h' : S.Hom sz sy := h
    have hc' : S.comp bu h' = bv := hc
    exact ((congrArg (Phi.map h') pu.symm).trans (Phi.map_comp bu h' ex).symm).trans
      ((congrArg (fun k => Phi.map k ex) hc').trans pv)⟩
  cartComp := fun u v h hc => by
    cases u; cases v
    dsimp only [UnStCat, unstProj] at hc ⊢
    cases hc
    rfl
  cartMap := fun _ _ _ _ => rfl
  cartUniq := fun _ w₁ w₂ _ hmap => by
    cases w₁; cases w₂
    dsimp only [unstProj] at hmap
    cases hmap
    rfl

private theorem unst_correspondence (S : SmallCat) (Phi : Presheaf S) :
    ∃ rf : RightFib (UnStCat Phi) S,
      rf.proj = unstProj Phi ∧
      ∀ s : S.Obj,
        ∃ (toF : Phi.obj s → FiberObj (unstProj Phi) s)
          (fromF : FiberObj (unstProj Phi) s → Phi.obj s),
          (∀ a, fromF (toF a) = a) ∧ (∀ b, toF (fromF b) = b) := by
  refine ⟨unstRightFib Phi, rfl, ?_⟩
  intro s
  refine ⟨fun a => ⟨⟨s, a⟩, rfl⟩, fun b => b.over ▸ b.obj.elem, ?_, ?_⟩
  · intro a
    rfl
  · intro b
    rcases b with ⟨⟨sb, eb⟩, hb⟩
    dsimp only [unstProj] at hb
    cases hb
    rfl

/-! ## 5. Part 4: Non-Unique Lifting Witness (`BZ2` over `WalkingArrow`) & Non-Fibration Counterexample -/

private inductive ArrowHom : Bool → Bool → Type where
  | id : (b : Bool) → ArrowHom b b
  | toTrue : ArrowHom false true

private def arrowComp : {a b c : Bool} → ArrowHom b c → ArrowHom a b → ArrowHom a c
  | _, _, _, .id _, f => f
  | _, _, _, .toTrue, .id false => .toTrue

private theorem arrowComp_id : {a b : Bool} → (f : ArrowHom a b) → arrowComp f (.id a) = f
  | _, _, .id _ => rfl
  | _, _, .toTrue => rfl

private theorem arrowComp_assoc : {w x y z : Bool} →
    (h : ArrowHom y z) → (g : ArrowHom x y) → (f : ArrowHom w x) →
    arrowComp (arrowComp h g) f = arrowComp h (arrowComp g f)
  | _, _, _, _, .id _, _, _ => rfl
  | _, _, _, _, .toTrue, .id false, .id false => rfl

private def walkingArrow : SmallCat where
  Obj := Bool
  Hom := ArrowHom
  id := ArrowHom.id
  comp := arrowComp
  id_comp := fun _ => rfl
  comp_id := arrowComp_id
  comp_assoc := arrowComp_assoc

private theorem xor_false_left (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xor_false_right (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem xor_assoc_bool (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem xor_inj_left (a b c : Bool) (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

private def bz2OverArrow : SmallCat where
  Obj := Bool
  Hom := fun a b => ArrowHom a b × Bool
  id := fun b => (.id b, false)
  comp := fun g f => (arrowComp g.1 f.1, xor g.2 f.2)
  id_comp := fun f => by
    cases f
    simp only [arrowComp, xor_false_left]
  comp_id := fun f => by
    cases f
    simp only [arrowComp_id, xor_false_right]
  comp_assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [arrowComp_assoc, xor_assoc_bool]

private def bz2Proj : CatFunctor bz2OverArrow walkingArrow where
  obj := fun b => b
  map := fun u => u.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def bz2RightFib : RightFib bz2OverArrow walkingArrow where
  proj := bz2Proj
  liftObj := fun _ s _ => s
  liftOver := fun _ _ _ => rfl
  liftHom := fun _ _ g => (g, false)
  liftMap := fun _ _ g => arrowComp_id g
  cartHom := fun u v h _ => (h, xor u.2 v.2)
  cartComp := fun u v h hc => by
    cases u with | mk uf uc =>
    cases v with | mk vf vc =>
    dsimp only [bz2OverArrow, bz2Proj, walkingArrow] at hc ⊢
    rw [hc, xor_cancel_left]
  cartMap := fun _ _ _ _ => rfl
  cartUniq := fun u w₁ w₂ hcomp hmap => by
    cases u with | mk uf uc =>
    cases w₁ with | mk f₁ c₁ =>
    cases w₂ with | mk f₂ c₂ =>
    dsimp only [bz2OverArrow, bz2Proj] at hcomp hmap
    have h2 : xor uc c₁ = xor uc c₂ := congrArg Prod.snd hcomp
    have hc : c₁ = c₂ := xor_inj_left uc c₁ c₂ h2
    cases hmap
    cases hc
    rfl

private theorem nonunique_lift_witness :
    ∃ (X S : SmallCat) (rf : RightFib X S) (x y : X.Obj)
      (s₁ s₂ : S.Obj) (g : S.Hom s₁ s₂) (hx : rf.proj.obj x = s₂) (hy : rf.proj.obj y = s₁)
      (u₁ u₂ : X.Hom y x),
      u₁ ≠ u₂ ∧
      S.comp (eqToHom S hx) (S.comp (rf.proj.map u₁) (eqToHom S hy.symm)) = g ∧
      S.comp (eqToHom S hx) (S.comp (rf.proj.map u₂) (eqToHom S hy.symm)) = g := by
  refine ⟨bz2OverArrow, walkingArrow, bz2RightFib, true, false, false, true,
    ArrowHom.toTrue, rfl, rfl, (ArrowHom.toTrue, false), (ArrowHom.toTrue, true), ?_, rfl, rfl⟩
  intro h
  have hc := congrArg Prod.snd h
  cases hc

private def unitCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def pointToTrue : CatFunctor unitCat walkingArrow where
  obj := fun _ => true
  map := fun _ => ArrowHom.id true
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem nonfibration_counterexample :
    ∃ (X S : SmallCat) (p : CatFunctor X S) (s : S.Obj),
      (FiberObj p s → False) ∧ Nonempty (StObj p s) := by
  refine ⟨unitCat, walkingArrow, pointToTrue, false, ?_, ⟨⟨(), ArrowHom.toTrue⟩⟩⟩
  intro a
  cases a.over

end OMA.S_mo_187706

theorem OMA.solution : type_of% @OMA.S_mo_187706.main := by
  refine ⟨OMA.S_mo_187706.fiber_isGroupoid,
    ⟨OMA.S_mo_187706.stPullback_id,
      OMA.S_mo_187706.stPullback_comp,
      fun _ _ rf s => ⟨OMA.S_mo_187706.stRect rf s,
        ⟨OMA.S_mo_187706.stAdjunction rf s⟩,
        ⟨OMA.S_mo_187706.stUnitIso rf s⟩,
        OMA.S_mo_187706.st_rect_pi0_left rf s,
        OMA.S_mo_187706.st_rect_pi0_right rf s⟩⟩,
    OMA.S_mo_187706.unst_correspondence,
    ⟨OMA.S_mo_187706.nonunique_lift_witness,
      OMA.S_mo_187706.nonfibration_counterexample⟩⟩
