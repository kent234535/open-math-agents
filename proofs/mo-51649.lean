import OMAStatements.S_mo_51649
import Mathlib.Logic.Basic

namespace OMA.S_mo_51649

/-! ## Part 1 Helpers: Groupoids, Image Factorization, and Yoneda Pullback Characterization -/

private theorem grpdFun_ext {G H : Grpd} {F₁ F₂ : GrpdFun G H}
    (hobj : F₁.obj = F₂.obj)
    (hmap : ∀ (x y : G.Obj) (f : G.Hom x y), HEq (F₁.map f) (F₂.map f)) :
    F₁ = F₂ := by
  cases F₁ with
  | mk o1 m1 _ _ =>
    cases F₂ with
    | mk o2 m2 _ _ =>
      dsimp only at hobj
      cases hobj
      have hm : @m1 = @m2 := by
        funext x y f
        exact eq_of_heq (hmap x y f)
      cases hm
      rfl

private theorem grpd_pi0_eq {G : Grpd} (x y : G.Obj) :
    (Quot.mk (fun a b : G.Obj => Nonempty (G.Hom a b)) x = Quot.mk _ y) ↔ Nonempty (G.Hom x y) := by
  constructor
  · intro h
    let P : Pi0 G → Prop :=
      Quot.lift (fun z => Nonempty (G.Hom x z)) fun _ _ ⟨f⟩ =>
        propext ⟨fun ⟨g⟩ => ⟨G.comp f g⟩, fun ⟨g⟩ => ⟨G.comp (G.inv f) g⟩⟩
    have hx : P (Quot.mk _ x) := ⟨G.id x⟩
    rw [h] at hx
    exact hx
  · rintro ⟨f⟩
    exact Quot.sound ⟨f⟩

private theorem grpd_map_inv {G H : Grpd} (F : GrpdFun G H) {x y : G.Obj} (f : G.Hom x y) :
    F.map (G.inv f) = H.inv (F.map f) := by
  calc F.map (G.inv f)
      = H.comp (F.map (G.inv f)) (H.id (F.obj y)) := (H.comp_id _).symm
    _ = H.comp (F.map (G.inv f)) (H.comp (F.map f) (H.inv (F.map f))) := by rw [H.comp_inv]
    _ = H.comp (H.comp (F.map (G.inv f)) (F.map f)) (H.inv (F.map f)) := (H.assoc _ _ _).symm
    _ = H.comp (F.map (G.comp (G.inv f) f)) (H.inv (F.map f)) := by rw [F.map_comp]
    _ = H.comp (H.id (F.obj x)) (H.inv (F.map f)) := by rw [G.inv_comp, F.map_id]
    _ = H.inv (F.map f) := H.id_comp _

private theorem grpd_cancel_left {G : Grpd} {x y z : G.Obj}
    (k : G.Hom y z) {f g : G.Hom x y} (h : G.comp k f = G.comp k g) : f = g := by
  calc f = G.comp (G.id y) f := (G.id_comp f).symm
    _ = G.comp (G.comp (G.inv k) k) f := by rw [G.inv_comp]
    _ = G.comp (G.inv k) (G.comp k f) := G.assoc _ _ _
    _ = G.comp (G.inv k) (G.comp k g) := by rw [h]
    _ = G.comp (G.comp (G.inv k) k) g := (G.assoc _ _ _).symm
    _ = G.comp (G.id y) g := by rw [G.inv_comp]
    _ = g := G.id_comp g

private theorem grpd_negOneTrunc_hom_bij {G H : Grpd} {F : GrpdFun G H}
    (hF : IsGrpdNegOneTrunc F) (x y : G.Obj) :
    Function.Injective (fun f : G.Hom x y => F.map f) ∧
    Function.Surjective (fun f : G.Hom x y => F.map f) := by
  constructor
  · intro f g hfg
    dsimp only at hfg
    have h1 : pi1Map F x (G.comp (G.inv g) f) = pi1Map F x (G.id x) := by
      show F.map (G.comp (G.inv g) f) = F.map (G.id x)
      rw [F.map_comp, grpd_map_inv, F.map_id, hfg, H.inv_comp]
    have h2 : G.comp (G.inv g) f = G.id x := (hF.2 x).1 h1
    calc f = G.comp (G.id y) f := (G.id_comp f).symm
      _ = G.comp (G.comp g (G.inv g)) f := by rw [G.comp_inv]
      _ = G.comp g (G.comp (G.inv g) f) := G.assoc _ _ _
      _ = G.comp g (G.id x) := by rw [h2]
      _ = g := G.comp_id g
  · intro h
    have hpi0 : pi0Map F (Quot.mk _ x) = pi0Map F (Quot.mk _ y) := Quot.sound ⟨h⟩
    have ⟨k⟩ : Nonempty (G.Hom x y) := (grpd_pi0_eq x y).mp (hF.1 hpi0)
    obtain ⟨a, ha⟩ := (hF.2 x).2 (H.comp (H.inv (F.map k)) h)
    have ha' : F.map a = H.comp (H.inv (F.map k)) h := ha
    refine ⟨G.comp k a, ?_⟩
    show F.map (G.comp k a) = h
    calc F.map (G.comp k a)
        = H.comp (F.map k) (F.map a) := F.map_comp k a
      _ = H.comp (F.map k) (H.comp (H.inv (F.map k)) h) := by rw [ha']
      _ = H.comp (H.comp (F.map k) (H.inv (F.map k))) h := (H.assoc _ _ _).symm
      _ = H.comp (H.id (F.obj y)) h := by rw [H.comp_inv]
      _ = h := H.id_comp h

private def imgGrpd {G H : Grpd} (F : GrpdFun G H) : Grpd where
  Obj := { y : H.Obj // ∃ x : G.Obj, Nonempty (H.Hom (F.obj x) y) }
  Hom := fun a b => H.Hom a.1 b.1
  id := fun a => H.id a.1
  comp := fun g f => H.comp g f
  inv := fun f => H.inv f
  id_comp := fun f => H.id_comp f
  comp_id := fun f => H.comp_id f
  assoc := fun h g f => H.assoc h g f
  inv_comp := fun f => H.inv_comp f
  comp_inv := fun f => H.comp_inv f

private def imgPrestack {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y) : GrpdPrestack C where
  sec := fun U => imgGrpd (F.app U)
  res := fun {U V} f =>
    { obj := fun a =>
        ⟨(Y.res f).obj a.1, by
          obtain ⟨x, ⟨h⟩⟩ := a.2
          refine ⟨(X.res f).obj x, ?_⟩
          have hnat : (F.app U).obj ((X.res f).obj x) = (Y.res f).obj ((F.app V).obj x) :=
            congrFun (congrArg GrpdFun.obj (F.nat f)) x
          exact ⟨hnat.symm ▸ (Y.res f).map h⟩⟩
      map := fun m => (Y.res f).map m
      map_id := fun a => (Y.res f).map_id a.1
      map_comp := fun g h => (Y.res f).map_comp g h }
  res_id := fun U => by
    apply grpdFun_ext
    · funext a
      apply Subtype.ext
      exact congrFun (congrArg GrpdFun.obj (Y.res_id U)) a.1
    · intro a b m
      have hY := Y.res_id U
      show HEq ((Y.res (C.id U)).map m) m
      rw [hY]
      exact HEq.rfl
  res_comp := fun {U V W} g f => by
    apply grpdFun_ext
    · funext a
      apply Subtype.ext
      exact congrFun (congrArg GrpdFun.obj (Y.res_comp g f)) a.1
    · intro a b m
      have hY := Y.res_comp g f
      show HEq ((Y.res (C.comp g f)).map m) ((Y.res f).map ((Y.res g).map m))
      rw [hY]
      exact HEq.rfl

private def imgE {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y) : GrpdPrestackMor X (imgPrestack F) where
  app := fun U =>
    { obj := fun x => ⟨(F.app U).obj x, ⟨x, ⟨(Y.sec U).id ((F.app U).obj x)⟩⟩⟩
      map := fun m => (F.app U).map m
      map_id := fun x => (F.app U).map_id x
      map_comp := fun g h => (F.app U).map_comp g h }
  nat := fun {U V} f => by
    apply grpdFun_ext
    · funext x
      apply Subtype.ext
      exact congrFun (congrArg GrpdFun.obj (F.nat f)) x
    · intro x y m
      have hF := F.nat f
      show HEq (((F.app U).comp (X.res f)).map m) (((Y.res f).comp (F.app V)).map m)
      rw [hF]

private def imgM {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y) : GrpdPrestackMor (imgPrestack F) Y where
  app := fun _ =>
    { obj := fun a => a.1
      map := fun m => m
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  nat := fun _ => rfl

private theorem img_factor_comp {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y) : (imgM F).comp (imgE F) = F := by
  cases F with
  | mk app nat => rfl

private theorem imgE_zeroConn {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y) : IsPrestackZeroConn (imgE F) := by
  intro _
  refine Quot.ind (fun a => ?_)
  obtain ⟨x, ⟨h⟩⟩ := a.2
  refine ⟨Quot.mk _ x, ?_⟩
  exact Quot.sound ⟨h⟩

private theorem imgM_negOneTrunc {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y) : IsPrestackNegOneTrunc (imgM F) := by
  intro U
  refine ⟨?_, fun a => ⟨fun _ _ h => h, fun h => ⟨h, rfl⟩⟩⟩
  refine Quot.ind (fun a => Quot.ind (fun b hab => ?_))
  have ⟨h⟩ : Nonempty ((Y.sec U).Hom a.1 b.1) := (grpd_pi0_eq a.1 b.1).mp hab
  exact Quot.sound ⟨h⟩

private theorem grpd_negOneTrunc_pullback {G H K : Grpd} {F : GrpdFun G K}
    (hF : IsGrpdNegOneTrunc F) (J : GrpdFun H K) :
    IsGrpdNegOneTrunc (twoFiberProj2 F J) := by
  constructor
  · refine Quot.ind (fun p => Quot.ind (fun q hpq => ?_))
    have ⟨h⟩ : Nonempty (H.Hom p.snd q.snd) := (grpd_pi0_eq p.snd q.snd).mp hpq
    let target : K.Hom (F.obj p.fst) (F.obj q.fst) :=
      K.comp (K.inv q.iso) (K.comp (J.map h) p.iso)
    obtain ⟨g, hg⟩ := (grpd_negOneTrunc_hom_bij hF p.fst q.fst).2 target
    have hg' : F.map g = target := hg
    refine Quot.sound ⟨{ fst := g, snd := h, comm := ?_ }⟩
    symm
    calc K.comp q.iso (F.map g)
        = K.comp q.iso (K.comp (K.inv q.iso) (K.comp (J.map h) p.iso)) := by rw [hg']
      _ = K.comp (K.comp q.iso (K.inv q.iso)) (K.comp (J.map h) p.iso) := (K.assoc _ _ _).symm
      _ = K.comp (K.id (J.obj q.snd)) (K.comp (J.map h) p.iso) := by rw [K.comp_inv]
      _ = K.comp (J.map h) p.iso := K.id_comp _
  · intro p
    constructor
    · intro m₁ m₂ hm
      have hsnd : m₁.snd = m₂.snd := hm
      have hcomm : K.comp p.iso (F.map m₁.fst) = K.comp p.iso (F.map m₂.fst) := by
        rw [← m₁.comm, ← m₂.comm, hsnd]
      have hFmap : F.map m₁.fst = F.map m₂.fst := grpd_cancel_left p.iso hcomm
      have hfst : m₁.fst = m₂.fst := (grpd_negOneTrunc_hom_bij hF p.fst p.fst).1 hFmap
      cases m₁; cases m₂
      cases hfst; cases hsnd
      rfl
    · intro h
      let target : K.Hom (F.obj p.fst) (F.obj p.fst) :=
        K.comp (K.inv p.iso) (K.comp (J.map h) p.iso)
      obtain ⟨g, hg⟩ := (grpd_negOneTrunc_hom_bij hF p.fst p.fst).2 target
      have hg' : F.map g = target := hg
      refine ⟨{ fst := g, snd := h, comm := ?_ }, rfl⟩
      show K.comp (J.map h) p.iso = K.comp p.iso (F.map g)
      rw [hg', ← K.assoc, K.comp_inv, K.id_comp]; rfl

private def discGrpd (A : Type) : Grpd where
  Obj := A
  Hom := fun x y => PLift (x = y)
  id := fun _ => PLift.up rfl
  comp := fun h g => PLift.up (g.down.trans h.down)
  inv := fun g => PLift.up g.down.symm
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

private theorem plift_eq_heq {A : Type} {a b c d : A} (h1 : a = c) (h2 : b = d)
    (p : PLift (a = b)) (q : PLift (c = d)) : HEq p q := by
  cases h1; cases h2; cases p; cases q; rfl

private def yonedaPrestack (C : SmallCat) (U : C.Obj) : GrpdPrestack C where
  sec := fun V => discGrpd (C.Hom V U)
  res := fun {V W} f =>
    { obj := fun g => C.comp g f
      map := fun {g₁ g₂} h => PLift.up (congrArg (fun k => C.comp k f) h.down)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  res_id := fun V => by
    apply grpdFun_ext
    · funext g; exact C.comp_id g
    · intro a b h
      exact plift_eq_heq (C.comp_id a) (C.comp_id b) _ _
  res_comp := fun {V W Z} g f => by
    apply grpdFun_ext
    · funext k; exact (C.assoc k g f).symm
    · intro a b h
      exact plift_eq_heq (C.assoc a g f).symm (C.assoc b g f).symm _ _

private theorem grpd_id_heq {G : Grpd} {x y : G.Obj} (h : x = y) :
    HEq (G.id x) (G.id y) := by
  cases h; exact HEq.rfl

private def yonedaMor {C : SmallCat} {Y : GrpdPrestack C} (U : C.Obj) (y : (Y.sec U).Obj) :
    GrpdPrestackMor (yonedaPrestack C U) Y where
  app := fun V =>
    { obj := fun f => (Y.res f).obj y
      map := fun {f₁ f₂} h => by
        cases h with
        | up hf =>
          cases hf
          exact (Y.sec V).id ((Y.res f₁).obj y)
      map_id := fun _ => rfl
      map_comp := fun {f₁ f₂ f₃} g h => by
        cases g with
        | up hg =>
          cases hg
          cases h with
          | up hh =>
            cases hh
            exact ((Y.sec V).id_comp _).symm }
  nat := fun {V W} f => by
    apply grpdFun_ext
    · funext g
      exact congrFun (congrArg GrpdFun.obj (Y.res_comp g f)) y
    · intro g₁ g₂ h
      cases h with
      | up hg =>
        cases hg
        show HEq ((Y.sec V).id ((Y.res (C.comp g₁ f)).obj y))
          ((Y.res f).map ((Y.sec W).id ((Y.res g₁).obj y)))
        rw [(Y.res f).map_id]
        exact grpd_id_heq (congrFun (congrArg GrpdFun.obj (Y.res_comp g₁ f)) y)

private theorem prestack_univ_piMono_to_negOneTrunc {C : SmallCat} {X Y : GrpdPrestack C}
    (F : GrpdPrestackMor X Y)
    (hU : ∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
      IsGrpdPiMono (twoFiberProj2 (F.app U) (J.app U))) :
    IsPrestackNegOneTrunc F := by
  intro U
  have hYid : ∀ y : (Y.sec U).Obj, (Y.res (C.id U)).obj y = y := fun y =>
    congrFun (congrArg GrpdFun.obj (Y.res_id U)) y
  constructor
  · refine Quot.ind (fun x₁ => Quot.ind (fun x₂ hx => ?_))
    have ⟨h⟩ : Nonempty ((Y.sec U).Hom ((F.app U).obj x₁) ((F.app U).obj x₂)) :=
      (grpd_pi0_eq _ _).mp hx
    let y := (F.app U).obj x₂
    let J := yonedaMor U y
    have hMono := hU (yonedaPrestack C U) J U
    have hy : (J.app U).obj (C.id U) = y := hYid y
    let p₁ : TwoFiberObj (F.app U) (J.app U) := ⟨x₁, C.id U, hy.symm ▸ h⟩
    let p₂ : TwoFiberObj (F.app U) (J.app U) := ⟨x₂, C.id U, hy.symm ▸ (Y.sec U).id y⟩
    have hp : pi0Map (twoFiberProj2 (F.app U) (J.app U)) (Quot.mk _ p₁) =
        pi0Map (twoFiberProj2 (F.app U) (J.app U)) (Quot.mk _ p₂) := rfl
    have ⟨m⟩ : Nonempty ((TwoFiberProd (F.app U) (J.app U)).Hom p₁ p₂) :=
      (grpd_pi0_eq p₁ p₂).mp (hMono.1 hp)
    exact Quot.sound ⟨m.fst⟩
  · intro x
    let y := (F.app U).obj x
    let J := yonedaMor U y
    have hMono := hU (yonedaPrestack C U) J U
    have hy : (J.app U).obj (C.id U) = y := hYid y
    let eqIso : (Y.sec U).Hom y ((J.app U).obj (C.id U)) := hy.symm ▸ (Y.sec U).id y
    let p₀ : TwoFiberObj (F.app U) (J.app U) := ⟨x, C.id U, eqIso⟩
    constructor
    · intro g₁ g₂ hg
      have hg' : (F.app U).map g₁ = (F.app U).map g₂ := hg
      have hJmap : (J.app U).map (PLift.up (rfl : C.id U = C.id U)) =
          (Y.sec U).id ((J.app U).obj (C.id U)) := rfl
      let g := (X.sec U).comp ((X.sec U).inv g₂) g₁
      have hg0 : (F.app U).map g = (Y.sec U).id y := by
        show (F.app U).map ((X.sec U).comp ((X.sec U).inv g₂) g₁) = (Y.sec U).id y
        rw [(F.app U).map_comp, grpd_map_inv, hg', (Y.sec U).inv_comp]
      let m₁ : TwoFiberHom p₀ p₀ :=
        { fst := g
          snd := PLift.up rfl
          comm := by
            show (Y.sec U).comp ((J.app U).map (PLift.up rfl)) eqIso =
              (Y.sec U).comp eqIso ((F.app U).map g)
            rw [hg0, hJmap, (Y.sec U).comp_id, (Y.sec U).id_comp] }
      let m₂ : TwoFiberHom p₀ p₀ :=
        { fst := (X.sec U).id x
          snd := PLift.up rfl
          comm := by
            show (Y.sec U).comp ((J.app U).map (PLift.up rfl)) eqIso =
              (Y.sec U).comp eqIso ((F.app U).map ((X.sec U).id x))
            rw [(F.app U).map_id, hJmap, (Y.sec U).comp_id, (Y.sec U).id_comp] }
      have hm : m₁ = m₂ := hMono.2 p₀ rfl
      have hgf : g = (X.sec U).id x := congrArg TwoFiberHom.fst hm
      calc g₁ = (X.sec U).comp ((X.sec U).id x) g₁ := ((X.sec U).id_comp g₁).symm
        _ = (X.sec U).comp ((X.sec U).comp g₂ ((X.sec U).inv g₂)) g₁ := by rw [(X.sec U).comp_inv]
        _ = (X.sec U).comp g₂ g := (X.sec U).assoc _ _ _
        _ = (X.sec U).comp g₂ ((X.sec U).id x) := by rw [hgf]
        _ = g₂ := (X.sec U).comp_id g₂
    · intro α
      let p₁ : TwoFiberObj (F.app U) (J.app U) := ⟨x, C.id U, (Y.sec U).comp eqIso α⟩
      have hp : pi0Map (twoFiberProj2 (F.app U) (J.app U)) (Quot.mk _ p₀) =
          pi0Map (twoFiberProj2 (F.app U) (J.app U)) (Quot.mk _ p₁) := rfl
      have ⟨m⟩ : Nonempty ((TwoFiberProd (F.app U) (J.app U)).Hom p₀ p₁) :=
        (grpd_pi0_eq p₀ p₁).mp (hMono.1 hp)
      have hsnd : m.snd = PLift.up rfl := by
        cases m.snd; rfl
      have hJmap : (J.app U).map m.snd = (Y.sec U).id ((J.app U).obj (C.id U)) := by
        rw [hsnd]; rfl
      have hcomm : (Y.sec U).comp ((Y.sec U).comp eqIso α) ((F.app U).map m.fst) = eqIso := by
        have hc := m.comm.symm
        rw [hJmap, (Y.sec U).id_comp] at hc
        exact hc
      have hcomp : (Y.sec U).comp α ((F.app U).map m.fst) = (Y.sec U).id y := by
        apply grpd_cancel_left eqIso
        rw [(Y.sec U).comp_id, ← (Y.sec U).assoc, hcomm]
      refine ⟨(X.sec U).inv m.fst, ?_⟩
      show (F.app U).map ((X.sec U).inv m.fst) = α
      rw [grpd_map_inv]
      calc (Y.sec U).inv ((F.app U).map m.fst)
          = (Y.sec U).comp ((Y.sec U).id y) ((Y.sec U).inv ((F.app U).map m.fst)) :=
              ((Y.sec U).id_comp _).symm
        _ = (Y.sec U).comp ((Y.sec U).comp α ((F.app U).map m.fst))
              ((Y.sec U).inv ((F.app U).map m.fst)) := by rw [hcomp]
        _ = (Y.sec U).comp α ((Y.sec U).comp ((F.app U).map m.fst)
              ((Y.sec U).inv ((F.app U).map m.fst))) := (Y.sec U).assoc _ _ _
        _ = (Y.sec U).comp α ((Y.sec U).id y) := by rw [(Y.sec U).comp_inv]
        _ = α := (Y.sec U).comp_id α

private def unitGrpd : Grpd where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  inv := fun _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

private def bZ2Grpd : Grpd where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  inv := fun a => a
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  inv_comp := fun a => by cases a <;> rfl
  comp_inv := fun a => by cases a <;> rfl

private def constPrestack (C : SmallCat) (G : Grpd) : GrpdPrestack C where
  sec := fun _ => G
  res := fun _ => GrpdFun.id G
  res_id := fun _ => rfl
  res_comp := fun _ _ => rfl

private def basepointToBZ2 (C : SmallCat) :
    GrpdPrestackMor (constPrestack C unitGrpd) (constPrestack C bZ2Grpd) where
  app := fun _ =>
    { obj := fun _ => PUnit.unit
      map := fun _ => false
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  nat := fun _ => rfl

private theorem part1_counterexample (C : SmallCat) (hC : Nonempty C.Obj) :
    ∃ (X Y : GrpdPrestack C) (i : GrpdPrestackMor X Y),
      IsPrestackZeroConn i ∧
      IsPrestackPiMono i ∧
      ¬ IsPrestackEquiv i ∧
      ¬ IsPrestackNegOneTrunc i ∧
      ∃ U : C.Obj, ¬ IsGrpdPiMono (twoFiberProj2 (i.app U) (i.app U)) := by
  obtain ⟨U₀⟩ := hC
  refine ⟨constPrestack C unitGrpd, constPrestack C bZ2Grpd, basepointToBZ2 C,
    ?_, ?_, ?_, ?_, U₀, ?_⟩
  · intro _
    refine Quot.ind (fun _ => ⟨Quot.mk _ PUnit.unit, rfl⟩)
  · intro _
    refine ⟨?_, fun _ _ _ _ => rfl⟩
    refine Quot.ind (fun _ => Quot.ind (fun _ _ => rfl))
  · intro heq
    obtain ⟨_, hsurj⟩ := (heq U₀).2 PUnit.unit
    obtain ⟨_, h⟩ := hsurj true
    exact Bool.false_ne_true h
  · intro hnt
    obtain ⟨_, hsurj⟩ := (hnt U₀).2 PUnit.unit
    obtain ⟨_, h⟩ := hsurj true
    exact Bool.false_ne_true h
  · intro hmono
    let p₀ : TwoFiberObj ((basepointToBZ2 C).app U₀) ((basepointToBZ2 C).app U₀) :=
      ⟨PUnit.unit, PUnit.unit, false⟩
    let p₁ : TwoFiberObj ((basepointToBZ2 C).app U₀) ((basepointToBZ2 C).app U₀) :=
      ⟨PUnit.unit, PUnit.unit, true⟩
    have hp : pi0Map (twoFiberProj2 ((basepointToBZ2 C).app U₀) ((basepointToBZ2 C).app U₀))
        (Quot.mk _ p₀) =
      pi0Map (twoFiberProj2 ((basepointToBZ2 C).app U₀) ((basepointToBZ2 C).app U₀))
        (Quot.mk _ p₁) := rfl
    have ⟨m⟩ : Nonempty ((TwoFiberProd ((basepointToBZ2 C).app U₀) ((basepointToBZ2 C).app U₀)).Hom p₀ p₁) :=
      (grpd_pi0_eq p₀ p₁).mp (hmono.1 hp)
    have hc : false = true := m.comm
    exact Bool.noConfusion hc

/-! ## Part 2 Helpers: Abelian Groups, Homology, Homotopy Fiber & Pullback Exactness -/

private theorem ab_add_zero (A : AbGroup) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (x : A.G) : A.neg (A.neg x) = x := by
  calc A.neg (A.neg x)
      = A.add A.zero (A.neg (A.neg x)) := (A.zero_add _).symm
    _ = A.add (A.add x (A.neg x)) (A.neg (A.neg x)) := by rw [ab_add_right_neg]
    _ = A.add x (A.add (A.neg x) (A.neg (A.neg x))) := A.add_assoc _ _ _
    _ = A.add x A.zero := by rw [ab_add_right_neg]
    _ = x := ab_add_zero A x

private theorem ab_neg_add (A : AbGroup) (x y : A.G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
      A.add_left_neg, ab_add_zero, A.add_left_neg]
  calc A.neg (A.add x y)
      = A.add A.zero (A.neg (A.add x y)) := (A.zero_add _).symm
    _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by rw [hsum]
    _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) :=
        A.add_assoc _ _ _
    _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by rw [ab_add_right_neg]
    _ = A.add (A.neg x) (A.neg y) := ab_add_zero A _

private theorem ab_hom_neg {A B : AbGroup} (h : AbHom A B) (x : A.G) :
    h.toFun (A.neg x) = B.neg (h.toFun x) := by
  have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
    rw [← h.map_add, A.add_left_neg, h.map_zero]
  calc h.toFun (A.neg x)
      = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by rw [B.add_left_neg]
    _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
    _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by
        rw [B.add_comm (h.toFun x)]
    _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
    _ = B.neg (h.toFun x) := ab_add_zero B _

private theorem ab_sub_eq_zero (A : AbGroup) {x y : A.G} (h : A.add x (A.neg y) = A.zero) :
    x = y := by
  calc x = A.add x A.zero := (ab_add_zero A x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [A.add_left_neg]
    _ = A.add (A.add x (A.neg y)) y := (A.add_assoc _ _ _).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := A.zero_add y

private theorem ab_add_sub_cancel (A : AbGroup) (x y : A.G) :
    A.add (A.add x (A.neg y)) y = x := by
  rw [A.add_assoc, A.add_left_neg, ab_add_zero]

private theorem ab_sub_add_sub (A : AbGroup) (x y z : A.G) :
    A.add (A.add x (A.neg y)) (A.add y (A.neg z)) = A.add x (A.neg z) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_left_neg, A.zero_add]

private theorem ab_neg_sub (A : AbGroup) (x y : A.G) :
    A.neg (A.add x (A.neg y)) = A.add y (A.neg x) := by
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private theorem homology_eq_iff (C : ChainCpx) (n : Nat) (a b : Cycle C n) :
    (Quot.mk (fun x y : Cycle C n =>
      ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = (C.obj n).add x.1 ((C.obj n).neg y.1)) a =
      Quot.mk _ b) ↔
    ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = (C.obj n).add a.1 ((C.obj n).neg b.1) := by
  constructor
  · intro h
    let P : Homology C n → Prop :=
      Quot.lift
        (fun c => ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = (C.obj n).add a.1 ((C.obj n).neg c.1))
        (fun c₁ c₂ ⟨w, hw⟩ => propext ⟨
          fun ⟨z, hz⟩ => ⟨(C.obj (n + 1)).add z w, by
            rw [(C.d n).map_add, hz, hw, ab_sub_add_sub]⟩,
          fun ⟨z, hz⟩ => ⟨(C.obj (n + 1)).add z ((C.obj (n + 1)).neg w), by
            rw [(C.d n).map_add, ab_hom_neg, hz, hw, ab_neg_sub, ab_sub_add_sub]⟩⟩)
    have ha : P (Quot.mk _ a) := ⟨(C.obj (n + 1)).zero, by
      rw [(C.d n).map_zero, ab_add_right_neg]⟩
    rw [h] at ha
    exact ha
  · intro h
    exact Quot.sound h

private def zeroCycle (C : ChainCpx) (n : Nat) : Cycle C n :=
  ⟨(C.obj n).zero, by
    cases n with
    | zero => trivial
    | succ m => exact (C.d m).map_zero⟩

private def subCycle (C : ChainCpx) (n : Nat) (a b : Cycle C n) : Cycle C n :=
  ⟨(C.obj n).add a.1 ((C.obj n).neg b.1), by
    cases n with
    | zero => trivial
    | succ m =>
      show (C.d m).toFun ((C.obj (m + 1)).add a.1 ((C.obj (m + 1)).neg b.1)) = (C.obj m).zero
      rw [(C.d m).map_add, ab_hom_neg, a.2, b.2, ab_neg_zero, (C.obj m).zero_add]⟩

private theorem homology_eq_zero_iff (C : ChainCpx) (n : Nat) (a : Cycle C n) :
    (Quot.mk _ a : Homology C n) = Quot.mk _ (zeroCycle C n) ↔
    ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = a.1 := by
  rw [homology_eq_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hz]
    show (C.obj n).add a.1 ((C.obj n).neg (C.obj n).zero) = a.1
    rw [ab_neg_zero, ab_add_zero]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    show (C.d n).toFun z = (C.obj n).add a.1 ((C.obj n).neg (C.obj n).zero)
    rw [ab_neg_zero, ab_add_zero, hz]

private theorem chain_piMono_iff_connecting_surj {C D : ChainCpx} (f : ChainMap C D) :
    IsChainPiMono f ↔ ∀ n : Nat, Function.Surjective (connectingMap f n) := by
  constructor
  · intro hMono n
    refine Quot.ind (fun a => ?_)
    cases n with
    | zero =>
      let c : (C.obj 0).G := a.1.1.1
      let y : (D.obj 1).G := a.1.1.2.2
      have hcy : (f.map 0).toFun c = (D.d 0).toFun y := by
        have h0 : (D.obj 0).add ((f.map 0).toFun c) ((D.obj 0).neg (D.obj 0).zero) = (D.d 0).toFun y := a.1.2
        rw [ab_neg_zero, ab_add_zero] at h0
        exact h0
      have hfc0 : homologyMap f 0 (Quot.mk _ ⟨c, trivial⟩) =
          homologyMap f 0 (Quot.mk _ (zeroCycle C 0)) := by
        apply Quot.sound
        refine ⟨y, ?_⟩
        show (D.d 0).toFun y = (D.obj 0).add ((f.map 0).toFun c) ((D.obj 0).neg ((f.map 0).toFun (C.obj 0).zero))
        rw [(f.map 0).map_zero, ab_neg_zero, ab_add_zero, hcy]
      have hc0 := hMono 0 hfc0
      obtain ⟨w, hw⟩ := (homology_eq_zero_iff C 0 ⟨c, trivial⟩).mp hc0
      let z : (D.obj 1).G := (D.obj 1).add y ((D.obj 1).neg ((f.map 1).toFun w))
      have hz : IsCycle D 1 z := by
        show (D.d 0).toFun ((D.obj 1).add y ((D.obj 1).neg ((f.map 1).toFun w))) = (D.obj 0).zero
        rw [(D.d 0).map_add, ab_hom_neg, f.comm 0 w, hw, ← hcy, ab_add_right_neg]
      refine ⟨Quot.mk _ ⟨z, hz⟩, ?_⟩
      apply Quot.sound
      refine ⟨((C.obj 1).neg w, PUnit.unit, (D.obj 2).zero), ?_⟩
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · show (C.d 0).toFun ((C.obj 1).neg w) = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg c)
        rw [ab_hom_neg, hw, (C.obj 0).zero_add]
      · show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun ((C.obj 1).neg w)) ((D.obj 1).neg (D.obj 1).zero))
            ((D.obj 1).neg ((D.d 1).toFun (D.obj 2).zero)) =
          (D.obj 1).add z ((D.obj 1).neg y)
        rw [ab_hom_neg, ab_neg_zero, ab_add_zero, (D.d 1).map_zero, ab_neg_zero, ab_add_zero]
        show (D.obj 1).neg ((f.map 1).toFun w) =
          (D.obj 1).add ((D.obj 1).add y ((D.obj 1).neg ((f.map 1).toFun w))) ((D.obj 1).neg y)
        rw [(D.obj 1).add_comm y, (D.obj 1).add_assoc, ab_add_right_neg, ab_add_zero]
    | succ m =>
      let c : (C.obj (m + 1)).G := a.1.1
      let y : (D.obj (m + 2)).G := a.1.2.2
      have ha2 := a.2
      have hdc : (C.d m).toFun c = (C.obj m).zero := by
        cases m with
        | zero => exact congrArg (fun t => t.1.1) ha2
        | succ k => exact congrArg (fun t => t.1) ha2
      have hcy : (f.map (m + 1)).toFun c = (D.d (m + 1)).toFun y := by
        have hraw : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun c)
            ((D.obj (m + 1)).neg (D.obj (m + 1)).zero))
            ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun y)) = (D.obj (m + 1)).zero := by
          cases m with
          | zero => exact congrArg (fun t => t.1.2.2) ha2
          | succ k => exact congrArg (fun t => t.2.2) ha2
        rw [ab_neg_zero, ab_add_zero] at hraw
        exact ab_sub_eq_zero (D.obj (m + 1)) hraw
      have hfc0 : homologyMap f (m + 1) (Quot.mk _ ⟨c, hdc⟩) =
          homologyMap f (m + 1) (Quot.mk _ (zeroCycle C (m + 1))) := by
        apply Quot.sound
        refine ⟨y, ?_⟩
        show (D.d (m + 1)).toFun y =
          (D.obj (m + 1)).add ((f.map (m + 1)).toFun c)
            ((D.obj (m + 1)).neg ((f.map (m + 1)).toFun (C.obj (m + 1)).zero))
        rw [(f.map (m + 1)).map_zero, ab_neg_zero, ab_add_zero, hcy]
      have hc0 := hMono (m + 1) hfc0
      obtain ⟨w, hw⟩ := (homology_eq_zero_iff C (m + 1) ⟨c, hdc⟩).mp hc0
      let z : (D.obj (m + 2)).G :=
        (D.obj (m + 2)).add y ((D.obj (m + 2)).neg ((f.map (m + 2)).toFun w))
      have hz : IsCycle D (m + 2) z := by
        show (D.d (m + 1)).toFun ((D.obj (m + 2)).add y ((D.obj (m + 2)).neg ((f.map (m + 2)).toFun w))) =
          (D.obj (m + 1)).zero
        rw [(D.d (m + 1)).map_add, ab_hom_neg, f.comm (m + 1) w, hw, ← hcy, ab_add_right_neg]
      refine ⟨Quot.mk _ ⟨z, hz⟩, ?_⟩
      apply Quot.sound
      refine ⟨((C.obj (m + 2)).neg w, PUnit.unit, (D.obj (m + 3)).zero), ?_⟩
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · show (C.d (m + 1)).toFun ((C.obj (m + 2)).neg w) =
          (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg c)
        rw [ab_hom_neg, hw, (C.obj (m + 1)).zero_add]
      · show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun ((C.obj (m + 2)).neg w))
            ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
            ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun (D.obj (m + 3)).zero)) =
          (D.obj (m + 2)).add z ((D.obj (m + 2)).neg y)
        rw [ab_hom_neg, ab_neg_zero, ab_add_zero, (D.d (m + 2)).map_zero, ab_neg_zero, ab_add_zero]
        show (D.obj (m + 2)).neg ((f.map (m + 2)).toFun w) =
          (D.obj (m + 2)).add ((D.obj (m + 2)).add y ((D.obj (m + 2)).neg ((f.map (m + 2)).toFun w)))
            ((D.obj (m + 2)).neg y)
        rw [(D.obj (m + 2)).add_comm y, (D.obj (m + 2)).add_assoc, ab_add_right_neg, ab_add_zero]
  · intro hSurj n
    refine Quot.ind (fun a => Quot.ind (fun b hab => ?_))
    obtain ⟨y, hy⟩ := (homology_eq_iff D n _ _).mp hab
    let c := subCycle C n a b
    have hfc : (f.map n).toFun c.1 = (D.d n).toFun y := by
      show (f.map n).toFun ((C.obj n).add a.1 ((C.obj n).neg b.1)) = (D.d n).toFun y
      rw [(f.map n).map_add, ab_hom_neg, hy]
    cases n with
    | zero =>
      let cyc : Cycle (HomotopyFiber f) 0 :=
        ⟨⟨(c.1, PUnit.unit, y), by
          show (D.obj 0).add ((f.map 0).toFun c.1) ((D.obj 0).neg (D.obj 0).zero) = (D.d 0).toFun y
          rw [ab_neg_zero, ab_add_zero, hfc]⟩, trivial⟩
      obtain ⟨qz, hqz⟩ := hSurj 0 (Quot.mk _ cyc)
      refine Quot.inductionOn qz (fun z hz => ?_) hqz
      obtain ⟨w, hw⟩ := (homology_eq_iff (HomotopyFiber f) 0 _ _).mp hz
      apply Quot.sound
      refine ⟨(C.obj 1).neg w.1, ?_⟩
      have hw1 : (C.d 0).toFun w.1 = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg c.1) :=
        congrArg (fun t => t.1.1) hw
      rw [(C.obj 0).zero_add] at hw1
      rw [ab_hom_neg, hw1, ab_neg_neg]; rfl
    | succ m =>
      let cyc : Cycle (HomotopyFiber f) (m + 1) :=
        ⟨(c.1, PUnit.unit, y), by
          cases m with
          | zero =>
            apply Subtype.ext
            refine Prod.ext c.2 (Prod.ext rfl ?_)
            show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun c.1) ((D.obj 1).neg (D.obj 1).zero))
              ((D.obj 1).neg ((D.d 1).toFun y)) = (D.obj 1).zero
            rw [ab_neg_zero, ab_add_zero, hfc, ab_add_right_neg]
          | succ k =>
            refine Prod.ext c.2 (Prod.ext rfl ?_)
            show (D.obj (k + 2)).add ((D.obj (k + 2)).add ((f.map (k + 2)).toFun c.1)
              ((D.obj (k + 2)).neg (D.obj (k + 2)).zero))
              ((D.obj (k + 2)).neg ((D.d (k + 2)).toFun y)) = (D.obj (k + 2)).zero
            rw [ab_neg_zero, ab_add_zero, hfc, ab_add_right_neg]⟩
      obtain ⟨qz, hqz⟩ := hSurj (m + 1) (Quot.mk _ cyc)
      refine Quot.inductionOn qz (fun z hz => ?_) hqz
      obtain ⟨w, hw⟩ := (homology_eq_iff (HomotopyFiber f) (m + 1) _ _).mp hz
      apply Quot.sound
      refine ⟨(C.obj (m + 2)).neg w.1, ?_⟩
      have hw1 : (C.d (m + 1)).toFun w.1 =
          (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg c.1) :=
        congrArg (fun t => t.1) hw
      rw [(C.obj (m + 1)).zero_add] at hw1
      rw [ab_hom_neg, hw1, ab_neg_neg]; rfl

private theorem chain_negOneTrunc_iff_hofib_acyclic {C D : ChainCpx} (f : ChainMap C D) :
    IsChainNegOneTrunc f ↔ ∀ n : Nat, Subsingleton (Homology (HomotopyFiber f) n) := by
  constructor
  · intro hTrunc n
    have hMono : IsChainPiMono f := fun k => by
      cases k with
      | zero => exact hTrunc.1
      | succ m => exact (hTrunc.2 m).1
    have hSurjConn := (chain_piMono_iff_connecting_surj f).mp hMono n
    have hConnZero : ∀ qz : Homology D (n + 1),
        connectingMap f n qz = Quot.mk _ (zeroCycle (HomotopyFiber f) n) := by
      refine Quot.ind (fun z => ?_)
      obtain ⟨qw, hqw⟩ := (hTrunc.2 n).2 (Quot.mk _ z)
      refine Quot.inductionOn qw (fun w hw => ?_) hqw
      obtain ⟨u, hu⟩ := (homology_eq_iff D (n + 1) _ _).mp hw
      apply (homology_eq_zero_iff (HomotopyFiber f) n _).mpr
      refine ⟨(w.1, PUnit.unit, u), ?_⟩
      have hfu : (D.obj (n + 1)).add ((f.map (n + 1)).toFun w.1) ((D.obj (n + 1)).neg ((D.d (n + 1)).toFun u)) = z.1 := by
        rw [hu, ab_neg_sub]
        dsimp only
        rw [(D.obj (n + 1)).add_comm z.1, ← (D.obj (n + 1)).add_assoc, ab_add_right_neg, (D.obj (n + 1)).zero_add]
      cases n with
      | zero =>
        apply Subtype.ext
        refine Prod.ext w.2 (Prod.ext rfl ?_)
        show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun w.1) ((D.obj 1).neg (D.obj 1).zero))
          ((D.obj 1).neg ((D.d 1).toFun u)) = z.1
        rw [ab_neg_zero, ab_add_zero, hfu]
      | succ m =>
        refine Prod.ext w.2 (Prod.ext rfl ?_)
        show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun w.1)
          ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun u)) = z.1
        rw [ab_neg_zero, ab_add_zero, hfu]
    refine ⟨fun x y => ?_⟩
    obtain ⟨qx, hqx⟩ := hSurjConn x
    obtain ⟨qy, hqy⟩ := hSurjConn y
    rw [← hqx, ← hqy, hConnZero qx, hConnZero qy]
  · intro hAcyc
    have hSurjConn : ∀ n : Nat, Function.Surjective (connectingMap f n) := fun n x =>
      ⟨Quot.mk _ (zeroCycle D (n + 1)), (hAcyc n).elim _ _⟩
    have hMono := (chain_piMono_iff_connecting_surj f).mpr hSurjConn
    refine ⟨hMono 0, fun n => ⟨hMono (n + 1), ?_⟩⟩
    refine Quot.ind (fun z => ?_)
    have hz0 : connectingMap f n (Quot.mk _ z) = Quot.mk _ (zeroCycle (HomotopyFiber f) n) :=
      (hAcyc n).elim _ _
    obtain ⟨t, ht⟩ := (homology_eq_zero_iff (HomotopyFiber f) n _).mp hz0
    have hw : IsCycle C (n + 1) t.1 := by
      cases n with
      | zero => exact congrArg (fun p => p.1.1) ht
      | succ m => exact congrArg (fun p => p.1) ht
    have hu : (D.d (n + 1)).toFun t.2.2 =
        (D.obj (n + 1)).add ((f.map (n + 1)).toFun t.1) ((D.obj (n + 1)).neg z.1) := by
      have hraw : (D.obj (n + 1)).add ((D.obj (n + 1)).add ((f.map (n + 1)).toFun t.1)
          ((D.obj (n + 1)).neg (D.obj (n + 1)).zero))
          ((D.obj (n + 1)).neg ((D.d (n + 1)).toFun t.2.2)) = z.1 := by
        cases n with
        | zero => exact congrArg (fun p => p.1.2.2) ht
        | succ m => exact congrArg (fun p => p.2.2) ht
      rw [ab_neg_zero, ab_add_zero] at hraw
      calc (D.d (n + 1)).toFun t.2.2
          = (D.obj (n + 1)).add ((D.obj (n + 1)).add ((f.map (n + 1)).toFun t.1)
              ((D.obj (n + 1)).neg ((D.obj (n + 1)).add ((f.map (n + 1)).toFun t.1)
                ((D.obj (n + 1)).neg ((D.d (n + 1)).toFun t.2.2))))) (D.obj (n + 1)).zero := by
              rw [ab_add_zero, ab_neg_sub, (D.obj (n + 1)).add_comm ((D.d (n + 1)).toFun t.2.2),
                ← (D.obj (n + 1)).add_assoc, ab_add_right_neg, (D.obj (n + 1)).zero_add]
        _ = (D.obj (n + 1)).add ((f.map (n + 1)).toFun t.1) ((D.obj (n + 1)).neg z.1) := by
              rw [hraw, ab_add_zero]
    refine ⟨Quot.mk _ ⟨t.1, hw⟩, ?_⟩
    exact Quot.sound ⟨t.2.2, hu⟩

private theorem chain_univ_pb_piMono_iff_negOneTrunc {C D : ChainCpx} (f : ChainMap C D) :
    (∀ (E : ChainCpx) (g : ChainMap E D), IsChainPiMono (homotopyPullbackProj2 f g)) ↔
    IsChainNegOneTrunc f := by
  constructor
  · intro hUniv
    rw [chain_negOneTrunc_iff_hofib_acyclic]
    intro n
    have hInj := hUniv zeroChainCpx (zeroToChainMap D) n
    refine ⟨fun x y => hInj ?_⟩
    have hsub : Subsingleton (Homology zeroChainCpx n) := ⟨by
      refine Quot.ind (fun a => Quot.ind (fun b => ?_))
      have hab : a = b := Subtype.ext rfl
      rw [hab]⟩
    exact hsub.elim _ _
  · intro hTrunc E g n
    have hAcyc := (chain_negOneTrunc_iff_hofib_acyclic f).mp hTrunc
    refine Quot.ind (fun a => Quot.ind (fun b hab => ?_))
    obtain ⟨v, hv⟩ := (homology_eq_iff E n _ _).mp hab
    let p := subCycle (HomotopyPullback f g) n a b
    cases n with
    | zero =>
      let c : (C.obj 0).G := p.1.1.1
      let e : (E.obj 0).G := p.1.1.2.1
      let y : (D.obj 1).G := p.1.1.2.2
      have hev : (E.d 0).toFun v = e := hv
      let y' : (D.obj 1).G := (D.obj 1).add y ((g.map 1).toFun v)
      have hcy' : (D.obj 0).add ((f.map 0).toFun c) ((D.obj 0).neg (D.obj 0).zero) = (D.d 0).toFun y' := by
        rw [ab_neg_zero, ab_add_zero, (D.d 0).map_add, g.comm 0 v, hev]
        have hp2 : (D.obj 0).add ((f.map 0).toFun c) ((D.obj 0).neg ((g.map 0).toFun e)) = (D.d 0).toFun y := p.1.2
        rw [← hp2, ab_add_sub_cancel]
      let fibCyc : Cycle (HomotopyFiber f) 0 := ⟨⟨(c, PUnit.unit, y'), hcy'⟩, trivial⟩
      have hfib0 : Quot.mk _ fibCyc = Quot.mk _ (zeroCycle (HomotopyFiber f) 0) :=
        (hAcyc 0).elim _ _
      obtain ⟨t, ht⟩ := (homology_eq_zero_iff (HomotopyFiber f) 0 fibCyc).mp hfib0
      apply Quot.sound
      refine ⟨(t.1, v, t.2.2), ?_⟩
      apply Subtype.ext
      refine Prod.ext (congrArg (fun q => q.1.1) ht) (Prod.ext hev ?_)
      have ht2 : (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun t.1) ((D.obj 1).neg (D.obj 1).zero))
          ((D.obj 1).neg ((D.d 1).toFun t.2.2)) = y' := congrArg (fun q => q.1.2.2) ht
      rw [ab_neg_zero, ab_add_zero] at ht2
      show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun t.1) ((D.obj 1).neg ((g.map 1).toFun v)))
          ((D.obj 1).neg ((D.d 1).toFun t.2.2)) = y
      calc (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun t.1) ((D.obj 1).neg ((g.map 1).toFun v)))
            ((D.obj 1).neg ((D.d 1).toFun t.2.2))
          = (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun t.1) ((D.obj 1).neg ((D.d 1).toFun t.2.2)))
              ((D.obj 1).neg ((g.map 1).toFun v)) := by
              rw [(D.obj 1).add_assoc, (D.obj 1).add_comm ((D.obj 1).neg ((g.map 1).toFun v)),
                ← (D.obj 1).add_assoc]
        _ = (D.obj 1).add ((D.obj 1).add y ((g.map 1).toFun v)) ((D.obj 1).neg ((g.map 1).toFun v)) := by
              rw [ht2]
        _ = y := by
              rw [(D.obj 1).add_assoc, ab_add_right_neg, ab_add_zero]
    | succ m =>
      let c : (C.obj (m + 1)).G := p.1.1
      let e : (E.obj (m + 1)).G := p.1.2.1
      let y : (D.obj (m + 2)).G := p.1.2.2
      have hev : (E.d (m + 1)).toFun v = e := hv
      have hp2 := p.2
      have hdc : (C.d m).toFun c = (C.obj m).zero := by
        cases m with
        | zero => exact congrArg (fun q => q.1.1) hp2
        | succ k => exact congrArg (fun q => q.1) hp2
      have hdy : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun c)
          ((D.obj (m + 1)).neg ((g.map (m + 1)).toFun e)))
          ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun y)) = (D.obj (m + 1)).zero := by
        cases m with
        | zero => exact congrArg (fun q => q.1.2.2) hp2
        | succ k => exact congrArg (fun q => q.2.2) hp2
      let y' : (D.obj (m + 2)).G := (D.obj (m + 2)).add y ((g.map (m + 2)).toFun v)
      have hcy' : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun c)
          ((D.obj (m + 1)).neg (D.obj (m + 1)).zero))
          ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun y')) = (D.obj (m + 1)).zero := by
        rw [ab_neg_zero, ab_add_zero, (D.d (m + 1)).map_add, g.comm (m + 1) v, hev, ab_neg_add]
        rw [(D.obj (m + 1)).add_comm ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun y)),
          ← (D.obj (m + 1)).add_assoc]
        exact hdy
      let fibCyc : Cycle (HomotopyFiber f) (m + 1) :=
        ⟨(c, PUnit.unit, y'), by
          cases m with
          | zero =>
            apply Subtype.ext
            exact Prod.ext hdc (Prod.ext rfl hcy')
          | succ k =>
            exact Prod.ext hdc (Prod.ext rfl hcy')⟩
      have hfib0 : Quot.mk _ fibCyc = Quot.mk _ (zeroCycle (HomotopyFiber f) (m + 1)) :=
        (hAcyc (m + 1)).elim _ _
      obtain ⟨t, ht⟩ := (homology_eq_zero_iff (HomotopyFiber f) (m + 1) fibCyc).mp hfib0
      apply Quot.sound
      refine ⟨(t.1, v, t.2.2), ?_⟩
      refine Prod.ext (congrArg (fun q => q.1) ht) (Prod.ext hev ?_)
      have ht2 : (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun t.1)
          ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun t.2.2)) = y' := congrArg (fun q => q.2.2) ht
      rw [ab_neg_zero, ab_add_zero] at ht2
      show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun t.1)
          ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun v)))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun t.2.2)) = y
      calc (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun t.1)
            ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun v)))
            ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun t.2.2))
          = (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun t.1)
              ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun t.2.2)))
              ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun v)) := by
              rw [(D.obj (m + 2)).add_assoc, (D.obj (m + 2)).add_comm ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun v)),
                ← (D.obj (m + 2)).add_assoc]
        _ = (D.obj (m + 2)).add ((D.obj (m + 2)).add y ((g.map (m + 2)).toFun v))
              ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun v)) := by
              rw [ht2]
        _ = y := by
              rw [(D.obj (m + 2)).add_assoc, ab_add_right_neg, ab_add_zero]

private def z2AbGroup : AbGroup where
  G := Bool
  zero := false
  add := fun a b => xor a b
  neg := fun a => a
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

private def kz2Cpx (k : Nat) : ChainCpx where
  obj := fun n => if n == k then z2AbGroup else zeroAbGroup
  d := fun n =>
    { toFun := fun _ => (if n == k then z2AbGroup else zeroAbGroup).zero
      map_zero := rfl
      map_add := fun _ _ => ((if n == k then z2AbGroup else zeroAbGroup).zero_add _).symm }
  dd := fun _ _ => rfl

private theorem eq_rec_ab_ne_zero {A B : AbGroup} (h : A = B) (x : A.G) (hx : x ≠ A.zero) :
    (h ▸ x : B.G) ≠ B.zero := by
  cases h
  exact hx

private theorem part2_counterexample (m : Nat) :
    ∃ D : ChainCpx,
      IsChainPiMono (zeroToChainMap D) ∧
      ¬ IsChainNegOneTrunc (zeroToChainMap D) ∧
      ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) ∧
      ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D)) := by
  let D := kz2Cpx (m + 1)
  have hPiMono : IsChainPiMono (zeroToChainMap D) := by
    intro n
    refine Quot.ind (fun a => Quot.ind (fun b _ => ?_))
    have hab : a = b := Subtype.ext rfl
    rw [hab]
  have hNotSub : ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) := by
    intro hSub
    have hDobj : z2AbGroup = D.obj (m + 1) := by
      show z2AbGroup = (if (m + 1) == (m + 1) then z2AbGroup else zeroAbGroup)
      simp only [beq_self_eq_true, ite_true]
    let yTrue : (D.obj (m + 1)).G := hDobj ▸ (true : z2AbGroup.G)
    have hyNe : yTrue ≠ (D.obj (m + 1)).zero :=
      eq_rec_ab_ne_zero hDobj (true : z2AbGroup.G) (fun h => Bool.noConfusion h)
    have hCycTrue : ∃ a : Cycle (HomotopyFiber (zeroToChainMap D)) m,
        (Quot.mk _ a : Homology (HomotopyFiber (zeroToChainMap D)) m) =
          Quot.mk _ (zeroCycle (HomotopyFiber (zeroToChainMap D)) m) → False := by
      cases m with
      | zero =>
        let a : Cycle (HomotopyFiber (zeroToChainMap D)) 0 :=
          ⟨⟨(PUnit.unit, PUnit.unit, yTrue), by
            show (D.obj 0).add (D.obj 0).zero ((D.obj 0).neg (D.obj 0).zero) = (D.obj 0).zero
            rw [ab_neg_zero, (D.obj 0).zero_add]⟩, trivial⟩
        refine ⟨a, fun h => ?_⟩
        obtain ⟨z, hz⟩ := (homology_eq_zero_iff (HomotopyFiber (zeroToChainMap D)) 0 a).mp h
        have hz2 : (D.obj 1).add ((D.obj 1).add (D.obj 1).zero ((D.obj 1).neg (D.obj 1).zero))
            ((D.obj 1).neg (D.obj 1).zero) = yTrue := congrArg (fun p => p.1.2.2) hz
        rw [ab_neg_zero, (D.obj 1).zero_add, (D.obj 1).zero_add] at hz2
        exact hyNe hz2.symm
      | succ k =>
        let a : Cycle (HomotopyFiber (zeroToChainMap D)) (k + 1) :=
          ⟨(PUnit.unit, PUnit.unit, yTrue), by
            cases k with
            | zero =>
              apply Subtype.ext
              refine Prod.ext rfl (Prod.ext rfl ?_)
              show (D.obj 1).add ((D.obj 1).add (D.obj 1).zero ((D.obj 1).neg (D.obj 1).zero))
                ((D.obj 1).neg (D.obj 1).zero) = (D.obj 1).zero
              rw [ab_neg_zero, (D.obj 1).zero_add, (D.obj 1).zero_add]
            | succ j =>
              refine Prod.ext rfl (Prod.ext rfl ?_)
              show (D.obj (j + 2)).add ((D.obj (j + 2)).add (D.obj (j + 2)).zero
                ((D.obj (j + 2)).neg (D.obj (j + 2)).zero))
                ((D.obj (j + 2)).neg (D.obj (j + 2)).zero) = (D.obj (j + 2)).zero
              rw [ab_neg_zero, (D.obj (j + 2)).zero_add, (D.obj (j + 2)).zero_add]⟩
        refine ⟨a, fun h => ?_⟩
        obtain ⟨z, hz⟩ := (homology_eq_zero_iff (HomotopyFiber (zeroToChainMap D)) (k + 1) a).mp h
        have hz2 : (D.obj (k + 2)).add ((D.obj (k + 2)).add (D.obj (k + 2)).zero
            ((D.obj (k + 2)).neg (D.obj (k + 2)).zero))
            ((D.obj (k + 2)).neg (D.obj (k + 2)).zero) = yTrue := congrArg (fun p => p.2.2) hz
        rw [ab_neg_zero, (D.obj (k + 2)).zero_add, (D.obj (k + 2)).zero_add] at hz2
        exact hyNe hz2.symm
    obtain ⟨a, ha⟩ := hCycTrue
    exact ha (hSub.elim _ _)
  have hNotTrunc : ¬ IsChainNegOneTrunc (zeroToChainMap D) := fun h =>
    hNotSub ((chain_negOneTrunc_iff_hofib_acyclic (zeroToChainMap D)).mp h m)
  have hNotPbMono : ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D)) := by
    intro h
    apply hNotSub
    refine ⟨fun x y => h m ?_⟩
    have hsub : Subsingleton (Homology zeroChainCpx m) := ⟨by
      refine Quot.ind (fun a => Quot.ind (fun b => ?_))
      have hab : a = b := Subtype.ext rfl
      rw [hab]⟩
    exact hsub.elim _ _
  exact ⟨D, hPiMono, hNotTrunc, hNotSub, hNotPbMono⟩

end OMA.S_mo_51649

theorem OMA.solution : type_of% @OMA.S_mo_51649.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C X Y F
    refine ⟨⟨OMA.S_mo_51649.imgPrestack F, OMA.S_mo_51649.imgE F, OMA.S_mo_51649.imgM F,
      OMA.S_mo_51649.imgE_zeroConn F, OMA.S_mo_51649.imgM_negOneTrunc F,
      OMA.S_mo_51649.img_factor_comp F⟩, ?_, ?_⟩
    · constructor
      · rintro ⟨hZ, hN⟩ U
        exact ⟨⟨(hN U).1, hZ U⟩, (hN U).2⟩
      · intro hE
        exact ⟨fun U => (hE U).1.2, fun U => ⟨(hE U).1.1, (hE U).2⟩⟩
    · intro hN Z J U
      exact OMA.S_mo_51649.grpd_negOneTrunc_pullback (hN U) (J.app U)
  · intro C X Y F
    constructor
    · exact OMA.S_mo_51649.prestack_univ_piMono_to_negOneTrunc F
    · intro hN Z J U
      have hPb := OMA.S_mo_51649.grpd_negOneTrunc_pullback (hN U) (J.app U)
      exact ⟨hPb.1, fun p => (hPb.2 p).1⟩
  · exact OMA.S_mo_51649.part1_counterexample
  · intro C D f
    exact ⟨OMA.S_mo_51649.chain_piMono_iff_connecting_surj f,
      OMA.S_mo_51649.chain_negOneTrunc_iff_hofib_acyclic f,
      OMA.S_mo_51649.chain_univ_pb_piMono_iff_negOneTrunc f⟩
  · exact OMA.S_mo_51649.part2_counterexample
