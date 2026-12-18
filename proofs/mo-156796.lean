import OMAStatements.S_mo_156796

open OMA.S_mo_156796

namespace OMA.P_mo_156796

/-! ### Part 1: 1D Base Case — Cleavage Monad on Groupoids over `G` -/

private theorem groupoid_inv_id (G : Groupoid) (x : G.toCat.Obj) :
    G.inv (G.toCat.id x) = G.toCat.id x := by
  have h := G.comp_inv (G.toCat.id x)
  rw [G.toCat.id_comp] at h
  exact h

private theorem groupoid_inv_comp (G : Groupoid) {x y z : G.toCat.Obj}
    (g : G.toCat.Hom y z) (f : G.toCat.Hom x y) :
    G.inv (G.toCat.comp g f) = G.toCat.comp (G.inv f) (G.inv g) := by
  have h1 : G.toCat.comp (G.toCat.comp (G.inv f) (G.inv g)) (G.toCat.comp g f) = G.toCat.id x := by
    rw [G.toCat.assoc, ← G.toCat.assoc (G.inv g) g f, G.inv_comp, G.toCat.id_comp, G.inv_comp]
  have h2 := congrArg (fun k => G.toCat.comp k (G.inv (G.toCat.comp g f))) h1
  rw [G.toCat.assoc, G.comp_inv, G.toCat.comp_id, G.toCat.id_comp] at h2
  exact h2.symm

private theorem functor_map_inv {G H : Groupoid} (F : Functor G.toCat H.toCat)
    {x y : G.toCat.Obj} (f : G.toCat.Hom x y) :
    F.map (G.inv f) = H.inv (F.map f) := by
  have h1 : H.toCat.comp (F.map (G.inv f)) (F.map f) = H.toCat.id (F.obj x) := by
    rw [← F.map_comp, G.inv_comp, F.map_id]
  have h2 := congrArg (fun k => H.toCat.comp k (H.inv (F.map f))) h1
  rw [H.toCat.assoc, H.comp_inv, H.toCat.comp_id, H.toCat.id_comp] at h2
  exact h2

private theorem sliceHom_ext {G : Groupoid} {X Y : SliceObj G} {f g : SliceHom G X Y}
    (hobj : ∀ x, f.functor.obj x = g.functor.obj x)
    (hmap : ∀ {x y : X.E.toCat.Obj} (u : X.E.toCat.Hom x y),
      Eq.rec (motive := fun a _ => Y.E.toCat.Hom a (g.functor.obj y))
        (Eq.rec (motive := fun b _ => Y.E.toCat.Hom (f.functor.obj x) b)
          (f.functor.map u) (hobj y))
        (hobj x) = g.functor.map u) : f = g := by
  cases f with
  | mk ff fco fcm =>
    cases g with
    | mk gf gco gcm =>
      cases ff with
      | mk fo fm fmi fmc =>
        cases gf with
        | mk go gm gmi gmc =>
          have hfo : fo = go := funext hobj
          subst hfo
          have hfm : @fm = @gm := by
            funext x y u
            exact hmap u
          subst hfm
          rfl

private abbrev cleavageObj (G : Groupoid) (X : SliceObj G) : SliceObj G where
  E := {
    toCat := {
      Obj := Σ (x : X.E.toCat.Obj) (y : G.toCat.Obj), G.toCat.Hom y (X.proj.obj x)
      Hom := fun a b => X.E.toCat.Hom a.1 b.1
      id := fun a => X.E.toCat.id a.1
      comp := fun g f => X.E.toCat.comp g f
      id_comp := fun f => X.E.toCat.id_comp f
      comp_id := fun f => X.E.toCat.comp_id f
      assoc := fun h g f => X.E.toCat.assoc h g f
    }
    inv := fun f => X.E.inv f
    inv_comp := fun f => X.E.inv_comp f
    comp_inv := fun f => X.E.comp_inv f
  }
  proj := {
    obj := fun a => a.2.1
    map := fun {a b} f => G.toCat.comp (G.inv b.2.2) (G.toCat.comp (X.proj.map f) a.2.2)
    map_id := fun a => by
      rw [X.proj.map_id, G.toCat.id_comp, G.inv_comp]
    map_comp := fun {a b c} g f => by
      rw [X.proj.map_comp]
      have h1 : G.toCat.comp (G.toCat.comp (G.inv c.2.2) (G.toCat.comp (X.proj.map g) b.2.2))
          (G.toCat.comp (G.inv b.2.2) (G.toCat.comp (X.proj.map f) a.2.2)) =
        G.toCat.comp (G.inv c.2.2) (G.toCat.comp (X.proj.map g)
          (G.toCat.comp (G.toCat.comp b.2.2 (G.inv b.2.2)) (G.toCat.comp (X.proj.map f) a.2.2))) := by
        rw [G.toCat.assoc, G.toCat.assoc, G.toCat.assoc]
      rw [h1, G.comp_inv, G.toCat.id_comp, G.toCat.assoc]
  }

private def cleavageMap (G : Groupoid) {X Y : SliceObj G} (F : SliceHom G X Y) :
    SliceHom G (cleavageObj G X) (cleavageObj G Y) where
  functor := {
    obj := fun a =>
      ⟨F.functor.obj a.1, a.2.1,
       Eq.rec (motive := fun b _ => G.toCat.Hom a.2.1 b) a.2.2 (F.comm_obj a.1).symm⟩
    map := fun f => F.functor.map f
    map_id := fun a => F.functor.map_id a.1
    map_comp := fun g f => F.functor.map_comp g f
  }
  comm_obj := fun _ => rfl
  comm_map := fun {a b} f => by
    dsimp only [cleavageObj]
    have haux : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : G.toCat.Obj}
        (hx : x₁ = x₂) (hy : y₁ = y₂)
        (u₁ : G.toCat.Hom z₁ x₂) (u₂ : G.toCat.Hom z₂ y₂)
        (m₁ : G.toCat.Hom x₁ y₁) (m₂ : G.toCat.Hom x₂ y₂),
        Eq.rec (motive := fun p _ => G.toCat.Hom p y₂)
          (Eq.rec (motive := fun q _ => G.toCat.Hom x₁ q) m₁ hy) hx = m₂ →
        G.toCat.comp (G.inv (Eq.rec (motive := fun q _ => G.toCat.Hom z₂ q) u₂ hy.symm))
          (G.toCat.comp m₁ (Eq.rec (motive := fun p _ => G.toCat.Hom z₁ p) u₁ hx.symm)) =
        G.toCat.comp (G.inv u₂) (G.toCat.comp m₂ u₁) := by
      intro _ _ _ _ _ _ hx hy _ _ _ _ hm
      subst hx; subst hy; dsimp only at hm ⊢; rw [hm]
    exact haux (F.comm_obj a.1) (F.comm_obj b.1) a.2.2 b.2.2
      (Y.proj.map (F.functor.map f)) (X.proj.map f) (F.comm_map f)

private def cleavageUnit (G : Groupoid) (X : SliceObj G) : SliceHom G X (cleavageObj G X) where
  functor := {
    obj := fun x => ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun f => by
    dsimp only [cleavageObj]
    rw [G.toCat.comp_id, groupoid_inv_id, G.toCat.id_comp]

private def cleavageMult (G : Groupoid) (X : SliceObj G) :
    SliceHom G (cleavageObj G (cleavageObj G X)) (cleavageObj G X) where
  functor := {
    obj := fun a => ⟨a.1.1, a.2.1, G.toCat.comp a.1.2.2 a.2.2⟩
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun {a b} f => by
    dsimp only [cleavageObj]
    rw [groupoid_inv_comp, G.toCat.assoc, G.toCat.assoc, G.toCat.assoc]

private theorem eqRec_cleavage_map {G : Groupoid} {Y : SliceObj G}
    {a₁ a₂ b₁ b₂ : (cleavageObj G Y).E.toCat.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hfa : a₁.1 = a₂.1) (hfb : b₁.1 = b₂.1)
    (m : Y.E.toCat.Hom a₁.1 b₁.1) :
    Eq.rec (motive := fun x _ => (cleavageObj G Y).E.toCat.Hom x b₂)
      (Eq.rec (motive := fun y _ => (cleavageObj G Y).E.toCat.Hom a₁ y) m hb) ha =
    Eq.rec (motive := fun x _ => Y.E.toCat.Hom x b₂.1)
      (Eq.rec (motive := fun y _ => Y.E.toCat.Hom a₁.1 y) m hfb) hfa := by
  subst ha; subst hb; rfl

private abbrev cleavageMonad (G : Groupoid) : SliceMonad G where
  obj := cleavageObj G
  map := cleavageMap G
  map_id X := sliceHom_ext (fun _ => rfl) (fun _ => rfl)
  map_comp {X Y Z} g f := by
    have hobj : ∀ a : (cleavageObj G X).E.toCat.Obj,
        (cleavageMap G (SliceHom.comp g f)).functor.obj a =
        (SliceHom.comp (cleavageMap G g) (cleavageMap G f)).functor.obj a := by
      rintro ⟨x, y, u⟩
      dsimp only [cleavageMap, SliceHom.comp]
      have haux : ∀ {p₁ p₂ p₃ : G.toCat.Obj} (h1 : p₁ = p₂) (h2 : p₂ = p₃)
          (v : G.toCat.Hom y p₃),
          Eq.rec (motive := fun b _ => G.toCat.Hom y b) v (h1.trans h2).symm =
          Eq.rec (motive := fun b _ => G.toCat.Hom y b)
            (Eq.rec (motive := fun b _ => G.toCat.Hom y b) v h2.symm) h1.symm := by
        intro _ _ _ h1 h2 _; subst h1; subst h2; rfl
      exact congrArg (fun w => (⟨g.functor.obj (f.functor.obj x), y, w⟩ : (cleavageObj G Z).E.toCat.Obj))
        (haux (g.comm_obj (f.functor.obj x)) (f.comm_obj x) u)
    exact sliceHom_ext hobj (fun {a b} u => eqRec_cleavage_map (hobj a) (hobj b) rfl rfl _)
  unit := cleavageUnit G
  unit_nat {X Y} f := by
    have hobj : ∀ x : X.E.toCat.Obj,
        (SliceHom.comp (cleavageMap G f) (cleavageUnit G X)).functor.obj x =
        (SliceHom.comp (cleavageUnit G Y) f).functor.obj x := by
      intro x
      dsimp only [cleavageMap, cleavageUnit, SliceHom.comp]
      have haux : ∀ {p₁ p₂ : G.toCat.Obj} (h : p₁ = p₂),
          (⟨p₂, Eq.rec (motive := fun b _ => G.toCat.Hom p₂ b) (G.toCat.id p₂) h.symm⟩ :
            Σ y : G.toCat.Obj, G.toCat.Hom y p₁) =
          ⟨p₁, G.toCat.id p₁⟩ := by
        intro _ _ h; subst h; rfl
      exact congrArg (fun p => (⟨f.functor.obj x, p⟩ : (cleavageObj G Y).E.toCat.Obj)) (haux (f.comm_obj x))
    exact sliceHom_ext hobj (fun {x y} u => eqRec_cleavage_map (hobj x) (hobj y) rfl rfl _)
  mult := cleavageMult G
  mult_nat {X Y} f := by
    have hobj : ∀ a : (cleavageObj G (cleavageObj G X)).E.toCat.Obj,
        (SliceHom.comp (cleavageMap G f) (cleavageMult G X)).functor.obj a =
        (SliceHom.comp (cleavageMult G Y) (cleavageMap G (cleavageMap G f))).functor.obj a := by
      rintro ⟨⟨x, y, u⟩, z, v⟩
      dsimp only [cleavageMap, cleavageMult, SliceHom.comp]
      have haux : ∀ {p₁ p₂ : G.toCat.Obj} (h : p₁ = p₂) (u₀ : G.toCat.Hom y p₂),
          Eq.rec (motive := fun b _ => G.toCat.Hom z b) (G.toCat.comp u₀ v) h.symm =
          G.toCat.comp (Eq.rec (motive := fun b _ => G.toCat.Hom y b) u₀ h.symm) v := by
        intro _ _ h _; subst h; rfl
      exact congrArg (fun w => (⟨f.functor.obj x, z, w⟩ : (cleavageObj G Y).E.toCat.Obj))
        (haux (f.comm_obj x) u)
    exact sliceHom_ext hobj (fun {a b} u => eqRec_cleavage_map (hobj a) (hobj b) rfl rfl _)
  left_unit X := by
    have hobj : ∀ a : (cleavageObj G X).E.toCat.Obj,
        (SliceHom.comp (cleavageMult G X) (cleavageUnit G (cleavageObj G X))).functor.obj a =
        (SliceHom.id (cleavageObj G X)).functor.obj a := by
      rintro ⟨x, y, u⟩
      dsimp only [cleavageMult, cleavageUnit, SliceHom.comp, SliceHom.id]
      rw [G.toCat.comp_id]
    exact sliceHom_ext hobj (fun {a b} u => eqRec_cleavage_map (hobj a) (hobj b) rfl rfl _)
  right_unit X := by
    have hobj : ∀ a : (cleavageObj G X).E.toCat.Obj,
        (SliceHom.comp (cleavageMult G X) (cleavageMap G (cleavageUnit G X))).functor.obj a =
        (SliceHom.id (cleavageObj G X)).functor.obj a := by
      rintro ⟨x, y, u⟩
      dsimp only [cleavageMult, cleavageMap, cleavageUnit, SliceHom.comp, SliceHom.id]
      rw [G.toCat.id_comp]
    exact sliceHom_ext hobj (fun {a b} u => eqRec_cleavage_map (hobj a) (hobj b) rfl rfl _)
  assoc X := by
    have hobj : ∀ a : (cleavageObj G (cleavageObj G (cleavageObj G X))).E.toCat.Obj,
        (SliceHom.comp (cleavageMult G X) (cleavageMult G (cleavageObj G X))).functor.obj a =
        (SliceHom.comp (cleavageMult G X) (cleavageMap G (cleavageMult G X))).functor.obj a := by
      rintro ⟨⟨⟨x, y, u⟩, z, v⟩, w, t⟩
      dsimp only [cleavageMult, cleavageMap, SliceHom.comp]
      rw [G.toCat.assoc]
    exact sliceHom_ext hobj (fun {a b} u => eqRec_cleavage_map (hobj a) (hobj b) rfl rfl _)

private theorem sliceAlg_unit_obj {G : Groupoid} {X : SliceObj G}
    (A : SliceMonadAlg G (cleavageMonad G) X) (x : X.E.toCat.Obj) :
    A.act.functor.obj ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩ = x := by
  have h := congrArg (fun m => m.functor.obj x) A.unit_law
  exact h

private theorem sliceAlg_unit_map {G : Groupoid} {X : SliceObj G}
    (A : SliceMonadAlg G (cleavageMonad G) X) {x y : X.E.toCat.Obj} (f : X.E.toCat.Hom x y) :
    Eq.rec (motive := fun a _ => X.E.toCat.Hom a y)
      (Eq.rec (motive := fun b _ => X.E.toCat.Hom
          (A.act.functor.obj ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩) b)
        (A.act.functor.map (x := ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩)
          (y := ⟨y, X.proj.obj y, G.toCat.id (X.proj.obj y)⟩) f)
        (sliceAlg_unit_obj A y))
      (sliceAlg_unit_obj A x) = f := by
  have haux : ∀ (F₁ F₂ : SliceHom G X X), F₁ = F₂ →
      ∀ (hx : F₁.functor.obj x = F₂.functor.obj x) (hy : F₁.functor.obj y = F₂.functor.obj y),
      Eq.rec (motive := fun a _ => X.E.toCat.Hom a (F₂.functor.obj y))
        (Eq.rec (motive := fun b _ => X.E.toCat.Hom (F₁.functor.obj x) b) (F₁.functor.map f) hy) hx =
      F₂.functor.map f := by
    intro _ _ h _ _; subst h; rfl
  exact haux (SliceHom.comp A.act (cleavageUnit G X)) (SliceHom.id X) A.unit_law
    (sliceAlg_unit_obj A x) (sliceAlg_unit_obj A y)

private theorem sliceAlg_assoc_obj {G : Groupoid} {X : SliceObj G}
    (A : SliceMonadAlg G (cleavageMonad G) X) (x : X.E.toCat.Obj)
    {y z : G.toCat.Obj} (u : G.toCat.Hom y (X.proj.obj x)) (v : G.toCat.Hom z y) :
    A.act.functor.obj ⟨A.act.functor.obj ⟨x, y, u⟩, z,
      Eq.rec (motive := fun a _ => G.toCat.Hom z a) v (A.act.comm_obj ⟨x, y, u⟩).symm⟩ =
    A.act.functor.obj ⟨x, z, G.toCat.comp u v⟩ := by
  have h := congrArg (fun m => m.functor.obj ⟨⟨x, y, u⟩, z, v⟩) A.assoc_law
  exact h.symm

private def sliceAlgToFib {G : Groupoid} {X : SliceObj G}
    (A : SliceMonadAlg G (cleavageMonad G) X) : SplitClovenFib G X where
  liftObj x {_} u := A.act.functor.obj ⟨x, _, u⟩
  liftObj_proj x {_} u := A.act.comm_obj ⟨x, _, u⟩
  liftMor x {y} u :=
    Eq.rec (motive := fun b _ => X.E.toCat.Hom (A.act.functor.obj ⟨x, y, u⟩) b)
      (A.act.functor.map (x := ⟨x, y, u⟩) (y := ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩)
        (X.E.toCat.id x))
      (sliceAlg_unit_obj A x)
  liftMor_proj x {y} u := by
    have hcm := A.act.comm_map (x := ⟨x, y, u⟩)
      (y := ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩) (X.E.toCat.id x)
    dsimp only [cleavageMonad, cleavageObj] at hcm
    rw [X.proj.map_id, G.toCat.id_comp, groupoid_inv_id, G.toCat.id_comp] at hcm
    have hu := sliceAlg_unit_obj A x
    have haux : ∀ {a₁ b₁ b₂ : X.E.toCat.Obj} (hb : b₁ = b₂) (ha : X.proj.obj a₁ = y)
        (hb' : X.proj.obj b₁ = X.proj.obj b₂) (m : X.E.toCat.Hom a₁ b₁)
        (u₀ : G.toCat.Hom y (X.proj.obj b₂)),
        Eq.rec (motive := fun p _ => G.toCat.Hom p (X.proj.obj b₂))
          (Eq.rec (motive := fun q _ => G.toCat.Hom (X.proj.obj a₁) q) (X.proj.map m) hb') ha = u₀ →
        Eq.rec (motive := fun p _ => G.toCat.Hom p (X.proj.obj b₂))
          (X.proj.map (Eq.rec (motive := fun q _ => X.E.toCat.Hom a₁ q) m hb)) ha = u₀ := by
      intro _ _ _ hb ha hb' m u₀ hm; subst hb; exact hm
    exact haux hu (A.act.comm_obj ⟨x, y, u⟩)
      (A.act.comm_obj ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩) _ u hcm
  liftObj_id x := sliceAlg_unit_obj A x
  liftMor_id x := by
    have h := sliceAlg_unit_map A (X.E.toCat.id x)
    exact h
  liftObj_comp x {y z} u v := sliceAlg_assoc_obj A x u v
  liftMor_comp x {y z} u v := by
    have hassoc := A.assoc_law
    let a : (cleavageObj G (cleavageObj G X)).E.toCat.Obj := ⟨⟨x, y, u⟩, z, v⟩
    let b : (cleavageObj G (cleavageObj G X)).E.toCat.Obj :=
      ⟨⟨x, y, u⟩, y, G.toCat.id y⟩
    have hmap_ab :
        Eq.rec (motive := fun p _ => X.E.toCat.Hom p (A.act.functor.obj ⟨x, y, u⟩))
          (A.act.functor.map (x := ⟨x, z, G.toCat.comp u v⟩) (y := ⟨x, y, u⟩) (X.E.toCat.id x))
          (sliceAlg_assoc_obj A x u v).symm =
        Eq.rec (motive := fun q _ => X.E.toCat.Hom
            (A.act.functor.obj ⟨A.act.functor.obj ⟨x, y, u⟩, z,
              Eq.rec (motive := fun r _ => G.toCat.Hom z r) v (A.act.comm_obj ⟨x, y, u⟩).symm⟩) q)
          (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y, u⟩, z,
              Eq.rec (motive := fun r _ => G.toCat.Hom z r) v (A.act.comm_obj ⟨x, y, u⟩).symm⟩)
            (y := ⟨A.act.functor.obj ⟨x, y, u⟩, X.proj.obj (A.act.functor.obj ⟨x, y, u⟩),
              G.toCat.id (X.proj.obj (A.act.functor.obj ⟨x, y, u⟩))⟩)
            (X.E.toCat.id (A.act.functor.obj ⟨x, y, u⟩)))
          (sliceAlg_unit_obj A (A.act.functor.obj ⟨x, y, u⟩)) := by
      have h1 : ∀ (f g : SliceHom G (cleavageObj G (cleavageObj G X)) X), f = g →
          ∀ (p q : (cleavageObj G (cleavageObj G X)).E.toCat.Obj)
            (m : (cleavageObj G (cleavageObj G X)).E.toCat.Hom p q)
            (hp : f.functor.obj p = g.functor.obj p)
            (hq : f.functor.obj q = g.functor.obj q),
            Eq.rec (motive := fun r _ => X.E.toCat.Hom r (g.functor.obj q))
              (Eq.rec (motive := fun s _ => X.E.toCat.Hom (f.functor.obj p) s)
                (f.functor.map m) hq) hp = g.functor.map m := by
        intro f g hfg p q m hp hq
        subst hfg; rfl
      have h2 := h1 (SliceHom.comp A.act (cleavageMult G X))
        (SliceHom.comp A.act (cleavageMap G A.act)) hassoc a b (X.E.toCat.id x)
        (congrArg (fun k => k.functor.obj a) hassoc)
        (congrArg (fun k => k.functor.obj b) hassoc)
      dsimp only [SliceHom.comp, cleavageMult, cleavageMap, a, b] at h2
      have hcb := A.act.comm_obj ⟨x, y, u⟩
      have hu2 : G.toCat.comp u (G.toCat.id y) = u := G.toCat.comp_id u
      have hobj_b : A.act.functor.obj ⟨x, y, G.toCat.comp u (G.toCat.id y)⟩ =
          A.act.functor.obj ⟨x, y, u⟩ := by rw [hu2]
      have hunit_b := sliceAlg_unit_obj A (A.act.functor.obj ⟨x, y, u⟩)
      have hrec : ∀ {p₁ p₂ q₁ q₂ : X.E.toCat.Obj}
          (hp : p₁ = p₂) (hq : q₁ = q₂)
          (m₁ : X.E.toCat.Hom p₁ q₁) (m₂ : X.E.toCat.Hom p₂ q₂),
          Eq.rec (motive := fun r _ => X.E.toCat.Hom r q₂)
            (Eq.rec (motive := fun s _ => X.E.toCat.Hom p₁ s) m₁ hq) hp = m₂ →
          Eq.rec (motive := fun r _ => X.E.toCat.Hom r q₁) m₁ hp =
            Eq.rec (motive := fun s _ => X.E.toCat.Hom p₂ s) m₂ hq.symm := by
        intro p₁ p₂ q₁ q₂ hp hq m₁ m₂ hm
        subst hp; subst hq; exact hm
      have h2' := hrec _ _ _ _ h2
      -- Transport along hu2 and hcb to match exact endpoints
      have hmap_id : A.act.functor.map (x := ⟨x, y, u⟩) (y := ⟨x, y, u⟩) (X.E.toCat.id x) =
          X.E.toCat.id (A.act.functor.obj ⟨x, y, u⟩) := A.act.functor.map_id ⟨x, y, u⟩
      have hfin : Eq.rec (motive := fun r _ => X.E.toCat.Hom r (A.act.functor.obj ⟨x, y, u⟩))
            (A.act.functor.map (x := ⟨x, z, G.toCat.comp u v⟩) (y := ⟨x, y, u⟩) (X.E.toCat.id x))
            (sliceAlg_assoc_obj A x u v).symm =
          Eq.rec (motive := fun q _ => X.E.toCat.Hom
              (A.act.functor.obj ⟨A.act.functor.obj ⟨x, y, u⟩, z,
                Eq.rec (motive := fun r _ => G.toCat.Hom z r) v (A.act.comm_obj ⟨x, y, u⟩).symm⟩) q)
            (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y, u⟩, z,
                Eq.rec (motive := fun r _ => G.toCat.Hom z r) v (A.act.comm_obj ⟨x, y, u⟩).symm⟩)
              (y := ⟨A.act.functor.obj ⟨x, y, u⟩, X.proj.obj (A.act.functor.obj ⟨x, y, u⟩),
                G.toCat.id (X.proj.obj (A.act.functor.obj ⟨x, y, u⟩))⟩)
              (X.E.toCat.id (A.act.functor.obj ⟨x, y, u⟩)))
            (sliceAlg_unit_obj A (A.act.functor.obj ⟨x, y, u⟩)) := by
        -- Prove directly by generalizing hcb and hu2
        clear h1 h2 hrec hmap_id hobj_b hunit_b
        have hcomp_id : ∀ {y₀ : G.toCat.Obj} (u₀ : G.toCat.Hom y₀ (X.proj.obj x))
            (v₀ : G.toCat.Hom z y₀),
            Eq.rec (motive := fun r _ => X.E.toCat.Hom r (A.act.functor.obj ⟨x, y₀, u₀⟩))
              (A.act.functor.map (x := ⟨x, z, G.toCat.comp u₀ v₀⟩) (y := ⟨x, y₀, u₀⟩) (X.E.toCat.id x))
              (sliceAlg_assoc_obj A x u₀ v₀).symm =
            Eq.rec (motive := fun q _ => X.E.toCat.Hom
                (A.act.functor.obj ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, z,
                  Eq.rec (motive := fun r _ => G.toCat.Hom z r) v₀ (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩) q)
              (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, z,
                  Eq.rec (motive := fun r _ => G.toCat.Hom z r) v₀ (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                (y := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, X.proj.obj (A.act.functor.obj ⟨x, y₀, u₀⟩),
                  G.toCat.id (X.proj.obj (A.act.functor.obj ⟨x, y₀, u₀⟩))⟩)
                (X.E.toCat.id (A.act.functor.obj ⟨x, y₀, u₀⟩)))
              (sliceAlg_unit_obj A (A.act.functor.obj ⟨x, y₀, u₀⟩)) := by
          intro y₀ u₀ v₀

          -- Both sides of h2'' are HEq! Use Eq.rec transport cleanly:
          have hheq : HEq
              (A.act.functor.map (x := ⟨x, z, G.toCat.comp u₀ v₀⟩) (y := ⟨x, y₀, u₀⟩) (X.E.toCat.id x))
              (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, z,
                  Eq.rec (motive := fun r _ => G.toCat.Hom z r) v₀ (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                (y := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, X.proj.obj (A.act.functor.obj ⟨x, y₀, u₀⟩),
                  G.toCat.id (X.proj.obj (A.act.functor.obj ⟨x, y₀, u₀⟩))⟩)
                (X.E.toCat.id (A.act.functor.obj ⟨x, y₀, u₀⟩))) := by
            have hL : HEq
                (A.act.functor.map (x := ⟨x, z, G.toCat.comp u₀ v₀⟩) (y := ⟨x, y₀, u₀⟩) (X.E.toCat.id x))
                (A.act.functor.map (x := ⟨x, z, G.toCat.comp u₀ v₀⟩) (y := ⟨x, y₀, G.toCat.comp u₀ (G.toCat.id y₀)⟩) (X.E.toCat.id x)) := by
              have hcid : G.toCat.comp u₀ (G.toCat.id y₀) = u₀ := G.toCat.comp_id u₀
              revert hcid
              generalize G.toCat.comp u₀ (G.toCat.id y₀) = u₁
              intro hcid; subst hcid; exact HEq.rfl
            have hR : HEq
                (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, z,
                    Eq.rec (motive := fun r _ => G.toCat.Hom z r) v₀ (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                  (y := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, y₀,
                    Eq.rec (motive := fun r _ => G.toCat.Hom y₀ r) (G.toCat.id y₀) (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                  (A.act.functor.map (x := ⟨x, y₀, u₀⟩) (y := ⟨x, y₀, u₀⟩) (X.E.toCat.id x)))
                (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, z,
                    Eq.rec (motive := fun r _ => G.toCat.Hom z r) v₀ (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                  (y := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, X.proj.obj (A.act.functor.obj ⟨x, y₀, u₀⟩),
                    G.toCat.id (X.proj.obj (A.act.functor.obj ⟨x, y₀, u₀⟩))⟩)
                  (X.E.toCat.id (A.act.functor.obj ⟨x, y₀, u₀⟩))) := by
              have hmid : A.act.functor.map (x := ⟨x, y₀, u₀⟩) (y := ⟨x, y₀, u₀⟩) (X.E.toCat.id x) =
                  X.E.toCat.id (A.act.functor.obj ⟨x, y₀, u₀⟩) := A.act.functor.map_id ⟨x, y₀, u₀⟩
              rw [hmid]
              have hRaux : ∀ (o : X.E.toCat.Obj) {p₂ : G.toCat.Obj} (hp : X.proj.obj o = p₂)
                  (u₁ : G.toCat.Hom z (X.proj.obj o)),
                  HEq (A.act.functor.map (x := ⟨o, z, u₁⟩)
                        (y := ⟨o, p₂, Eq.rec (motive := fun r _ => G.toCat.Hom p₂ r) (G.toCat.id p₂) hp.symm⟩)
                        (X.E.toCat.id o))
                      (A.act.functor.map (x := ⟨o, z, u₁⟩)
                        (y := ⟨o, X.proj.obj o, G.toCat.id (X.proj.obj o)⟩)
                        (X.E.toCat.id o)) := by
                intro o p₂ hp u₁; subst hp; exact HEq.rfl
              exact hRaux (A.act.functor.obj ⟨x, y₀, u₀⟩) (A.act.comm_obj ⟨x, y₀, u₀⟩) _
            have hM : HEq
                (A.act.functor.map (x := ⟨x, z, G.toCat.comp u₀ v₀⟩) (y := ⟨x, y₀, G.toCat.comp u₀ (G.toCat.id y₀)⟩) (X.E.toCat.id x))
                (A.act.functor.map (x := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, z,
                    Eq.rec (motive := fun r _ => G.toCat.Hom z r) v₀ (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                  (y := ⟨A.act.functor.obj ⟨x, y₀, u₀⟩, y₀,
                    Eq.rec (motive := fun r _ => G.toCat.Hom y₀ r) (G.toCat.id y₀) (A.act.comm_obj ⟨x, y₀, u₀⟩).symm⟩)
                  (A.act.functor.map (x := ⟨x, y₀, u₀⟩) (y := ⟨x, y₀, u₀⟩) (X.E.toCat.id x))) := by
              have hMaux : ∀ (f g : SliceHom G (cleavageObj G (cleavageObj G X)) X), f = g →
                  ∀ (p q : (cleavageObj G (cleavageObj G X)).E.toCat.Obj)
                    (m : (cleavageObj G (cleavageObj G X)).E.toCat.Hom p q),
                    HEq (f.functor.map m) (g.functor.map m) := by
                intro f g hfg _ _ _; subst hfg; exact HEq.rfl
              exact hMaux (SliceHom.comp A.act (cleavageMult G X))
                (SliceHom.comp A.act (cleavageMap G A.act)) hassoc
                ⟨⟨x, y₀, u₀⟩, z, v₀⟩ ⟨⟨x, y₀, u₀⟩, y₀, G.toCat.id y₀⟩ (X.E.toCat.id x)
            exact hL.trans (hM.trans hR)
          apply eq_of_heq
          have hEqRec1 : ∀ {p₁ p₂ q : X.E.toCat.Obj} (hp : p₁ = p₂) (m : X.E.toCat.Hom p₁ q),
              HEq (Eq.rec (motive := fun r _ => X.E.toCat.Hom r q) m hp) m := by
            intro _ _ _ hp _; subst hp; exact HEq.rfl
          have hEqRec2 : ∀ {p q₁ q₂ : X.E.toCat.Obj} (hq : q₁ = q₂) (m : X.E.toCat.Hom p q₁),
              HEq (Eq.rec (motive := fun s _ => X.E.toCat.Hom p s) m hq) m := by
            intro _ _ _ hq _; subst hq; exact HEq.rfl
          exact (hEqRec1 _ _).trans (hheq.trans (hEqRec2 _ _).symm)
        exact hcomp_id u v
      exact hfin
    -- Now compose on the left with liftMor x u and use functoriality of A.act!
    have hcomp_act := A.act.functor.map_comp
      (x := ⟨x, z, G.toCat.comp u v⟩) (y := ⟨x, y, u⟩)
      (z := ⟨x, X.proj.obj x, G.toCat.id (X.proj.obj x)⟩)
      (X.E.toCat.id x) (X.E.toCat.id x)
    dsimp only [cleavageMonad, cleavageObj] at hcomp_act
    rw [X.E.toCat.id_comp] at hcomp_act
    rw [← hmap_ab]
    have haux : ∀ {p₁ p₂ q r₁ r₂ : X.E.toCat.Obj}
        (hp : p₁ = p₂) (hr : r₁ = r₂)
        (f : X.E.toCat.Hom q r₁) (g : X.E.toCat.Hom p₂ q),
        Eq.rec (motive := fun a _ => X.E.toCat.Hom a r₂)
          (X.E.toCat.comp (Eq.rec (motive := fun b _ => X.E.toCat.Hom q b) f hr)
            (Eq.rec (motive := fun a _ => X.E.toCat.Hom a q) g hp.symm)) hp =
        Eq.rec (motive := fun b _ => X.E.toCat.Hom p₂ b) (X.E.toCat.comp f g) hr := by
      intro _ _ _ _ _ hp hr _ _; subst hp; subst hr; rfl
    rw [haux, ← hcomp_act]

private def fibToSliceAlg {G : Groupoid} {X : SliceObj G}
    (S : SplitClovenFib G X) : SliceMonadAlg G (cleavageMonad G) X where
  act := {
    functor := {
      obj := fun a => S.liftObj a.1 a.2.2
      map := fun {a b} f =>
        X.E.toCat.comp (X.E.inv (S.liftMor b.1 b.2.2)) (X.E.toCat.comp f (S.liftMor a.1 a.2.2))
      map_id := fun a => by
        dsimp only [cleavageMonad, cleavageObj]
        rw [X.E.toCat.id_comp, X.E.inv_comp]
      map_comp := fun {a b c} g f => by
        have h1 : X.E.toCat.comp
            (X.E.toCat.comp (X.E.inv (S.liftMor c.1 c.2.2)) (X.E.toCat.comp g (S.liftMor b.1 b.2.2)))
            (X.E.toCat.comp (X.E.inv (S.liftMor b.1 b.2.2)) (X.E.toCat.comp f (S.liftMor a.1 a.2.2))) =
          X.E.toCat.comp (X.E.inv (S.liftMor c.1 c.2.2)) (X.E.toCat.comp g
            (X.E.toCat.comp (X.E.toCat.comp (S.liftMor b.1 b.2.2) (X.E.inv (S.liftMor b.1 b.2.2)))
              (X.E.toCat.comp f (S.liftMor a.1 a.2.2)))) := by
          rw [X.E.toCat.assoc, X.E.toCat.assoc, X.E.toCat.assoc]
        rw [h1, X.E.comp_inv, X.E.toCat.id_comp, X.E.toCat.assoc]
    }
    comm_obj := fun a => S.liftObj_proj a.1 a.2.2
    comm_map := fun {a b} f => by
      dsimp only [cleavageMonad, cleavageObj]
      rw [X.proj.map_comp (X.E.inv (S.liftMor b.1 b.2.2)), X.proj.map_comp f, functor_map_inv X.proj]
      have haux : ∀ {pa pb : G.toCat.Obj} (hpa : pa = a.2.1) (hpb : pb = b.2.1)
          (ma : G.toCat.Hom pa (X.proj.obj a.1)) (mb : G.toCat.Hom pb (X.proj.obj b.1)),
          Eq.rec (motive := fun q _ => G.toCat.Hom q (X.proj.obj a.1)) ma hpa = a.2.2 →
          Eq.rec (motive := fun q _ => G.toCat.Hom q (X.proj.obj b.1)) mb hpb = b.2.2 →
          Eq.rec (motive := fun p _ => G.toCat.Hom p b.2.1)
            (Eq.rec (motive := fun q _ => G.toCat.Hom pa q)
              (G.toCat.comp (G.inv mb) (G.toCat.comp (X.proj.map f) ma)) hpb) hpa =
          G.toCat.comp (G.inv b.2.2) (G.toCat.comp (X.proj.map f) a.2.2) := by
        intro _ _ hpa hpb _ _ ha hb; subst hpa; subst hpb; dsimp only at ha hb ⊢; rw [ha, hb]
      exact haux (S.liftObj_proj a.1 a.2.2) (S.liftObj_proj b.1 b.2.2)
        (X.proj.map (S.liftMor a.1 a.2.2)) (X.proj.map (S.liftMor b.1 b.2.2))
        (S.liftMor_proj a.1 a.2.2) (S.liftMor_proj b.1 b.2.2)
  }
  unit_law := sliceHom_ext (fun x => S.liftObj_id x) (fun {x y} f => by
      dsimp only [cleavageMonad, cleavageUnit, SliceHom.comp, SliceHom.id]
      have haux : ∀ {ox oy : X.E.toCat.Obj} (hx : ox = x) (hy : oy = y)
          (mx : X.E.toCat.Hom ox x) (my : X.E.toCat.Hom oy y),
          Eq.rec (motive := fun a _ => X.E.toCat.Hom a x) mx hx = X.E.toCat.id x →
          Eq.rec (motive := fun a _ => X.E.toCat.Hom a y) my hy = X.E.toCat.id y →
          Eq.rec (motive := fun a _ => X.E.toCat.Hom a y)
            (Eq.rec (motive := fun b _ => X.E.toCat.Hom ox b)
              (X.E.toCat.comp (X.E.inv my) (X.E.toCat.comp f mx)) hy) hx = f := by
        intro _ _ hx hy _ _ hmx hmy; subst hx; subst hy
        dsimp only at hmx hmy ⊢
        rw [hmx, hmy, X.E.toCat.comp_id, groupoid_inv_id, X.E.toCat.id_comp]
      exact haux (S.liftObj_id x) (S.liftObj_id y) _ _ (S.liftMor_id x) (S.liftMor_id y))
  assoc_law := sliceHom_ext (fun ⟨⟨x, y, u⟩, z, v⟩ => (S.liftObj_comp x u v).symm) (fun {a b} f => by
      rcases a with ⟨⟨xa, ya, ua⟩, za, va⟩
      rcases b with ⟨⟨xb, yb, ub⟩, zb, vb⟩
      dsimp only [cleavageMonad, cleavageMult, cleavageMap, SliceHom.comp]
      have haux : ∀ {oa1 ob1 : X.E.toCat.Obj}
          (ha : S.liftObj (S.liftObj xa ua) (Eq.rec (motive := fun r _ => G.toCat.Hom za r) va (S.liftObj_proj xa ua).symm) = oa1)
          (hb : S.liftObj (S.liftObj xb ub) (Eq.rec (motive := fun r _ => G.toCat.Hom zb r) vb (S.liftObj_proj xb ub).symm) = ob1)
          (ma : X.E.toCat.Hom oa1 xa) (mb : X.E.toCat.Hom ob1 xb),
          Eq.rec (motive := fun q _ => X.E.toCat.Hom q xa)
            (X.E.toCat.comp (S.liftMor xa ua) (S.liftMor (S.liftObj xa ua) (Eq.rec (motive := fun r _ => G.toCat.Hom za r) va (S.liftObj_proj xa ua).symm))) ha = ma →
          Eq.rec (motive := fun q _ => X.E.toCat.Hom q xb)
            (X.E.toCat.comp (S.liftMor xb ub) (S.liftMor (S.liftObj xb ub) (Eq.rec (motive := fun r _ => G.toCat.Hom zb r) vb (S.liftObj_proj xb ub).symm))) hb = mb →
          Eq.rec (motive := fun p _ => X.E.toCat.Hom p (S.liftObj (S.liftObj xb ub) (Eq.rec (motive := fun r _ => G.toCat.Hom zb r) vb (S.liftObj_proj xb ub).symm)))
            (Eq.rec (motive := fun q _ => X.E.toCat.Hom oa1 q)
              (X.E.toCat.comp (X.E.inv mb) (X.E.toCat.comp f ma)) hb.symm) ha.symm =
          X.E.toCat.comp (X.E.inv (S.liftMor (S.liftObj xb ub) (Eq.rec (motive := fun r _ => G.toCat.Hom zb r) vb (S.liftObj_proj xb ub).symm)))
            (X.E.toCat.comp (X.E.toCat.comp (X.E.inv (S.liftMor xb ub)) (X.E.toCat.comp f (S.liftMor xa ua)))
              (S.liftMor (S.liftObj xa ua) (Eq.rec (motive := fun r _ => G.toCat.Hom za r) va (S.liftObj_proj xa ua).symm))) := by
        intro _ _ ha hb _ _ hma hmb; subst ha; subst hb; dsimp only at hma hmb ⊢
        rw [← hma, ← hmb, groupoid_inv_comp, X.E.toCat.assoc, X.E.toCat.assoc, X.E.toCat.assoc]
      exact haux (S.liftObj_comp xa ua va) (S.liftObj_comp xb ub vb) _ _
        (S.liftMor_comp xa ua va) (S.liftMor_comp xb ub vb))

private def sliceAlgEquivFib (G : Groupoid) (X : SliceObj G) :
    Bij (SliceMonadAlg G (cleavageMonad G) X) (SplitClovenFib G X) where
  toFun := sliceAlgToFib
  invFun := fibToSliceAlg
  left_inv A := by
    cases A with
    | mk act ul al =>
      have hact : (fibToSliceAlg (sliceAlgToFib ⟨act, ul, al⟩)).act = act :=
        sliceHom_ext (fun _ => rfl) (fun {a b} f => by
        dsimp only [fibToSliceAlg, sliceAlgToFib]
        have hu1 := sliceAlg_unit_obj ⟨act, ul, al⟩ a.1
        have hu2 := sliceAlg_unit_obj ⟨act, ul, al⟩ b.1
        have hm := sliceAlg_unit_map ⟨act, ul, al⟩ f
        have hcomp1 := act.functor.map_comp
          (x := a) (y := ⟨a.1, X.proj.obj a.1, G.toCat.id (X.proj.obj a.1)⟩)
          (z := ⟨b.1, X.proj.obj b.1, G.toCat.id (X.proj.obj b.1)⟩)
          f (X.E.toCat.id a.1)
        have hcomp2 := act.functor.map_comp
          (x := a) (y := ⟨b.1, X.proj.obj b.1, G.toCat.id (X.proj.obj b.1)⟩) (z := b)
          (X.E.toCat.id b.1) f
        dsimp only [cleavageMonad, cleavageObj] at hcomp1 hcomp2
        rw [X.E.toCat.comp_id] at hcomp1
        rw [X.E.toCat.id_comp] at hcomp2
        have hinv_b : X.E.inv (act.functor.map (x := b)
            (y := ⟨b.1, X.proj.obj b.1, G.toCat.id (X.proj.obj b.1)⟩) (X.E.toCat.id b.1)) =
            act.functor.map (x := ⟨b.1, X.proj.obj b.1, G.toCat.id (X.proj.obj b.1)⟩) (y := b)
              (X.E.toCat.id b.1) := by
          have hinv := functor_map_inv (G := (cleavageObj G X).E) (H := X.E) act.functor
            (x := b) (y := ⟨b.1, X.proj.obj b.1, G.toCat.id (X.proj.obj b.1)⟩) (X.E.toCat.id b.1)
          dsimp only [cleavageObj] at hinv
          rw [groupoid_inv_id] at hinv
          exact hinv.symm
        have haux : ∀ {xa' xb' : X.E.toCat.Obj} (hu1' : xa' = a.1) (hu2' : xb' = b.1)
            (ma : X.E.toCat.Hom (act.functor.obj a) xa')
            (mb : X.E.toCat.Hom (act.functor.obj b) xb')
            (mf : X.E.toCat.Hom xa' xb')
            (mb' : X.E.toCat.Hom xb' (act.functor.obj b))
            (mfa : X.E.toCat.Hom (act.functor.obj a) xb'),
            Eq.rec (motive := fun p _ => X.E.toCat.Hom p b.1)
              (Eq.rec (motive := fun q _ => X.E.toCat.Hom xa' q) mf hu2') hu1' = f →
            mfa = X.E.toCat.comp mf ma →
            act.functor.map f = X.E.toCat.comp mb' mfa →
            X.E.inv mb = mb' →
            X.E.toCat.comp (X.E.inv (Eq.rec (motive := fun q _ => X.E.toCat.Hom (act.functor.obj b) q) mb hu2'))
              (X.E.toCat.comp f (Eq.rec (motive := fun q _ => X.E.toCat.Hom (act.functor.obj a) q) ma hu1')) =
            act.functor.map f := by
          intro _ _ hu1' hu2' _ _ _ _ _ hm' hc1 hc2 hinv'
          subst hu1'; subst hu2'; dsimp only at hm' ⊢
          subst hm'; rw [← hc1, hinv', ← hc2]
        exact haux hu1 hu2 _ _ _ _ _ hm hcomp1 hcomp2 hinv_b)
      have hmk : ∀ (A₁ A₂ : SliceMonadAlg G (cleavageMonad G) X), A₁.act = A₂.act → A₁ = A₂ := by
        intro A₁ A₂ h; cases A₁; cases A₂; dsimp only at h; subst h; rfl
      exact hmk _ _ hact
  right_inv S := by
    cases S with
    | mk lo lop lm lmp loi lmi loc lmc =>
      have hlm : (sliceAlgToFib (fibToSliceAlg ⟨lo, lop, lm, lmp, loi, lmi, loc, lmc⟩)).liftMor = lm := by
        funext x y u
        dsimp only [sliceAlgToFib, fibToSliceAlg]
        have haux : ∀ {ox : X.E.toCat.Obj} (hx : ox = x) (mx : X.E.toCat.Hom ox x),
            Eq.rec (motive := fun a _ => X.E.toCat.Hom a x) mx hx = X.E.toCat.id x →
            Eq.rec (motive := fun b _ => X.E.toCat.Hom (lo x u) b)
              (X.E.toCat.comp (X.E.inv mx) (X.E.toCat.comp (X.E.toCat.id x) (lm x u))) hx = lm x u := by
          intro _ hx _ hmx; subst hx; dsimp only at hmx ⊢
          rw [hmx, groupoid_inv_id, X.E.toCat.id_comp, X.E.toCat.id_comp]
        exact haux (loi x) (lm x (G.toCat.id (X.proj.obj x))) (lmi x)
      have hmk : ∀ (S₁ S₂ : SplitClovenFib G X) (ho : S₁.liftObj = S₂.liftObj),
          HEq S₁.liftMor S₂.liftMor → S₁ = S₂ := by
        intro S₁ S₂ ho hm
        cases S₁; cases S₂; dsimp only at ho hm; subst ho
        have hm' := eq_of_heq hm; subst hm'; rfl
      exact hmk _ _ rfl (heq_of_eq hlm)

/-! ### Part 2: Exact No-Go Theorem for Kan's `Ex` Functor -/

private theorem simpHom_ext {m n : Nat} {f g : SimpHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  subst hfun; rfl

private theorem ssetHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr 1
  funext n x
  exact h n x

private theorem ssetHom_comp_assoc {A B C D : SSet}
    (h : SSetHom C D) (g : SSetHom B C) (f : SSetHom A B) :
    SSetHom.comp (SSetHom.comp h g) f = SSetHom.comp h (SSetHom.comp g f) := by
  apply ssetHom_ext; intro _ _; rfl

private theorem ssetHom_id_comp {A B : SSet} (f : SSetHom A B) :
    SSetHom.comp (SSetHom.id B) f = f := by
  cases f; rfl

private theorem ssetHom_comp_id {A B : SSet} (f : SSetHom A B) :
    SSetHom.comp f (SSetHom.id A) = f := by
  cases f; rfl

/-- The 5-vertex poset `P₅ = sd²(Δ[1])`:
    `v0 = {0}`, `v1 = {1}`, `v01 = {0,1}`, `e0 = ({0} < {0,1})`, `e1 = ({1} < {0,1})`. -/
private inductive P5 where
  | v0 | v1 | v01 | e0 | e1
  deriving DecidableEq

private def P5.le : P5 → P5 → Prop
  | .v0, .v0 | .v0, .e0 => True
  | .v1, .v1 | .v1, .e1 => True
  | .v01, .v01 | .v01, .e0 | .v01, .e1 => True
  | .e0, .e0 | .e1, .e1 => True
  | _, _ => False


private def sd2Delta1 : SSet where
  obj m := { c : Fin (m + 1) → P5 // ∀ i j : Fin (m + 1), i.val ≤ j.val → P5.le (c i) (c j) }
  map f c := ⟨fun i => c.1 (f.toFun i), fun i j hij => c.2 _ _ (f.monotone i j hij)⟩
  map_id _ := by apply Subtype.ext; rfl
  map_comp _ _ _ := by apply Subtype.ext; rfl

private def sub0 : NonemptySub 1 :=
  ⟨fun i => decide (i.val = 0), ⟨⟨0, by omega⟩, rfl⟩⟩

private def sub1 : NonemptySub 1 :=
  ⟨fun i => decide (i.val = 1), ⟨⟨1, by omega⟩, rfl⟩⟩

private def sub01 : NonemptySub 1 :=
  ⟨fun _ => true, ⟨⟨0, by omega⟩, rfl⟩⟩

private instance : DecidableEq (NonemptySub 1) := fun a b =>
  if h : a.mem ⟨0, by omega⟩ = b.mem ⟨0, by omega⟩ ∧ a.mem ⟨1, by omega⟩ = b.mem ⟨1, by omega⟩ then
    isTrue (by
      cases a; cases b; congr 1; funext ⟨i, hi⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h.1
      · exact h.2)
  else
    isFalse (fun heq => h (by rw [heq]; exact ⟨rfl, rfl⟩))

private theorem nonemptySub1_cases (S : NonemptySub 1) : S = sub0 ∨ S = sub1 ∨ S = sub01 := by
  rcases S with ⟨mem, hne⟩
  cases h0 : mem ⟨0, by omega⟩ <;> cases h1 : mem ⟨1, by omega⟩
  · exfalso
    rcases hne with ⟨⟨i, hi⟩, hmi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [h0] at hmi; exact Bool.noConfusion hmi
    · rw [h1] at hmi; exact Bool.noConfusion hmi
  · right; left
    congr 1; funext ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · left
    congr 1; funext ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · right; right
    congr 1; funext ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1

/-- Projection `d_sd : sd²(Δ[1]) → sd(Δ[1])` (last vertex in `sd(Δ[1])`). -/
private def dSdVal : P5 → NonemptySub 1
  | .v0 => sub0
  | .v1 => sub1
  | .v01 => sub01
  | .e0 => sub01
  | .e1 => sub01

private def dSdMap : SSetHom sd2Delta1 (sdSimplex 1) where
  app _ c :=
    ⟨fun i => dSdVal (c.1 i), fun i j hij => by
      have hle := c.2 i j hij
      intro a ha
      dsimp only at ha ⊢
      cases h1 : c.1 i <;> cases h2 : c.1 j <;> rw [h1, h2] at hle <;> rw [h1] at ha
      all_goals first | exact False.elim hle | exact ha | rfl⟩
  naturality _ _ := by apply Subtype.ext; rfl

/-- Projection `sd(d) : sd²(Δ[1]) → sd(Δ[1])` (applying last-vertex map `d₁` to each simplex). -/
private def sdDVal : P5 → NonemptySub 1
  | .v0 => sub0
  | .v1 => sub1
  | .v01 => sub1
  | .e0 => sub01
  | .e1 => sub1

private def sdDMap : SSetHom sd2Delta1 (sdSimplex 1) where
  app _ c :=
    ⟨fun i => sdDVal (c.1 i), fun i j hij => by
      have hle := c.2 i j hij
      intro a ha
      dsimp only at ha ⊢
      cases h1 : c.1 i <;> cases h2 : c.1 j <;> rw [h1, h2] at hle <;> rw [h1] at ha
      all_goals first | exact False.elim hle | exact ha | rfl⟩
  naturality _ _ := by apply Subtype.ext; rfl

/-- Given a simplex `c : (sdSimplex 1).obj m` and a non-empty subset `S ⊆ [m]`,
    the non-degenerate simplex of `sd(Δ[1])` spanned by `c(S)`, as an element of `P5`. -/
private def spanInP5 {m : Nat} (c : (sdSimplex 1).obj m) (S : NonemptySub m) : P5 :=
  let has0 := (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0))
  let has1 := (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1))
  let has01 := (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01))
  if has0 && has01 then P5.e0
  else if has1 && has01 then P5.e1
  else if has0 then P5.v0
  else if has1 then P5.v1
  else P5.v01

private theorem sdSimplex1_no_both_0_1 {m : Nat} (c : (sdSimplex 1).obj m)
    (i j : Fin (m + 1)) (hi : c.1 i = sub0) (hj : c.1 j = sub1) : False := by
  by_cases hle : i.val ≤ j.val
  · have h := c.2 i j hle ⟨0, by omega⟩
    rw [hi, hj] at h
    exact Bool.noConfusion (h rfl)
  · have h := c.2 j i (Nat.le_of_not_le hle) ⟨1, by omega⟩
    rw [hi, hj] at h
    exact Bool.noConfusion (h rfl)

private theorem spanInP5_mono {m : Nat} (c : (sdSimplex 1).obj m)
    {S T : NonemptySub m} (hST : NonemptySub.le S T) :
    P5.le (spanInP5 c S) (spanInP5 c T) := by
  have hmono : ∀ (tgt : NonemptySub 1),
      (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = tgt)) = true →
      (List.finRange (m + 1)).any (fun i => T.mem i && decide (c.1 i = tgt)) = true := by
    intro tgt h
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨i, him, hi⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨i, him, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hST i hi.1, hi.2⟩⟩
  have hno01 : ∀ (U : NonemptySub m),
      (List.finRange (m + 1)).any (fun i => U.mem i && decide (c.1 i = sub0)) = true →
      (List.finRange (m + 1)).any (fun i => U.mem i && decide (c.1 i = sub1)) = true → False := by
    intro U h0 h1
    rw [List.any_eq_true] at h0 h1
    rcases h0 with ⟨i, _, hi⟩
    rcases h1 with ⟨j, _, hj⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hi hj
    exact sdSimplex1_no_both_0_1 c i j hi.2 hj.2
  have hex : ∀ (U : NonemptySub m),
      (List.finRange (m + 1)).any (fun i => U.mem i && decide (c.1 i = sub0)) = true ∨
      (List.finRange (m + 1)).any (fun i => U.mem i && decide (c.1 i = sub1)) = true ∨
      (List.finRange (m + 1)).any (fun i => U.mem i && decide (c.1 i = sub01)) = true := by
    intro U
    rcases U.nonempty with ⟨i, hi⟩
    rcases nonemptySub1_cases (c.1 i) with hc | hc | hc
    · left; rw [List.any_eq_true]
      exact ⟨i, List.mem_finRange i, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hc⟩⟩
    · right; left; rw [List.any_eq_true]
      exact ⟨i, List.mem_finRange i, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hc⟩⟩
    · right; right; rw [List.any_eq_true]
      exact ⟨i, List.mem_finRange i, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hc⟩⟩
  dsimp only [spanInP5]
  have m0 := hmono sub0
  have m1 := hmono sub1
  have m01 := hmono sub01
  have nT := hno01 T
  have eS := hex S
  generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = s0 at m0 eS ⊢
  generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) = s1 at m1 eS ⊢
  generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = s01 at m01 eS ⊢
  generalize (List.finRange (m + 1)).any (fun i => T.mem i && decide (c.1 i = sub0)) = t0 at m0 nT ⊢
  generalize (List.finRange (m + 1)).any (fun i => T.mem i && decide (c.1 i = sub1)) = t1 at m1 nT ⊢
  generalize (List.finRange (m + 1)).any (fun i => T.mem i && decide (c.1 i = sub01)) = t01 at m01 ⊢
  cases s0 <;> cases s1 <;> cases s01 <;> cases t0 <;> cases t1 <;> cases t01 <;> simp_all <;> trivial

private theorem spanInP5_natural {l m : Nat} (f : SimpHom l m) (c : (sdSimplex 1).obj m)
    (S : NonemptySub l) :
    spanInP5 ((sdSimplex 1).map f c) S = spanInP5 c (nonemptySubImage f S) := by
  have heq : ∀ (tgt : NonemptySub 1),
      (List.finRange (l + 1)).any (fun i => S.mem i && decide (c.1 (f.toFun i) = tgt)) =
      (List.finRange (m + 1)).any (fun j => (nonemptySubImage f S).mem j && decide (c.1 j = tgt)) := by
    intro tgt
    cases hL : (List.finRange (l + 1)).any (fun i => S.mem i && decide (c.1 (f.toFun i) = tgt))
    · symm
      rw [Bool.eq_false_iff]
      intro hR
      rw [List.any_eq_true] at hR
      rcases hR with ⟨j, _, hj⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hj
      have hj1 := hj.1
      simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj1
      rcases hj1 with ⟨i, him, hiS, hfi⟩
      have hT : (List.finRange (l + 1)).any (fun i => S.mem i && decide (c.1 (f.toFun i) = tgt)) = true := by
        rw [List.any_eq_true]
        exact ⟨i, him, by rw [Bool.and_eq_true, decide_eq_true_eq]; rw [hfi]; exact ⟨hiS, hj.2⟩⟩
      rw [hL] at hT; exact Bool.noConfusion hT
    · symm
      rw [List.any_eq_true] at hL ⊢
      rcases hL with ⟨i, him, hi⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      refine ⟨f.toFun i, List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hi.2⟩
      simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨i, him, hi.1, rfl⟩
  dsimp only [spanInP5, sdSimplex]
  rw [heq sub0, heq sub1, heq sub01]

/-- Canonical element `ι ∈ Ex(Ex(sd²(Δ[1])))₁`. -/
private def canonicalExExElem : (Ex (Ex sd2Delta1)).obj 1 where
  app m c :=
    { app := fun k d =>
        ⟨fun a => spanInP5 c (d.1 a), fun a b hab => spanInP5_mono c (d.2 a b hab)⟩
      naturality := fun _ _ => by apply Subtype.ext; rfl }
  naturality f c := by
    apply ssetHom_ext
    intro k d
    apply Subtype.ext
    funext a
    exact spanInP5_natural f c (d.1 a)

private theorem maxVertex_mem {r : Nat} (S : NonemptySub r) : S.mem (maxVertex S) = true := by
  have haux : ∀ (k : Nat) (hk : k < r + 1)
      (hS : ∃ a : Fin (r + 1), a.val ≤ k ∧ S.mem a = true),
      S.mem (maxVertexAux r S.mem k hk hS) = true := by
    intro k
    induction k with
    | zero =>
      intro hk hS
      rcases hS with ⟨a, ha, hpa⟩
      have ha0 : a = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha)
      rw [ha0] at hpa; exact hpa
    | succ k ih =>
      intro hk hS; dsimp only [maxVertexAux]
      split
      · assumption
      · exact ih _ _
  exact haux r (Nat.lt_succ_self r) _

private theorem maxVertex_ge {r : Nat} (S : NonemptySub r) (i : Fin (r + 1))
    (hi : S.mem i = true) : i.val ≤ (maxVertex S).val := by
  have haux : ∀ (k : Nat) (hk : k < r + 1)
      (hS : ∃ a : Fin (r + 1), a.val ≤ k ∧ S.mem a = true),
      i.val ≤ k → i.val ≤ (maxVertexAux r S.mem k hk hS).val := by
    intro k
    induction k with
    | zero => intro _ _ hle; exact hle
    | succ k ih =>
      intro hk hS hle; dsimp only [maxVertexAux]
      split
      · exact hle
      · rename_i hp
        apply ih
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Nat.le_of_lt_succ hlt
        · exfalso; have hfin : i = ⟨k + 1, hk⟩ := Fin.ext heq; rw [hfin] at hi; exact hp hi
  exact haux r (Nat.lt_succ_self r) _ (Nat.le_of_lt_succ i.isLt)

private theorem dSdVal_spanInP5 {m : Nat} (c : (sdSimplex 1).obj m) (S : NonemptySub m) :
    dSdVal (spanInP5 c S) = c.1 (maxVertex S) := by
  have hm := maxVertex_mem S
  have hno01 : ∀ i j, c.1 i = sub0 → c.1 j = sub1 → False := sdSimplex1_no_both_0_1 c
  rcases nonemptySub1_cases (c.1 (maxVertex S)) with hmax | hmax | hmax
  · -- c (maxVertex S) = sub0, so every i ∈ S has c i = sub0
    have hall : ∀ i : Fin (m + 1), S.mem i = true → c.1 i = sub0 := by
      intro i hi
      have hle := c.2 i (maxVertex S) (maxVertex_ge S i hi)
      rcases nonemptySub1_cases (c.1 i) with hc | hc | hc
      · exact hc
      · exfalso; exact hno01 (maxVertex S) i hmax hc
      · exfalso
        have h1 := hle ⟨1, by omega⟩
        rw [hc, hmax] at h1
        exact Bool.noConfusion (h1 rfl)
    have h0 : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = true := by
      rw [List.any_eq_true]
      exact ⟨maxVertex S, List.mem_finRange _, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm, hmax⟩⟩
    have h01 : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
      rcases h with ⟨i, _, hi⟩; rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      have := hall i hi.1; rw [this] at hi
      have hbad := congrArg (fun (U : NonemptySub 1) => U.mem ⟨1, by omega⟩) hi.2
      exact Bool.noConfusion hbad
    dsimp only [spanInP5]
    simp [h0, h01, hmax, dSdVal]
  · -- c (maxVertex S) = sub1, so every i ∈ S has c i = sub1
    have hall : ∀ i : Fin (m + 1), S.mem i = true → c.1 i = sub1 := by
      intro i hi
      have hle := c.2 i (maxVertex S) (maxVertex_ge S i hi)
      rcases nonemptySub1_cases (c.1 i) with hc | hc | hc
      · exfalso; exact hno01 i (maxVertex S) hc hmax
      · exact hc
      · exfalso
        have h0 := hle ⟨0, by omega⟩
        rw [hc, hmax] at h0
        exact Bool.noConfusion (h0 rfl)
    have h1 : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) = true := by
      rw [List.any_eq_true]
      exact ⟨maxVertex S, List.mem_finRange _, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm, hmax⟩⟩
    have h0 : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
      rcases h with ⟨i, _, hi⟩; rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hno01 i (maxVertex S) hi.2 hmax
    have h01 : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
      rcases h with ⟨i, _, hi⟩; rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      have := hall i hi.1; rw [this] at hi
      have hbad := congrArg (fun (U : NonemptySub 1) => U.mem ⟨0, by omega⟩) hi.2
      exact Bool.noConfusion hbad
    dsimp only [spanInP5]
    rw [h0, h1, h01, hmax]; rfl
  · -- c (maxVertex S) = sub01, so has01 = true, hence dSdVal (spanInP5 c S) = sub01
    have h01 : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = true := by
      rw [List.any_eq_true]
      exact ⟨maxVertex S, List.mem_finRange _, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm, hmax⟩⟩
    dsimp only [spanInP5]
    rw [h01, hmax]
    cases (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) <;>
    cases (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) <;> rfl

private theorem sdDVal_spanInP5 {m : Nat} (c : (sdSimplex 1).obj m) (S : NonemptySub m) :
    sdDVal (spanInP5 c S) = nonemptySubImage ((lastVertex 1).app m c) S := by
  have hmax_sub : ∀ (U : NonemptySub 1),
      (maxVertex U = ⟨0, by omega⟩ ↔ U = sub0) ∧
      (maxVertex U = ⟨1, by omega⟩ ↔ U = sub1 ∨ U = sub01) := by
    intro U
    rcases nonemptySub1_cases U with rfl | rfl | rfl
    · refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => by exact False.elim (by cases h), ?_⟩⟩
      rintro (h | h)
      · exact False.elim (Bool.noConfusion (congrArg (fun (V : NonemptySub 1) => V.mem ⟨0, by omega⟩) h))
      · exact False.elim (Bool.noConfusion (congrArg (fun (V : NonemptySub 1) => V.mem ⟨1, by omega⟩) h))
    · refine ⟨⟨fun h => False.elim (by cases h), fun h => False.elim (Bool.noConfusion (congrArg (fun (V : NonemptySub 1) => V.mem ⟨0, by omega⟩) h))⟩,
        ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
    · refine ⟨⟨fun h => False.elim (by cases h), fun h => False.elim (Bool.noConfusion (congrArg (fun (V : NonemptySub 1) => V.mem ⟨1, by omega⟩) h))⟩,
        ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
  have hmem0 : (nonemptySubImage ((lastVertex 1).app m c) S).mem ⟨0, by omega⟩ =
      (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) := by
    dsimp only [nonemptySubImage, lastVertex]
    congr 1; funext i; congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (hmax_sub (c.1 i)).1
  have hmem1 : (nonemptySubImage ((lastVertex 1).app m c) S).mem ⟨1, by omega⟩ =
      ((List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) ||
       (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01))) := by
    dsimp only [nonemptySubImage, lastVertex]
    cases hL : (List.finRange (m + 1)).any (fun i => S.mem i && decide (maxVertex (c.1 i) = ⟨1, by omega⟩))
    · symm; rw [Bool.or_eq_false_iff]
      constructor <;> rw [Bool.eq_false_iff] <;> intro h <;> rw [List.any_eq_true] at h <;>
      rcases h with ⟨i, him, hi⟩ <;> rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      · have hT : (List.finRange (m + 1)).any (fun i => S.mem i && decide (maxVertex (c.1 i) = ⟨1, by omega⟩)) = true := by
          rw [List.any_eq_true]
          exact ⟨i, him, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi.1, (hmax_sub (c.1 i)).2.2 (Or.inl hi.2)⟩⟩
        rw [hL] at hT; exact Bool.noConfusion hT
      · have hT : (List.finRange (m + 1)).any (fun i => S.mem i && decide (maxVertex (c.1 i) = ⟨1, by omega⟩)) = true := by
          rw [List.any_eq_true]
          exact ⟨i, him, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi.1, (hmax_sub (c.1 i)).2.2 (Or.inr hi.2)⟩⟩
        rw [hL] at hT; exact Bool.noConfusion hT
    · symm; rw [Bool.or_eq_true]
      rw [List.any_eq_true] at hL
      rcases hL with ⟨i, him, hi⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases (hmax_sub (c.1 i)).2.1 hi.2 with hc | hc
      · left; rw [List.any_eq_true]
        exact ⟨i, him, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi.1, hc⟩⟩
      · right; rw [List.any_eq_true]
        exact ⟨i, him, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi.1, hc⟩⟩
  have hex : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = true ∨
      (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) = true ∨
      (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = true := by
    rcases S.nonempty with ⟨i, hi⟩
    rcases nonemptySub1_cases (c.1 i) with hc | hc | hc
    · left; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hc⟩⟩
    · right; left; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hc⟩⟩
    · right; right; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hc⟩⟩
  have hno : (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = true →
      (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) = true → False := by
    intro h0 h1; rw [List.any_eq_true] at h0 h1
    rcases h0 with ⟨i, _, hi⟩; rcases h1 with ⟨j, _, hj⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hi hj
    exact sdSimplex1_no_both_0_1 c i j hi.2 hj.2
  have hgoal : ∀ (U V : NonemptySub 1),
      U.mem ⟨0, by omega⟩ = V.mem ⟨0, by omega⟩ →
      U.mem ⟨1, by omega⟩ = V.mem ⟨1, by omega⟩ → U = V := by
    intro U V h0 h1
    cases U; cases V; congr 1; funext ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  apply hgoal
  · rw [hmem0]; dsimp only [spanInP5]
    generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = s0 at hex hno ⊢
    generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) = s1 at hex hno ⊢
    generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = s01 at hex ⊢
    cases s0 <;> cases s1 <;> cases s01 <;> simp_all [sdDVal, sub0, sub1, sub01]
  · rw [hmem1]; dsimp only [spanInP5]
    generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub0)) = s0 at hex hno ⊢
    generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub1)) = s1 at hex hno ⊢
    generalize (List.finRange (m + 1)).any (fun i => S.mem i && decide (c.1 i = sub01)) = s01 at hex ⊢
    cases s0 <;> cases s1 <;> cases s01 <;> simp_all [sdDVal, sub0, sub1, sub01]

private theorem ex_no_monad :
    ¬ ∃ (μ : ∀ X : SSet, SSetHom (Ex (Ex X)) (Ex X)),
      (∀ {X Y : SSet} (f : SSetHom X Y),
        SSetHom.comp (μ Y) (ExMap (ExMap f)) = SSetHom.comp (ExMap f) (μ X)) ∧
      (∀ X : SSet, SSetHom.comp (μ X) (exUnit (Ex X)) = SSetHom.id (Ex X)) ∧
      (∀ X : SSet, SSetHom.comp (μ X) (ExMap (exUnit X)) = SSetHom.id (Ex X)) := by
  rintro ⟨μ, hnat, hleft, hright⟩
  let δ : SSetHom (sdSimplex 1) sd2Delta1 := (μ sd2Delta1).app 1 canonicalExExElem
  -- 1. dSdMap ∘ δ = id
  have hdSd : SSetHom.comp dSdMap δ = SSetHom.id (sdSimplex 1) := by
    have h1 : (μ (sdSimplex 1)).app 1 ((ExMap (ExMap dSdMap)).app 1 canonicalExExElem) =
        SSetHom.comp dSdMap δ :=
      congrArg (fun m => m.app 1 canonicalExExElem) (hnat dSdMap)
    have h2 : (ExMap (ExMap dSdMap)).app 1 canonicalExExElem =
        (ExMap (exUnit (sdSimplex 1))).app 1 (SSetHom.id (sdSimplex 1)) := by
      apply ssetHom_ext; intro m c
      apply ssetHom_ext; intro k d
      apply Subtype.ext; funext a
      exact dSdVal_spanInP5 c (d.1 a)
    rw [h2] at h1
    have h3 := congrArg (fun m => m.app 1 (SSetHom.id (sdSimplex 1))) (hright (sdSimplex 1))
    dsimp only [SSetHom.comp, SSetHom.id] at h3
    exact h1.symm.trans h3
  -- 2. sdDMap ∘ δ = id
  have hsdD : SSetHom.comp sdDMap δ = SSetHom.id (sdSimplex 1) := by
    have h1 : (μ (sdSimplex 1)).app 1 ((ExMap (ExMap sdDMap)).app 1 canonicalExExElem) =
        SSetHom.comp sdDMap δ :=
      congrArg (fun m => m.app 1 canonicalExExElem) (hnat sdDMap)
    have h2 : (ExMap (ExMap sdDMap)).app 1 canonicalExExElem =
        (exUnit (Ex (sdSimplex 1))).app 1 (SSetHom.id (sdSimplex 1)) := by
      apply ssetHom_ext; intro m c
      apply ssetHom_ext; intro k d
      apply Subtype.ext; funext a
      exact sdDVal_spanInP5 c (d.1 a)
    rw [h2] at h1
    have h3 := congrArg (fun m => m.app 1 (SSetHom.id (sdSimplex 1))) (hleft (sdSimplex 1))
    dsimp only [SSetHom.comp, SSetHom.id] at h3
    exact h1.symm.trans h3
  -- 3. Evaluate δ on the 1-simplex (sub1 ≤ sub01) in sd(Δ[1])
  let edge1 : (sdSimplex 1).obj 1 :=
    ⟨fun i => if i.val = 0 then sub1 else sub01, by
      intro i j hij a ha
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp_all [sub1, sub01]⟩
  let img := δ.app 1 edge1
  have hle : P5.le (img.1 ⟨0, by omega⟩) (img.1 ⟨1, by omega⟩) :=
    img.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
  have h0_dSd : dSdVal (img.1 ⟨0, by omega⟩) = sub1 := by
    have := congrArg (fun (f : SSetHom (sdSimplex 1) (sdSimplex 1)) => (f.app 1 edge1).1 ⟨0, by omega⟩) hdSd
    exact this
  have h1_sdD : sdDVal (img.1 ⟨1, by omega⟩) = sub01 := by
    have := congrArg (fun (f : SSetHom (sdSimplex 1) (sdSimplex 1)) => (f.app 1 edge1).1 ⟨1, by omega⟩) hsdD
    exact this
  have hv1 : img.1 ⟨0, by omega⟩ = P5.v1 := by
    cases h : img.1 ⟨0, by omega⟩ with
    | v1 => rfl
    | v0 | v01 | e0 | e1 =>
      rw [h] at h0_dSd
      exact False.elim (Bool.noConfusion (congrArg (fun (U : NonemptySub 1) => U.mem ⟨0, by omega⟩) h0_dSd))
  have he0 : img.1 ⟨1, by omega⟩ = P5.e0 := by
    cases h : img.1 ⟨1, by omega⟩ with
    | e0 => rfl
    | v0 =>
      rw [h] at h1_sdD
      exact False.elim (Bool.noConfusion (congrArg (fun (U : NonemptySub 1) => U.mem ⟨1, by omega⟩) h1_sdD))
    | v1 | v01 | e1 =>
      rw [h] at h1_sdD
      exact False.elim (Bool.noConfusion (congrArg (fun (U : NonemptySub 1) => U.mem ⟨0, by omega⟩) h1_sdD))
  rw [hv1, he0] at hle
  exact hle

/-! ### Part 3: Free Cloven Kan Complex Monad (Garner Algebraic Small Object Construction) -/

/-- Standard coface map `d^j : [n] → [n + 1]` skipping vertex `j`. -/
private def coface (n : Nat) (j : Fin (n + 2)) : SimpHom n (n + 1) where
  toFun i := if h : i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  monotone a b hab := by
    split <;> split <;> dsimp only <;> omega

private theorem coface_ne (n : Nat) (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (coface n j).toFun i ≠ j := by
  dsimp only [coface]
  split
  · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

private def faceInHorn (n : Nat) (k : Fin (n + 2)) (j : Fin (n + 2)) (hj : j ≠ k) :
    (horn (n + 1) k).obj n :=
  ⟨coface n j, ⟨j, hj, coface_ne n j⟩⟩

/-- Factor any monotone map `f : [m] → [n + 1]` missing `j` through `coface n j`. -/
private def factorCoface {m n : Nat} (f : SimpHom m (n + 1)) (j : Fin (n + 2))
    (hmiss : ∀ i : Fin (m + 1), f.toFun i ≠ j) : SimpHom m n where
  toFun i :=
    if h : (f.toFun i).val < j.val then ⟨(f.toFun i).val, by omega⟩
    else ⟨(f.toFun i).val - 1, by
      have hne : (f.toFun i).val ≠ j.val := fun heq => hmiss i (Fin.ext heq)
      omega⟩
  monotone a b hab := by
    have hf := f.monotone a b hab
    have hna : (f.toFun a).val ≠ j.val := fun heq => hmiss a (Fin.ext heq)
    have hnb : (f.toFun b).val ≠ j.val := fun heq => hmiss b (Fin.ext heq)
    by_cases ha : (f.toFun a).val < j.val <;> by_cases hb : (f.toFun b).val < j.val <;>
      simp only [ha, hb, ↓reduceDIte] <;> omega

private theorem coface_comp_factorCoface {m n : Nat} (f : SimpHom m (n + 1)) (j : Fin (n + 2))
    (hmiss : ∀ i : Fin (m + 1), f.toFun i ≠ j) :
    SimpHom.comp (coface n j) (factorCoface f j hmiss) = f := by
  apply simpHom_ext
  intro i
  apply Fin.ext
  have hne : (f.toFun i).val ≠ j.val := fun heq => hmiss i (Fin.ext heq)
  dsimp only [SimpHom.comp, coface, factorCoface]
  by_cases hlt : (f.toFun i).val < j.val
  · simp [hlt]
  · have hlt2 : ¬ ((f.toFun i).val - 1 < j.val) := by omega
    simp [hlt, hlt2]
    omega

private theorem coface_cosimp {n : Nat} (j₁ j₂ : Fin (n + 3)) (h : j₁.val < j₂.val) :
    SimpHom.comp (coface (n + 1) j₂) (coface n ⟨j₁.val, by omega⟩) =
    SimpHom.comp (coface (n + 1) j₁) (coface n ⟨j₂.val - 1, by omega⟩) := by
  apply simpHom_ext
  intro i
  apply Fin.ext
  dsimp only [SimpHom.comp, coface]
  by_cases h1 : i.val < j₁.val
  · have h2 : i.val < j₂.val - 1 := by omega
    have h3 : i.val < j₂.val := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
  · by_cases h2 : i.val < j₂.val - 1
    · have h3 : i.val + 1 < j₂.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ (i.val + 1 < j₂.val) := by omega
      have h4 : ¬ (i.val + 1 < j₁.val) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]

private theorem coface_injective {n : Nat} (j : Fin (n + 2)) {x y : Fin (n + 1)}
    (h : (coface n j).toFun x = (coface n j).toFun y) : x = y := by
  have hv := congrArg Fin.val h
  dsimp only [coface] at hv
  apply Fin.ext
  by_cases hx : x.val < j.val <;> by_cases hy : y.val < j.val <;>
    simp only [hx, hy, ↓reduceDIte] at hv <;> omega

private theorem horn_hom_ext {n : Nat} {k : Fin (n + 2)} {Y : SSet}
    {u v : SSetHom (horn (n + 1) k) Y}
    (hfaces : ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      u.app n (faceInHorn n k j hj) = v.app n (faceInHorn n k j hj)) : u = v := by
  apply ssetHom_ext
  intro m x
  rcases x with ⟨f, j, hj, hmiss⟩
  have hfac : (horn (n + 1) k).map (factorCoface f j hmiss) (faceInHorn n k j hj) =
      ⟨f, ⟨j, hj, hmiss⟩⟩ := by
    apply Subtype.ext
    exact coface_comp_factorCoface f j hmiss
  rw [← hfac, u.naturality, v.naturality, hfaces j hj]

/-- One-step Garner horn-filling raw terms over `A`. -/
private inductive StepRaw (A : SSet) (m : Nat) : Type where
  | inc : A.obj m → StepRaw A m
  | fill : (n : Nat) → (k : Fin (n + 2)) → SSetHom (horn (n + 1) k) A → SimpHom m (n + 1) →
      StepRaw A m

/-- Previous-stage gluing data for Garner's identification of already-filled horns. -/
private structure PrevData (A : SSet) where
  A₀ : SSet
  inc₀ : SSetHom A₀ A
  fill₀ : ∀ {n : Nat} {k : Fin (n + 2)}, SSetHom (horn (n + 1) k) A₀ →
    SSetHom (stdSimplex (n + 1)) A

private inductive StepRel (A : SSet) (prev : Option (PrevData A)) (m : Nat) :
    StepRaw A m → StepRaw A m → Prop where
  | boundary {n : Nat} {k : Fin (n + 2)} (u : SSetHom (horn (n + 1) k) A)
      (h : (horn (n + 1) k).obj m) :
      StepRel A prev m (StepRaw.fill n k u h.1) (StepRaw.inc (u.app m h))
  | garner {P : PrevData A} (hP : prev = some P) {n : Nat} {k : Fin (n + 2)}
      (u₀ : SSetHom (horn (n + 1) k) P.A₀) (f : SimpHom m (n + 1)) :
      StepRel A prev m (StepRaw.fill n k (SSetHom.comp P.inc₀ u₀) f)
        (StepRaw.inc ((P.fill₀ u₀).app m f))

private def stepRawMap {A : SSet} {m l : Nat} (g : SimpHom l m) :
    StepRaw A m → StepRaw A l
  | StepRaw.inc x => StepRaw.inc (A.map g x)
  | StepRaw.fill n k u f => StepRaw.fill n k u (SimpHom.comp f g)

private def stepSSet (A : SSet) (prev : Option (PrevData A)) : SSet where
  obj m := Quot (StepRel A prev m)
  map g := Quot.lift (fun t => Quot.mk _ (stepRawMap g t)) (by
    intro a b hrel
    cases hrel with
    | boundary u h =>
      dsimp only [stepRawMap]
      have hnat := u.naturality g h
      rw [← hnat]
      exact Quot.sound (StepRel.boundary u ((horn _ _).map g h))
    | garner hP u₀ f =>
      rename_i P _ _
      dsimp only [stepRawMap]
      have hnat := (P.fill₀ u₀).naturality g f
      rw [← hnat]
      exact Quot.sound (StepRel.garner hP u₀ (SimpHom.comp f g)))
  map_id x := by
    induction x using Quot.ind with
    | _ t =>
      cases t with
      | inc a => dsimp only [stepRawMap]; rw [A.map_id]
      | fill n k u f =>
        dsimp only [stepRawMap]
        have hf : SimpHom.comp f (SimpHom.id _) = f := by cases f; rfl
        rw [hf]
  map_comp g f x := by
    induction x using Quot.ind with
    | _ t =>
      cases t with
      | inc a => dsimp only [stepRawMap]; rw [A.map_comp]
      | fill n k u h =>
        dsimp only [stepRawMap]
        have hc : SimpHom.comp h (SimpHom.comp g f) = SimpHom.comp (SimpHom.comp h g) f := by
          cases h; cases g; cases f; rfl
        rw [hc]

private def stepInc (A : SSet) (prev : Option (PrevData A)) : SSetHom A (stepSSet A prev) where
  app _ x := Quot.mk _ (StepRaw.inc x)
  naturality _ _ := rfl

private def stepFill (A : SSet) (prev : Option (PrevData A)) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) A) : SSetHom (stdSimplex (n + 1)) (stepSSet A prev) where
  app _ f := Quot.mk _ (StepRaw.fill n k u f)
  naturality _ _ := rfl

private theorem stepFill_boundary (A : SSet) (prev : Option (PrevData A)) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) A) :
    SSetHom.comp (stepFill A prev u) (hornIncl (n + 1) k) =
    SSetHom.comp (stepInc A prev) u := by
  apply ssetHom_ext
  intro m h
  exact Quot.sound (StepRel.boundary u h)

private theorem stepFill_garner (A : SSet) (P : PrevData A) {n : Nat} {k : Fin (n + 2)}
    (u₀ : SSetHom (horn (n + 1) k) P.A₀) :
    stepFill A (some P) (SSetHom.comp P.inc₀ u₀) =
    SSetHom.comp (stepInc A (some P)) (P.fill₀ u₀) := by
  apply ssetHom_ext
  intro m f
  exact Quot.sound (StepRel.garner rfl u₀ f)

/-- The `ω`-stage Garner tower on `X`. -/
private def garnerTower (X : SSet) : Nat → Σ (A : SSet), Option (PrevData A)
  | 0 => ⟨X, none⟩
  | r + 1 =>
      let prev := garnerTower X r
      ⟨stepSSet prev.1 prev.2,
       some ⟨prev.1, stepInc prev.1 prev.2, fun u => stepFill prev.1 prev.2 u⟩⟩

private abbrev stage (X : SSet) (r : Nat) : SSet := (garnerTower X r).1

private abbrev stageStep (X : SSet) (r : Nat) : SSetHom (stage X r) (stage X (r + 1)) :=
  stepInc (garnerTower X r).1 (garnerTower X r).2

private def stageFill (X : SSet) (r : Nat) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) (stage X r)) : SSetHom (stdSimplex (n + 1)) (stage X (r + 1)) :=
  stepFill (garnerTower X r).1 (garnerTower X r).2 u

private theorem stageFill_boundary (X : SSet) (r : Nat) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) (stage X r)) :
    SSetHom.comp (stageFill X r u) (hornIncl (n + 1) k) = SSetHom.comp (stageStep X r) u :=
  stepFill_boundary (garnerTower X r).1 (garnerTower X r).2 u

private theorem stageFill_garner (X : SSet) (r : Nat) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) (stage X r)) :
    stageFill X (r + 1) (SSetHom.comp (stageStep X r) u) =
    SSetHom.comp (stageStep X (r + 1)) (stageFill X r u) :=
  stepFill_garner (garnerTower X (r + 1)).1
    ⟨(garnerTower X r).1, stepInc _ _, fun u => stepFill _ _ u⟩ u

/-- Transition map `stage X r → stage X (r + d)`. -/
private def stageShift (X : SSet) (r : Nat) : (d : Nat) → SSetHom (stage X r) (stage X (r + d))
  | 0 => SSetHom.id (stage X r)
  | d + 1 => SSetHom.comp (stageStep X (r + d)) (stageShift X r d)

private def stageTrans (X : SSet) {r s : Nat} (h : r ≤ s) : SSetHom (stage X r) (stage X s) :=
  Eq.rec (motive := fun t _ => SSetHom (stage X r) (stage X t))
    (stageShift X r (s - r)) (Nat.add_sub_of_le h)

private theorem stageTrans_eq_shift (X : SSet) {r d : Nat} (h : r ≤ r + d) :
    stageTrans X h = stageShift X r d := by
  unfold stageTrans
  have hsub : r + d - r = d := Nat.add_sub_cancel_left r d
  have haux : ∀ (k : Nat) (hk : k = d) (e : r + k = r + d),
      Eq.rec (motive := fun t _ => SSetHom (stage X r) (stage X t)) (stageShift X r k) e =
      stageShift X r d := by
    intro k hk _; subst hk; rfl
  exact haux (r + d - r) hsub (Nat.add_sub_of_le h)

private theorem stageTrans_refl (X : SSet) (r : Nat) :
    stageTrans X (Nat.le_refl r) = SSetHom.id (stage X r) :=
  stageTrans_eq_shift X (d := 0) (Nat.le_refl r)

private theorem stageTrans_step (X : SSet) {r s : Nat} (h : r ≤ s) :
    stageTrans X (Nat.le_succ_of_le h) = SSetHom.comp (stageStep X s) (stageTrans X h) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [stageTrans_eq_shift X (d := d) h, stageTrans_eq_shift X (d := d + 1) (Nat.le_succ_of_le h)]
  rfl

private theorem stageTrans_comp (X : SSet) {r s t : Nat} (h1 : r ≤ s) (h2 : s ≤ t) :
    SSetHom.comp (stageTrans X h2) (stageTrans X h1) = stageTrans X (Nat.le_trans h1 h2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  induction d with
  | zero =>
    rw [stageTrans_refl]
    cases stageTrans X h1; rfl
  | succ d ih =>
    have hst : s ≤ s + d := Nat.le_add_right s d
    rw [stageTrans_step X hst, stageTrans_step X (Nat.le_trans h1 hst)]
    have hassoc : SSetHom.comp (SSetHom.comp (stageStep X (s + d)) (stageTrans X hst)) (stageTrans X h1) =
        SSetHom.comp (stageStep X (s + d)) (SSetHom.comp (stageTrans X hst) (stageTrans X h1)) := by
      apply ssetHom_ext; intro _ _; rfl
    rw [hassoc, ih hst]

private theorem stageFill_trans (X : SSet) {r s : Nat} (h : r ≤ s) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) (stage X r)) :
    stageFill X s (SSetHom.comp (stageTrans X h) u) =
    SSetHom.comp (stageTrans X (Nat.succ_le_succ h)) (stageFill X r u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    rw [stageTrans_refl X r, stageTrans_refl X (r + 1)]
    have h1 : SSetHom.comp (SSetHom.id (stage X r)) u = u := by cases u; rfl
    have h2 : SSetHom.comp (SSetHom.id (stage X (r + 1))) (stageFill X r u) = stageFill X r u := by
      cases stageFill X r u; rfl
    rw [h1, h2]; rfl
  | succ d ih =>
    have hrd : r ≤ r + d := Nat.le_add_right r d
    rw [stageTrans_step X hrd]
    have ha1 : SSetHom.comp (SSetHom.comp (stageStep X (r + d)) (stageTrans X hrd)) u =
        SSetHom.comp (stageStep X (r + d)) (SSetHom.comp (stageTrans X hrd) u) := by
      apply ssetHom_ext; intro _ _; rfl
    rw [ha1]
    change stageFill X (r + d + 1) _ = _
    rw [stageFill_garner, ih hrd]
    rw [stageTrans_step X (Nat.succ_le_succ hrd)]
    apply ssetHom_ext; intro _ _; rfl

/-- Sequential colimit `FreeKan X = colim_r stage X r`. -/
private inductive ColimRel (X : SSet) (m : Nat) :
    (Σ r : Nat, (stage X r).obj m) → (Σ r : Nat, (stage X r).obj m) → Prop where
  | step (r : Nat) (x : (stage X r).obj m) :
      ColimRel X m ⟨r, x⟩ ⟨r + 1, (stageStep X r).app m x⟩

private def freeKan (X : SSet) : SSet where
  obj m := Quot (ColimRel X m)
  map g := Quot.lift (fun p => Quot.mk _ ⟨p.1, (stage X p.1).map g p.2⟩) (by
    intro a b hrel
    cases hrel with
    | step r x =>
      dsimp only
      rw [← (stageStep X r).naturality g x]
      exact Quot.sound (ColimRel.step r ((stage X r).map g x)))
  map_id x := by
    induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) (congrArg (Sigma.mk p.1) ((stage X p.1).map_id p.2))
  map_comp g f x := by
    induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) (congrArg (Sigma.mk p.1) ((stage X p.1).map_comp g f p.2))

private def stageIncl (X : SSet) (r : Nat) : SSetHom (stage X r) (freeKan X) where
  app _ x := Quot.mk _ ⟨r, x⟩
  naturality _ _ := rfl

private def freeKanUnit (X : SSet) : SSetHom X (freeKan X) := stageIncl X 0

private theorem stageIncl_step (X : SSet) (r : Nat) :
    SSetHom.comp (stageIncl X (r + 1)) (stageStep X r) = stageIncl X r := by
  apply ssetHom_ext; intro m x
  exact (Quot.sound (ColimRel.step r x)).symm

private theorem stageIncl_trans (X : SSet) {r s : Nat} (h : r ≤ s) :
    SSetHom.comp (stageIncl X s) (stageTrans X h) = stageIncl X r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    rw [stageTrans_refl]; cases stageIncl X r; rfl
  | succ d ih =>
    have hrd : r ≤ r + d := Nat.le_add_right r d
    rw [stageTrans_step X hrd]
    change SSetHom.comp (stageIncl X (r + d + 1)) _ = _
    have ha : SSetHom.comp (stageIncl X (r + d + 1)) (SSetHom.comp (stageStep X (r + d)) (stageTrans X hrd)) =
        SSetHom.comp (SSetHom.comp (stageIncl X (r + d + 1)) (stageStep X (r + d))) (stageTrans X hrd) := by
      apply ssetHom_ext; intro _ _; rfl
    rw [ha, stageIncl_step, ih hrd]

/-- Directed colimit equality criterion: two elements become equal at some finite stage `t`. -/
private theorem colim_eq_exists (X : SSet) {m : Nat} {r s : Nat}
    {x : (stage X r).obj m} {y : (stage X s).obj m}
    (h : (stageIncl X r).app m x = (stageIncl X s).app m y) :
    ∃ (t : Nat) (hr : r ≤ t) (hs : s ≤ t),
      (stageTrans X hr).app m x = (stageTrans X hs).app m y := by
  let R : (Σ r, (stage X r).obj m) → (Σ r, (stage X r).obj m) → Prop :=
    fun a b => ∃ (t : Nat) (ha : a.1 ≤ t) (hb : b.1 ≤ t),
      (stageTrans X ha).app m a.2 = (stageTrans X hb).app m b.2
  have hEqv : Equivalence R := {
    refl := fun a => ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩
    symm := fun ⟨t, ha, hb, heq⟩ => ⟨t, hb, ha, heq.symm⟩
    trans := fun {a b c} ⟨t1, ha1, hb1, h1⟩ ⟨t2, hb2, hc2, h2⟩ => by
      let t := Nat.max t1 t2
      have ht1 : t1 ≤ t := Nat.le_max_left t1 t2
      have ht2 : t2 ≤ t := Nat.le_max_right t1 t2
      refine ⟨t, Nat.le_trans ha1 ht1, Nat.le_trans hc2 ht2, ?_⟩
      have he1 := congrArg (fun z => (stageTrans X ht1).app m z) h1
      have he2 := congrArg (fun z => (stageTrans X ht2).app m z) h2
      have hc1 : (stageTrans X ht1).app m ((stageTrans X ha1).app m a.2) =
          (stageTrans X (Nat.le_trans ha1 ht1)).app m a.2 :=
        congrArg (fun f => f.app m a.2) (stageTrans_comp X ha1 ht1)
      have hc2' : (stageTrans X ht1).app m ((stageTrans X hb1).app m b.2) =
          (stageTrans X (Nat.le_trans hb1 ht1)).app m b.2 :=
        congrArg (fun f => f.app m b.2) (stageTrans_comp X hb1 ht1)
      have hc3 : (stageTrans X ht2).app m ((stageTrans X hb2).app m b.2) =
          (stageTrans X (Nat.le_trans hb2 ht2)).app m b.2 :=
        congrArg (fun f => f.app m b.2) (stageTrans_comp X hb2 ht2)
      have hc4 : (stageTrans X ht2).app m ((stageTrans X hc2).app m c.2) =
          (stageTrans X (Nat.le_trans hc2 ht2)).app m c.2 :=
        congrArg (fun f => f.app m c.2) (stageTrans_comp X hc2 ht2)
      rw [hc1, hc2'] at he1
      rw [hc3, hc4] at he2
      exact he1.trans he2
  }
  have hsub : ∀ a b, ColimRel X m a b → R a b := by
    intro a b hr
    cases hr with
    | step r₀ x₀ =>
      refine ⟨r₀ + 1, Nat.le_succ r₀, Nat.le_refl _, ?_⟩
      rw [stageTrans_step X (Nat.le_refl r₀), stageTrans_refl X r₀, stageTrans_refl X (r₀ + 1)]
      rfl
  let hsetoid : Setoid (Σ r, (stage X r).obj m) := ⟨R, hEqv⟩
  let toQ : Quot (ColimRel X m) → Quotient hsetoid :=
    Quot.lift (fun a => Quotient.mk hsetoid a) (fun a b hr => @Quotient.sound _ hsetoid _ _ (hsub a b hr))
  have hq : toQ (Quot.mk _ ⟨r, x⟩) = toQ (Quot.mk _ ⟨s, y⟩) := congrArg toQ h
  exact @Quotient.exact _ hsetoid _ _ hq

/-- Construct a horn map `horn (n+1) k → Y` from a compatible family of `n+1` faces. -/
private noncomputable def mkHornHom {n : Nat} {k : Fin (n + 2)} {Y : SSet}
    (faces : ∀ (j : Fin (n + 2)), j ≠ k → Y.obj n)
    (compat : ∀ {m : Nat} (f : SimpHom m (n + 1)) (j₁ j₂ : Fin (n + 2))
      (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
      (hm₁ : ∀ i, f.toFun i ≠ j₁) (hm₂ : ∀ i, f.toFun i ≠ j₂),
      Y.map (factorCoface f j₁ hm₁) (faces j₁ hj₁) =
      Y.map (factorCoface f j₂ hm₂) (faces j₂ hj₂)) :
    SSetHom (horn (n + 1) k) Y where
  app m x :=
    let j := Classical.choose x.2
    let hj := (Classical.choose_spec x.2).1
    let hmiss := (Classical.choose_spec x.2).2
    Y.map (factorCoface x.1 j hmiss) (faces j hj)
  naturality {l m} g x := by
    dsimp only
    let j₁ := Classical.choose ((horn (n + 1) k).map g x).2
    have hspec₁ := Classical.choose_spec ((horn (n + 1) k).map g x).2
    let j₂ := Classical.choose x.2
    have hspec₂ := Classical.choose_spec x.2
    have hm₂g : ∀ i, (SimpHom.comp x.1 g).toFun i ≠ j₂ := fun i => hspec₂.2 (g.toFun i)
    rw [compat (SimpHom.comp x.1 g) j₁ j₂ hspec₁.1 hspec₂.1 hspec₁.2 hm₂g]
    rw [← Y.map_comp]
    have hfac : SimpHom.comp (factorCoface x.1 j₂ hspec₂.2) g =
        factorCoface (SimpHom.comp x.1 g) j₂ hm₂g := by
      apply simpHom_ext; intro _; rfl
    rw [hfac]

private theorem mkHornHom_face {n : Nat} {k : Fin (n + 2)} {Y : SSet}
    (faces : ∀ (j : Fin (n + 2)), j ≠ k → Y.obj n)
    (compat : ∀ {m : Nat} (f : SimpHom m (n + 1)) (j₁ j₂ : Fin (n + 2))
      (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
      (hm₁ : ∀ i, f.toFun i ≠ j₁) (hm₂ : ∀ i, f.toFun i ≠ j₂),
      Y.map (factorCoface f j₁ hm₁) (faces j₁ hj₁) =
      Y.map (factorCoface f j₂ hm₂) (faces j₂ hj₂))
    (j : Fin (n + 2)) (hj : j ≠ k) :
    (mkHornHom faces compat).app n (faceInHorn n k j hj) = faces j hj := by
  dsimp only [mkHornHom, faceInHorn]
  have hspec := Classical.choose_spec (faceInHorn n k j hj).2
  refine (compat (coface n j) _ j hspec.1 hj hspec.2 (coface_ne n j)).trans ?_
  have hid : factorCoface (coface n j) j (coface_ne n j) = SimpHom.id n := by
    apply simpHom_ext; intro i; apply Fin.ext
    dsimp only [factorCoface, coface, SimpHom.id]
    by_cases h1 : i.val < j.val
    · simp only [h1, ↓reduceDIte]
    · have h2 : ¬ (i.val + 1 < j.val) := by omega
      simp only [h1, h2, ↓reduceDIte]
      omega
  rw [hid, Y.map_id]

private theorem quot_exists_rep {α : Type} {r : α → α → Prop} (q : Quot r) :
    ∃ a, Quot.mk r a = q := by
  induction q using Quot.ind with
  | _ a => exact ⟨a, rfl⟩

/-- Compactness of `horn (n + 1) k` in `freeKan X`: every horn factors through a finite stage. -/
private theorem horn_compact (X : SSet) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) (freeKan X)) :
    ∃ (R : Nat) (u' : SSetHom (horn (n + 1) k) (stage X R)),
      SSetHom.comp (stageIncl X R) u' = u := by
  -- 1. Choose a representative stage for each of the `n + 1` faces
  let rep : ∀ (j : Fin (n + 2)), j ≠ k → Σ r : Nat, (stage X r).obj n :=
    fun j hj => Classical.choose (quot_exists_rep (u.app n (faceInHorn n k j hj)))
  have hrep : ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      (stageIncl X (rep j hj).1).app n (rep j hj).2 = u.app n (faceInHorn n k j hj) :=
    fun j hj => Classical.choose_spec (quot_exists_rep (u.app n (faceInHorn n k j hj)))
  -- 2. Base stage `R0` above all face stages
  let R0 : Nat :=
    (List.finRange (n + 2)).foldl (fun acc j =>
      if hj : j ≠ k then Nat.max acc (rep j hj).1 else acc) 0
  have hR0 : ∀ (j : Fin (n + 2)) (hj : j ≠ k), (rep j hj).1 ≤ R0 := by
    intro j hj
    have hfold : ∀ (l : List (Fin (n + 2))) (acc : Nat),
        (acc ≤ l.foldl (fun a i => if hi : i ≠ k then Nat.max a (rep i hi).1 else a) acc) ∧
        (j ∈ l → (rep j hj).1 ≤ l.foldl (fun a i => if hi : i ≠ k then Nat.max a (rep i hi).1 else a) acc) := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun h => nomatch h⟩
      | cons hd tl ih =>
        intro acc
        dsimp only [List.foldl]
        have hstep : acc ≤ (if hi : hd ≠ k then Nat.max acc (rep hd hi).1 else acc) := by
          split
          · exact Nat.le_max_left _ _
          · exact Nat.le_refl _
        refine ⟨Nat.le_trans hstep (ih _).1, ?_⟩
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [dif_pos hj]
          exact Nat.le_trans (Nat.le_max_right _ _) (ih _).1
        · exact (ih _).2 htl
    exact (hfold (List.finRange (n + 2)) 0).2 (List.mem_finRange j)
  -- 3. Lift each face to stage R0
  let face0 : ∀ (j : Fin (n + 2)), j ≠ k → (stage X R0).obj n :=
    fun j hj => (stageTrans X (hR0 j hj)).app n (rep j hj).2
  have hface0 : ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      (stageIncl X R0).app n (face0 j hj) = u.app n (faceInHorn n k j hj) := by
    intro j hj
    dsimp only [face0]
    have htr := congrArg (fun f => f.app n (rep j hj).2) (stageIncl_trans X (hR0 j hj))
    exact htr.trans (hrep j hj)
  -- 4. Find stage R ≥ R0 where all pairwise codimension-2 intersections agree
  cases n with
  | zero =>
    -- When n = 0, Fin 2 has only ONE element j ≠ k, so compatibility is vacuous!
    refine ⟨R0, mkHornHom face0 ?_, ?_⟩
    · intro m f j₁ j₂ hj₁ hj₂ hm₁ hm₂
      have heq : j₁ = j₂ := by
        apply Fin.ext
        have h1 : j₁.val ≠ k.val := fun h => hj₁ (Fin.ext h)
        have h2 : j₂.val ≠ k.val := fun h => hj₂ (Fin.ext h)
        omega
      subst heq; rfl
    · apply horn_hom_ext
      intro j hj
      dsimp only [SSetHom.comp]
      rw [mkHornHom_face]
      exact hface0 j hj
  | succ n' =>
    -- For every pair j₁ < j₂ with j₁ ≠ k, j₂ ≠ k, the codimension-2 faces agree in freeKan X
    have hpair_eq : ∀ (j₁ j₂ : Fin (n' + 3)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) (hlt : j₁.val < j₂.val),
        ∃ (t : Nat) (ht : R0 ≤ t),
          (stageTrans X ht).app n' ((stage X R0).map (coface n' ⟨j₁.val, by omega⟩) (face0 j₂ hj₂)) =
          (stageTrans X ht).app n' ((stage X R0).map (coface n' ⟨j₂.val - 1, by omega⟩) (face0 j₁ hj₁)) := by
      intro j₁ j₂ hj₁ hj₂ hlt
      have hcol : (stageIncl X R0).app n' ((stage X R0).map (coface n' ⟨j₁.val, by omega⟩) (face0 j₂ hj₂)) =
          (stageIncl X R0).app n' ((stage X R0).map (coface n' ⟨j₂.val - 1, by omega⟩) (face0 j₁ hj₁)) := by
        rw [(stageIncl X R0).naturality (coface n' ⟨j₁.val, by omega⟩) (face0 j₂ hj₂),
            (stageIncl X R0).naturality (coface n' ⟨j₂.val - 1, by omega⟩) (face0 j₁ hj₁),
            hface0 j₂ hj₂, hface0 j₁ hj₁,
            ← u.naturality, ← u.naturality]
        apply congrArg (u.app n')
        apply Subtype.ext
        exact coface_cosimp j₁ j₂ hlt
      rcases colim_eq_exists X hcol with ⟨t, hr1, hr2, heq⟩
      exact ⟨t, hr1, heq⟩
    let pairStage : Fin (n' + 3) → Fin (n' + 3) → Nat := fun j₁ j₂ =>
      if h : j₁ ≠ k ∧ j₂ ≠ k ∧ j₁.val < j₂.val then
        Classical.choose (hpair_eq j₁ j₂ h.1 h.2.1 h.2.2)
      else R0
    let R : Nat :=
      (List.finRange (n' + 3)).foldl (fun acc j₁ =>
        (List.finRange (n' + 3)).foldl (fun a j₂ => Nat.max a (pairStage j₁ j₂)) acc) R0
    have hfold_mono : ∀ {α : Type} (l : List α) (g : α → Nat) (acc : Nat),
        acc ≤ l.foldl (fun a x => Nat.max a (g x)) acc := by
      intro α l g
      induction l with
      | nil => intro acc; exact Nat.le_refl _
      | cons hd tl ih =>
        intro acc; dsimp only [List.foldl]
        exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    have hfold_mem : ∀ {α : Type} (l : List α) (g : α → Nat) (acc : Nat) (x : α),
        x ∈ l → g x ≤ l.foldl (fun a y => Nat.max a (g y)) acc := by
      intro α l g
      induction l with
      | nil => intro _ _ h; exact nomatch h
      | cons hd tl ih =>
        intro acc x hx; dsimp only [List.foldl]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact Nat.le_trans (Nat.le_max_right _ _) (hfold_mono tl g _)
        · exact ih _ x htl
    have hR0_R : R0 ≤ R := by
      have haux : ∀ (l : List (Fin (n' + 3))) (acc : Nat),
          acc ≤ l.foldl (fun a j₁ => (List.finRange (n' + 3)).foldl (fun b j₂ => Nat.max b (pairStage j₁ j₂)) a) acc := by
        intro l; induction l with
        | nil => intro acc; exact Nat.le_refl _
        | cons hd tl ih =>
          intro acc; dsimp only [List.foldl]
          exact Nat.le_trans (hfold_mono _ _ acc) (ih _)
      exact haux (List.finRange (n' + 3)) R0
    have hpair_le_R : ∀ (j₁ j₂ : Fin (n' + 3)), pairStage j₁ j₂ ≤ R := by
      intro j₁ j₂
      have haux : ∀ (l : List (Fin (n' + 3))) (acc : Nat),
          j₁ ∈ l → pairStage j₁ j₂ ≤
            l.foldl (fun a i₁ => (List.finRange (n' + 3)).foldl (fun b i₂ => Nat.max b (pairStage i₁ i₂)) a) acc := by
        intro l; induction l with
        | nil => intro _ h; exact nomatch h
        | cons hd tl ih =>
          intro acc hmem; dsimp only [List.foldl]
          rcases List.mem_cons.mp hmem with rfl | htl
          · have h1 := hfold_mem (List.finRange (n' + 3)) (pairStage j₁) acc j₂ (List.mem_finRange j₂)
            have h2 : ∀ (l' : List (Fin (n' + 3))) (a : Nat),
                a ≤ l'.foldl (fun b i₁ => (List.finRange (n' + 3)).foldl (fun c i₂ => Nat.max c (pairStage i₁ i₂)) b) a := by
              intro l'; induction l' with
              | nil => intro a; exact Nat.le_refl _
              | cons _ t' iht => intro a; dsimp only [List.foldl]; exact Nat.le_trans (hfold_mono _ _ a) (iht _)
            exact Nat.le_trans h1 (h2 tl _)
          · exact ih _ htl
      exact haux (List.finRange (n' + 3)) R0 (List.mem_finRange j₁)
    let faceR : ∀ (j : Fin (n' + 3)), j ≠ k → (stage X R).obj (n' + 1) :=
      fun j hj => (stageTrans X hR0_R).app (n' + 1) (face0 j hj)
    have hpairR : ∀ (j₁ j₂ : Fin (n' + 3)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) (hlt : j₁.val < j₂.val),
        (stage X R).map (coface n' ⟨j₁.val, by omega⟩) (faceR j₂ hj₂) =
        (stage X R).map (coface n' ⟨j₂.val - 1, by omega⟩) (faceR j₁ hj₁) := by
      intro j₁ j₂ hj₁ hj₂ hlt
      have hcond : j₁ ≠ k ∧ j₂ ≠ k ∧ j₁.val < j₂.val := ⟨hj₁, hj₂, hlt⟩
      have hspec := Classical.choose_spec (hpair_eq j₁ j₂ hj₁ hj₂ hlt)
      rcases hspec with ⟨ht, heq⟩
      have hleR : Classical.choose (hpair_eq j₁ j₂ hj₁ hj₂ hlt) ≤ R := by
        have hp := hpair_le_R j₁ j₂
        dsimp only [pairStage] at hp
        rw [dif_pos hcond] at hp
        exact hp
      have h1 := congrArg (fun z => (stageTrans X hleR).app n' z) heq
      have hc := stageTrans_comp X ht hleR
      have hc1 := congrArg (fun f => f.app n' ((stage X R0).map (coface n' ⟨j₁.val, by omega⟩) (face0 j₂ hj₂))) hc
      have hc2 := congrArg (fun f => f.app n' ((stage X R0).map (coface n' ⟨j₂.val - 1, by omega⟩) (face0 j₁ hj₁))) hc
      dsimp only [SSetHom.comp] at hc1 hc2
      rw [hc1, hc2] at h1
      dsimp only [faceR]
      rw [← (stageTrans X hR0_R).naturality, ← (stageTrans X hR0_R).naturality]
      exact h1
    refine ⟨R, mkHornHom faceR ?_, ?_⟩
    · intro m f j₁ j₂ hj₁ hj₂ hm₁ hm₂
      by_cases heq : j₁ = j₂
      · subst heq; rfl
      · have horder : ∀ (a b : Fin (n' + 3)) (ha : a ≠ k) (hb : b ≠ k) (hab : a.val < b.val)
            (hma : ∀ i, f.toFun i ≠ a) (hmb : ∀ i, f.toFun i ≠ b),
            (stage X R).map (factorCoface f a hma) (faceR a ha) =
            (stage X R).map (factorCoface f b hmb) (faceR b hb) := by
          intro a b ha hb hab hma hmb
          have hma' : ∀ i, (factorCoface f b hmb).toFun i ≠ ⟨a.val, by omega⟩ := by
            intro i heqi
            have hv := congrArg Fin.val heqi
            dsimp only [factorCoface] at hv
            have hnb : (f.toFun i).val ≠ b.val := fun h => hmb i (Fin.ext h)
            have hna : (f.toFun i).val ≠ a.val := fun h => hma i (Fin.ext h)
            split at hv <;> dsimp only at hv <;> omega
          let h : SimpHom m n' := factorCoface (factorCoface f b hmb) ⟨a.val, by omega⟩ hma'
          have hfb : SimpHom.comp (coface n' ⟨a.val, by omega⟩) h = factorCoface f b hmb :=
            coface_comp_factorCoface (factorCoface f b hmb) ⟨a.val, by omega⟩ hma'
          have hfa : SimpHom.comp (coface n' ⟨b.val - 1, by omega⟩) h = factorCoface f a hma := by
            have hcomp : SimpHom.comp (coface (n' + 1) a) (SimpHom.comp (coface n' ⟨b.val - 1, by omega⟩) h) =
                SimpHom.comp (coface (n' + 1) a) (factorCoface f a hma) := by
              have h1 : SimpHom.comp (coface (n' + 1) a) (SimpHom.comp (coface n' ⟨b.val - 1, by omega⟩) h) =
                  SimpHom.comp (SimpHom.comp (coface (n' + 1) a) (coface n' ⟨b.val - 1, by omega⟩)) h := by
                apply simpHom_ext; intro _; rfl
              rw [h1, ← coface_cosimp a b hab]
              have h2 : SimpHom.comp (SimpHom.comp (coface (n' + 1) b) (coface n' ⟨a.val, by omega⟩)) h =
                  SimpHom.comp (coface (n' + 1) b) (SimpHom.comp (coface n' ⟨a.val, by omega⟩) h) := by
                apply simpHom_ext; intro _; rfl
              rw [h2, hfb, coface_comp_factorCoface, coface_comp_factorCoface]
            apply simpHom_ext; intro i
            exact coface_injective a (congrArg (fun g => g.toFun i) hcomp)
          rw [← hfa, ← hfb, (stage X R).map_comp, (stage X R).map_comp, hpairR a b ha hb hab]
        rcases Nat.lt_or_gt_of_ne (fun h => heq (Fin.ext h)) with hlt | hgt
        · exact horder j₁ j₂ hj₁ hj₂ hlt hm₁ hm₂
        · exact (horder j₂ j₁ hj₂ hj₁ hgt hm₂ hm₁).symm
    · apply horn_hom_ext
      intro j hj
      dsimp only [SSetHom.comp]
      rw [mkHornHom_face]
      dsimp only [faceR]
      have htr := congrArg (fun f => f.app (n' + 1) (face0 j hj)) (stageIncl_trans X hR0_R)
      exact htr.trans (hface0 j hj)

/-- Two finite-stage lifts of the same horn in `freeKan X` yield the same filler in `freeKan X`. -/
private theorem stageFill_well_defined (X : SSet) {n : Nat} {k : Fin (n + 2)}
    {r₁ r₂ : Nat} (u₁ : SSetHom (horn (n + 1) k) (stage X r₁))
    (u₂ : SSetHom (horn (n + 1) k) (stage X r₂))
    (heq : SSetHom.comp (stageIncl X r₁) u₁ = SSetHom.comp (stageIncl X r₂) u₂) :
    SSetHom.comp (stageIncl X (r₁ + 1)) (stageFill X r₁ u₁) =
    SSetHom.comp (stageIncl X (r₂ + 1)) (stageFill X r₂ u₂) := by
  have hface_eq : ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      ∃ (t : Nat) (h1 : r₁ ≤ t) (h2 : r₂ ≤ t),
        (stageTrans X h1).app n (u₁.app n (faceInHorn n k j hj)) =
        (stageTrans X h2).app n (u₂.app n (faceInHorn n k j hj)) := by
    intro j hj
    exact colim_eq_exists X (congrArg (fun f => f.app n (faceInHorn n k j hj)) heq)
  let tFace : Fin (n + 2) → Nat := fun j =>
    if hj : j ≠ k then Classical.choose (hface_eq j hj) else Nat.max r₁ r₂
  let T : Nat := (List.finRange (n + 2)).foldl (fun a j => Nat.max a (tFace j)) (Nat.max r₁ r₂)
  have hmono : ∀ (l : List (Fin (n + 2))) (acc : Nat),
      acc ≤ l.foldl (fun a j => Nat.max a (tFace j)) acc := by
    intro l; induction l with
    | nil => intro acc; exact Nat.le_refl _
    | cons _ tl ih => intro acc; dsimp only [List.foldl]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hmem : ∀ (l : List (Fin (n + 2))) (acc : Nat) (j : Fin (n + 2)),
      j ∈ l → tFace j ≤ l.foldl (fun a i => Nat.max a (tFace i)) acc := by
    intro l; induction l with
    | nil => intro _ _ h; exact nomatch h
    | cons hd tl ih =>
      intro acc j hj; dsimp only [List.foldl]
      rcases List.mem_cons.mp hj with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (hmono tl _)
      · exact ih _ j htl
  have hT1 : r₁ ≤ T := Nat.le_trans (Nat.le_max_left r₁ r₂) (hmono _ _)
  have hT2 : r₂ ≤ T := Nat.le_trans (Nat.le_max_right r₁ r₂) (hmono _ _)
  have huT : SSetHom.comp (stageTrans X hT1) u₁ = SSetHom.comp (stageTrans X hT2) u₂ := by
    apply horn_hom_ext; intro j hj
    have hspec := Classical.choose_spec (hface_eq j hj)
    rcases hspec with ⟨h1, h2, hf⟩
    have hleT : Classical.choose (hface_eq j hj) ≤ T := by
      have hm := hmem (List.finRange (n + 2)) (Nat.max r₁ r₂) j (List.mem_finRange j)
      dsimp only [tFace] at hm; rw [dif_pos hj] at hm; exact hm
    have h3 := congrArg (fun z => (stageTrans X hleT).app n z) hf
    have hc1 := congrArg (fun f => f.app n (u₁.app n (faceInHorn n k j hj))) (stageTrans_comp X h1 hleT)
    have hc2 := congrArg (fun f => f.app n (u₂.app n (faceInHorn n k j hj))) (stageTrans_comp X h2 hleT)
    dsimp only [SSetHom.comp] at hc1 hc2 ⊢
    rw [hc1, hc2] at h3
    exact h3
  have hf1 := stageFill_trans X hT1 u₁
  have hf2 := stageFill_trans X hT2 u₂
  have hl1 : SSetHom.comp (stageIncl X (T + 1)) (stageFill X T (SSetHom.comp (stageTrans X hT1) u₁)) =
      SSetHom.comp (stageIncl X (r₁ + 1)) (stageFill X r₁ u₁) := by
    rw [hf1]
    have ha : SSetHom.comp (stageIncl X (T + 1)) (SSetHom.comp (stageTrans X (Nat.succ_le_succ hT1)) (stageFill X r₁ u₁)) =
        SSetHom.comp (SSetHom.comp (stageIncl X (T + 1)) (stageTrans X (Nat.succ_le_succ hT1))) (stageFill X r₁ u₁) := by
      apply ssetHom_ext; intro _ _; rfl
    rw [ha, stageIncl_trans]
  have hl2 : SSetHom.comp (stageIncl X (T + 1)) (stageFill X T (SSetHom.comp (stageTrans X hT2) u₂)) =
      SSetHom.comp (stageIncl X (r₂ + 1)) (stageFill X r₂ u₂) := by
    rw [hf2]
    have ha : SSetHom.comp (stageIncl X (T + 1)) (SSetHom.comp (stageTrans X (Nat.succ_le_succ hT2)) (stageFill X r₂ u₂)) =
        SSetHom.comp (SSetHom.comp (stageIncl X (T + 1)) (stageTrans X (Nat.succ_le_succ hT2))) (stageFill X r₂ u₂) := by
      apply ssetHom_ext; intro _ _; rfl
    rw [ha, stageIncl_trans]
  rw [← hl1, ← hl2, huT]

/-- Canonical cloven Kan complex structure on `freeKan X`. -/
private noncomputable def freeKanComplex (X : SSet) : ClovenKanComplex (freeKan X) where
  fill {n k} u :=
    let R := Classical.choose (horn_compact X u)
    let u' := Classical.choose (Classical.choose_spec (horn_compact X u))
    have hu' : SSetHom.comp (stageIncl X R) u' = u :=
      Classical.choose_spec (Classical.choose_spec (horn_compact X u))
    ⟨SSetHom.comp (stageIncl X (R + 1)) (stageFill X R u'), by
      have ha : SSetHom.comp (SSetHom.comp (stageIncl X (R + 1)) (stageFill X R u')) (hornIncl (n + 1) k) =
          SSetHom.comp (stageIncl X (R + 1)) (SSetHom.comp (stageFill X R u') (hornIncl (n + 1) k)) := by
        apply ssetHom_ext; intro _ _; rfl
      rw [ha, stageFill_boundary]
      have ha2 : SSetHom.comp (stageIncl X (R + 1)) (SSetHom.comp (stageStep X R) u') =
          SSetHom.comp (SSetHom.comp (stageIncl X (R + 1)) (stageStep X R)) u' := by
        apply ssetHom_ext; intro _ _; rfl
      rw [ha2, stageIncl_step, hu']⟩

private theorem freeKanComplex_fill_stage (X : SSet) (r : Nat) {n : Nat} {k : Fin (n + 2)}
    (u : SSetHom (horn (n + 1) k) (stage X r)) :
    ((freeKanComplex X).fill (SSetHom.comp (stageIncl X r) u)).1 =
    SSetHom.comp (stageIncl X (r + 1)) (stageFill X r u) := by
  dsimp only [freeKanComplex]
  exact stageFill_well_defined X _ u (Classical.choose_spec (Classical.choose_spec (horn_compact X _)))

private def freeKanExtendStageAux {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y) :
    (r : Nat) → { h : SSetHom (stage X r) Y //
      ∀ (P : PrevData (stage X r)), (garnerTower X r).2 = some P →
        ∀ {n : Nat} {k : Fin (n + 2)} (u₀ : SSetHom (horn (n + 1) k) P.A₀),
          SSetHom.comp h (P.fill₀ u₀) = (K.fill (SSetHom.comp h (SSetHom.comp P.inc₀ u₀))).1 }
  | 0 => ⟨f, fun _ hP => nomatch hP⟩
  | r + 1 =>
      let prev := freeKanExtendStageAux K f r
      ⟨{ app := fun m => Quot.lift
          (fun t => match t with
            | StepRaw.inc x => prev.1.app m x
            | StepRaw.fill _ _ u φ => (K.fill (SSetHom.comp prev.1 u)).1.app m φ)
          (by
            intro a b hrel
            cases hrel with
            | boundary u h =>
              exact congrArg (fun g => g.app m h) (K.fill (SSetHom.comp prev.1 u)).2
            | garner hP u₀ φ =>
              exact (congrArg (fun g => g.app m φ) (prev.2 _ hP u₀)).symm)
         naturality := fun g x => by
          induction x using Quot.ind with
          | _ t =>
            cases t with
            | inc a => exact prev.1.naturality g a
            | fill _ _ u φ => exact (K.fill (SSetHom.comp prev.1 u)).1.naturality g φ },
       fun P hP {n k} u₀ => by
         dsimp only [garnerTower] at hP
         cases hP
         apply ssetHom_ext; intro _ _; rfl⟩

/-- Universal extension of a simplicial map `f : X → Y` to `freeKan X → Y` given `K : ClovenKanComplex Y`. -/
private def freeKanExtendStage {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y) (r : Nat) :
    SSetHom (stage X r) Y :=
  (freeKanExtendStageAux K f r).1

private theorem freeKanExtendStage_step {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y)
    (r : Nat) :
    SSetHom.comp (freeKanExtendStage K f (r + 1)) (stageStep X r) = freeKanExtendStage K f r := by
  apply ssetHom_ext; intro _ _; rfl

private def freeKanExtend {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y) :
    SSetHom (freeKan X) Y where
  app m := Quot.lift (fun p => (freeKanExtendStage K f p.1).app m p.2) (by
    intro a b hrel
    cases hrel with
    | step r x =>
      exact (congrArg (fun g => g.app m x) (freeKanExtendStage_step K f r)).symm)
  naturality g x := by
    induction x using Quot.ind with
    | _ p => exact (freeKanExtendStage K f p.1).naturality g p.2

private theorem freeKanExtend_unit {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y) :
    SSetHom.comp (freeKanExtend K f) (freeKanUnit X) = f := by
  apply ssetHom_ext; intro _ _; rfl

private theorem freeKanExtend_fill {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y)
    {n : Nat} {k : Fin (n + 2)} (u : SSetHom (horn (n + 1) k) (freeKan X)) :
    SSetHom.comp (freeKanExtend K f) ((freeKanComplex X).fill u).1 =
    (K.fill (SSetHom.comp (freeKanExtend K f) u)).1 := by
  rcases horn_compact X u with ⟨r, u', rfl⟩
  rw [freeKanComplex_fill_stage X r u']
  apply ssetHom_ext; intro _ _
  rfl

private theorem freeKanExtend_uniq {X Y : SSet} (K : ClovenKanComplex Y) (f : SSetHom X Y)
    (g : SSetHom (freeKan X) Y)
    (hunit : SSetHom.comp g (freeKanUnit X) = f)
    (hfill : ∀ {n : Nat} {k : Fin (n + 2)} (u : SSetHom (horn (n + 1) k) (freeKan X)),
      SSetHom.comp g ((freeKanComplex X).fill u).1 = (K.fill (SSetHom.comp g u)).1) :
    g = freeKanExtend K f := by
  have hstage : ∀ r, SSetHom.comp g (stageIncl X r) = freeKanExtendStage K f r := by
    intro r
    induction r with
    | zero => exact hunit
    | succ r ih =>
      apply ssetHom_ext; intro m x
      induction x using Quot.ind with
      | _ t =>
        cases t with
        | inc a =>
          have h1 := congrArg (fun h => h.app m a) (stageIncl_step X r)
          dsimp only [SSetHom.comp] at h1 ⊢
          change g.app m ((stageIncl X (r + 1)).app m ((stageStep X r).app m a)) = _
          rw [h1]
          exact congrArg (fun h => h.app m a) ih
        | fill n k u φ =>
          have hf := hfill (SSetHom.comp (stageIncl X r) u)
          rw [freeKanComplex_fill_stage X r u, ← ssetHom_comp_assoc g (stageIncl X r) u, ih] at hf
          exact congrArg (fun h => h.app m φ) hf
  apply ssetHom_ext; intro m x
  induction x using Quot.ind with
  | _ p => exact congrArg (fun h => h.app m p.2) (hstage p.1)

/-- The explicit Free Cloven Kan Complex Monad on `SSet`. -/
private noncomputable abbrev freeKanMonad : SSetMonad where
  obj := freeKan
  map {X Y} f := freeKanExtend (freeKanComplex Y) (SSetHom.comp (freeKanUnit Y) f)
  map_id X := by
    symm
    apply freeKanExtend_uniq (freeKanComplex X) (SSetHom.comp (freeKanUnit X) (SSetHom.id X))
    · apply ssetHom_ext; intro _ _; rfl
    · intro n k u; apply ssetHom_ext; intro _ _; rfl
  map_comp {X Y Z} g f := by
    symm
    apply freeKanExtend_uniq (freeKanComplex Z) (SSetHom.comp (freeKanUnit Z) (SSetHom.comp g f))
    · rw [ssetHom_comp_assoc, freeKanExtend_unit, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_comp_assoc]
    · intro n k u
      rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
  unit X := freeKanUnit X
  unit_nat {X Y} f := freeKanExtend_unit (freeKanComplex Y) (SSetHom.comp (freeKanUnit Y) f)
  mult X := freeKanExtend (freeKanComplex X) (SSetHom.id (freeKan X))
  mult_nat {X Y} f := by
    let Ff := freeKanExtend (freeKanComplex Y) (SSetHom.comp (freeKanUnit Y) f)
    have hL : SSetHom.comp Ff (freeKanExtend (freeKanComplex X) (SSetHom.id (freeKan X))) =
        freeKanExtend (freeKanComplex Y) Ff := by
      apply freeKanExtend_uniq (freeKanComplex Y) Ff
      · rw [ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_comp_id]
      · intro n k u
        rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
    have hR : SSetHom.comp (freeKanExtend (freeKanComplex Y) (SSetHom.id (freeKan Y)))
          (freeKanExtend (freeKanComplex (freeKan Y)) (SSetHom.comp (freeKanUnit (freeKan Y)) Ff)) =
        freeKanExtend (freeKanComplex Y) Ff := by
      apply freeKanExtend_uniq (freeKanComplex Y) Ff
      · rw [ssetHom_comp_assoc, freeKanExtend_unit, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_id_comp]
      · intro n k u
        rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
    exact hL.trans hR.symm
  left_unit X := freeKanExtend_unit (freeKanComplex X) (SSetHom.id (freeKan X))
  right_unit X := by
    have h := freeKanExtend_uniq (freeKanComplex X) (freeKanUnit X)
      (SSetHom.comp (freeKanExtend (freeKanComplex X) (SSetHom.id (freeKan X)))
        (freeKanExtend (freeKanComplex (freeKan X)) (SSetHom.comp (freeKanUnit (freeKan X)) (freeKanUnit X))))
      (by rw [ssetHom_comp_assoc, freeKanExtend_unit, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_id_comp])
      (by intro n k u; rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc])
    have hid : SSetHom.id (freeKan X) = freeKanExtend (freeKanComplex X) (freeKanUnit X) :=
      freeKanExtend_uniq (freeKanComplex X) (freeKanUnit X) (SSetHom.id (freeKan X))
        (ssetHom_id_comp _)
        (by intro _ _ _; rw [ssetHom_id_comp, ssetHom_id_comp])
    exact h.trans hid.symm
  assoc X := by
    let μX := freeKanExtend (freeKanComplex X) (SSetHom.id (freeKan X))
    have hL : SSetHom.comp μX (freeKanExtend (freeKanComplex (freeKan X)) (SSetHom.id (freeKan (freeKan X)))) =
        freeKanExtend (freeKanComplex X) μX := by
      apply freeKanExtend_uniq (freeKanComplex X) μX
      · rw [ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_comp_id]
      · intro n k u
        rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
    have hR : SSetHom.comp μX (freeKanExtend (freeKanComplex (freeKan X)) (SSetHom.comp (freeKanUnit (freeKan X)) μX)) =
        freeKanExtend (freeKanComplex X) μX := by
      apply freeKanExtend_uniq (freeKanComplex X) μX
      · rw [ssetHom_comp_assoc, freeKanExtend_unit, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_id_comp]
      · intro n k u
        rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
    exact hL.trans hR.symm

/-- Exact bijection between `freeKanMonad`-algebras on `X` and cloven Kan complex structures on `X`. -/
private noncomputable def freeKanAlgToKan {X : SSet} (A : SSetMonadAlg freeKanMonad X) : ClovenKanComplex X where
  fill {n k} u :=
    ⟨SSetHom.comp A.act ((freeKanComplex X).fill (SSetHom.comp (freeKanUnit X) u)).1, by
      rw [ssetHom_comp_assoc, ((freeKanComplex X).fill (SSetHom.comp (freeKanUnit X) u)).2,
          ← ssetHom_comp_assoc, A.unit_law, ssetHom_id_comp]⟩

private noncomputable def kanToFreeKanAlg {X : SSet} (K : ClovenKanComplex X) : SSetMonadAlg freeKanMonad X where
  act := freeKanExtend K (SSetHom.id X)
  unit_law := freeKanExtend_unit K (SSetHom.id X)
  assoc_law := by
    let α := freeKanExtend K (SSetHom.id X)
    have hL : SSetHom.comp α (freeKanMonad.mult X) = freeKanExtend K α := by
      apply freeKanExtend_uniq K α
      · rw [ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_comp_id]
      · intro n k u
        rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
    have hR : SSetHom.comp α (freeKanMonad.map α) = freeKanExtend K α := by
      apply freeKanExtend_uniq K α
      · rw [ssetHom_comp_assoc, freeKanExtend_unit, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_id_comp]
      · intro n k u
        rw [ssetHom_comp_assoc, freeKanExtend_fill, freeKanExtend_fill, ← ssetHom_comp_assoc]
    exact hL.trans hR.symm

private noncomputable def freeKanAlgEquiv (X : SSet) :
    Bij (SSetMonadAlg freeKanMonad X) (ClovenKanComplex X) where
  toFun := freeKanAlgToKan
  invFun := kanToFreeKanAlg
  left_inv A := by
    cases A with
    | mk act ul al =>
      have hact : freeKanExtend (freeKanAlgToKan ⟨act, ul, al⟩) (SSetHom.id X) = act := by
        symm
        apply freeKanExtend_uniq (freeKanAlgToKan ⟨act, ul, al⟩) (SSetHom.id X) act ul
        intro n k u
        dsimp only [freeKanAlgToKan]
        have h1 : SSetHom.comp (freeKanMonad.map act) ((freeKanComplex (freeKan X)).fill (SSetHom.comp (freeKanUnit (freeKan X)) u)).1 =
            ((freeKanComplex X).fill (SSetHom.comp (freeKanUnit X) (SSetHom.comp act u))).1 := by
          rw [freeKanExtend_fill, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_comp_assoc]
        have h2 : SSetHom.comp (freeKanMonad.mult X) ((freeKanComplex (freeKan X)).fill (SSetHom.comp (freeKanUnit (freeKan X)) u)).1 =
            ((freeKanComplex X).fill u).1 := by
          rw [freeKanExtend_fill, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_id_comp]
        have h3 : SSetHom.comp act (SSetHom.comp (freeKanMonad.mult X) ((freeKanComplex (freeKan X)).fill (SSetHom.comp (freeKanUnit (freeKan X)) u)).1) =
            SSetHom.comp act (SSetHom.comp (freeKanMonad.map act) ((freeKanComplex (freeKan X)).fill (SSetHom.comp (freeKanUnit (freeKan X)) u)).1) := by
          rw [← ssetHom_comp_assoc, ← ssetHom_comp_assoc, al]
        rw [h2, h1] at h3
        exact h3
      have hmk : ∀ (A₁ A₂ : SSetMonadAlg freeKanMonad X), A₁.act = A₂.act → A₁ = A₂ := by
        intro A₁ A₂ h; cases A₁; cases A₂; dsimp only at h; subst h; rfl
      exact hmk _ _ hact
  right_inv K := by
    cases K with
    | mk fill =>
      have hfill : @ClovenKanComplex.fill X (freeKanAlgToKan (kanToFreeKanAlg ⟨fill⟩)) = @fill := by
        funext n k u
        apply Subtype.ext
        dsimp only [freeKanAlgToKan, kanToFreeKanAlg]
        rw [freeKanExtend_fill, ← ssetHom_comp_assoc, freeKanExtend_unit, ssetHom_id_comp]
      have hmk : ∀ (K₁ K₂ : ClovenKanComplex X), @ClovenKanComplex.fill X K₁ = @ClovenKanComplex.fill X K₂ → K₁ = K₂ := by
        intro K₁ K₂ h; cases K₁; cases K₂; dsimp only at h; subst h; rfl
      exact hmk _ _ hfill

private theorem garner_stageFill_eq (X : SSet) (r : Nat) (P : PrevData (stage X r))
    (hP : (garnerTower X r).2 = some P) {n : Nat} {k : Fin (n + 2)}
    (w₀ : SSetHom (horn (n + 1) k) P.A₀) :
    SSetHom.comp (stageIncl X (r + 1)) (stageFill X r (SSetHom.comp P.inc₀ w₀)) =
    SSetHom.comp (stageIncl X r) (P.fill₀ w₀) := by
  cases r with
  | zero => cases hP
  | succ r' =>
    dsimp only [garnerTower] at hP
    cases hP
    rw [stageFill_garner, ← ssetHom_comp_assoc, stageIncl_step]; rfl

/-- The monad unit `X → freeKan X` has the left lifting property against every cloven Kan fibration. -/
private def freeKanLiftStageAux {X E B : SSet} {p : SSetHom E B} (K : ClovenKanFib p)
    (u : SSetHom X E) (v : SSetHom (freeKan X) B)
    (hcomm : SSetHom.comp p u = SSetHom.comp v (freeKanUnit X)) :
    (r : Nat) → { l : SSetHom (stage X r) E //
      SSetHom.comp p l = SSetHom.comp v (stageIncl X r) ∧
      ∀ (P : PrevData (stage X r)), (garnerTower X r).2 = some P →
        ∀ {n : Nat} {k : Fin (n + 2)} (w₀ : SSetHom (horn (n + 1) k) P.A₀)
          (sq : HornSquare p n k),
          sq.top = SSetHom.comp l (SSetHom.comp P.inc₀ w₀) →
          sq.bot = SSetHom.comp v (SSetHom.comp (stageIncl X r) (P.fill₀ w₀)) →
          SSetHom.comp l (P.fill₀ w₀) = (K.fill sq).diag }
  | 0 => ⟨u, hcomm, fun _ hP => nomatch hP⟩
  | r + 1 =>
      let prev := freeKanLiftStageAux K u v hcomm r
      let sqOf : ∀ {n : Nat} {k : Fin (n + 2)} (w : SSetHom (horn (n + 1) k) (stage X r)),
          HornSquare p n k := fun {n k} w =>
        { top := SSetHom.comp prev.1 w
          bot := SSetHom.comp v (SSetHom.comp (stageIncl X (r + 1)) (stageFill X r w))
          comm := by
            rw [← ssetHom_comp_assoc, prev.2.1,
                ssetHom_comp_assoc v _ (hornIncl (n + 1) k),
                ssetHom_comp_assoc (stageIncl X (r + 1)) (stageFill X r w) (hornIncl (n + 1) k),
                stageFill_boundary,
                ← ssetHom_comp_assoc (stageIncl X (r + 1)) (stageStep X r) w,
                stageIncl_step, ssetHom_comp_assoc] }
      ⟨{ app := fun m => Quot.lift
          (fun t => match t with
            | StepRaw.inc x => prev.1.app m x
            | StepRaw.fill _ _ w φ => (K.fill (sqOf w)).diag.app m φ)
          (by
            intro a b hrel
            cases hrel with
            | boundary w h =>
              exact congrArg (fun g => g.app m h) (K.fill (sqOf w)).top_comm
            | garner hP w₀ φ =>
              rename_i P _ _
              have hbot : (sqOf (SSetHom.comp P.inc₀ w₀)).bot =
                  SSetHom.comp v (SSetHom.comp (stageIncl X r) (P.fill₀ w₀)) :=
                congrArg (SSetHom.comp v) (garner_stageFill_eq X r P hP w₀)
              exact (congrArg (fun g => g.app m φ) (prev.2.2 P hP w₀ (sqOf _) rfl hbot)).symm)
         naturality := fun g x => by
          induction x using Quot.ind with
          | _ t =>
            cases t with
            | inc a => exact prev.1.naturality g a
            | fill _ _ w φ => exact (K.fill (sqOf w)).diag.naturality g φ },
       by
        refine ⟨?_, ?_⟩
        · apply ssetHom_ext; intro m x
          induction x using Quot.ind with
          | _ t =>
            cases t with
            | inc a =>
              have h1 := congrArg (fun f => f.app m a) prev.2.1
              have h2 := congrArg (fun f => f.app m a) (stageIncl_step X r)
              dsimp only [SSetHom.comp] at h1 h2 ⊢
              change p.app m (prev.1.app m a) = v.app m ((stageIncl X (r + 1)).app m ((stageStep X r).app m a))
              rw [h1, h2]
            | fill _ _ w φ =>
              exact congrArg (fun f => f.app m φ) (K.fill (sqOf w)).bot_comm
        · intro P hP n k w₀ sq htop hbot
          dsimp only [garnerTower] at hP
          cases hP
          have hsq : sq = sqOf w₀ := by
            cases sq
            dsimp only at htop hbot
            subst htop; subst hbot; rfl
          subst hsq
          apply ssetHom_ext; intro _ _; rfl⟩

private theorem freeKanUnit_llp (X E B : SSet) (p : SSetHom E B) (hK : Nonempty (ClovenKanFib p)) :
    HasLLP (freeKanMonad.unit X) p := by
  rcases hK with ⟨K⟩
  intro u v hcomm
  refine ⟨{
    app := fun m => Quot.lift (fun q => (freeKanLiftStageAux K u v hcomm q.1).1.app m q.2) (by
      intro a b hrel
      cases hrel with
      | step r x => rfl)
    naturality := fun g x => by
      induction x using Quot.ind with
      | _ q => exact (freeKanLiftStageAux K u v hcomm q.1).1.naturality g q.2
  }, ?_, ?_⟩
  · apply ssetHom_ext; intro _ _; rfl
  · apply ssetHom_ext; intro m x
    induction x using Quot.ind with
    | _ q => exact congrArg (fun f => f.app m q.2) (freeKanLiftStageAux K u v hcomm q.1).2.1

/-! ### Part 4: Non-Degenerate Concrete Separation Benchmark -/

private theorem horn21_not_kan : ¬ Nonempty (ClovenKanComplex (horn 2 ⟨1, by omega⟩)) := by
  rintro ⟨K⟩
  let u : SSetHom (horn 2 ⟨1, by omega⟩) (horn 2 ⟨1, by omega⟩) := SSetHom.id _
  let l := (K.fill u).1
  have hcomp := (K.fill u).2
  -- Image of the top 2-simplex `id : [2] → [2]` in `horn 2 1` must miss some `j ≠ 1`
  let top : (horn 2 ⟨1, by omega⟩).obj 2 := l.app 2 (SimpHom.id 2)
  rcases top.2 with ⟨j, hj, hmiss⟩
  -- For any vertex `a : Fin 3`, `top.1.toFun a = a` because `a` lies in some face `≠ 1`!
  have hface0 : l.app 1 (coface 1 ⟨0, by omega⟩) = faceInHorn 1 ⟨1, by omega⟩ ⟨0, by omega⟩ (by decide) :=
    congrArg (fun f => f.app 1 (faceInHorn 1 ⟨1, by omega⟩ ⟨0, by omega⟩ (by decide))) hcomp
  have hface2 : l.app 1 (coface 1 ⟨2, by omega⟩) = faceInHorn 1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) :=
    congrArg (fun f => f.app 1 (faceInHorn 1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))) hcomp
  have hj_cases : j.val = 0 ∨ j.val = 2 := by
    have hne : j.val ≠ 1 := fun h => hj (Fin.ext h)
    omega
  rcases hj_cases with hj0 | hj2
  · -- Vertex 0 is in face 2: (coface 1 2) 0 = 0
    have hnat := l.naturality (coface 1 ⟨2, by omega⟩) (SimpHom.id 2)
    have hcid : (stdSimplex 2).map (coface 1 ⟨2, by omega⟩) (SimpHom.id 2) = coface 1 ⟨2, by omega⟩ := by
      apply simpHom_ext; intro _; rfl
    rw [hcid, hface2] at hnat
    have hv := congrArg (fun (x : (horn 2 ⟨1, by omega⟩).obj 1) => x.1.toFun ⟨0, by omega⟩) hnat
    dsimp only [horn, faceInHorn, SimpHom.comp, coface] at hv
    have h0 : top.1.toFun ⟨0, by omega⟩ = j := by
      apply Fin.ext; rw [hj0]; exact congrArg Fin.val hv.symm
    exact hmiss ⟨0, by omega⟩ h0
  · -- Vertex 2 is in face 0: (coface 1 0) 1 = 2
    have hnat := l.naturality (coface 1 ⟨0, by omega⟩) (SimpHom.id 2)
    have hcid : (stdSimplex 2).map (coface 1 ⟨0, by omega⟩) (SimpHom.id 2) = coface 1 ⟨0, by omega⟩ := by
      apply simpHom_ext; intro _; rfl
    rw [hcid, hface0] at hnat
    have hv := congrArg (fun (x : (horn 2 ⟨1, by omega⟩).obj 1) => x.1.toFun ⟨1, by omega⟩) hnat
    dsimp only [horn, faceInHorn, SimpHom.comp, coface] at hv
    have h2 : top.1.toFun ⟨2, by omega⟩ = j := by
      apply Fin.ext; rw [hj2]; exact congrArg Fin.val hv.symm
    exact hmiss ⟨2, by omega⟩ h2

private def terminalSSet_kan : ClovenKanComplex terminalSSet where
  fill _ :=
    ⟨{ app := fun _ _ => (), naturality := fun _ _ => rfl },
     by apply ssetHom_ext; intro _ _; rfl⟩

end OMA.P_mo_156796

theorem OMA.solution : type_of% @OMA.S_mo_156796.main := by
  exact ⟨fun G => ⟨OMA.P_mo_156796.cleavageMonad G, fun E => ⟨OMA.P_mo_156796.sliceAlgEquivFib G E⟩⟩,
         OMA.P_mo_156796.ex_no_monad,
         ⟨OMA.P_mo_156796.freeKanMonad,
          fun X => ⟨OMA.P_mo_156796.freeKanAlgEquiv X⟩,
          OMA.P_mo_156796.freeKanUnit_llp⟩,
         ⟨OMA.P_mo_156796.horn21_not_kan, ⟨OMA.P_mo_156796.terminalSSet_kan⟩⟩⟩
