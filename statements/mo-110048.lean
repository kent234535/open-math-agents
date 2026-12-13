import Mathlib.Logic.Basic

/-!
# Higher-Categorical Analogue of Concreteness (`mo-110048`)

A locally small category `C` is *concrete* if it admits a faithful functor `C → Set`.
Classic non-concrete locally small categories (such as the homotopy category of spaces
or categories up to natural isomorphism) arise as homotopy categories of higher categories.
This formalization answers `mo-110048` from first principles (using only the minimal leaf
`Mathlib.Logic.Basic`) across five tightly coupled structural results:

1. **Concreteness of Small & Separable Categories**: every locally `u`-small category
   whose object class is essentially `u`-small is `u`-concrete, and more generally every
   locally `u`-small category with a `u`-small separating family is `u`-concrete.
2. **Freyd–Isbell Non-Concreteness Obstruction**: for every universe `u`, there exists a
   locally `u`-small category `C : LocallySmallCat.{u}` admitting no faithful functor to `Set_u`.
3. **Discrete `(2,1)`-Embedding**: every locally `u`-small category `C` is isomorphic to the
   homotopy category `Ho(Disc(C))` of its discrete strict `(2,1)`-category `Disc(C)`.
4. **Obstruction to `π₀`-Faithful Concreteness into `Set`**: if a strict `(2,1)`-category `D`
   admits a strict 2-functor `F : D → Disc(Set_u)` whose induced functor on homotopy categories
   `Ho(F) : Ho(D) → Ho(Disc(Set_u))` is faithful, then `Ho(D)` is already `u`-concrete.
5. **Higher-Categorical Concrete Realization of a Non-Concrete Homotopy Category**:
   for every universe `u`, there exists a locally `u`-small strict `(2,1)`-category `D`
   that is simultaneously 1-concrete (`D.base` admits a faithful functor to `Set_u`) and
   2-concrete (admits a strict 2-functor `D → Grpd_u` faithful on both 1- and 2-morphisms),
   yet whose homotopy category `Ho(D)` is NOT `u`-concrete.
-/

namespace OMA.S_mo_110048

universe u

/-- A locally `u`-small category (objects in `Type (u + 1)`, hom-sets in `Type u`). -/
structure LocallySmallCat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between locally `u`-small categories. -/
structure Functor (C D : LocallySmallCat.{u}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Faithfulness of a functor on morphisms. -/
def IsFaithful {C D : LocallySmallCat.{u}} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map f = F.map g → f = g

/-- Bijective-on-objects, fully faithful isomorphism of categories. -/
def CatIso (C D : LocallySmallCat.{u}) : Prop :=
  ∃ F : Functor C D,
    (∀ X Y : C.Obj, F.obj X = F.obj Y → X = Y) ∧
    (∀ Y : D.Obj, ∃ X : C.Obj, F.obj X = Y) ∧
    IsFaithful F ∧
    (∀ (X Y : C.Obj) (g : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = g)

/-- The category `Set_u` of `u`-small types and functions. -/
def SetCat : LocallySmallCat.{u} where
  Obj := Type u
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- A locally `u`-small category is `u`-concrete if it admits a faithful functor to `Set_u`. -/
def IsConcrete (C : LocallySmallCat.{u}) : Prop :=
  ∃ F : Functor C SetCat.{u}, IsFaithful F

/-- A locally `u`-small category is `u`-small if its object class is surjected onto by a `u`-small type. -/
def IsSmallObj (C : LocallySmallCat.{u}) : Prop :=
  ∃ (I : Type u) (e : I → C.Obj), ∀ X : C.Obj, ∃ i : I, e i = X

/-- A locally `u`-small category has a `u`-small separating family if morphisms are
    jointly detected by precomposition from a `u`-small family of objects. -/
def HasSeparatingFamily (C : LocallySmallCat.{u}) : Prop :=
  ∃ (I : Type u) (G : I → C.Obj),
    ∀ {X Y : C.Obj} (f g : C.Hom X Y),
      (∀ (i : I) (h : C.Hom (G i) X), C.comp f h = C.comp g h) → f = g

/-- A strict locally `u`-small `(2,1)`-category (enriched in `u`-small groupoids). -/
structure TwoOneCat where
  base : LocallySmallCat.{u}
  Hom2 : {X Y : base.Obj} → base.Hom X Y → base.Hom X Y → Type u
  id2 : {X Y : base.Obj} → (f : base.Hom X Y) → Hom2 f f
  vcomp : {X Y : base.Obj} → {f g h : base.Hom X Y} → Hom2 g h → Hom2 f g → Hom2 f h
  inv2 : {X Y : base.Obj} → {f g : base.Hom X Y} → Hom2 f g → Hom2 g f
  id2_vcomp : ∀ {X Y : base.Obj} {f g : base.Hom X Y} (α : Hom2 f g),
    vcomp (id2 g) α = α
  vcomp_id2 : ∀ {X Y : base.Obj} {f g : base.Hom X Y} (α : Hom2 f g),
    vcomp α (id2 f) = α
  vcomp_assoc : ∀ {X Y : base.Obj} {f g h k : base.Hom X Y}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  vcomp_inv2 : ∀ {X Y : base.Obj} {f g : base.Hom X Y} (α : Hom2 f g),
    vcomp α (inv2 α) = id2 g
  inv2_vcomp : ∀ {X Y : base.Obj} {f g : base.Hom X Y} (α : Hom2 f g),
    vcomp (inv2 α) α = id2 f
  whiskerL : {X Y Z : base.Obj} → (g : base.Hom Y Z) → {f₁ f₂ : base.Hom X Y} →
    Hom2 f₁ f₂ → Hom2 (base.comp g f₁) (base.comp g f₂)
  whiskerR : {X Y Z : base.Obj} → {g₁ g₂ : base.Hom Y Z} →
    Hom2 g₁ g₂ → (f : base.Hom X Y) → Hom2 (base.comp g₁ f) (base.comp g₂ f)
  whiskerL_id2 : ∀ {X Y Z : base.Obj} (g : base.Hom Y Z) (f : base.Hom X Y),
    whiskerL g (id2 f) = id2 (base.comp g f)
  whiskerR_id2 : ∀ {X Y Z : base.Obj} (g : base.Hom Y Z) (f : base.Hom X Y),
    whiskerR (id2 g) f = id2 (base.comp g f)
  whiskerL_vcomp : ∀ {X Y Z : base.Obj} (g : base.Hom Y Z) {f₁ f₂ f₃ : base.Hom X Y}
    (β : Hom2 f₂ f₃) (α : Hom2 f₁ f₂),
    whiskerL g (vcomp β α) = vcomp (whiskerL g β) (whiskerL g α)
  whiskerR_vcomp : ∀ {X Y Z : base.Obj} {g₁ g₂ g₃ : base.Hom Y Z}
    (β : Hom2 g₂ g₃) (α : Hom2 g₁ g₂) (f : base.Hom X Y),
    whiskerR (vcomp β α) f = vcomp (whiskerR β f) (whiskerR α f)
  interchange : ∀ {X Y Z : base.Obj} {g₁ g₂ : base.Hom Y Z} {f₁ f₂ : base.Hom X Y}
    (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    vcomp (whiskerR β f₂) (whiskerL g₁ α) = vcomp (whiskerL g₂ α) (whiskerR β f₁)

/-- Existence of a 2-isomorphism between parallel 1-morphisms in a `(2,1)`-category. -/
def HoRel (D : TwoOneCat.{u}) {X Y : D.base.Obj} (f g : D.base.Hom X Y) : Prop :=
  Nonempty (D.Hom2 f g)

/-- The homotopy category `Ho(D)` of a strict `(2,1)`-category `D`, with 1-morphisms
    quotiented by 2-isomorphism (`π₀` on hom-groupoids). -/
def HoCat (D : TwoOneCat.{u}) : LocallySmallCat.{u} where
  Obj := D.base.Obj
  Hom X Y := Quot (HoRel D (X := X) (Y := Y))
  id X := Quot.mk (HoRel D) (D.base.id X)
  comp :=
    Quot.lift
      (fun g =>
        Quot.lift
          (fun f => Quot.mk (HoRel D) (D.base.comp g f))
          (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL g α⟩))
      (fun g₁ g₂ ⟨β⟩ =>
        funext fun qf =>
          @Quot.ind _ (HoRel D)
            (fun q =>
              Quot.lift (fun f => Quot.mk (HoRel D) (D.base.comp g₁ f))
                (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL g₁ α⟩) q =
              Quot.lift (fun f => Quot.mk (HoRel D) (D.base.comp g₂ f))
                (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL g₂ α⟩) q)
            (fun f => Quot.sound ⟨D.whiskerR β f⟩) qf)
  id_comp := fun qf =>
    @Quot.ind _ (HoRel D)
      (fun q =>
        Quot.lift (fun f => Quot.mk (HoRel D) (D.base.comp (D.base.id _) f))
          (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL (D.base.id _) α⟩) q = q)
      (fun f => congrArg (Quot.mk (HoRel D)) (D.base.id_comp f)) qf
  comp_id := fun qf =>
    @Quot.ind _ (HoRel D)
      (fun q =>
        Quot.lift
          (fun g =>
            Quot.lift (fun f => Quot.mk (HoRel D) (D.base.comp g f))
              (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL g α⟩))
          (fun g₁ g₂ ⟨β⟩ =>
            funext fun qx =>
              @Quot.ind _ (HoRel D)
                (fun q =>
                  Quot.lift (fun f => Quot.mk (HoRel D) (D.base.comp g₁ f))
                    (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL g₁ α⟩) q =
                  Quot.lift (fun f => Quot.mk (HoRel D) (D.base.comp g₂ f))
                    (fun _ _ ⟨α⟩ => Quot.sound ⟨D.whiskerL g₂ α⟩) q)
                (fun f => Quot.sound ⟨D.whiskerR β f⟩) qx)
          q (Quot.mk (HoRel D) (D.base.id _)) = q)
      (fun f => congrArg (Quot.mk (HoRel D)) (D.base.comp_id f)) qf
  comp_assoc := fun qh qg qf => by
    induction qh using Quot.ind with | _ h =>
    induction qg using Quot.ind with | _ g =>
    induction qf using Quot.ind with | _ f =>
    exact congrArg (Quot.mk (HoRel D)) (D.base.comp_assoc h g f)

/-- The discrete strict `(2,1)`-category on a 1-category `C` (only identity 2-morphisms). -/
def discTwoOneCat (C : LocallySmallCat.{u}) : TwoOneCat.{u} where
  base := C
  Hom2 f g := ULift.{u} (PLift (f = g))
  id2 _ := ⟨⟨rfl⟩⟩
  vcomp β α := ⟨⟨α.down.down.trans β.down.down⟩⟩
  inv2 α := ⟨⟨α.down.down.symm⟩⟩
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vcomp_assoc _ _ _ := rfl
  vcomp_inv2 _ := rfl
  inv2_vcomp _ := rfl
  whiskerL := fun {_ _ _} g {_ _} α => ⟨⟨congrArg (C.comp g) α.down.down⟩⟩
  whiskerR := fun {_ _ _} {_ _} β f => ⟨⟨congrArg (fun k => C.comp k f) β.down.down⟩⟩
  whiskerL_id2 _ _ := rfl
  whiskerR_id2 _ _ := rfl
  whiskerL_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  whiskerR_vcomp := fun {_ _ _} {_ _ _} _ _ _ => rfl
  interchange := fun {_ _ _} {_ _} {_ _} _ _ => rfl

/-- A `u`-small groupoid. -/
structure SmallGrpd where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  inv : {X Y : Obj} → Hom X Y → Hom Y X
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  comp_inv : ∀ {X Y : Obj} (f : Hom X Y), comp f (inv f) = id Y
  inv_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (inv f) f = id X

/-- A functor between `u`-small groupoids. -/
structure GrpdFunctor (G H : SmallGrpd.{u}) where
  obj : G.Obj → H.Obj
  map : {X Y : G.Obj} → G.Hom X Y → H.Hom (obj X) (obj Y)
  map_id : ∀ X : G.Obj, map (G.id X) = H.id (obj X)
  map_comp : ∀ {X Y Z : G.Obj} (g : G.Hom Y Z) (f : G.Hom X Y),
    map (G.comp g f) = H.comp (map g) (map f)

/-- Natural isomorphism between two functors of `u`-small groupoids. -/
structure GrpdNatIso {G H : SmallGrpd.{u}} (F₁ F₂ : GrpdFunctor G H) where
  app : (X : G.Obj) → H.Hom (F₁.obj X) (F₂.obj X)
  naturality : ∀ {X Y : G.Obj} (f : G.Hom X Y),
    H.comp (app Y) (F₁.map f) = H.comp (F₂.map f) (app X)

/-- The strict `(2,1)`-category `Grpd_u` of `u`-small groupoids, functors, and
    natural isomorphisms (the `(2,1)`-categorical analogue of `Set_u`). -/
def grpdTwoOneCat : TwoOneCat.{u} where
  base :=
    { Obj := SmallGrpd.{u}
      Hom G H := GrpdFunctor G H
      id G :=
        { obj := fun X => X
          map := fun f => f
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      comp F₂ F₁ :=
        { obj := fun X => F₂.obj (F₁.obj X)
          map := fun f => F₂.map (F₁.map f)
          map_id := fun X => by rw [F₁.map_id, F₂.map_id]
          map_comp := fun g f => by rw [F₁.map_comp, F₂.map_comp] }
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      comp_assoc := fun _ _ _ => rfl }
  Hom2 F₁ F₂ := GrpdNatIso F₁ F₂
  id2 := fun {G H} F =>
    { app := fun X => H.id (F.obj X)
      naturality := fun f => by rw [H.id_comp, H.comp_id] }
  vcomp := fun {G H} _ _ _ β α =>
    { app := fun X => H.comp (β.app X) (α.app X)
      naturality := fun f => by
        rw [H.comp_assoc, α.naturality, ← H.comp_assoc, β.naturality, H.comp_assoc] }
  inv2 := fun {G H} _ _ α =>
    { app := fun X => H.inv (α.app X)
      naturality := fun {X Y} f => by
        have h := α.naturality f
        have h1 := congrArg (fun k => H.comp (H.inv (α.app Y)) k) h
        rw [← H.comp_assoc, H.inv_comp, H.id_comp] at h1
        have h2 := congrArg (fun k => H.comp k (H.inv (α.app X))) h1
        rw [H.comp_assoc, H.comp_assoc, H.comp_inv, H.comp_id] at h2
        exact h2.symm }
  id2_vcomp := fun {G H} _ _ α => by
    cases α
    congr
    funext X
    exact H.id_comp _
  vcomp_id2 := fun {G H} _ _ α => by
    cases α
    congr
    funext X
    exact H.comp_id _
  vcomp_assoc := fun {G H} _ _ _ _ γ β α => by
    cases γ; cases β; cases α
    congr
    funext X
    exact H.comp_assoc _ _ _
  vcomp_inv2 := fun {G H} _ _ α => by
    cases α
    congr
    funext X
    exact H.comp_inv _
  inv2_vcomp := fun {G H} _ _ α => by
    cases α
    congr
    funext X
    exact H.inv_comp _
  whiskerL := fun {_ _ _} G _ _ α =>
    { app := fun X => G.map (α.app X)
      naturality := fun f => by rw [← G.map_comp, ← G.map_comp, α.naturality] }
  whiskerR := fun {_ _ _} _ _ β F =>
    { app := fun X => β.app (F.obj X)
      naturality := fun f => β.naturality (F.map f) }
  whiskerL_id2 := fun {_ _ _} G F => by
    congr
    funext X
    exact G.map_id (F.obj X)
  whiskerR_id2 := fun _ _ => rfl
  whiskerL_vcomp := fun {_ _ _} G _ _ _ β α => by
    congr
    funext X
    exact G.map_comp (β.app X) (α.app X)
  whiskerR_vcomp := fun _ _ _ => rfl
  interchange := fun {_ _ _} _ _ _ _ β α => by
    congr
    funext X
    exact β.naturality (α.app X)

/-- A strict 2-functor between strict `(2,1)`-categories. -/
structure TwoOneFunctor (D E : TwoOneCat.{u}) where
  base : Functor D.base E.base
  map2 : {X Y : D.base.Obj} → {f g : D.base.Hom X Y} →
    D.Hom2 f g → E.Hom2 (base.map f) (base.map g)
  map2_id2 : ∀ {X Y : D.base.Obj} (f : D.base.Hom X Y),
    map2 (D.id2 f) = E.id2 (base.map f)
  map2_vcomp : ∀ {X Y : D.base.Obj} {f g h : D.base.Hom X Y}
    (β : D.Hom2 g h) (α : D.Hom2 f g),
    map2 (D.vcomp β α) = E.vcomp (map2 β) (map2 α)

/-- A strict 2-functor is 2-faithful if it is faithful on both 1-morphisms and 2-morphisms. -/
def IsTwoFaithful {D E : TwoOneCat.{u}} (F : TwoOneFunctor D E) : Prop :=
  IsFaithful F.base ∧
  ∀ {X Y : D.base.Obj} {f g : D.base.Hom X Y} (α β : D.Hom2 f g),
    F.map2 α = F.map2 β → α = β

/-- Functor `Ho(F) : Ho(D) → Ho(E)` induced by a strict 2-functor `F : D → E`. -/
def hoFunctor {D E : TwoOneCat.{u}} (F : TwoOneFunctor D E) :
    Functor (HoCat D) (HoCat E) where
  obj := fun X => F.base.obj X
  map := fun {X Y} =>
    Quot.lift (fun f => Quot.mk (HoRel E) (F.base.map f))
      (fun _ _ h => by rcases h with ⟨α⟩; exact Quot.sound ⟨F.map2 α⟩)
  map_id := fun X => congrArg (Quot.mk (HoRel E)) (F.base.map_id X)
  map_comp := fun qg qf => by
    induction qg using Quot.ind with | _ g =>
    induction qf using Quot.ind with | _ f =>
    exact congrArg (Quot.mk (HoRel E)) (F.base.map_comp g f)

/-- Main theorem on the higher-categorical analogue of concreteness (`mo-110048`):
1. Every `u`-small locally `u`-small category is `u`-concrete, and every locally `u`-small
   category with a `u`-small separating family is `u`-concrete.
2. For every universe `u`, there exists a locally `u`-small category that is NOT `u`-concrete.
3. Every locally `u`-small category `C` is isomorphic to `Ho(Disc(C))`.
4. If a strict `(2,1)`-category `D` admits a strict 2-functor `F : D → Disc(Set_u)` such that
   `Ho(F)` is faithful, then `Ho(D)` is already `u`-concrete.
5. For every universe `u`, there exists a locally `u`-small strict `(2,1)`-category `D`
   whose underlying 1-category `D.base` is `u`-concrete and which admits a 2-faithful strict
   2-functor `D → Grpd_u`, yet whose homotopy category `Ho(D)` is NOT `u`-concrete. -/
theorem main :
    ((∀ C : LocallySmallCat.{u}, IsSmallObj C → IsConcrete C) ∧
     (∀ C : LocallySmallCat.{u}, HasSeparatingFamily C → IsConcrete C)) ∧
    (∃ C : LocallySmallCat.{u}, ¬ IsConcrete C) ∧
    (∀ C : LocallySmallCat.{u}, CatIso C (HoCat (discTwoOneCat C))) ∧
    (∀ (D : TwoOneCat.{u}) (F : TwoOneFunctor D (discTwoOneCat SetCat.{u})),
      IsFaithful (hoFunctor F) → IsConcrete (HoCat D)) ∧
    (∃ D : TwoOneCat.{u},
      IsConcrete D.base ∧
      (∃ F : TwoOneFunctor D grpdTwoOneCat.{u}, IsTwoFaithful F) ∧
      ¬ IsConcrete (HoCat D)) := by
  sorry

end OMA.S_mo_110048
