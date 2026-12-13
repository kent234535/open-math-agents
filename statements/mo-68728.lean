import Mathlib.Logic.Basic

/-!
# Lax Slice 2-Category (`mo-68728`)

Given a strict 2-category `C` and an object `c : C.Obj`, the category whose
objects are pairs `(d, f)` with `f : d → c` and whose morphisms `(h, α) : (d, f) → (e, g)`
consist of a 1-cell `h : d → e` and a 2-cell `α : f ⇒ g ∘ h` is the
**lax slice 2-category** `C // c` (equivalently, the lax comma 2-category `Id_C ⇓ Δ_c`).

This statement formalizes from first principles (using only the minimal leaf `Mathlib.Logic.Basic`):
1. Strict 2-categories (`Strict2CatStruct` / `Strict2Cat`), strict 2-functors
   (`Strict2Functor`), and strict 2-isomorphisms (`Strict2Iso`).
2. The lax slice 2-category structure on `(LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c)`
   extending the exact 1-morphisms `(h, α)` with identity `laxSliceId1` and composition
   `laxSliceComp1`.
3. The lax comma 2-category `(Id_C ⇓ Δ_c)` on `(LaxCommaObj, LaxCommaHom, LaxCommaTwoCell)`
   and a strict 2-isomorphism between `C // c` and `Id_C ⇓ Δ_c`.
4. The 2-categorical universal property of `C // c`: for any strict 2-category `X`,
   strict 2-functors `X → C // c` are in explicit bijection with pairs
   `(F : Strict2Functor X C, λ : LaxCone X C c F)`.
5. Collapse to the classical strict slice category `StrictSliceHom C c` when `C` is
   locally discrete, together with non-vacuous strict/lax/oplax separation on a
   concrete non-discrete strict 2-category.
-/

namespace OMA.S_mo_68728

universe u

/-- Transport a family indexed by two endpoints along equalities of both endpoints. -/
def castEq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (val : P x y) : P x' y' :=
  hx ▸ hy ▸ val

/-- A strict 2-category structure on given 0-cells `Obj`, 1-cells `Hom`, and 2-cells `TwoCell`. -/
structure Strict2CatStruct (Obj : Type u) (Hom : Obj → Obj → Type u)
    (TwoCell : {a b : Obj} → Hom a b → Hom a b → Type u) where
  id1 : (a : Obj) → Hom a a
  comp1 : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id1_comp1 : ∀ {a b : Obj} (f : Hom a b), comp1 (id1 b) f = f
  comp1_id1 : ∀ {a b : Obj} (f : Hom a b), comp1 f (id1 a) = f
  comp1_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : {a b : Obj} → (f : Hom a b) → TwoCell f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → TwoCell g h → TwoCell f g → TwoCell f h
  id2_vcomp : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : {a b c : Obj} → {g g' : Hom b c} → {f f' : Hom a b} →
    TwoCell g g' → TwoCell f f' → TwoCell (comp1 g f) (comp1 g' f')
  hcomp_id2 : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {a b c : Obj} {g₀ g₁ g₂ : Hom b c} {f₀ f₁ f₂ : Hom a b}
    (β₂ : TwoCell g₁ g₂) (β₁ : TwoCell g₀ g₁) (α₂ : TwoCell f₁ f₂) (α₁ : TwoCell f₀ f₁),
    hcomp (vcomp β₂ β₁) (vcomp α₂ α₁) = vcomp (hcomp β₂ α₂) (hcomp β₁ α₁)
  hcomp_id1_left : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g),
    castEq (id1_comp1 f) (id1_comp1 g) (hcomp (id2 (id1 b)) α) = α
  hcomp_id1_right : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g),
    castEq (comp1_id1 f) (comp1_id1 g) (hcomp α (id2 (id1 a))) = α
  hcomp_assoc : ∀ {a b c d : Obj} {h h' : Hom c d} {g g' : Hom b c} {f f' : Hom a b}
    (γ : TwoCell h h') (β : TwoCell g g') (α : TwoCell f f'),
    castEq (comp1_assoc h g f) (comp1_assoc h' g' f') (hcomp (hcomp γ β) α) =
      hcomp γ (hcomp β α)

/-- A bundled strict 2-category in universe `u`. -/
structure Strict2Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  TwoCell : {a b : Obj} → Hom a b → Hom a b → Type u
  str : Strict2CatStruct Obj Hom TwoCell

/-- A strict 2-functor between strict 2-categories. -/
structure Strict2Functor (A B : Strict2Cat.{u}) where
  mapObj : A.Obj → B.Obj
  mapHom : {a b : A.Obj} → A.Hom a b → B.Hom (mapObj a) (mapObj b)
  map_id1 : ∀ (a : A.Obj), mapHom (A.str.id1 a) = B.str.id1 (mapObj a)
  map_comp1 : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b),
    mapHom (A.str.comp1 g f) = B.str.comp1 (mapHom g) (mapHom f)
  mapTwo : {a b : A.Obj} → {f g : A.Hom a b} →
    A.TwoCell f g → B.TwoCell (mapHom f) (mapHom g)
  map_id2 : ∀ {a b : A.Obj} (f : A.Hom a b), mapTwo (A.str.id2 f) = B.str.id2 (mapHom f)
  map_vcomp : ∀ {a b : A.Obj} {f g h : A.Hom a b}
    (β : A.TwoCell g h) (α : A.TwoCell f g),
    mapTwo (A.str.vcomp β α) = B.str.vcomp (mapTwo β) (mapTwo α)
  map_hcomp : ∀ {a b c : A.Obj} {g g' : A.Hom b c} {f f' : A.Hom a b}
    (β : A.TwoCell g g') (α : A.TwoCell f f'),
    castEq (map_comp1 g f) (map_comp1 g' f') (mapTwo (A.str.hcomp β α)) =
      B.str.hcomp (mapTwo β) (mapTwo α)

/-- Identity strict 2-functor. -/
def id2Functor (C : Strict2Cat.{u}) : Strict2Functor C C where
  mapObj x := x
  mapHom f := f
  map_id1 _ := rfl
  map_comp1 _ _ := rfl
  mapTwo α := α
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := rfl

/-- Composition of strict 2-functors. -/
def comp2Functor {A B C : Strict2Cat.{u}}
    (G : Strict2Functor B C) (F : Strict2Functor A B) : Strict2Functor A C where
  mapObj x := G.mapObj (F.mapObj x)
  mapHom f := G.mapHom (F.mapHom f)
  map_id1 a := Eq.trans (congrArg G.mapHom (F.map_id1 a)) (G.map_id1 (F.mapObj a))
  map_comp1 g f :=
    Eq.trans (congrArg G.mapHom (F.map_comp1 g f)) (G.map_comp1 (F.mapHom g) (F.mapHom f))
  mapTwo α := G.mapTwo (F.mapTwo α)
  map_id2 f := Eq.trans (congrArg G.mapTwo (F.map_id2 f)) (G.map_id2 (F.mapHom f))
  map_vcomp β α :=
    Eq.trans (congrArg G.mapTwo (F.map_vcomp β α)) (G.map_vcomp (F.mapTwo β) (F.mapTwo α))
  map_hcomp {a b c g g' f f'} β α := by
    have hstep : ∀ {u1 v1 u2 v2 : B.Hom (F.mapObj a) (F.mapObj c)}
        (e1 : u1 = v1) (e2 : u2 = v2) (γ : B.TwoCell u1 u2) (δ : B.TwoCell v1 v2),
        castEq e1 e2 γ = δ →
        ∀ (k1 : G.mapHom v1 = C.str.comp1 (G.mapHom (F.mapHom g)) (G.mapHom (F.mapHom f)))
          (k2 : G.mapHom v2 = C.str.comp1 (G.mapHom (F.mapHom g')) (G.mapHom (F.mapHom f'))),
        castEq (Eq.trans (congrArg G.mapHom e1) k1) (Eq.trans (congrArg G.mapHom e2) k2) (G.mapTwo γ) =
          castEq k1 k2 (G.mapTwo δ) := by
      intro u1 v1 u2 v2 e1 e2 γ δ hγ k1 k2
      cases e1; cases e2; cases hγ; rfl
    exact Eq.trans
      (hstep (F.map_comp1 g f) (F.map_comp1 g' f')
        (F.mapTwo (A.str.hcomp β α)) (B.str.hcomp (F.mapTwo β) (F.mapTwo α))
        (F.map_hcomp β α)
        (G.map_comp1 (F.mapHom g) (F.mapHom f)) (G.map_comp1 (F.mapHom g') (F.mapHom f')))
      (G.map_hcomp (F.mapTwo β) (F.mapTwo α))

/-- A strict 2-isomorphism between strict 2-categories. -/
structure Strict2Iso (A B : Strict2Cat.{u}) where
  toFun : Strict2Functor A B
  invFun : Strict2Functor B A
  left_inv : comp2Functor invFun toFun = id2Functor A
  right_inv : comp2Functor toFun invFun = id2Functor B

/-- Terminal strict 2-category `1` in universe `u`. -/
def unit2Cat : Strict2Cat.{u} where
  Obj := PUnit
  Hom _ _ := PUnit
  TwoCell _ _ := PUnit
  str :=
    { id1 := fun _ => PUnit.unit
      comp1 := fun _ _ => PUnit.unit
      id1_comp1 := fun _ => rfl
      comp1_id1 := fun _ => rfl
      comp1_assoc := fun _ _ _ => rfl
      id2 := fun _ => PUnit.unit
      vcomp := fun _ _ => PUnit.unit
      id2_vcomp := fun _ => rfl
      vcomp_id2 := fun _ => rfl
      vcomp_assoc := fun _ _ _ => rfl
      hcomp := fun _ _ => PUnit.unit
      hcomp_id2 := fun _ _ => rfl
      interchange := fun _ _ _ _ => rfl
      hcomp_id1_left := fun _ => rfl
      hcomp_id1_right := fun _ => rfl
      hcomp_assoc := fun _ _ _ => rfl }

/-- Constant strict 2-functor `Δ_c : A → C` picking out an object `c : C.Obj`. -/
def const2Functor (A C : Strict2Cat.{u}) (c : C.Obj) : Strict2Functor A C where
  mapObj _ := c
  mapHom _ := C.str.id1 c
  map_id1 _ := rfl
  map_comp1 _ _ := (C.str.id1_comp1 (C.str.id1 c)).symm
  mapTwo _ := C.str.id2 (C.str.id1 c)
  map_id2 _ := rfl
  map_vcomp _ _ := (C.str.id2_vcomp (C.str.id2 (C.str.id1 c))).symm
  map_hcomp _ _ := by
    have hcast : ∀ {f g : C.Hom c c} (e : f = g),
        castEq e e (C.str.id2 f) = C.str.id2 g := by
      intro f g e; cases e; rfl
    exact Eq.trans
      (hcast (C.str.id1_comp1 (C.str.id1 c)).symm)
      (C.str.hcomp_id2 (C.str.id1 c) (C.str.id1 c)).symm

/-! ## Lax Slice 2-Category `C // c` (Exact Construction from `mo-68728`) -/

/-- An object `(d, f)` of the lax slice 2-category `C // c`. -/
structure LaxSliceObj (C : Strict2Cat.{u}) (c : C.Obj) where
  dom : C.Obj
  arrow : C.Hom dom c

/-- A 1-morphism `(h, α) : (d, f) → (e, g)` in `C // c`:
    a 1-cell `h : d → e` and a 2-cell `α : f ⇒ g ∘ h`. -/
structure LaxSliceHom (C : Strict2Cat.{u}) (c : C.Obj)
    (X Y : LaxSliceObj C c) where
  map : C.Hom X.dom Y.dom
  cell : C.TwoCell X.arrow (C.str.comp1 Y.arrow map)

/-- A 2-cell `θ : (h, α) ⇒ (h', α')` in `C // c`:
    a 2-cell `θ : h ⇒ h'` satisfying `(id_g ⋆ θ) • α = α'`. -/
structure LaxSliceTwoCell (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y : LaxSliceObj C c} (u v : LaxSliceHom C c X Y) where
  two : C.TwoCell u.map v.map
  coh : C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) two) u.cell = v.cell

/-- Identity 1-morphism on `(d, f)` in `C // c`. -/
def laxSliceId1 (C : Strict2Cat.{u}) (c : C.Obj) (X : LaxSliceObj C c) :
    LaxSliceHom C c X X where
  map := C.str.id1 X.dom
  cell := castEq rfl (C.str.comp1_id1 X.arrow).symm (C.str.id2 X.arrow)

/-- Composition of 1-morphisms in `C // c`. -/
def laxSliceComp1 (C : Strict2Cat.{u}) (c : C.Obj)
    {X Y Z : LaxSliceObj C c}
    (v : LaxSliceHom C c Y Z) (u : LaxSliceHom C c X Y) :
    LaxSliceHom C c X Z where
  map := C.str.comp1 v.map u.map
  cell := C.str.vcomp
    (castEq rfl (C.str.comp1_assoc Z.arrow v.map u.map) (C.str.hcomp v.cell (C.str.id2 u.map)))
    u.cell

/-! ## General Lax Comma 2-Category `(F ⇓ G)` -/

/-- An object `(a, b, f : F a → G b)` of the lax comma 2-category `F ⇓ G`. -/
structure LaxCommaObj {A B C : Strict2Cat.{u}}
    (F : Strict2Functor A C) (G : Strict2Functor B C) where
  left : A.Obj
  right : B.Obj
  hom : C.Hom (F.mapObj left) (G.mapObj right)

/-- A 1-morphism `(h_a, h_b, α)` in `F ⇓ G`, with `α : G h_b ∘ f ⇒ f' ∘ F h_a`. -/
structure LaxCommaHom {A B C : Strict2Cat.{u}}
    (F : Strict2Functor A C) (G : Strict2Functor B C)
    (X Y : LaxCommaObj F G) where
  mapLeft : A.Hom X.left Y.left
  mapRight : B.Hom X.right Y.right
  cell : C.TwoCell (C.str.comp1 (G.mapHom mapRight) X.hom)
    (C.str.comp1 Y.hom (F.mapHom mapLeft))

/-- A 2-cell `(θ_a, θ_b)` in `F ⇓ G` satisfying the lax comma coherence equation. -/
structure LaxCommaTwoCell {A B C : Strict2Cat.{u}}
    (F : Strict2Functor A C) (G : Strict2Functor B C)
    {X Y : LaxCommaObj F G} (u v : LaxCommaHom F G X Y) where
  twoLeft : A.TwoCell u.mapLeft v.mapLeft
  twoRight : B.TwoCell u.mapRight v.mapRight
  coh : C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) (F.mapTwo twoLeft)) u.cell =
    C.str.vcomp v.cell (C.str.hcomp (G.mapTwo twoRight) (C.str.id2 X.hom))

/-! ## Lax Cones (Universal Property), Strict Slice Collapse & Oplax Separation -/

/-- A lax cone `F ⇒_lax Δ_c` from a strict 2-functor `F : X → C` to `c : C.Obj`. -/
structure LaxCone (X C : Strict2Cat.{u}) (c : C.Obj)
    (F : Strict2Functor X C) where
  leg : (x : X.Obj) → C.Hom (F.mapObj x) c
  cell : {x y : X.Obj} → (h : X.Hom x y) →
    C.TwoCell (leg x) (C.str.comp1 (leg y) (F.mapHom h))
  cell_id1 : ∀ (x : X.Obj),
    castEq rfl (Eq.trans (congrArg (C.str.comp1 (leg x)) (F.map_id1 x)) (C.str.comp1_id1 (leg x)))
      (cell (X.str.id1 x)) = C.str.id2 (leg x)
  cell_comp1 : ∀ {x y z : X.Obj} (k : X.Hom y z) (h : X.Hom x y),
    castEq rfl (congrArg (C.str.comp1 (leg z)) (F.map_comp1 k h)) (cell (X.str.comp1 k h)) =
      C.str.vcomp
        (castEq rfl (C.str.comp1_assoc (leg z) (F.mapHom k) (F.mapHom h))
          (C.str.hcomp (cell k) (C.str.id2 (F.mapHom h))))
        (cell h)
  cell_two : ∀ {x y : X.Obj} {h h' : X.Hom x y} (θ : X.TwoCell h h'),
    C.str.vcomp (C.str.hcomp (C.str.id2 (leg y)) (F.mapTwo θ)) (cell h) = cell h'

/-- Locally discrete strict 2-category (every 2-cell forces equality of parallel 1-cells
    and is unique between parallel 1-cells). -/
def IsLocallyDiscrete (C : Strict2Cat.{u}) : Prop :=
  (∀ {a b : C.Obj} {f g : C.Hom a b}, C.TwoCell f g → f = g) ∧
  (∀ {a b : C.Obj} {f g : C.Hom a b} (α β : C.TwoCell f g), α = β)

/-- A 1-morphism in the classical strict slice category `C / c`:
    a 1-cell `h : d → e` with strictly commuting triangle `g ∘ h = f`. -/
structure StrictSliceHom (C : Strict2Cat.{u}) (c : C.Obj)
    (X Y : LaxSliceObj C c) where
  map : C.Hom X.dom Y.dom
  comm : C.str.comp1 Y.arrow map = X.arrow

/-- A 1-morphism in the oplax slice 2-category `C //_oplax c`:
    a 1-cell `h : d → e` with reversed 2-cell `α : g ∘ h ⇒ f`. -/
structure OplaxSliceHom (C : Strict2Cat.{u}) (c : C.Obj)
    (X Y : LaxSliceObj C c) where
  map : C.Hom X.dom Y.dom
  cell : C.TwoCell (C.str.comp1 Y.arrow map) X.arrow

/-- Main theorem characterizing the lax slice 2-category `C // c` from `mo-68728`:
1. **Strict 2-category & lax comma identification**: For every strict 2-category `C`
   and object `c`, the lax slice data `(LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c)`
   admits a strict 2-category structure `S` with `S.id1 = laxSliceId1 C c`,
   `S.comp1 = laxSliceComp1 C c`, and underlying 2-cell operations matching `C`;
   moreover, `S` is strictly 2-isomorphic to a strict 2-category structure `K` on the
   lax comma 2-category `(Id_C ⇓ Δ_c)`.
2. **2-categorical universal property**: For every strict 2-category `X`, strict
   2-functors `X → C // c` are in explicit bijection with pairs
   `(F : Strict2Functor X C, λ : LaxCone X C c F)`.
3. **Locally discrete collapse**: When `C` is locally discrete, `C // c` is locally
   discrete and for all `X, Y`, `LaxSliceHom C c X Y` is in explicit bijection with
   `StrictSliceHom C c X Y` preserving the underlying 1-cell.
4. **Non-vacuous strict/lax/oplax separation**: There exists a concrete strict 2-category
   `C : Strict2Cat.{0}`, an object `c : C.Obj`, and objects `X, Y : LaxSliceObj C c`
   such that `LaxSliceHom C c X Y` is inhabited, `StrictSliceHom C c X Y` and
   `OplaxSliceHom C c X Y` are empty, and dually `OplaxSliceHom C c Y X` is inhabited
   while `LaxSliceHom C c Y X` is empty. -/
theorem main :
    (∀ (C : Strict2Cat.{u}) (c : C.Obj),
      ∃ (S : Strict2CatStruct (LaxSliceObj C c) (LaxSliceHom C c) (LaxSliceTwoCell C c)),
        let S2 : Strict2Cat.{u} := ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, S⟩
        S.id1 = laxSliceId1 C c ∧
        (∀ {X Y Z : LaxSliceObj C c} (v : LaxSliceHom C c Y Z) (u : LaxSliceHom C c X Y),
          S.comp1 v u = laxSliceComp1 C c v u) ∧
        (∀ {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y),
          (S.id2 u).two = C.str.id2 u.map) ∧
        (∀ {X Y : LaxSliceObj C c} {u v w : LaxSliceHom C c X Y}
          (β : LaxSliceTwoCell C c v w) (α : LaxSliceTwoCell C c u v),
          (S.vcomp β α).two = C.str.vcomp β.two α.two) ∧
        (∀ {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z} {u u' : LaxSliceHom C c X Y}
          (β : LaxSliceTwoCell C c v v') (α : LaxSliceTwoCell C c u u'),
          HEq (S.hcomp β α).two (C.str.hcomp β.two α.two)) ∧
        (∃ (K : Strict2CatStruct
              (LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c))
              (LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c))
              (LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c))),
          Nonempty (Strict2Iso S2
            ⟨LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c),
             LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c),
             LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c),
             K⟩)) ∧
        (∀ (X : Strict2Cat.{u}),
          ∃ (toCone : Strict2Functor X S2 → (F : Strict2Functor X C) × LaxCone X C c F)
            (ofCone : ((F : Strict2Functor X C) × LaxCone X C c F) → Strict2Functor X S2),
            (∀ K : Strict2Functor X S2, ofCone (toCone K) = K) ∧
            (∀ P : (F : Strict2Functor X C) × LaxCone X C c F, toCone (ofCone P) = P)) ∧
        (IsLocallyDiscrete C →
          IsLocallyDiscrete S2 ∧
          ∀ (X Y : LaxSliceObj C c),
            ∃ (toStrict : LaxSliceHom C c X Y → StrictSliceHom C c X Y)
              (ofStrict : StrictSliceHom C c X Y → LaxSliceHom C c X Y),
              (∀ u, ofStrict (toStrict u) = u) ∧
              (∀ s, toStrict (ofStrict s) = s) ∧
              (∀ u, (toStrict u).map = u.map))) ∧
    (∃ (C : Strict2Cat.{0}) (c : C.Obj) (X Y : LaxSliceObj C c),
      Nonempty (LaxSliceHom C c X Y) ∧
      (StrictSliceHom C c X Y → False) ∧
      (OplaxSliceHom C c X Y → False) ∧
      Nonempty (OplaxSliceHom C c Y X) ∧
      (LaxSliceHom C c Y X → False)) := by
  sorry

end OMA.S_mo_68728
