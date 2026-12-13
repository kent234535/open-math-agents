import Mathlib.Logic.Basic

/-!
# MathOverflow 444632: Formal Properties of Limits of Categories (Scholze, Condensed Mathematics Prop. 10.5)

Formalization of the explicit description of the pseudolimit (2-limit) $\varprojlim_{i \in I} \mathcal{C}_i$
of a diagram of categories and the formal construction of the right adjoint
$$R : \varprojlim_{i \in I} \mathcal{C}_i \longrightarrow \mathcal{C}, \qquad (M_i, \varphi_u) \longmapsto \varprojlim_{i \in I} G_i(M_i)$$
to the canonical functor $F : \mathcal{C} \to \varprojlim_{i \in I} \mathcal{C}_i$ induced by
a compatible cone of left adjoints $F_i \dashv G_i$ (as invoked in Proposition 10.5 of
Scholze's Condensed Mathematics lecture notes).

We formalize from first principles:
1. Categories (`Cat`), functors (`Functor`, `idFunctor`, `compFunctor`), natural
   transformations (`NatTrans`), isomorphisms (`Iso`), natural isomorphisms (`NatIso`),
   and adjunctions (`Adjunction`).
2. Pseudofunctors / diagrams of categories (`CatDiagram I`), the explicit pseudolimit
   category `pseudoLimCat D` whose objects are compatible collections `(M_i, φ_u)` satisfying
   cocycle conditions and whose morphisms are compatible families `(f_i : M_i → N_i)`,
   together with its projection functors (`pseudoLimProj`).
3. Compatible cones of functors `ConeFunctor C D` (families `F_i : C → C_i` with coherent
   isomorphisms `θ_u : L_u ∘ F_i ≅ F_j`), inducing the canonical functor
   `inducedFunctor : Functor C (pseudoLimCat D)`.
4. Limits in `C` (`LimitCone`) for diagrams `Functor I C`.

Main theorem (`main`):
1. **Projection Compatibility**: For any `CatDiagram I` and any compatible cone
   `K : ConeFunctor C D`, the induced functor `inducedFunctor K : C → pseudoLimCat D`
   satisfies `compFunctor (inducedFunctor K) (pseudoLimProj D i) = K.F i` for every `i`.
2. **Formal Right Adjoint via Limits (Scholze Prop. 10.5)**:
   Whenever each `K.F i : C → D.obj i` admits a right adjoint `G i` (`adj i : Adjunction (K.F i) (G i)`),
   for every object `M = (M_i, φ_u)` of `pseudoLimCat D`, the mate transition maps
   `t_u : G_i(M_i) → G_j(M_j)` assemble into a genuine functorial diagram `mateDiag M : Functor I C`
   with `(mateDiag M).obj i = (G i).obj (M.obj i)`. Moreover, if every such diagram admits a limit
   `limM M : LimitCone (mateDiag M)` in `C`, then `M ↦ (limM M).pt` extends to a functor
   `R : Functor (pseudoLimCat D) C` that is **right adjoint** to `inducedFunctor K`
   (`Nonempty (Adjunction (inducedFunctor K) R)`).
-/

namespace OMA.S_mo_444632

/-- A category (diagrammatic composition order `comp : Hom X Y → Hom Y Z → Hom X Z`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on `C`. -/
abbrev idFunctor (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors (diagrammatic order: `F` followed by `G`). -/
abbrev compFunctor {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors `F, G : C → D`. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- An isomorphism in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A natural isomorphism between parallel functors `F, G : C → D`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (G.obj X)

/-- An adjunction `F ⊣ G` given by a natural Hom-set bijection. -/
structure Adjunction {C D : Cat} (F : Functor C D) (G : Functor D C) where
  toRight : ∀ {X : C.Obj} {Y : D.Obj}, D.Hom (F.obj X) Y → C.Hom X (G.obj Y)
  toLeft : ∀ {X : C.Obj} {Y : D.Obj}, C.Hom X (G.obj Y) → D.Hom (F.obj X) Y
  left_right : ∀ {X : C.Obj} {Y : D.Obj} (f : D.Hom (F.obj X) Y), toLeft (toRight f) = f
  right_left : ∀ {X : C.Obj} {Y : D.Obj} (g : C.Hom X (G.obj Y)), toRight (toLeft g) = g
  nat_left : ∀ {X' X : C.Obj} {Y : D.Obj} (h : C.Hom X' X) (f : D.Hom (F.obj X) Y),
    toRight (D.comp (F.map h) f) = C.comp h (toRight f)
  nat_right : ∀ {X : C.Obj} {Y Y' : D.Obj} (f : D.Hom (F.obj X) Y) (k : D.Hom Y Y'),
    toRight (D.comp f k) = C.comp (toRight f) (G.map k)

/-- A pseudofunctor / diagram of categories indexed by `I`. -/
structure CatDiagram (I : Cat) where
  obj : I.Obj → Cat
  map : ∀ {i j : I.Obj}, I.Hom i j → Functor (obj i) (obj j)
  idIso : ∀ i : I.Obj, NatIso (map (I.id i)) (idFunctor (obj i))
  compIso : ∀ {i j k : I.Obj} (u : I.Hom i j) (v : I.Hom j k),
    NatIso (map (I.comp u v)) (compFunctor (map u) (map v))

/-- An object of the pseudolimit category `lim_i C_i`: a collection of objects `M_i ∈ C_i`
    together with coherent transition isomorphisms `φ_u : L_u(M_i) ≅ M_j`. -/
structure PseudoLimObj {I : Cat} (D : CatDiagram I) where
  obj : ∀ i : I.Obj, (D.obj i).Obj
  trans : ∀ {i j : I.Obj} (u : I.Hom i j), Iso (D.obj j) ((D.map u).obj (obj i)) (obj j)
  trans_id : ∀ i : I.Obj, (trans (I.id i)).hom = (D.idIso i).hom.app (obj i)
  trans_comp : ∀ {i j k : I.Obj} (u : I.Hom i j) (v : I.Hom j k),
    (trans (I.comp u v)).hom =
      (D.obj k).comp ((D.compIso u v).hom.app (obj i))
        ((D.obj k).comp ((D.map v).map (trans u).hom) (trans v).hom)

/-- A morphism in the pseudolimit category `lim_i C_i`: a family `f_i : M_i → N_i`
    compatible with the transition isomorphisms. -/
structure PseudoLimHom {I : Cat} {D : CatDiagram I} (M N : PseudoLimObj D) where
  app : ∀ i : I.Obj, (D.obj i).Hom (M.obj i) (N.obj i)
  compat : ∀ {i j : I.Obj} (u : I.Hom i j),
    (D.obj j).comp ((D.map u).map (app i)) (N.trans u).hom =
      (D.obj j).comp (M.trans u).hom (app j)

/-- The explicit pseudolimit category `lim_i C_i` of a diagram of categories `D`. -/
def pseudoLimCat {I : Cat} (D : CatDiagram I) : Cat where
  Obj := PseudoLimObj D
  Hom := PseudoLimHom
  id := fun M => {
    app := fun i => (D.obj i).id (M.obj i)
    compat := fun {i j} u => by
      rw [(D.map u).map_id, (D.obj j).id_comp, (D.obj j).comp_id]
  }
  comp := fun f g => {
    app := fun i => (D.obj i).comp (f.app i) (g.app i)
    compat := fun {i j} u => by
      rw [(D.map u).map_comp, (D.obj j).assoc, g.compat u, ← (D.obj j).assoc, f.compat u, (D.obj j).assoc]
  }
  id_comp := fun f => by
    cases f
    congr
    funext i
    exact (D.obj i).id_comp _
  comp_id := fun f => by
    cases f
    congr
    funext i
    exact (D.obj i).comp_id _
  assoc := fun f g h => by
    cases f; cases g; cases h
    congr
    funext i
    exact (D.obj i).assoc _ _ _

/-- The `i`-th projection functor `pseudoLimCat D → D.obj i`. -/
def pseudoLimProj {I : Cat} (D : CatDiagram I) (i : I.Obj) :
    Functor (pseudoLimCat D) (D.obj i) where
  obj := fun M => M.obj i
  map := fun f => f.app i
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A compatible cone of functors `F_i : C → D.obj i` with coherent isomorphisms
    `θ_u : L_u ∘ F_i ≅ F_j`. -/
structure ConeFunctor {I : Cat} (C : Cat) (D : CatDiagram I) where
  F : ∀ i : I.Obj, Functor C (D.obj i)
  θ : ∀ {i j : I.Obj} (u : I.Hom i j), NatIso (compFunctor (F i) (D.map u)) (F j)
  θ_id : ∀ (i : I.Obj) (X : C.Obj),
    (θ (I.id i)).hom.app X = (D.idIso i).hom.app ((F i).obj X)
  θ_comp : ∀ {i j k : I.Obj} (u : I.Hom i j) (v : I.Hom j k) (X : C.Obj),
    (θ (I.comp u v)).hom.app X =
      (D.obj k).comp ((D.compIso u v).hom.app ((F i).obj X))
        ((D.obj k).comp ((D.map v).map ((θ u).hom.app X)) ((θ v).hom.app X))

/-- The canonical functor `F : C → pseudoLimCat D` induced by a compatible cone `K`. -/
def inducedFunctor {I : Cat} {C : Cat} {D : CatDiagram I} (K : ConeFunctor C D) :
    Functor C (pseudoLimCat D) where
  obj := fun X => {
    obj := fun i => (K.F i).obj X
    trans := fun u => {
      hom := (K.θ u).hom.app X
      inv := (K.θ u).inv.app X
      hom_inv := (K.θ u).hom_inv X
      inv_hom := (K.θ u).inv_hom X
    }
    trans_id := fun i => K.θ_id i X
    trans_comp := fun u v => K.θ_comp u v X
  }
  map := fun f => {
    app := fun i => (K.F i).map f
    compat := fun u => (K.θ u).hom.naturality f
  }
  map_id := fun X => by
    dsimp only [pseudoLimCat]
    congr
    funext i
    exact (K.F i).map_id X
  map_comp := fun f g => by
    dsimp only [pseudoLimCat]
    congr
    funext i
    exact (K.F i).map_comp f g

/-- A limit cone `lim_i H(i)` in `C` for a functor `H : Functor I C`. -/
structure LimitCone {I C : Cat} (H : Functor I C) where
  pt : C.Obj
  proj : ∀ i : I.Obj, C.Hom pt (H.obj i)
  comm : ∀ {i j : I.Obj} (u : I.Hom i j), C.comp (proj i) (H.map u) = proj j
  lift : ∀ {X : C.Obj} (c : ∀ i : I.Obj, C.Hom X (H.obj i)),
    (∀ {i j : I.Obj} (u : I.Hom i j), C.comp (c i) (H.map u) = c j) →
    C.Hom X pt
  lift_proj : ∀ {X : C.Obj} (c : ∀ i : I.Obj, C.Hom X (H.obj i))
    (hc : ∀ {i j : I.Obj} (u : I.Hom i j), C.comp (c i) (H.map u) = c j) (i : I.Obj),
    C.comp (lift c hc) (proj i) = c i
  lift_unique : ∀ {X : C.Obj} (f₁ f₂ : C.Hom X pt),
    (∀ i : I.Obj, C.comp f₁ (proj i) = C.comp f₂ (proj i)) → f₁ = f₂

/-- **Main Theorem (MathOverflow 444632 / Scholze Condensed Mathematics Prop. 10.5)**:
    For any indexing category `I`, any diagram of categories `D : CatDiagram I`,
    any category `C`, and any compatible cone `K : ConeFunctor C D`:
    1. **Projection Compatibility**: For every `i`, `compFunctor (inducedFunctor K) (pseudoLimProj D i)`
       equals `K.F i`.
    2. **Mate Diagram & Formal Right Adjoint**: Given right adjoints `G i` to `K.F i`
       (`adj i : Adjunction (K.F i) (G i)`), for every object `M` of `pseudoLimCat D` there is a
       canonical functor `mateDiag M : Functor I C` sending `i ↦ (G i).obj (M.obj i)` with
       mate transition maps `t_u : (G i).obj (M.obj i) → (G j).obj (M.obj j)`; and if every
       `mateDiag M` admits a limit cone `limM M : LimitCone (mateDiag M)` in `C`, then there is a
       functor `R : Functor (pseudoLimCat D) C` with `R.obj M = (limM M).pt` for all `M` that is
       **right adjoint** to `inducedFunctor K` (`Nonempty (Adjunction (inducedFunctor K) R)`). -/
theorem main :
    ∀ (I C : Cat) (D : CatDiagram I) (K : ConeFunctor C D),
      (∀ (i : I.Obj),
        compFunctor (inducedFunctor K) (pseudoLimProj D i) = K.F i) ∧
      (∀ (G : ∀ i : I.Obj, Functor (D.obj i) C)
         (adj : ∀ i : I.Obj, Adjunction (K.F i) (G i)),
        ∃ (mateDiag : PseudoLimObj D → Functor I C),
          (∀ (M : PseudoLimObj D) (i : I.Obj), (mateDiag M).obj i = (G i).obj (M.obj i)) ∧
          (∀ (limM : ∀ M : PseudoLimObj D, LimitCone (mateDiag M)),
            ∃ (R : Functor (pseudoLimCat D) C),
              (∀ M : PseudoLimObj D, R.obj M = (limM M).pt) ∧
              Nonempty (Adjunction (inducedFunctor K) R))) := by
  sorry

end OMA.S_mo_444632
