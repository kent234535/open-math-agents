import OMAStatements.S_mo_432572

/-!
# Proof of `mo-432572`: The Tangent Bundle and Dual Tangent Bundle in Topos Theory

We prove all four parts of `OMA.S_mo_432572.main` constructively (zero `Classical.choice`):
1. `LexFunctor` pushforward of internal abelian group objects (`mapAbGroup`), applied both
   to slice pushforward `sliceMapLexFunctor F B` and base-change `pullbackSliceLexFunctor C f`.
2. Groupoid slice-collapse theorem (`groupoid_slice_collapse`): every slice of a `Groupoid`
   is contractible (unique parallel morphisms), forcing every internal abelian group object
   in `groupoidSliceLexCat G M` to be isomorphic to `ZeroAbGroup`.
3. Concrete separation on `B Z_2`: `Z2SetCat` (`Z_2`-sets encoded over `Tree`) with the
   non-trivial swap `Z_2`-module vs. the non-discrete `Z_2`-torsor groupoid `Z2TorsorGroupoid`.
4. Non-collapse contrast on `SetLexCat` (a non-groupoid `LexCat` of `Tree`-sets with a
   non-trivial Beck module over the terminal object).
-/

namespace OMA.P_mo_432572

open OMA.S_mo_432572

/-! ### Part 0: Product Calculus in a `LexCat` -/

private theorem prodPair_proj1 (C : LexCat) {W X Y : C.toCat.Obj}
    (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp (prodPair C p q) (prodProj1 C X Y) = p :=
  C.pbLift_proj1 (C.toTerm X) (C.toTerm Y) p q (C.toTerm_unique _ _)

private theorem prodPair_proj2 (C : LexCat) {W X Y : C.toCat.Obj}
    (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp (prodPair C p q) (prodProj2 C X Y) = q :=
  C.pbLift_proj2 (C.toTerm X) (C.toTerm Y) p q (C.toTerm_unique _ _)

private theorem prod_hom_ext (C : LexCat) {W X Y : C.toCat.Obj}
    {u v : C.toCat.Hom W (binProd C X Y)}
    (h1 : C.toCat.comp u (prodProj1 C X Y) = C.toCat.comp v (prodProj1 C X Y))
    (h2 : C.toCat.comp u (prodProj2 C X Y) = C.toCat.comp v (prodProj2 C X Y)) :
    u = v :=
  C.pbLift_unique (C.toTerm X) (C.toTerm Y) u v h1 h2

/-! ### Part 1: `LexFunctor` Pushforward of `AbGroupObj` -/

private theorem lex_term_unique {C D : LexCat} (F : LexFunctor C D) {W : D.toCat.Obj}
    (u v : D.toCat.Hom W (F.obj C.term)) : u = v := by
  have h : D.toCat.comp u F.presTerm.hom = D.toCat.comp v F.presTerm.hom := D.toTerm_unique _ _
  have h' := congrArg (fun k => D.toCat.comp k F.presTerm.inv) h
  rw [D.toCat.comp_assoc, D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right, D.toCat.id_right] at h'
  exact h'

private def lexProdIso {C D : LexCat} (F : LexFunctor C D) (X Y : C.toCat.Obj) :
    CatIso D.toCat (binProd D (F.obj X) (F.obj Y)) (F.obj (binProd C X Y)) where
  hom := F.presPbLift (C.toTerm X) (C.toTerm Y)
    (prodProj1 D (F.obj X) (F.obj Y)) (prodProj2 D (F.obj X) (F.obj Y)) (lex_term_unique F _ _)
  inv := prodPair D (F.map (prodProj1 C X Y)) (F.map (prodProj2 C X Y))
  hom_inv := by
    apply prod_hom_ext
    · rw [D.toCat.comp_assoc, prodPair_proj1, F.presPbLift_proj1, D.toCat.id_left]
    · rw [D.toCat.comp_assoc, prodPair_proj2, F.presPbLift_proj2, D.toCat.id_left]
  inv_hom := by
    apply F.presPbLift_unique (C.toTerm X) (C.toTerm Y)
    · rw [D.toCat.comp_assoc, F.presPbLift_proj1, prodPair_proj1, D.toCat.id_left]
    · rw [D.toCat.comp_assoc, F.presPbLift_proj2, prodPair_proj2, D.toCat.id_left]

private theorem lexProdIso_proj1 {C D : LexCat} (F : LexFunctor C D) (X Y : C.toCat.Obj) :
    D.toCat.comp (lexProdIso F X Y).hom (F.map (prodProj1 C X Y)) = prodProj1 D (F.obj X) (F.obj Y) :=
  F.presPbLift_proj1 (C.toTerm X) (C.toTerm Y) _ _ _

private theorem lexProdIso_proj2 {C D : LexCat} (F : LexFunctor C D) (X Y : C.toCat.Obj) :
    D.toCat.comp (lexProdIso F X Y).hom (F.map (prodProj2 C X Y)) = prodProj2 D (F.obj X) (F.obj Y) :=
  F.presPbLift_proj2 (C.toTerm X) (C.toTerm Y) _ _ _

private theorem lex_map_prodPair {C D : LexCat} (F : LexFunctor C D) {W X Y : C.toCat.Obj}
    (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    D.toCat.comp (prodPair D (F.map p) (F.map q)) (lexProdIso F X Y).hom =
      F.map (prodPair C p q) := by
  apply F.presPbLift_unique (C.toTerm X) (C.toTerm Y)
  · rw [D.toCat.comp_assoc, lexProdIso_proj1, prodPair_proj1, ← F.map_comp, prodPair_proj1]
  · rw [D.toCat.comp_assoc, lexProdIso_proj2, prodPair_proj2, ← F.map_comp, prodPair_proj2]

private theorem lex_prodMap_comm {C D : LexCat} (F : LexFunctor C D) {X₁ X₂ Y₁ Y₂ : C.toCat.Obj}
    (f : C.toCat.Hom X₁ X₂) (g : C.toCat.Hom Y₁ Y₂) :
    D.toCat.comp (prodMap D (F.map f) (F.map g)) (lexProdIso F X₂ Y₂).hom =
      D.toCat.comp (lexProdIso F X₁ Y₁).hom (F.map (prodMap C f g)) := by
  apply F.presPbLift_unique (C.toTerm X₂) (C.toTerm Y₂)
  · rw [D.toCat.comp_assoc, lexProdIso_proj1]
    dsimp only [prodMap]
    rw [prodPair_proj1, D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp,
        ← D.toCat.comp_assoc, lexProdIso_proj1]
  · rw [D.toCat.comp_assoc, lexProdIso_proj2]
    dsimp only [prodMap]
    rw [prodPair_proj2, D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2, F.map_comp,
        ← D.toCat.comp_assoc, lexProdIso_proj2]

private def mapAbGroup {C D : LexCat} (F : LexFunctor C D) (G : AbGroupObj C) : AbGroupObj D where
  carrier := F.obj G.carrier
  zero := D.toCat.comp F.presTerm.inv (F.map G.zero)
  add := D.toCat.comp (lexProdIso F G.carrier G.carrier).hom (F.map G.add)
  inv := F.map G.inv
  add_assoc := by
    let X := G.carrier
    let P := binProd C X X
    let θ := (lexProdIso F P X).hom
    let φ := (lexProdIso F X X).hom
    let ψ := prodMap D φ (D.toCat.id (F.obj X))
    have hL : D.toCat.comp
        (prodPair D
          (D.toCat.comp (prodProj1 D (binProd D (F.obj X) (F.obj X)) (F.obj X))
                        (D.toCat.comp φ (F.map G.add)))
          (prodProj2 D (binProd D (F.obj X) (F.obj X)) (F.obj X)))
        φ =
      D.toCat.comp (D.toCat.comp ψ θ)
        (F.map (prodPair C (C.toCat.comp (prodProj1 C P X) G.add) (prodProj2 C P X))) := by
      apply F.presPbLift_unique (C.toTerm X) (C.toTerm X)
      · rw [D.toCat.comp_assoc, lexProdIso_proj1, prodPair_proj1,
            D.toCat.comp_assoc, D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp,
            ← D.toCat.comp_assoc θ, lexProdIso_proj1]
        dsimp only [ψ, prodMap]
        rw [← D.toCat.comp_assoc (prodPair _ _ _), prodPair_proj1, D.toCat.comp_assoc]
      · rw [D.toCat.comp_assoc, lexProdIso_proj2, prodPair_proj2,
            D.toCat.comp_assoc, D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2,
            lexProdIso_proj2]
        dsimp only [ψ, prodMap]
        rw [prodPair_proj2, D.toCat.id_right]
    have hR : D.toCat.comp
        (prodPair D
          (D.toCat.comp (prodProj1 D (binProd D (F.obj X) (F.obj X)) (F.obj X))
                        (prodProj1 D (F.obj X) (F.obj X)))
          (D.toCat.comp
            (prodPair D
              (D.toCat.comp (prodProj1 D (binProd D (F.obj X) (F.obj X)) (F.obj X))
                            (prodProj2 D (F.obj X) (F.obj X)))
              (prodProj2 D (binProd D (F.obj X) (F.obj X)) (F.obj X)))
            (D.toCat.comp φ (F.map G.add))))
        φ =
      D.toCat.comp (D.toCat.comp ψ θ)
        (F.map (prodPair C
          (C.toCat.comp (prodProj1 C P X) (prodProj1 C X X))
          (C.toCat.comp (prodPair C (C.toCat.comp (prodProj1 C P X) (prodProj2 C X X)) (prodProj2 C P X)) G.add))) := by
      apply F.presPbLift_unique (C.toTerm X) (C.toTerm X)
      · rw [D.toCat.comp_assoc, lexProdIso_proj1, prodPair_proj1,
            D.toCat.comp_assoc, D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp,
            ← D.toCat.comp_assoc θ, lexProdIso_proj1]
        dsimp only [ψ, prodMap]
        rw [← D.toCat.comp_assoc, prodPair_proj1, D.toCat.comp_assoc, lexProdIso_proj1]
      · rw [D.toCat.comp_assoc, lexProdIso_proj2, prodPair_proj2,
            D.toCat.comp_assoc, D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2, F.map_comp]
        rw [← D.toCat.comp_assoc, ← D.toCat.comp_assoc ψ, ← D.toCat.comp_assoc (D.toCat.comp ψ θ)]
        apply congrArg (fun k => D.toCat.comp k (F.map G.add))
        apply F.presPbLift_unique (C.toTerm X) (C.toTerm X)
        · rw [D.toCat.comp_assoc, lexProdIso_proj1, prodPair_proj1,
              D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp,
              D.toCat.comp_assoc ψ, ← D.toCat.comp_assoc θ, lexProdIso_proj1]
          dsimp only [ψ, prodMap]
          rw [← D.toCat.comp_assoc, prodPair_proj1, D.toCat.comp_assoc, lexProdIso_proj2]
        · rw [D.toCat.comp_assoc, lexProdIso_proj2, prodPair_proj2,
              D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2,
              D.toCat.comp_assoc ψ, lexProdIso_proj2]
          dsimp only [ψ, prodMap]
          rw [prodPair_proj2, D.toCat.id_right]
    rw [← D.toCat.comp_assoc, hL, D.toCat.comp_assoc, ← F.map_comp, G.add_assoc, F.map_comp,
        ← D.toCat.comp_assoc, ← hR, D.toCat.comp_assoc]
  add_zero_left := by
    have hterm : D.toCat.comp (D.toTerm (F.obj G.carrier)) F.presTerm.inv = F.map (C.toTerm G.carrier) :=
      lex_term_unique F _ _
    rw [← D.toCat.comp_assoc, ← D.toCat.comp_assoc, hterm, ← F.map_comp, ← F.map_id,
        lex_map_prodPair, ← F.map_comp, G.add_zero_left, F.map_id]
  add_zero_right := by
    have hterm : D.toCat.comp (D.toTerm (F.obj G.carrier)) F.presTerm.inv = F.map (C.toTerm G.carrier) :=
      lex_term_unique F _ _
    rw [← D.toCat.comp_assoc, ← D.toCat.comp_assoc, hterm, ← F.map_comp, ← F.map_id,
        lex_map_prodPair, ← F.map_comp, G.add_zero_right, F.map_id]
  add_inv_left := by
    have hterm : D.toCat.comp (D.toTerm (F.obj G.carrier)) F.presTerm.inv = F.map (C.toTerm G.carrier) :=
      lex_term_unique F _ _
    rw [← D.toCat.comp_assoc, ← F.map_id, lex_map_prodPair, ← F.map_comp, G.add_inv_left,
        F.map_comp, ← hterm, D.toCat.comp_assoc]
  add_comm := by
    have hswap : D.toCat.comp
        (prodPair D (prodProj2 D (F.obj G.carrier) (F.obj G.carrier))
                    (prodProj1 D (F.obj G.carrier) (F.obj G.carrier)))
        (lexProdIso F G.carrier G.carrier).hom =
      D.toCat.comp (lexProdIso F G.carrier G.carrier).hom
        (F.map (prodPair C (prodProj2 C G.carrier G.carrier) (prodProj1 C G.carrier G.carrier))) := by
      apply F.presPbLift_unique (C.toTerm G.carrier) (C.toTerm G.carrier)
      · exact (D.toCat.comp_assoc _ _ _).trans
          ((congrArg (D.toCat.comp _) (lexProdIso_proj1 F _ _)).trans
            ((prodPair_proj1 D _ _).trans
              ((lexProdIso_proj2 F _ _).symm.trans
                ((congrArg (D.toCat.comp _)
                  ((congrArg F.map (prodPair_proj1 C _ _)).symm.trans (F.map_comp _ _))).trans
                  (D.toCat.comp_assoc _ _ _).symm))))
      · exact (D.toCat.comp_assoc _ _ _).trans
          ((congrArg (D.toCat.comp _) (lexProdIso_proj2 F _ _)).trans
            ((prodPair_proj2 D _ _).trans
              ((lexProdIso_proj1 F _ _).symm.trans
                ((congrArg (D.toCat.comp _)
                  ((congrArg F.map (prodPair_proj2 C _ _)).symm.trans (F.map_comp _ _))).trans
                  (D.toCat.comp_assoc _ _ _).symm))))
    rw [← D.toCat.comp_assoc, hswap, D.toCat.comp_assoc, ← F.map_comp, G.add_comm]

private def mapAbGroupHom {C D : LexCat} (F : LexFunctor C D) {G H : AbGroupObj C}
    (h : AbGroupHom G H) : AbGroupHom (mapAbGroup F G) (mapAbGroup F H) where
  hom := F.map h.hom
  map_zero := by
    dsimp only [mapAbGroup]
    rw [D.toCat.comp_assoc, ← F.map_comp, h.map_zero]
  map_add := by
    dsimp only [mapAbGroup]
    rw [D.toCat.comp_assoc, ← F.map_comp, h.map_add, F.map_comp,
        ← D.toCat.comp_assoc, ← lex_prodMap_comm, D.toCat.comp_assoc]
  map_inv := by
    dsimp only [mapAbGroup]
    rw [← F.map_comp, h.map_inv, F.map_comp]

private def mapAbGroupIso {C D : LexCat} (F : LexFunctor C D) {G H : AbGroupObj C}
    (iso : AbGroupIso G H) : AbGroupIso (mapAbGroup F G) (mapAbGroup F H) where
  toHom := mapAbGroupHom F iso.toHom
  invHom := mapAbGroupHom F iso.invHom
  left_inv := by
    dsimp only [mapAbGroupHom, mapAbGroup]
    rw [← F.map_comp, iso.left_inv, F.map_id]
  right_inv := by
    dsimp only [mapAbGroupHom, mapAbGroup]
    rw [← F.map_comp, iso.right_inv, F.map_id]

private def mapZeroAbGroupIso {C D : LexCat} (F : LexFunctor C D) :
    AbGroupIso (mapAbGroup F (ZeroAbGroup C)) (ZeroAbGroup D) where
  toHom := {
    hom := F.presTerm.hom
    map_zero := D.toTerm_unique _ _
    map_add := D.toTerm_unique _ _
    map_inv := D.toTerm_unique _ _
  }
  invHom := {
    hom := F.presTerm.inv
    map_zero := lex_term_unique F _ _
    map_add := lex_term_unique F _ _
    map_inv := lex_term_unique F _ _
  }
  left_inv := F.presTerm.hom_inv
  right_inv := F.presTerm.inv_hom

/-! ### Part 2: Slice Pushforward and Base-Change `LexFunctor`s -/

private def sliceMapLexFunctor {C D : LexCat} (F : LexFunctor C D) (B : C.toCat.Obj) :
    LexFunctor (sliceLexCat C B) (sliceLexCat D (F.obj B)) where
  obj X := ⟨F.obj X.dom, F.map X.proj⟩
  map h := ⟨F.map h.hom, by rw [← F.map_comp, h.comm]⟩
  map_id X := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    exact F.map_id X.dom
  map_comp f g := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    exact F.map_comp f.hom g.hom
  presTerm := {
    hom := ⟨D.toCat.id (F.obj B), (D.toCat.id_left _).trans (F.map_id B).symm⟩
    inv := ⟨D.toCat.id (F.obj B), (D.toCat.id_left _).trans (F.map_id B)⟩
    hom_inv := by dsimp only [sliceLexCat, sliceCat]; congr 1; exact D.toCat.id_left _
    inv_hom := by dsimp only [sliceLexCat, sliceCat]; congr 1; exact D.toCat.id_left _
  }
  presPbLift {X Y Z} f g {W} p q h :=
    ⟨F.presPbLift f.hom g.hom p.hom q.hom (congrArg SliceHom.hom h),
      (congrArg (D.toCat.comp _) (F.map_comp _ _)).trans
        ((D.toCat.comp_assoc _ _ _).symm.trans
          ((congrArg (fun k => D.toCat.comp k _) (F.presPbLift_proj1 _ _ _ _ _)).trans p.comm))⟩
  presPbLift_proj1 {X Y Z} f g {W} p q h := by
    cases p
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    exact F.presPbLift_proj1 f.hom g.hom _ _ _
  presPbLift_proj2 {X Y Z} f g {W} p q h := by
    cases q
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    exact F.presPbLift_proj2 f.hom g.hom _ _ _
  presPbLift_unique {X Y Z} f g {W} u v h1 h2 := by
    cases u with
    | mk uh uc =>
      cases v with
      | mk vh vc =>
        have h : uh = vh :=
          F.presPbLift_unique f.hom g.hom uh vh (congrArg SliceHom.hom h1) (congrArg SliceHom.hom h2)
        subst h
        rfl

private theorem pullback_pbLift_unique_aux (C : LexCat) {A B : C.toCat.Obj} (f : C.toCat.Hom A B)
    {X Y Z W : SliceObj C.toCat B} {W0 : C.toCat.Obj}
    (u : SliceHom X Z) (v : SliceHom Y Z)
    (k1h k2h : C.toCat.Hom W0 (C.pb (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f))
    (hproj : C.toCat.comp k1h (C.pbProj2 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) =
             C.toCat.comp k2h (C.pbProj2 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f))
    (h1 : C.toCat.comp k1h (C.pbLift X.proj f
            (C.toCat.comp (C.pbProj1 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) (C.pbProj1 u.hom v.hom))
            (C.pbProj2 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f)
            (by rw [C.toCat.comp_assoc, C.pbComm])) =
          C.toCat.comp k2h (C.pbLift X.proj f
            (C.toCat.comp (C.pbProj1 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) (C.pbProj1 u.hom v.hom))
            (C.pbProj2 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f)
            (by rw [C.toCat.comp_assoc, C.pbComm])))
    (h2 : C.toCat.comp k1h (C.pbLift Y.proj f
            (C.toCat.comp (C.pbProj1 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) (C.pbProj2 u.hom v.hom))
            (C.pbProj2 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f)
            (by rw [C.toCat.comp_assoc, ← v.comm, ← C.toCat.comp_assoc (C.pbProj2 u.hom v.hom),
                    ← C.pbComm u.hom v.hom, C.toCat.comp_assoc, u.comm, C.pbComm])) =
          C.toCat.comp k2h (C.pbLift Y.proj f
            (C.toCat.comp (C.pbProj1 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) (C.pbProj2 u.hom v.hom))
            (C.pbProj2 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f)
            (by rw [C.toCat.comp_assoc, ← v.comm, ← C.toCat.comp_assoc (C.pbProj2 u.hom v.hom),
                    ← C.pbComm u.hom v.hom, C.toCat.comp_assoc, u.comm, C.pbComm]))) :
    k1h = k2h := by
  let _ := W
  apply C.pbLift_unique (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f
  · apply C.pbLift_unique u.hom v.hom
    · have h1' := congrArg (fun m => C.toCat.comp m (C.pbProj1 X.proj f)) h1
      rw [C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.comp_assoc, C.pbLift_proj1,
          ← C.toCat.comp_assoc, ← C.toCat.comp_assoc] at h1'
      exact h1'
    · have h2' := congrArg (fun m => C.toCat.comp m (C.pbProj1 Y.proj f)) h2
      rw [C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.comp_assoc, C.pbLift_proj1,
          ← C.toCat.comp_assoc, ← C.toCat.comp_assoc] at h2'
      exact h2'
  · exact hproj

private def pullbackSliceLexFunctor (C : LexCat) {A B : C.toCat.Obj} (f : C.toCat.Hom A B) :
    LexFunctor (sliceLexCat C B) (sliceLexCat C A) where
  obj X := ⟨C.pb X.proj f, C.pbProj2 X.proj f⟩
  map {X Y} h :=
    ⟨C.pbLift Y.proj f (C.toCat.comp (C.pbProj1 X.proj f) h.hom) (C.pbProj2 X.proj f)
      (by rw [C.toCat.comp_assoc, h.comm, C.pbComm]),
     C.pbLift_proj2 Y.proj f _ _ _⟩
  map_id X := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply C.pbLift_unique X.proj f
    · exact (C.pbLift_proj1 _ _ _ _ _).trans ((C.toCat.id_right _).trans (C.toCat.id_left _).symm)
    · exact (C.pbLift_proj2 _ _ _ _ _).trans (C.toCat.id_left _).symm
  map_comp {X Y Z} u v := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply C.pbLift_unique Z.proj f
    · exact (C.pbLift_proj1 _ _ _ _ _).trans
        ((C.toCat.comp_assoc _ _ _).symm.trans
          ((congrArg (fun k => C.toCat.comp k v.hom) (C.pbLift_proj1 _ _ _ _ _).symm).trans
            ((C.toCat.comp_assoc _ _ _).trans
              ((congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _).symm).trans
                (C.toCat.comp_assoc _ _ _).symm))))
    · exact (C.pbLift_proj2 _ _ _ _ _).trans
        ((C.pbLift_proj2 _ _ _ _ _).symm.trans
          ((congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _).symm).trans
            (C.toCat.comp_assoc _ _ _).symm))
  presTerm := {
    hom := ⟨C.pbProj2 (C.toCat.id B) f, C.toCat.id_right _⟩
    inv := ⟨C.pbLift (C.toCat.id B) f f (C.toCat.id A) ((C.toCat.id_right f).trans (C.toCat.id_left f).symm),
            C.pbLift_proj2 (C.toCat.id B) f _ _ _⟩
    hom_inv := by
      dsimp only [sliceLexCat, sliceCat]
      congr 1
      apply C.pbLift_unique (C.toCat.id B) f
      · exact (C.toCat.comp_assoc _ _ _).trans ((congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _)).trans ((C.pbComm _ _).symm.trans ((C.toCat.id_right _).trans (C.toCat.id_left _).symm)))
      · exact (C.toCat.comp_assoc _ _ _).trans ((congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _)).trans ((C.toCat.id_right _).trans (C.toCat.id_left _).symm))
    inv_hom := by
      dsimp only [sliceLexCat, sliceCat]
      congr 1
      exact C.pbLift_proj2 _ _ _ _ _
  }
  presPbLift {X Y Z} u v {W} p q h :=
    let p1 := C.toCat.comp p.hom (C.pbProj1 X.proj f)
    let q1 := C.toCat.comp q.hom (C.pbProj1 Y.proj f)
    have hpq : C.toCat.comp p1 u.hom = C.toCat.comp q1 v.hom := by
      have h' : C.toCat.comp p.hom (C.pbLift Z.proj f (C.toCat.comp (C.pbProj1 X.proj f) u.hom) (C.pbProj2 X.proj f) _) =
                C.toCat.comp q.hom (C.pbLift Z.proj f (C.toCat.comp (C.pbProj1 Y.proj f) v.hom) (C.pbProj2 Y.proj f) _) :=
        congrArg SliceHom.hom h
      have h'' := congrArg (fun k => C.toCat.comp k (C.pbProj1 Z.proj f)) h'
      dsimp only at h''
      rw [C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.comp_assoc, C.pbLift_proj1,
          ← C.toCat.comp_assoc, ← C.toCat.comp_assoc] at h''
      exact h''
    let baseLift := C.pbLift u.hom v.hom p1 q1 hpq
    have hbaseComm : C.toCat.comp baseLift (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) =
                     C.toCat.comp W.proj f := by
      rw [← C.toCat.comp_assoc, C.pbLift_proj1]
      dsimp only [p1]
      rw [C.toCat.comp_assoc, C.pbComm, ← C.toCat.comp_assoc, p.comm]
    ⟨C.pbLift (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f baseLift W.proj hbaseComm,
     C.pbLift_proj2 _ _ _ _ _⟩
  presPbLift_proj1 {X Y Z} u v {W} p q h := by
    cases p with
    | mk ph pc =>
      dsimp only [sliceLexCat, sliceCat]
      congr 1
      apply C.pbLift_unique X.proj f
      · exact (C.toCat.comp_assoc _ _ _).trans ((congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _)).trans ((C.toCat.comp_assoc _ _ _).symm.trans ((congrArg (fun k => C.toCat.comp k _) (C.pbLift_proj1 _ _ _ _ _)).trans (C.pbLift_proj1 _ _ _ _ _))))
      · exact (C.toCat.comp_assoc _ _ _).trans ((congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _)).trans ((C.pbLift_proj2 _ _ _ _ _).trans pc.symm))
  presPbLift_proj2 {X Y Z} u v {W} p q h := by
    cases q with
    | mk qh qc =>
      dsimp only [sliceLexCat, sliceCat]
      congr 1
      apply C.pbLift_unique Y.proj f
      · exact (C.toCat.comp_assoc _ _ _).trans ((congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _)).trans ((C.toCat.comp_assoc _ _ _).symm.trans ((congrArg (fun k => C.toCat.comp k _) (C.pbLift_proj1 _ _ _ _ _)).trans (C.pbLift_proj2 _ _ _ _ _))))
      · exact (C.toCat.comp_assoc _ _ _).trans ((congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _)).trans ((C.pbLift_proj2 _ _ _ _ _).trans qc.symm))
  presPbLift_unique {X Y Z} u v {W} k₁ k₂ h1 h2 := by
    cases k₁ with
    | mk k1h k1c =>
      cases k₂ with
      | mk k2h k2c =>
        have hk : k1h = k2h :=
          pullback_pbLift_unique_aux C f (W := X) u v k1h k2h (k1c.trans k2c.symm)
            (congrArg SliceHom.hom h1) (congrArg SliceHom.hom h2)
        subst hk
        rfl

private theorem part1a_eval (C D : LexCat) (F : LexFunctor C D) (B : C.toCat.Obj) :
    ∃ Φ : BeckTangentFiber C B → BeckTangentFiber D (F.obj B),
      (∀ E : BeckTangentFiber C B,
        (Φ E).carrier = ⟨F.obj E.carrier.dom, F.map E.carrier.proj⟩) ∧
      Nonempty (AbGroupIso (Φ (ZeroAbGroup (sliceLexCat C B)))
                           (ZeroAbGroup (sliceLexCat D (F.obj B)))) ∧
      ∀ E₁ E₂ : BeckTangentFiber C B,
        Nonempty (AbGroupIso E₁ E₂) → Nonempty (AbGroupIso (Φ E₁) (Φ E₂)) := by
  let SF := sliceMapLexFunctor F B
  refine ⟨mapAbGroup SF, fun _ => rfl, ⟨mapZeroAbGroupIso SF⟩, ?_⟩
  intro E₁ E₂ ⟨iso⟩
  exact ⟨mapAbGroupIso SF iso⟩

private theorem part1b_basechange (C : LexCat) (A B : C.toCat.Obj) (f : C.toCat.Hom A B) :
    ∃ Ψ : BeckTangentFiber C B → BeckTangentFiber C A,
      (∀ E : BeckTangentFiber C B,
        (Ψ E).carrier = ⟨C.pb E.carrier.proj f, C.pbProj2 E.carrier.proj f⟩) ∧
      Nonempty (AbGroupIso (Ψ (ZeroAbGroup (sliceLexCat C B)))
                           (ZeroAbGroup (sliceLexCat C A))) ∧
      ∀ E₁ E₂ : BeckTangentFiber C B,
        Nonempty (AbGroupIso E₁ E₂) → Nonempty (AbGroupIso (Ψ E₁) (Ψ E₂)) := by
  let PF := pullbackSliceLexFunctor C f
  refine ⟨mapAbGroup PF, fun _ => rfl, ⟨mapZeroAbGroupIso PF⟩, ?_⟩
  intro E₁ E₂ ⟨iso⟩
  exact ⟨mapAbGroupIso PF iso⟩

/-! ### Part 3: Groupoid Slice-Collapse Theorem -/

private theorem groupoidSlice_hom_unique (G : Groupoid) (M : G.toCat.Obj)
    {X Y : SliceObj G.toCat M} (u v : SliceHom X Y) : u = v := by
  cases u with
  | mk uh uc =>
    cases v with
    | mk vh vc =>
      have h : G.toCat.comp uh Y.proj = G.toCat.comp vh Y.proj := uc.trans vc.symm
      have h' : G.toCat.comp (G.toCat.comp uh Y.proj) (G.inv Y.proj) =
                G.toCat.comp (G.toCat.comp vh Y.proj) (G.inv Y.proj) :=
        congrArg (fun k => G.toCat.comp k (G.inv Y.proj)) h
      rw [G.toCat.comp_assoc, G.toCat.comp_assoc, G.comp_inv_right, G.toCat.id_right, G.toCat.id_right] at h'
      subst h'
      rfl

private theorem groupoid_slice_collapse (G : Groupoid) (M : G.toCat.Obj)
    (E : AbGroupObj (groupoidSliceLexCat G M)) :
    Nonempty (AbGroupIso E (ZeroAbGroup (groupoidSliceLexCat G M))) := by
  let L := groupoidSliceLexCat G M
  let toZ : AbGroupHom E (ZeroAbGroup L) := {
    hom := L.toTerm E.carrier
    map_zero := L.toTerm_unique _ _
    map_add := L.toTerm_unique _ _
    map_inv := L.toTerm_unique _ _
  }
  let fromZ : AbGroupHom (ZeroAbGroup L) E := {
    hom := ⟨G.inv E.carrier.proj, G.comp_inv_left E.carrier.proj⟩
    map_zero := groupoidSlice_hom_unique G M _ _
    map_add := groupoidSlice_hom_unique G M _ _
    map_inv := groupoidSlice_hom_unique G M _ _
  }
  exact ⟨{
    toHom := toZ
    invHom := fromZ
    left_inv := groupoidSlice_hom_unique G M _ _
    right_inv := L.toTerm_unique _ _
  }⟩

/-! ### Part 4: Concrete Universe-0 Models (`B Z_2`, `Z_2`-Torsors, and `Set`) -/

private def Z2TorsorGroupoid : Groupoid where
  toCat := {
    Obj := Unit
    Hom := fun _ _ => Bool
    id := fun _ => false
    comp := Bool.xor
    id_left := fun f => by cases f <;> rfl
    id_right := fun f => by cases f <;> rfl
    comp_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  }
  inv := fun f => f
  comp_inv_right := fun f => by cases f <;> rfl
  comp_inv_left := fun f => by cases f <;> rfl

/-- Small binary-tree universe (`Type 0`) closed under injective pairing `Tree.node`. -/
private inductive Tree : Type where
  | leaf : Tree
  | node : Tree → Tree → Tree

private def t0 : Tree := Tree.leaf
private def t1 : Tree := Tree.node Tree.leaf Tree.leaf

private def encBool (b : Bool) : Tree :=
  match b with
  | false => t0
  | true => t1

private def encPair (p : Bool × Bool) : Tree :=
  Tree.node (encBool p.1) (encBool p.2)

private structure Z2TreeSet : Type where
  pred : Tree → Prop
  act : Subtype pred → Subtype pred
  act_invol : ∀ x, act (act x) = x

private structure Z2TreeHom (X Y : Z2TreeSet) : Type where
  fn : Subtype X.pred → Subtype Y.pred
  equivar : ∀ x, fn (X.act x) = Y.act (fn x)

private theorem Z2TreeHom.ext {X Y : Z2TreeSet} {f g : Z2TreeHom X Y}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f with
  | mk ff fe =>
    cases g with
    | mk gf ge =>
      have hf : ff = gf := funext h
      subst hf
      rfl

private def z2Pb {X Y Z : Z2TreeSet} (f : Z2TreeHom X Z) (g : Z2TreeHom Y Z) : Z2TreeSet where
  pred := fun t => match t with
    | Tree.leaf => False
    | Tree.node a b => ∃ (hx : X.pred a) (hy : Y.pred b), f.fn ⟨a, hx⟩ = g.fn ⟨b, hy⟩
  act := fun ⟨t, ht⟩ => match t, ht with
    | Tree.node a b, ht =>
      have hx : X.pred a := by rcases ht with ⟨hx, _, _⟩; exact hx
      have hy : Y.pred b := by rcases ht with ⟨_, hy, _⟩; exact hy
      ⟨Tree.node (X.act ⟨a, hx⟩).1 (Y.act ⟨b, hy⟩).1,
       ⟨(X.act ⟨a, hx⟩).2, (Y.act ⟨b, hy⟩).2, by
         rcases ht with ⟨_, _, heq⟩
         change f.fn (X.act ⟨a, hx⟩) = g.fn (Y.act ⟨b, hy⟩)
         rw [f.equivar, g.equivar, heq]⟩⟩
  act_invol := fun ⟨t, ht⟩ => match t, ht with
    | Tree.node a b, ht => by
      rcases ht with ⟨hx, hy, _⟩
      apply Subtype.ext
      dsimp only
      rw [congrArg Subtype.val (X.act_invol ⟨a, hx⟩), congrArg Subtype.val (Y.act_invol ⟨b, hy⟩)]

private def z2PbProj1 {X Y Z : Z2TreeSet} (f : Z2TreeHom X Z) (g : Z2TreeHom Y Z) :
    Z2TreeHom (z2Pb f g) X where
  fn := fun ⟨t, ht⟩ => match t, ht with
    | Tree.node a _, ht => ⟨a, by rcases ht with ⟨hx, _, _⟩; exact hx⟩
  equivar := by
    rintro ⟨t, ht⟩
    rcases t with _ | ⟨a, b⟩
    · exact False.elim ht
    · exact Subtype.ext rfl

private def z2PbProj2 {X Y Z : Z2TreeSet} (f : Z2TreeHom X Z) (g : Z2TreeHom Y Z) :
    Z2TreeHom (z2Pb f g) Y where
  fn := fun ⟨t, ht⟩ => match t, ht with
    | Tree.node _ b, ht => ⟨b, by rcases ht with ⟨_, hy, _⟩; exact hy⟩
  equivar := by
    rintro ⟨t, ht⟩
    rcases t with _ | ⟨a, b⟩
    · exact False.elim ht
    · exact Subtype.ext rfl

private def Z2SetCat : LexCat where
  toCat := {
    Obj := Z2TreeSet
    Hom := Z2TreeHom
    id := fun _ => ⟨fun x => x, fun _ => rfl⟩
    comp := fun f g => ⟨fun x => g.fn (f.fn x), fun x => by rw [f.equivar, g.equivar]⟩
    id_left := fun _ => Z2TreeHom.ext (fun _ => rfl)
    id_right := fun _ => Z2TreeHom.ext (fun _ => rfl)
    comp_assoc := fun _ _ _ => Z2TreeHom.ext (fun _ => rfl)
  }
  term := {
    pred := fun t => t = Tree.leaf
    act := fun x => x
    act_invol := fun _ => rfl
  }
  toTerm := fun _ => ⟨fun _ => ⟨Tree.leaf, rfl⟩, fun _ => rfl⟩
  toTerm_unique := fun f g => Z2TreeHom.ext (fun x => Subtype.ext ((f.fn x).2.trans (g.fn x).2.symm))
  pb := z2Pb
  pbProj1 := z2PbProj1
  pbProj2 := z2PbProj2
  pbComm := fun _ _ => Z2TreeHom.ext (fun ⟨t, ht⟩ => match t, ht with | Tree.node _ _, ⟨_, _, h⟩ => h)
  pbLift := fun _ _ p q h =>
    ⟨fun w => ⟨Tree.node (p.fn w).1 (q.fn w).1,
               ⟨(p.fn w).2, (q.fn w).2, congrFun (congrArg Z2TreeHom.fn h) w⟩⟩,
     fun w => by
       apply Subtype.ext
       dsimp only [z2Pb]
       rw [congrArg Subtype.val (p.equivar w), congrArg Subtype.val (q.equivar w)]⟩
  pbLift_proj1 := fun _ _ _ _ _ => Z2TreeHom.ext (fun _ => rfl)
  pbLift_proj2 := fun _ _ _ _ _ => Z2TreeHom.ext (fun _ => rfl)
  pbLift_unique := fun _ _ u v h1 h2 =>
    Z2TreeHom.ext (fun w => by
      have hu := (u.fn w).2
      have hv := (v.fn w).2
      rcases htu : (u.fn w).1 with _ | ⟨au, bu⟩
      · rw [htu] at hu; exact False.elim hu
      · rcases htv : (v.fn w).1 with _ | ⟨av, bv⟩
        · rw [htv] at hv; exact False.elim hv
        · have h1w := congrFun (congrArg Z2TreeHom.fn h1) w
          have h2w := congrFun (congrArg Z2TreeHom.fn h2) w
          have hu' : u.fn w = ⟨Tree.node au bu, by rw [← htu]; exact hu⟩ := Subtype.ext htu
          have hv' : v.fn w = ⟨Tree.node av bv, by rw [← htv]; exact hv⟩ := Subtype.ext htv
          dsimp only at h1w h2w
          rw [hu', hv'] at h1w h2w
          have ha : au = av := congrArg Subtype.val h1w
          have hb : bu = bv := congrArg Subtype.val h2w
          exact Subtype.ext (by rw [htu, htv, ha, hb]))

private def swapPred (t : Tree) : Prop :=
  ∃ p : Bool × Bool, t = encPair p

private def decBoolTree (t : Tree) : Bool :=
  match t with
  | Tree.leaf => false
  | Tree.node _ _ => true

private def decPairTree (t : Tree) : Bool × Bool :=
  match t with
  | Tree.leaf => (false, false)
  | Tree.node a b => (decBoolTree a, decBoolTree b)

private theorem decPair_encPair (p : Bool × Bool) : decPairTree (encPair p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem encPair_decPair (t : Tree) (ht : swapPred t) : encPair (decPairTree t) = t := by
  rcases ht with ⟨p, rfl⟩
  rw [decPair_encPair]

private def swapZ2Set : Z2TreeSet where
  pred := swapPred
  act := fun x =>
    let p := decPairTree x.1
    ⟨encPair (p.2, p.1), ⟨(p.2, p.1), rfl⟩⟩
  act_invol := fun ⟨t, ht⟩ => by
    apply Subtype.ext
    dsimp only
    rw [decPair_encPair]
    exact encPair_decPair t ht

private theorem bool_xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private def swapZ2Module : BeckTangentFiber Z2SetCat Z2SetCat.term where
  carrier := ⟨swapZ2Set, Z2SetCat.toTerm swapZ2Set⟩
  zero :=
    ⟨⟨fun _ => ⟨encPair (false, false), ⟨(false, false), rfl⟩⟩, fun _ => rfl⟩,
     Z2SetCat.toTerm_unique _ _⟩
  add :=
    ⟨⟨fun ⟨t, ht⟩ =>
        match t, ht with
        | Tree.node a b, _ =>
          let pa := decPairTree a
          let pb := decPairTree b
          ⟨encPair (Bool.xor pa.1 pb.1, Bool.xor pa.2 pb.2),
           ⟨(Bool.xor pa.1 pb.1, Bool.xor pa.2 pb.2), rfl⟩⟩,
      fun ⟨t, ht⟩ =>
        match t, ht with
        | Tree.node a b, ht => by
          rcases ht with ⟨⟨pa, hpa⟩, ⟨pb, hpb⟩, _⟩
          subst hpa; subst hpb
          apply Subtype.ext
          dsimp only [binProd, sliceLexCat, Z2SetCat, z2Pb, swapZ2Set]
          rw [decPair_encPair, decPair_encPair, decPair_encPair, decPair_encPair, decPair_encPair]⟩,
     Z2SetCat.toTerm_unique _ _⟩
  inv := ⟨⟨fun x => x, fun _ => rfl⟩, Z2SetCat.toTerm_unique _ _⟩
  add_assoc := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply Z2TreeHom.ext
    rintro ⟨t, ht⟩
    rcases t with _ | ⟨t12, t3⟩
    · exact False.elim ht
    · rcases ht with ⟨ht12, ⟨⟨c1, c2⟩, hc⟩, _⟩
      rcases t12 with _ | ⟨t1, t2⟩
      · exact False.elim ht12
      · rcases ht12 with ⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩, _⟩
        subst ha; subst hb; subst hc
        apply Subtype.ext
        dsimp only [Z2SetCat, binProd, prodPair, prodProj1, prodProj2, z2PbProj1, z2PbProj2]
        rw [decPair_encPair, decPair_encPair, decPair_encPair, decPair_encPair, decPair_encPair,
            bool_xor_assoc, bool_xor_assoc]
  add_zero_left := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply Z2TreeHom.ext
    rintro ⟨t, ht⟩
    rcases ht with ⟨⟨a, b⟩, rfl⟩
    apply Subtype.ext
    cases a <;> cases b <;> rfl
  add_zero_right := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply Z2TreeHom.ext
    rintro ⟨t, ht⟩
    rcases ht with ⟨⟨a, b⟩, rfl⟩
    apply Subtype.ext
    cases a <;> cases b <;> rfl
  add_inv_left := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply Z2TreeHom.ext
    rintro ⟨t, ht⟩
    rcases ht with ⟨⟨a, b⟩, rfl⟩
    apply Subtype.ext
    cases a <;> cases b <;> rfl
  add_comm := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    apply Z2TreeHom.ext
    rintro ⟨t, ht⟩
    rcases t with _ | ⟨t1, t2⟩
    · exact False.elim ht
    · rcases ht with ⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩, _⟩
      subst ha; subst hb
      apply Subtype.ext
      dsimp only [Z2SetCat, binProd, prodPair, prodProj1, prodProj2, z2PbProj1, z2PbProj2]
      rw [decPair_encPair, decPair_encPair, bool_xor_comm b1 a1, bool_xor_comm b2 a2]

private theorem swapZ2Module_witness :
    (∃ σ : Z2SetCat.toCat.Hom swapZ2Module.carrier.dom swapZ2Module.carrier.dom,
      σ ≠ Z2SetCat.toCat.id swapZ2Module.carrier.dom) ∧
    ¬ Nonempty (AbGroupIso swapZ2Module (ZeroAbGroup (sliceLexCat Z2SetCat Z2SetCat.term))) := by
  constructor
  · refine ⟨⟨swapZ2Set.act, fun _ => rfl⟩, ?_⟩
    intro h
    have h' := congrArg Subtype.val
      (congrFun (congrArg Z2TreeHom.fn h) ⟨encPair (true, false), ⟨(true, false), rfl⟩⟩)
    cases h'
  · rintro ⟨iso⟩
    have hl : ∀ x : Subtype swapZ2Set.pred,
        iso.invHom.hom.hom.fn (iso.toHom.hom.hom.fn x) = x :=
      fun x => congrFun (congrArg (fun k => k.hom.fn) iso.left_inv) x
    let x1 : Subtype swapZ2Set.pred := ⟨encPair (true, false), ⟨(true, false), rfl⟩⟩
    let x2 : Subtype swapZ2Set.pred := ⟨encPair (false, false), ⟨(false, false), rfl⟩⟩
    have h1 := hl x1
    have h2 := hl x2
    have hu : iso.toHom.hom.hom.fn x1 = iso.toHom.hom.hom.fn x2 :=
      Subtype.ext ((iso.toHom.hom.hom.fn x1).2.trans (iso.toHom.hom.hom.fn x2).2.symm)
    rw [hu] at h1
    have h3 : x1.1 = x2.1 := congrArg Subtype.val (h1.symm.trans h2)
    cases h3

private def SetLexCat : LexCat where
  toCat := {
    Obj := Tree → Prop
    Hom := fun X Y => Subtype X → Subtype Y
    id := fun _ x => x
    comp := fun f g x => g (f x)
    id_left := fun _ => rfl
    id_right := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl
  }
  term := fun t => t = Tree.leaf
  toTerm := fun _ _ => ⟨Tree.leaf, rfl⟩
  toTerm_unique := fun f g => funext (fun x => Subtype.ext ((f x).2.trans (g x).2.symm))
  pb := fun {X Y _} f g t => match t with
    | Tree.leaf => False
    | Tree.node a b => ∃ (hx : X a) (hy : Y b), f ⟨a, hx⟩ = g ⟨b, hy⟩
  pbProj1 := fun _ _ ⟨t, ht⟩ => match t, ht with | Tree.node a _, ht => ⟨a, by rcases ht with ⟨hx, _, _⟩; exact hx⟩
  pbProj2 := fun _ _ ⟨t, ht⟩ => match t, ht with | Tree.node _ b, ht => ⟨b, by rcases ht with ⟨_, hy, _⟩; exact hy⟩
  pbComm := fun _ _ => funext (fun ⟨t, ht⟩ => match t, ht with | Tree.node _ _, ⟨_, _, h⟩ => h)
  pbLift := fun _ _ p q h w =>
    ⟨Tree.node (p w).1 (q w).1, ⟨(p w).2, (q w).2, congrFun h w⟩⟩
  pbLift_proj1 := fun _ _ _ _ _ => rfl
  pbLift_proj2 := fun _ _ _ _ _ => rfl
  pbLift_unique := fun _ _ u v h1 h2 =>
    funext (fun w => by
      have hu := (u w).2
      have hv := (v w).2
      rcases htu : (u w).1 with _ | ⟨au, bu⟩
      · rw [htu] at hu; exact False.elim hu
      · rcases htv : (v w).1 with _ | ⟨av, bv⟩
        · rw [htv] at hv; exact False.elim hv
        · have h1w := congrFun h1 w
          have h2w := congrFun h2 w
          have hu' : u w = ⟨Tree.node au bu, by rw [← htu]; exact hu⟩ := Subtype.ext htu
          have hv' : v w = ⟨Tree.node av bv, by rw [← htv]; exact hv⟩ := Subtype.ext htv
          dsimp only at h1w h2w
          rw [hu', hv'] at h1w h2w
          have ha : au = av := congrArg Subtype.val h1w
          have hb : bu = bv := congrArg Subtype.val h2w
          exact Subtype.ext (by rw [htu, htv, ha, hb]))

private def boolPred (t : Tree) : Prop :=
  ∃ b : Bool, t = encBool b

private def boolSetAbGroup : BeckTangentFiber SetLexCat SetLexCat.term where
  carrier := ⟨boolPred, SetLexCat.toTerm boolPred⟩
  zero := ⟨fun _ => ⟨encBool false, ⟨false, rfl⟩⟩, SetLexCat.toTerm_unique _ _⟩
  add :=
    ⟨fun ⟨t, ht⟩ =>
       match t, ht with
       | Tree.node a b, _ =>
         ⟨encBool (Bool.xor (decBoolTree a) (decBoolTree b)),
          ⟨Bool.xor (decBoolTree a) (decBoolTree b), rfl⟩⟩,
     SetLexCat.toTerm_unique _ _⟩
  inv := ⟨fun x => x, SetLexCat.toTerm_unique _ _⟩
  add_assoc := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨t, ht⟩
    rcases t with _ | ⟨t12, t3⟩
    · exact False.elim ht
    · rcases ht with ⟨ht12, ⟨c, hc⟩, _⟩
      rcases t12 with _ | ⟨t1, t2⟩
      · exact False.elim ht12
      · rcases ht12 with ⟨⟨a, ha⟩, ⟨b, hb⟩, _⟩
        subst ha; subst hb; subst hc
        apply Subtype.ext
        cases a <;> cases b <;> cases c <;> rfl
  add_zero_left := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨t, ht⟩
    rcases ht with ⟨a, rfl⟩
    apply Subtype.ext
    cases a <;> rfl
  add_zero_right := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨t, ht⟩
    rcases ht with ⟨a, rfl⟩
    apply Subtype.ext
    cases a <;> rfl
  add_inv_left := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨t, ht⟩
    rcases ht with ⟨a, rfl⟩
    apply Subtype.ext
    cases a <;> rfl
  add_comm := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨t, ht⟩
    rcases t with _ | ⟨t1, t2⟩
    · exact False.elim ht
    · rcases ht with ⟨⟨a, ha⟩, ⟨b, hb⟩, _⟩
      subst ha; subst hb
      apply Subtype.ext
      cases a <;> cases b <;> rfl

private theorem setLexCat_witness :
    (∃ (X Y : SetLexCat.toCat.Obj) (h : SetLexCat.toCat.Hom X Y),
      ¬ ∃ g : SetLexCat.toCat.Hom Y X,
        SetLexCat.toCat.comp h g = SetLexCat.toCat.id X ∧
        SetLexCat.toCat.comp g h = SetLexCat.toCat.id Y) ∧
    (∃ E : BeckTangentFiber SetLexCat SetLexCat.term,
      ¬ Nonempty (AbGroupIso E (ZeroAbGroup (sliceLexCat SetLexCat SetLexCat.term)))) := by
  let b1 : Subtype boolPred := ⟨encBool true, ⟨true, rfl⟩⟩
  let b0 : Subtype boolPred := ⟨encBool false, ⟨false, rfl⟩⟩
  constructor
  · refine ⟨boolPred, SetLexCat.term, SetLexCat.toTerm boolPred, ?_⟩
    rintro ⟨g, hl, _⟩
    have h1 : g ⟨Tree.leaf, rfl⟩ = b1 := congrFun hl b1
    have h2 : g ⟨Tree.leaf, rfl⟩ = b0 := congrFun hl b0
    have h3 : b1.1 = b0.1 := congrArg Subtype.val (h1.symm.trans h2)
    cases h3
  · refine ⟨boolSetAbGroup, ?_⟩
    rintro ⟨iso⟩
    have hl : ∀ x : Subtype boolPred, iso.invHom.hom.hom (iso.toHom.hom.hom x) = x :=
      fun x => congrFun (congrArg SliceHom.hom iso.left_inv) x
    have h1 := hl b1
    have h2 := hl b0
    have hu : iso.toHom.hom.hom b1 = iso.toHom.hom.hom b0 :=
      Subtype.ext ((iso.toHom.hom.hom b1).2.trans (iso.toHom.hom.hom b0).2.symm)
    rw [hu] at h1
    have h3 : b1.1 = b0.1 := congrArg Subtype.val (h1.symm.trans h2)
    cases h3

end OMA.P_mo_432572

theorem OMA.solution : type_of% @OMA.S_mo_432572.main :=
  ⟨OMA.P_mo_432572.part1a_eval,
   OMA.P_mo_432572.part1b_basechange,
   OMA.P_mo_432572.groupoid_slice_collapse,
   ⟨OMA.P_mo_432572.Z2SetCat, OMA.P_mo_432572.Z2TorsorGroupoid,
    ⟨(), true, by intro h; cases h⟩,
    OMA.P_mo_432572.groupoid_slice_collapse OMA.P_mo_432572.Z2TorsorGroupoid,
    ⟨OMA.P_mo_432572.swapZ2Module, OMA.P_mo_432572.swapZ2Module_witness⟩⟩,
   ⟨OMA.P_mo_432572.SetLexCat, OMA.P_mo_432572.setLexCat_witness⟩⟩
