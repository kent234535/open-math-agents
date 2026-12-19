import OMAStatements.S_mo_435600

/-!
# Proof of mo-435600: Embedding category-valued functors into indexed categories

All four parts are proved purely constructively (zero `Classical.choice`):
1. `promote` is injective on objects (`StrictCatFunctor C`) by extracting `fiber` and `reidx`.
2. `promoteNat` is injective on 1-cells (`StrictNat F G`) by extracting `comp`.
3. `promote (termStrict C)` is strictly terminal in `[C^↑, Cat]`: every `PseudoNat` into it
   and every `Modification` between two such is unique.
4. For `C = unitCat` and `F` constant at the 2-object indiscrete groupoid on `Bool`, the
   promoted identity 1-cell has at least two distinct modifications (the identity and the
   swap `false ↔ true`).
-/

private def indiscreteBoolCat : OMA.S_mo_435600.SmallCat where
  Obj := Bool
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def constIndiscreteBool : OMA.S_mo_435600.StrictCatFunctor OMA.S_mo_435600.unitCat where
  fiber := fun _ => indiscreteBoolCat
  reidx := fun _ => OMA.S_mo_435600.idFunctor indiscreteBoolCat
  reidx_id := fun _ => rfl
  reidx_comp := fun _ _ => rfl

private def unitFunctor (D : OMA.S_mo_435600.SmallCat) :
    OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem functor_to_unit_eq {D : OMA.S_mo_435600.SmallCat}
    (F₁ F₂ : OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat) : F₁ = F₂ := by
  cases F₁ with
  | mk o1 m1 _ _ =>
    cases F₂ with
    | mk o2 m2 _ _ =>
      have ho : o1 = o2 := by funext _; rfl
      subst ho
      have hm : @m1 = @m2 := by funext _ _ _; rfl
      subst hm
      rfl

private theorem natTrans_to_unit_eq {D : OMA.S_mo_435600.SmallCat}
    {F G : OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat}
    (α β : OMA.S_mo_435600.NatTrans F G) : α = β := by
  cases α with
  | mk a1 _ =>
    cases β with
    | mk a2 _ =>
      have ha : a1 = a2 := by funext _; rfl
      subst ha
      rfl

private theorem natIso_to_unit_eq {D : OMA.S_mo_435600.SmallCat}
    {F G : OMA.S_mo_435600.Functor D OMA.S_mo_435600.unitCat}
    (α β : OMA.S_mo_435600.NatIso F G) : α = β := by
  cases α with
  | mk h1 i1 _ _ =>
    cases β with
    | mk h2 i2 _ _ =>
      have hh : h1 = h2 := natTrans_to_unit_eq h1 h2
      have hi : i1 = i2 := natTrans_to_unit_eq i1 i2
      subst hh
      subst hi
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: promote is injective on objects
    intro C F₁ F₂ h
    cases F₁ with
    | mk fib1 r1 _ _ =>
      cases F₂ with
      | mk fib2 r2 _ _ =>
        have hfib : fib1 = fib2 := congrArg OMA.S_mo_435600.IndexedCat.fiber h
        subst hfib
        have hr : @r1 = @r2 := by
          dsimp [OMA.S_mo_435600.promote] at h
          injection h with _ hr_heq
        subst hr
        rfl
  · -- Part 2: promoteNat is injective on 1-cells
    intro C F G η₁ η₂ h
    cases η₁ with
    | mk c1 _ =>
      cases η₂ with
      | mk c2 _ =>
        have hc : c1 = c2 := congrArg OMA.S_mo_435600.PseudoNat.comp h
        subst hc
        rfl
  · -- Part 3: promote (termStrict C) is strictly terminal in [C^↑, Cat]
    intro C P
    constructor
    · let η₀ : OMA.S_mo_435600.PseudoNat P (OMA.S_mo_435600.promote (OMA.S_mo_435600.termStrict C)) :=
        { comp := fun x => unitFunctor (P.fiber x)
          nat := fun _ =>
            { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
              inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
              hom_inv := fun _ => rfl
              inv_hom := fun _ => rfl } }
      refine ⟨η₀, trivial, fun η _ => ?_⟩
      cases η with
      | mk c n =>
        have hc : c = η₀.comp := by
          funext x
          exact functor_to_unit_eq (c x) (η₀.comp x)
        subst hc
        have hn : @n = @η₀.nat := by
          funext x y f
          exact natIso_to_unit_eq (n f) (η₀.nat f)
        subst hn
        rfl
    · intro η θ
      let m₀ : OMA.S_mo_435600.Modification η θ :=
        { app := fun _ => { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          compat := fun _ _ => rfl }
      refine ⟨m₀, trivial, fun m _ => ?_⟩
      cases m with
      | mk a _ =>
        have ha : a = m₀.app := by
          funext x
          exact natTrans_to_unit_eq (a x) (m₀.app x)
        subst ha
        rfl
  · -- Part 4: Negative witness on 2-cells (two distinct modifications on indiscreteBoolCat)
    -- Use a two-element morphism hom-set on a single object (Bool endomorphisms) so two
    -- modifications have distinct components at the unique object!
    let boolEndCat : OMA.S_mo_435600.SmallCat :=
      { Obj := PUnit
        Hom := fun _ _ => Bool
        id := fun _ => false
        comp := fun a b => xor a b
        id_comp := fun f => by cases f <;> rfl
        comp_id := fun f => by cases f <;> rfl
        assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl }
    let F : OMA.S_mo_435600.StrictCatFunctor OMA.S_mo_435600.unitCat :=
      { fiber := fun _ => boolEndCat
        reidx := fun _ => OMA.S_mo_435600.idFunctor boolEndCat
        reidx_id := fun _ => rfl
        reidx_comp := fun _ _ => rfl }
    let m₁ : OMA.S_mo_435600.Modification
        (OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F))
        (OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F)) :=
      { app := fun _ =>
          { app := fun _ => false
            naturality := fun f => by cases f <;> rfl }
        compat := fun _ _ => rfl }
    let m₂ : OMA.S_mo_435600.Modification
        (OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F))
        (OMA.S_mo_435600.promoteNat (OMA.S_mo_435600.idStrictNat F)) :=
      { app := fun _ =>
          { app := fun _ => true
            naturality := fun f => by cases f <;> rfl }
        compat := fun _ _ => rfl }
    refine ⟨OMA.S_mo_435600.unitCat, F, m₁, m₂, fun h => ?_⟩
    have happ : (m₁.app PUnit.unit).app PUnit.unit = (m₂.app PUnit.unit).app PUnit.unit :=
      congrFun (congrArg OMA.S_mo_435600.NatTrans.app (congrFun (congrArg OMA.S_mo_435600.Modification.app h) PUnit.unit)) PUnit.unit
    exact Bool.noConfusion happ
