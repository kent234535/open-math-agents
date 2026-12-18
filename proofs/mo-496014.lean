import OMAStatements.S_mo_496014

open OMA.S_mo_496014

/-!
# Proof of MathOverflow 496014: Colimits in Segal Spaces (Flagged Categories)

All helpers are `private` and constructively proved without `Classical.choice`.
-/

private lemma catIso_ext {C : SmallCat} {x y : C.Obj} {i₁ i₂ : CatIso C x y}
    (h1 : i₁.toFun = i₂.toFun) (h2 : i₁.invFun = i₂.invFun) : i₁ = i₂ := by
  cases i₁
  cases i₂
  cases h1
  cases h2
  rfl

private def catIsoId (C : SmallCat) (x : C.Obj) : CatIso C x x where
  toFun := C.id x
  invFun := C.id x
  left_inv := C.id_comp (C.id x)
  right_inv := C.id_comp (C.id x)

private def catIsoComp (C : SmallCat) {x y z : C.Obj}
    (g : CatIso C y z) (f : CatIso C x y) : CatIso C x z where
  toFun := C.comp g.toFun f.toFun
  invFun := C.comp f.invFun g.invFun
  left_inv := by
    rw [C.assoc, ← C.assoc g.invFun g.toFun f.toFun, g.left_inv, C.id_comp, f.left_inv]
  right_inv := by
    rw [C.assoc, ← C.assoc f.toFun f.invFun g.invFun, f.right_inv, C.id_comp, g.right_inv]

private def catIsoInv (C : SmallCat) {x y : C.Obj} (f : CatIso C x y) : CatIso C y x where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

private lemma cocone_ext {J C : SmallCat} {D : Functor J C} {x : C.Obj}
    {c₁ c₂ : Cocone D x} (h : ∀ j : J.Obj, c₁.leg j = c₂.leg j) : c₁ = c₂ := by
  cases c₁ with
  | mk l₁ _ =>
    cases c₂ with
    | mk l₂ _ =>
      have hfun : l₁ = l₂ := funext h
      subst hfun
      rfl

private lemma coconePostcomp_comp {J C : SmallCat} {D : Functor J C} {x y z : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) (c : Cocone D x) :
    coconePostcomp (C.comp g f) c = coconePostcomp g (coconePostcomp f c) := by
  apply cocone_ext
  intro j
  exact C.assoc g f (c.leg j)

private lemma coconePostcomp_id {J C : SmallCat} {D : Functor J C} {x : C.Obj}
    (c : Cocone D x) : coconePostcomp (C.id x) c = c := by
  apply cocone_ext
  intro j
  exact C.id_comp (c.leg j)

private def yoneda_repNatIso_to_iso {C : SmallCat} {x y : C.Obj}
    (α : RepNatIso C x y) : CatIso C x y where
  toFun := α.invFun y (C.id y)
  invFun := α.toFun x (C.id x)
  left_inv := by
    rw [← α.nat_inv (α.toFun x (C.id x)) (C.id y), C.comp_id, α.left_inv]
  right_inv := by
    rw [← α.nat_to (α.invFun y (C.id y)) (C.id x), C.comp_id, α.right_inv]

private lemma weakColimit_unique_weakIso (F : FlaggedCat) (J : SmallCat) (D : Functor J F.C)
    (a b : F.G.toCat.Obj) (ha : IsWeakColimit F D a) (hb : IsWeakColimit F D b) :
    WeakIso F a b := by
  rcases ha with ⟨c₁, h₁⟩
  rcases hb with ⟨c₂, h₂⟩
  rcases h₁ (F.flag.obj b) with ⟨inv₁b, _, h₁bR⟩
  rcases h₂ (F.flag.obj a) with ⟨inv₂a, _, h₂aR⟩
  rcases h₁ (F.flag.obj a) with ⟨inv₁a, h₁aL, _⟩
  rcases h₂ (F.flag.obj b) with ⟨inv₂b, h₂bL, _⟩
  let f : F.C.Hom (F.flag.obj a) (F.flag.obj b) := inv₁b c₂
  let g : F.C.Hom (F.flag.obj b) (F.flag.obj a) := inv₂a c₁
  have hf : coconePostcomp f c₁ = c₂ := h₁bR c₂
  have hg : coconePostcomp g c₂ = c₁ := h₂aR c₁
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
  }⟩
  · have hcomp : coconePostcomp (F.C.comp g f) c₁ = coconePostcomp (F.C.id (F.flag.obj a)) c₁ := by
      rw [coconePostcomp_comp, hf, hg, coconePostcomp_id]
    have hinv := congrArg inv₁a hcomp
    rw [h₁aL, h₁aL] at hinv
    exact hinv
  · have hcomp : coconePostcomp (F.C.comp f g) c₂ = coconePostcomp (F.C.id (F.flag.obj b)) c₂ := by
      rw [coconePostcomp_comp, hg, hf, coconePostcomp_id]
    have hinv := congrArg inv₂b hcomp
    rw [h₂bL, h₂bL] at hinv
    exact hinv

private def constOneDiagram (C : SmallCat) (x : C.Obj) : Functor terminalCat C where
  obj := fun _ => x
  map := fun _ => C.id x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp (C.id x)).symm

private lemma weakColimit_constOne_of_iso (F : FlaggedCat) (a b : F.G.toCat.Obj)
    (iso : CatIso F.C (F.flag.obj a) (F.flag.obj b)) :
    IsWeakColimit F (constOneDiagram F.C (F.flag.obj a)) b := by
  refine ⟨{
    leg := fun _ => iso.toFun
    comm := fun _ => F.C.comp_id iso.toFun
  }, fun x => ?_⟩
  refine ⟨fun c' => F.C.comp (c'.leg ()) iso.invFun, fun h => ?_, fun c' => ?_⟩
  · exact (F.C.assoc h iso.toFun iso.invFun).trans
      ((congrArg (F.C.comp h) iso.right_inv).trans (F.C.comp_id h))
  · apply cocone_ext
    intro u
    cases u
    exact (F.C.assoc (c'.leg ()) iso.invFun iso.toFun).trans
      ((congrArg (F.C.comp (c'.leg ())) iso.left_inv).trans (F.C.comp_id (c'.leg ())))

private lemma strongUniqueColimits_iff_weak_imp_strong (F : FlaggedCat) :
    HasStrongUniqueColimits F ↔ (∀ a b : F.G.toCat.Obj, WeakIso F a b → StrongIso F a b) := by
  constructor
  · intro hU a b hw
    rcases hw with ⟨iso⟩
    have ha : IsWeakColimit F (constOneDiagram F.C (F.flag.obj a)) a :=
      weakColimit_constOne_of_iso F a a (catIsoId F.C (F.flag.obj a))
    have hb : IsWeakColimit F (constOneDiagram F.C (F.flag.obj a)) b :=
      weakColimit_constOne_of_iso F a b iso
    exact hU terminalCat (constOneDiagram F.C (F.flag.obj a)) a b ha hb
  · intro hWS J D a b ha hb
    exact hWS a b (weakColimit_unique_weakIso F J D a b ha hb)

private lemma complete_properties (F : FlaggedCat) (hComp : IsComplete F) :
    (∀ a b : F.G.toCat.Obj, StrongIso F a b ↔ WeakIso F a b) ∧
    HasStrongUniqueColimits F := by
  have hIff : ∀ a b : F.G.toCat.Obj, StrongIso F a b ↔ WeakIso F a b := by
    intro a b
    constructor
    · intro ⟨u⟩
      exact ⟨flagOnIso F u⟩
    · intro ⟨iso⟩
      rcases hComp a b with ⟨inv, _, _⟩
      exact ⟨inv iso⟩
  refine ⟨hIff, ?_⟩
  exact (strongUniqueColimits_iff_weak_imp_strong F).2 (fun a b hw => (hIff a b).2 hw)

private def coreGroupoid (C : SmallCat) : Groupoid where
  toCat := {
    Obj := C.Obj
    Hom := fun x y => CatIso C x y
    id := fun x => catIsoId C x
    comp := fun g f => catIsoComp C g f
    id_comp := fun f => catIso_ext (C.id_comp f.toFun) (C.comp_id f.invFun)
    comp_id := fun f => catIso_ext (C.comp_id f.toFun) (C.id_comp f.invFun)
    assoc := fun h g f => catIso_ext (C.assoc h.toFun g.toFun f.toFun)
      (C.assoc f.invFun g.invFun h.invFun).symm
  }
  inv := fun f => catIsoInv C f
  inv_comp := fun f => catIso_ext f.left_inv f.left_inv
  comp_inv := fun f => catIso_ext f.right_inv f.right_inv

private def coreCompletion (F : FlaggedCat) : FlaggedCat where
  G := coreGroupoid F.C
  C := F.C
  flag := {
    obj := fun x => x
    map := fun iso => iso.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  essSurj := fun x => ⟨x, ⟨catIsoId F.C x⟩⟩

private lemma coreCompletion_isComplete (F : FlaggedCat) : IsComplete (coreCompletion F) := by
  intro a b
  refine ⟨fun iso => iso, fun iso => ?_, fun iso => ?_⟩
  · exact catIso_ext rfl rfl
  · exact catIso_ext rfl rfl

private def coreCompletionMor (F : FlaggedCat) : FlaggedMor F (coreCompletion F) where
  onG := {
    obj := fun a => F.flag.obj a
    map := fun u => flagOnIso F u
    map_id := fun a => by
      apply catIso_ext
      · exact F.flag.map_id a
      · have hinv : F.G.inv (F.G.toCat.id a) = F.G.toCat.id a := by
          have h := F.G.comp_inv (F.G.toCat.id a)
          rw [F.G.toCat.id_comp] at h
          exact h
        dsimp only [flagOnIso, coreCompletion, coreGroupoid, catIsoId]
        rw [hinv, F.flag.map_id]
    map_comp := fun {a b c} v u => by
      apply catIso_ext
      · exact F.flag.map_comp v u
      · have hinv : F.G.inv (F.G.toCat.comp v u) = F.G.toCat.comp (F.G.inv u) (F.G.inv v) := by
          have h1 : F.G.toCat.comp (F.G.toCat.comp (F.G.inv u) (F.G.inv v))
              (F.G.toCat.comp v u) = F.G.toCat.id a := by
            rw [F.G.toCat.assoc, ← F.G.toCat.assoc (F.G.inv v) v u,
                F.G.inv_comp, F.G.toCat.id_comp, F.G.inv_comp]
          have h2 := congrArg (fun k => F.G.toCat.comp k (F.G.inv (F.G.toCat.comp v u))) h1
          rw [F.G.toCat.assoc, F.G.comp_inv, F.G.toCat.comp_id, F.G.toCat.id_comp] at h2
          exact h2.symm
        dsimp only [flagOnIso, coreCompletion, coreGroupoid, catIsoComp]
        rw [hinv, F.flag.map_comp]
  }
  onC := {
    obj := fun x => x
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun _ => rfl

private lemma coreCompletionMor_isDKEquiv (F : FlaggedCat) :
    IsDKEquiv (coreCompletionMor F) := by
  refine ⟨fun x => ⟨x, ⟨catIsoId F.C x⟩⟩, fun x y => ?_⟩
  exact ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩

private lemma nonComplete_weakColimit_empty (a : Bool) :
    IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) a := by
  refine ⟨{
    leg := fun j => Empty.elim j
    comm := fun {j₁ _} _ => Empty.elim j₁
  }, fun x => ?_⟩
  refine ⟨fun _ => (), fun h => ?_, fun c' => ?_⟩
  · cases h
    rfl
  · apply cocone_ext
    intro j
    exact Empty.elim j

private lemma nonComplete_weakIso : WeakIso nonCompleteFlagged false true :=
  ⟨{
    toFun := ()
    invFun := ()
    left_inv := rfl
    right_inv := rfl
  }⟩

private lemma nonComplete_not_strongIso : ¬ StrongIso nonCompleteFlagged false true := by
  intro ⟨⟨h⟩⟩
  exact Bool.noConfusion h

theorem OMA.solution : type_of% @OMA.S_mo_496014.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F a b ⟨α⟩
    exact ⟨yoneda_repNatIso_to_iso α⟩
  · exact weakColimit_unique_weakIso
  · exact strongUniqueColimits_iff_weak_imp_strong
  · exact complete_properties
  · intro F P hInv hUniq a b ha hw
    exact hUniq a b ha ((hInv a b hw).1 ha)
  · intro F
    have hComp := coreCompletion_isComplete F
    have hProp := complete_properties (coreCompletion F) hComp
    exact ⟨coreCompletion F, coreCompletionMor F, hComp,
      coreCompletionMor_isDKEquiv F, hProp.1, hProp.2⟩
  · refine ⟨?_, ?_, nonComplete_weakColimit_empty false,
      nonComplete_weakColimit_empty true, nonComplete_weakIso, nonComplete_not_strongIso⟩
    · intro hComp
      have hWS := (complete_properties nonCompleteFlagged hComp).1 false true
      exact nonComplete_not_strongIso (hWS.2 nonComplete_weakIso)
    · intro hU
      exact nonComplete_not_strongIso
        (hU emptyCat (emptyDiagram terminalCat) false true
          (nonComplete_weakColimit_empty false) (nonComplete_weakColimit_empty true))
