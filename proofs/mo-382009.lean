import OMAStatements.S_mo_382009

namespace OMA.S_mo_382009

/-!
Complete constructive first-principles proof for MathOverflow 382009.
Zero `Classical.choice`; all helper definitions and lemmas are `private`.
-/

-- ============================================================================
-- Section 1: Group action algebra and isomorphism combinators
-- ============================================================================

private lemma act_inv_cancel {G X : Type} (A : GroupAct G X) (g : G) (x : X) :
    A.act (A.inv g) (A.act g x) = x := by
  rw [← A.act_mul, A.mul_left_inv, A.act_one]

private lemma act_cancel_inv {G X : Type} (A : GroupAct G X) (g : G) (x : X) :
    A.act g (A.act (A.inv g) x) = x := by
  rw [← A.act_mul, A.mul_right_inv, A.act_one]

private def isoRefl {L : RelLang} {X : Type} (M : StructIn L X) : Iso M M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel _ _ := Iff.rfl

private def isoToAct {G X : Type} (A : GroupAct G X) {L : RelLang} (g : G)
    (M : StructIn L X) : Iso M (actStruct A g M) where
  toFun x := ⟨A.act g x.val, by
    change M.Dom (A.act (A.inv g) (A.act g x.val))
    rw [act_inv_cancel]
    exact x.property⟩
  invFun y := ⟨A.act (A.inv g) y.val, y.property⟩
  left_inv a := by
    apply Subtype.ext
    exact act_inv_cancel A g a.val
  right_inv b := by
    apply Subtype.ext
    exact act_cancel_inv A g b.val
  map_rel r v := by
    change M.interp r (fun i => A.act (A.inv g) (A.act g (v i).val)) ↔
      M.interp r (fun i => (v i).val)
    have hEq : (fun i => A.act (A.inv g) (A.act g (v i).val)) = (fun i => (v i).val) := by
      funext i
      exact act_inv_cancel A g (v i).val
    rw [hEq]

private lemma part1_auto_iso (G X : Type) (A : GroupAct G X) (L : RelLang)
    (M : StructIn L X) :
    IsDefUpToIso A M ∧ (IsDefStruct A M → HasDefCopy A M) :=
  ⟨fun g => ⟨isoToAct A g M⟩, fun hDef => ⟨M, ⟨isoRefl M⟩, hDef⟩⟩

-- ============================================================================
-- Section 2: Equivariant Descent Characterization (Galois Criterion)
-- ============================================================================

private lemma isInvSubset_act_fwd {G X : Type} {A : GroupAct G X} {D' : X → Prop}
    (hInv : IsInvSubset A D') (g : G) {y : X} (hy : D' y) :
    D' (A.act g y) := by
  apply (hInv g (A.act g y)).mp
  rw [act_inv_cancel]
  exact hy

private lemma isDefStruct_implies_equivDescent {G X : Type} {A : GroupAct G X}
    {L : RelLang} {M : StructIn L X} (hCopy : HasDefCopy A M) :
    HasEquivDescent A M := by
  rcases hCopy with ⟨N, ⟨e⟩, hDef⟩
  refine ⟨N.Dom, fun g x => (hDef g).1 x, ?_⟩
  let eBij : Bij { x : X // M.Dom x } { y : X // N.Dom y } :=
    ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩
  let actOnN (g : G) (y : { y : X // N.Dom y }) : { y : X // N.Dom y } :=
    ⟨A.act g y.val, isInvSubset_act_fwd (fun h z => (hDef h).1 z) g y.property⟩
  let invActOnN (g : G) (y : { y : X // N.Dom y }) : { y : X // N.Dom y } :=
    ⟨A.act (A.inv g) y.val, ((hDef g).1 y.val).mpr y.property⟩
  let ρ (g : G) : Iso M M := {
    toFun := fun x => e.invFun (actOnN g (e.toFun x))
    invFun := fun x => e.invFun (invActOnN g (e.toFun x))
    left_inv := fun a => by
      have h1 : e.toFun (e.invFun (actOnN g (e.toFun a))) = actOnN g (e.toFun a) :=
        e.right_inv _
      rw [h1]
      have h2 : invActOnN g (actOnN g (e.toFun a)) = e.toFun a := by
        apply Subtype.ext
        exact act_inv_cancel A g (e.toFun a).val
      rw [h2, e.left_inv]
    right_inv := fun b => by
      have h1 : e.toFun (e.invFun (invActOnN g (e.toFun b))) = invActOnN g (e.toFun b) :=
        e.right_inv _
      rw [h1]
      have h2 : actOnN g (invActOnN g (e.toFun b)) = e.toFun b := by
        apply Subtype.ext
        exact act_cancel_inv A g (e.toFun b).val
      rw [h2, e.left_inv]
    map_rel := fun r v => by
      have h1 := (e.map_rel r (fun i => e.invFun (actOnN g (e.toFun (v i))))).symm
      have hEq1 :
          (fun i => (e.toFun (e.invFun (actOnN g (e.toFun (v i))))).val) =
          (fun i => A.act g (e.toFun (v i)).val) := by
        funext i
        exact congrArg Subtype.val (e.right_inv (actOnN g (e.toFun (v i))))
      rw [hEq1] at h1
      have hDom : ∀ i, N.Dom (A.act g (e.toFun (v i)).val) :=
        fun i => isInvSubset_act_fwd (fun h z => (hDef h).1 z) g (e.toFun (v i)).property
      have h2 := ((hDef g).2 r (fun i => A.act g (e.toFun (v i)).val) hDom).symm
      have hEq2 :
          (fun i => A.act (A.inv g) (A.act g (e.toFun (v i)).val)) =
          (fun i => (e.toFun (v i)).val) := by
        funext i
        exact act_inv_cancel A g (e.toFun (v i)).val
      rw [hEq2] at h2
      exact (h1.trans h2).trans (e.map_rel r v)
  }
  refine ⟨eBij, ρ, fun g x => ?_⟩
  exact congrArg Subtype.val (e.right_inv (actOnN g (e.toFun x)))

private lemma equivDescent_implies_hasDefCopy {G X : Type} {A : GroupAct G X}
    {L : RelLang} {M : StructIn L X} (hDesc : HasEquivDescent A M) :
    HasDefCopy A M := by
  rcases hDesc with ⟨D', hInv, e, ρ, hInter⟩
  let N : StructIn L X := {
    Dom := D'
    interp := fun r v =>
      ∃ h : ∀ i, D' (v i), M.interp r (fun i => (e.invFun ⟨v i, h i⟩).val)
  }
  have hIso : Iso M N := {
    toFun := e.toFun
    invFun := e.invFun
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_rel := fun r v => by
      constructor
      · rintro ⟨h, hm⟩
        have hEq :
            (fun i => (e.invFun ⟨(e.toFun (v i)).val, h i⟩).val) =
            (fun i => (v i).val) := by
          funext i
          exact congrArg Subtype.val (e.left_inv (v i))
        rwa [hEq] at hm
      · intro hm
        refine ⟨fun i => (e.toFun (v i)).property, ?_⟩
        have hEq :
            (fun i => (e.invFun ⟨(e.toFun (v i)).val, (e.toFun (v i)).property⟩).val) =
            (fun i => (v i).val) := by
          funext i
          exact congrArg Subtype.val (e.left_inv (v i))
        rwa [hEq]
  }
  have hDef : IsDefStruct A N := by
    intro g
    refine ⟨hInv g, ?_⟩
    intro k r v hv
    have hv' : ∀ i, D' (A.act (A.inv g) (v i)) := fun i => (hInv g (v i)).mpr (hv i)
    have hInvConj : ∀ i : Fin k,
        e.invFun ⟨A.act (A.inv g) (v i), hv' i⟩ = (ρ g).invFun (e.invFun ⟨v i, hv i⟩) := by
      intro i
      let x := e.invFun ⟨v i, hv i⟩
      have hStep := hInter g ((ρ g).invFun x)
      rw [(ρ g).right_inv x] at hStep
      have hEx : (e.toFun x).val = v i := congrArg Subtype.val (e.right_inv ⟨v i, hv i⟩)
      rw [hEx] at hStep
      have hAct : (e.toFun ((ρ g).invFun x)).val = A.act (A.inv g) (v i) := by
        have := congrArg (A.act (A.inv g)) hStep
        rw [act_inv_cancel] at this
        exact this.symm
      have hSub : e.toFun ((ρ g).invFun x) = ⟨A.act (A.inv g) (v i), hv' i⟩ :=
        Subtype.ext hAct
      rw [← hSub, e.left_inv]
    constructor
    · rintro ⟨_, hm⟩
      refine ⟨hv, ?_⟩
      have hEq :
          (fun i => (e.invFun ⟨A.act (A.inv g) (v i), hv' i⟩).val) =
          (fun i => ((ρ g).invFun (e.invFun ⟨v i, hv i⟩)).val) := by
        funext i
        exact congrArg Subtype.val (hInvConj i)
      rw [hEq] at hm
      have hRel := ((ρ g).map_rel r (fun i => (ρ g).invFun (e.invFun ⟨v i, hv i⟩))).mpr hm
      have hCancel :
          (fun i => ((ρ g).toFun ((ρ g).invFun (e.invFun ⟨v i, hv i⟩))).val) =
          (fun i => (e.invFun ⟨v i, hv i⟩).val) := by
        funext i
        exact congrArg Subtype.val ((ρ g).right_inv _)
      rwa [hCancel] at hRel
    · rintro ⟨_, hm⟩
      refine ⟨hv', ?_⟩
      have hEq :
          (fun i => (e.invFun ⟨A.act (A.inv g) (v i), hv' i⟩).val) =
          (fun i => ((ρ g).invFun (e.invFun ⟨v i, hv i⟩)).val) := by
        funext i
        exact congrArg Subtype.val (hInvConj i)
      rw [hEq]
      have hCancel :
          (fun i => ((ρ g).toFun ((ρ g).invFun (e.invFun ⟨v i, hv i⟩))).val) =
          (fun i => (e.invFun ⟨v i, hv i⟩).val) := by
        funext i
        exact congrArg Subtype.val ((ρ g).right_inv _)
      apply ((ρ g).map_rel r (fun i => (ρ g).invFun (e.invFun ⟨v i, hv i⟩))).mp
      rwa [hCancel]
  exact ⟨N, ⟨hIso⟩, hDef⟩

private lemma part2_equiv_descent (G X : Type) (A : GroupAct G X) (L : RelLang)
    (M : StructIn L X) :
    HasDefCopy A M ↔ HasEquivDescent A M :=
  ⟨isDefStruct_implies_equivDescent, equivDescent_implies_hasDefCopy⟩

-- ============================================================================
-- Section 3: Positive Definable-Subuniverse Copy & Rigid Obstruction Theorems
-- ============================================================================

private lemma embedsInFixed_implies_hasDefCopy (G X : Type) (A : GroupAct G X)
    (L : RelLang) (M : StructIn L X) (hEmb : EmbedsInFixed A M) :
    HasDefCopy A M := by
  rcases hEmb with ⟨D', hFix, ⟨e⟩⟩
  apply equivDescent_implies_hasDefCopy
  refine ⟨D', ?_, e, fun _ => isoRefl M, ?_⟩
  · intro g x
    constructor
    · intro h
      have hEq : A.act g (A.act (A.inv g) x) = A.act (A.inv g) x := hFix _ h g
      rw [act_cancel_inv] at hEq
      rwa [hEq]
    · intro h
      have hEq : A.act (A.inv g) x = x := hFix x h (A.inv g)
      rwa [hEq]
  · intro g x
    exact (hFix (e.toFun x).val (e.toFun x).property g).symm

private lemma rigid_hasDefCopy_iff (G X : Type) (A : GroupAct G X)
    (L : RelLang) (M : StructIn L X) (hRig : IsRigid M) :
    HasDefCopy A M ↔ EmbedsInFixed A M := by
  constructor
  · intro hCopy
    rcases isDefStruct_implies_equivDescent hCopy with ⟨D', _, e, ρ, hInter⟩
    refine ⟨D', ?_, ⟨e⟩⟩
    intro y hy g
    let x := e.invFun ⟨y, hy⟩
    have hStep := hInter g x
    rw [hRig (ρ g) x] at hStep
    have hEx : (e.toFun x).val = y := congrArg Subtype.val (e.right_inv ⟨y, hy⟩)
    rw [hEx] at hStep
    exact hStep.symm
  · exact embedsInFixed_implies_hasDefCopy G X A L M

private lemma part5_trivial_symmetry (G X : Type) (A : GroupAct G X) (L : RelLang)
    (hTriv : ∀ g x, A.act g x = x) (M : StructIn L X) :
    IsDefStruct A M ∧ HasDefCopy A M := by
  have hDef : IsDefStruct A M := by
    intro g
    refine ⟨fun x => by rw [hTriv (A.inv g) x], ?_⟩
    intro k r v _
    have hEq : (fun i => A.act (A.inv g) (v i)) = v := by
      funext i
      exact hTriv (A.inv g) (v i)
    rw [hEq]
  exact ⟨hDef, ⟨M, ⟨isoRefl M⟩, hDef⟩⟩

-- ============================================================================
-- Section 4: Counterexample 1 — Finite rigid 2-element order in Z/2-universe
-- ============================================================================

private def z2ActBool : GroupAct Bool Bool where
  one := false
  mul := xor
  inv g := g
  act g x := xor g x
  mul_one g := by cases g <;> rfl
  one_mul g := by cases g <;> rfl
  mul_assoc g h k := by cases g <;> cases h <;> cases k <;> rfl
  mul_left_inv g := by cases g <;> rfl
  mul_right_inv g := by cases g <;> rfl
  act_one x := by cases x <;> rfl
  act_mul g h x := by cases g <;> cases h <;> cases x <;> rfl

private def edgeLang : RelLang where
  Rel
    | 2 => Unit
    | _ => Empty

private def edgeInterp : ∀ {k : Nat}, edgeLang.Rel k → (Fin k → Bool) → Prop
  | 0 => fun r _ => Empty.elim r
  | 1 => fun r _ => Empty.elim r
  | 2 => fun _ v => v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = true
  | _ + 3 => fun r _ => Empty.elim r

private def edgeStruct : StructIn edgeLang Bool where
  Dom _ := True
  interp := edgeInterp

private lemma edgeStruct_rigid : IsRigid edgeStruct := by
  intro σ x
  have hEdge : edgeStruct.interp (k := 2) ()
      (fun i => (σ.toFun (if i.val = 0 then ⟨false, trivial⟩ else ⟨true, trivial⟩)).val) := by
    apply (σ.map_rel (k := 2) () (fun i =>
      if i.val = 0 then ⟨false, trivial⟩ else ⟨true, trivial⟩)).mpr
    exact ⟨rfl, rfl⟩
  rcases hEdge with ⟨h0, h1⟩
  cases x with
  | mk b hb =>
    cases b with
    | false =>
      apply Subtype.ext
      exact h0
    | true =>
      apply Subtype.ext
      exact h1

private lemma part6_finite_counterexample :
    ∃ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      IsDefUpToIso A M ∧ IsRigid M ∧ ¬ HasDefCopy A M := by
  refine ⟨Bool, Bool, z2ActBool, edgeLang, edgeStruct,
    fun g => ⟨isoToAct z2ActBool g edgeStruct⟩, edgeStruct_rigid, ?_⟩
  intro hCopy
  rcases (rigid_hasDefCopy_iff Bool Bool z2ActBool edgeLang edgeStruct edgeStruct_rigid).mp hCopy
    with ⟨D', hFix, ⟨e⟩⟩
  let y := e.toFun ⟨false, trivial⟩
  have hFixed : z2ActBool.act true y.val = y.val := hFix y.val y.property true
  cases hy : y.val with
  | false =>
    rw [hy] at hFixed
    exact Bool.noConfusion hFixed
  | true =>
    rw [hy] at hFixed
    exact Bool.noConfusion hFixed

-- ============================================================================
-- Section 5: Counterexample 2 — Uncountable Cantor separation over Fix(G) = Nat
-- ============================================================================

private abbrev CantorUniv : Type := Sum Nat (Bool × (Nat → Prop))

private def cantorActFn : Bool → CantorUniv → CantorUniv
  | false, x => x
  | true, Sum.inl n => Sum.inl n
  | true, Sum.inr (b, P) => Sum.inr (!b, P)

private def cantorAct : GroupAct Bool CantorUniv where
  one := false
  mul := xor
  inv g := g
  act := cantorActFn
  mul_one g := by cases g <;> rfl
  one_mul g := by cases g <;> rfl
  mul_assoc g h k := by cases g <;> cases h <;> cases k <;> rfl
  mul_left_inv g := by cases g <;> rfl
  mul_right_inv g := by cases g <;> rfl
  act_one _ := rfl
  act_mul g h x := by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · cases x with
      | inl _ => rfl
      | inr bp =>
        cases bp with
        | mk b P =>
          change Sum.inr (b, P) = Sum.inr (!(!b), P)
          cases b <;> rfl

private lemma cantorAct_fixed_inl (n : Nat) : IsFixed cantorAct (Sum.inl n) := by
  intro g
  cases g <;> rfl

private lemma cantorAct_not_fixed_inr (b : Bool) (P : Nat → Prop) :
    ¬ IsFixed cantorAct (Sum.inr (b, P)) := by
  intro hFix
  have hT := hFix true
  change Sum.inr (!b, P) = Sum.inr (b, P) at hT
  have hB : (!b) = b := congrArg (fun u => match u with | Sum.inl _ => false | Sum.inr (c, _) => c) hT
  cases b <;> exact Bool.noConfusion hB

private lemma cantor_countable_copy (L : RelLang) (M : StructIn L CantorUniv)
    (P : Nat → Prop) (hBij : Nonempty (Bij { x : CantorUniv // M.Dom x } { n : Nat // P n })) :
    HasDefCopy cantorAct M := by
  rcases hBij with ⟨e⟩
  let D' : CantorUniv → Prop := fun x =>
    match x with
    | Sum.inl n => P n
    | Sum.inr _ => False
  apply embedsInFixed_implies_hasDefCopy Bool CantorUniv cantorAct L M
  refine ⟨D', ?_, ⟨{
    toFun := fun x => ⟨Sum.inl (e.toFun x).val, (e.toFun x).property⟩
    invFun := fun y =>
      match y with
      | ⟨Sum.inl n, hn⟩ => e.invFun ⟨n, hn⟩
      | ⟨Sum.inr _, h⟩ => False.elim h
    left_inv := fun a => e.left_inv a
    right_inv := fun b => by
      cases b with
      | mk y hy =>
        cases y with
        | inl n =>
          apply Subtype.ext
          exact congrArg Sum.inl (congrArg Subtype.val (e.right_inv ⟨n, hy⟩))
        | inr _ => exact False.elim hy
  }⟩⟩
  intro y hy
  cases y with
  | inl n => exact cantorAct_fixed_inl n
  | inr _ => exact False.elim hy

private def cantorLang : RelLang where
  Rel
    | 1 => Option Nat
    | _ => Empty

private def cantorInterp : ∀ {k : Nat}, cantorLang.Rel k → (Fin k → CantorUniv) → Prop
  | 0 => fun r _ => Empty.elim r
  | 1 => fun opt v =>
      match opt, v ⟨0, by omega⟩ with
      | none, Sum.inr (b, _) => b = true
      | some n, Sum.inr (_, P) => P n
      | _, Sum.inl _ => False
  | _ + 2 => fun r _ => Empty.elim r

private def cantorDom : CantorUniv → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

private def cantorStruct : StructIn cantorLang CantorUniv where
  Dom := cantorDom
  interp := cantorInterp

private lemma cantorStruct_rigid : IsRigid cantorStruct := by
  intro σ x
  cases x with
  | mk u hu =>
    cases u with
    | inl _ => exact False.elim hu
    | inr bp =>
      cases bp with
      | mk b P =>
        cases hσ : σ.toFun ⟨Sum.inr (b, P), trivial⟩ with
        | mk u' hu' =>
          cases u' with
          | inl _ => exact False.elim hu'
          | inr bp' =>
            cases bp' with
            | mk b' P' =>
              have hNone := σ.map_rel (k := 1) none (fun _ => ⟨Sum.inr (b, P), trivial⟩)
              rw [hσ] at hNone
              have hbEq : b' = b := by
                change (b' = true) ↔ (b = true) at hNone
                cases b <;> cases b'
                · rfl
                · exact False.elim (Bool.noConfusion (hNone.mp rfl))
                · exact False.elim (Bool.noConfusion (hNone.mpr rfl))
                · rfl
              have hPEq : P' = P := by
                funext n
                have hSome := σ.map_rel (k := 1) (some n) (fun _ => ⟨Sum.inr (b, P), trivial⟩)
                rw [hσ] at hSome
                exact propext hSome
              subst hbEq
              subst hPEq
              rfl

private lemma cantorStruct_not_hasDefCopy : ¬ HasDefCopy cantorAct cantorStruct := by
  intro hCopy
  rcases (rigid_hasDefCopy_iff Bool CantorUniv cantorAct cantorLang cantorStruct
    cantorStruct_rigid).mp hCopy with ⟨D', hFix, ⟨e⟩⟩
  let diag : Nat → Prop := fun n =>
    ∀ h : D' (Sum.inl n),
      ¬ (match (e.invFun ⟨Sum.inl n, h⟩).val with
         | Sum.inl _ => False
         | Sum.inr (_, P) => P n)
  let x0 : { x : CantorUniv // cantorStruct.Dom x } := ⟨Sum.inr (true, diag), trivial⟩
  have hFix0 : IsFixed cantorAct (e.toFun x0).val := hFix (e.toFun x0).val (e.toFun x0).property
  cases hy0 : e.toFun x0 with
  | mk y0 hy0Prop =>
    cases y0 with
    | inr bp =>
      cases bp with
      | mk b P =>
        rw [hy0] at hFix0
        exact cantorAct_not_fixed_inr b P hFix0
    | inl n0 =>
      have hInv0 : e.invFun ⟨Sum.inl n0, hy0Prop⟩ = x0 := by
        rw [← hy0]
        exact e.left_inv x0
      have hNotDiag : ¬ diag n0 := by
        intro hD
        have hBad := hD hy0Prop
        rw [hInv0] at hBad
        exact hBad hD
      apply hNotDiag
      intro h
      have hEqH : e.invFun ⟨Sum.inl n0, h⟩ = x0 := hInv0
      rw [hEqH]
      exact hNotDiag

private def emptyLang : RelLang where
  Rel _ := Empty

private def uncountableEqStruct : StructIn emptyLang CantorUniv where
  Dom := cantorDom
  interp r := Empty.elim r

private lemma uncountableEqStruct_hasDefCopy : HasDefCopy cantorAct uncountableEqStruct := by
  refine ⟨uncountableEqStruct, ⟨isoRefl uncountableEqStruct⟩, ?_⟩
  intro g
  refine ⟨fun x => ?_, fun r => Empty.elim r⟩
  cases g
  · rfl
  · cases x with
    | inl _ => rfl
    | inr bp =>
      cases bp
      rfl

private lemma part7_cantor_separation :
    ∃ (G X : Type) (A : GroupAct G X) (ι : Nat → X),
      (∀ n, IsFixed A (ι n)) ∧
      (∀ m n, ι m = ι n → m = n) ∧
      (∀ (L : RelLang) (M : StructIn L X) (P : Nat → Prop),
        Nonempty (Bij { x : X // M.Dom x } { n : Nat // P n }) → HasDefCopy A M) ∧
      (∃ (L₁ : RelLang) (M₁ : StructIn L₁ X) (L₂ : RelLang) (M₂ : StructIn L₂ X),
        (∀ x, M₁.Dom x ↔ M₂.Dom x) ∧
        IsDefUpToIso A M₁ ∧
        IsRigid M₁ ∧
        ¬ HasDefCopy A M₁ ∧
        HasDefCopy A M₂) := by
  refine ⟨Bool, CantorUniv, cantorAct, Sum.inl, cantorAct_fixed_inl,
    fun _ _ h => Sum.inl.inj h, cantor_countable_copy, ?_⟩
  exact ⟨cantorLang, cantorStruct, emptyLang, uncountableEqStruct,
    fun _ => Iff.rfl, fun g => ⟨isoToAct cantorAct g cantorStruct⟩,
    cantorStruct_rigid, cantorStruct_not_hasDefCopy, uncountableEqStruct_hasDefCopy⟩

end OMA.S_mo_382009

open OMA.S_mo_382009

theorem OMA.solution : type_of% @OMA.S_mo_382009.main := by
  refine ⟨part1_auto_iso, part2_equiv_descent, rigid_hasDefCopy_iff,
    embedsInFixed_implies_hasDefCopy, part5_trivial_symmetry,
    part6_finite_counterexample, part7_cantor_separation⟩
