import OMAStatements.S_mo_332759


open OMA.S_mo_332759

namespace Mo332759Proof

/-! ### Part 1: Universal reduction of simplicial colimits to `Δᵒᵖ_{≤ 1}` -/

private theorem simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f with
  | mk tf mf =>
    cases g with
    | mk tg mg =>
      have hfun : tf = tg := funext h
      subst hfun
      rfl

private def constZero (n : Nat) : SimplexHom 0 n where
  toFun _ := ⟨0, Nat.zero_lt_succ n⟩
  mono _ _ _ := Nat.le_refl 0

private def edgeFromZero {n : Nat} (u : SimplexHom 0 n) : SimplexHom 1 n where
  toFun i :=
    match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ n⟩
    | ⟨_ + 1, _⟩ => u.toFun ⟨0, Nat.zero_lt_succ 0⟩
  mono i j hij := by
    cases i with
    | mk iv ih =>
      cases iv with
      | zero => exact Nat.zero_le _
      | succ iv' =>
        cases j with
        | mk jv jh =>
          cases jv with
          | zero => cases hij
          | succ jv' => exact Nat.le_refl _

private theorem edgeFromZero_delta0 {n : Nat} (u : SimplexHom 0 n) :
    SimplexHom.comp (edgeFromZero u) delta0 = u := by
  apply simplexHom_ext
  intro i
  cases i with
  | mk iv ih =>
    cases iv with
    | zero => rfl
    | succ iv' =>
      exfalso
      exact Nat.not_lt_zero iv' (Nat.lt_of_succ_lt_succ ih)

private theorem edgeFromZero_delta1 {n : Nat} (u : SimplexHom 0 n) :
    SimplexHom.comp (edgeFromZero u) delta1 = constZero n := by
  apply simplexHom_ext
  intro i
  cases i with
  | mk iv ih =>
    cases iv with
    | zero => rfl
    | succ iv' =>
      exfalso
      exact Nat.not_lt_zero iv' (Nat.lt_of_succ_lt_succ ih)

private theorem constZero_zero : constZero 0 = SimplexHom.id 0 := by
  apply simplexHom_ext
  intro i
  cases i with
  | mk iv ih =>
    cases iv with
    | zero => rfl
    | succ iv' =>
      exfalso
      exact Nat.not_lt_zero iv' (Nat.lt_of_succ_lt_succ ih)

private theorem fork_vertex_eq {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (f : TruncatedFork X Y) {n : Nat} (u : SimplexHom 0 n) :
    C.comp f.leg0 (X.map u) = C.comp f.leg0 (X.map (constZero n)) := by
  rw [← edgeFromZero_delta0 u, X.map_comp, ← C.comp_assoc, f.coeq, C.comp_assoc,
    ← X.map_comp, edgeFromZero_delta1 u]

private def coconeToFork {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (c : SimplicialCocone X Y) : TruncatedFork X Y where
  leg0 := c.leg 0
  coeq := by rw [c.compat delta0, c.compat delta1]

private def forkToCocone {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (f : TruncatedFork X Y) : SimplicialCocone X Y where
  leg n := C.comp f.leg0 (X.map (constZero n))
  compat {m n} α := by
    rw [C.comp_assoc, ← X.map_comp]
    exact fork_vertex_eq f (SimplexHom.comp α (constZero m))

private theorem forkToCocone_coconeToFork {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (c : SimplicialCocone X Y) : forkToCocone (coconeToFork c) = c := by
  cases c with
  | mk leg compat =>
    have hleg : (fun n => C.comp (leg 0) (X.map (constZero n))) = leg :=
      funext (fun n => compat (constZero n))
    simp only [forkToCocone, coconeToFork]
    congr

private theorem coconeToFork_forkToCocone {C : Cat} {X : SimplicialObj C} {Y : C.Obj}
    (f : TruncatedFork X Y) : coconeToFork (forkToCocone f) = f := by
  cases f with
  | mk leg0 coeq =>
    have h0 : C.comp leg0 (X.map (constZero 0)) = leg0 := by
      rw [constZero_zero, X.map_id, C.comp_id]
    simp only [coconeToFork, forkToCocone]
    congr

/-! ### Part 2: Explicit coend geometric realization `∫^{[n]} Fₙ × Δⁿ ≅ diag(F)` -/

private def coendToDiag (F : SimplicialSSet) : SSetHom (coendRealization F) (diagSSet F) where
  toFun {k} := Quot.lift
    (fun r => (F.face r.coord).toFun r.val)
    (by
      intro a b h
      cases h with
      | step α x β =>
        exact (F.face_comp α β k x).symm)
  natural {m k} γ q := by
    revert q
    refine Quot.ind (fun r => ?_)
    change (F.face (SimplexHom.comp r.coord γ)).toFun ((F.level r.deg).map γ r.val) =
      (F.face γ).toFun ((F.level k).map γ ((F.face r.coord).toFun r.val))
    rw [F.face_comp r.coord γ m, (F.face r.coord).natural γ r.val]

private def diagToCoend (F : SimplicialSSet) : SSetHom (diagSSet F) (coendRealization F) where
  toFun {k} x := Quot.mk (CoendRel F k) ⟨k, x, SimplexHom.id k⟩
  natural {m k} α x := by
    change Quot.mk (CoendRel F m) ⟨m, (F.face α).toFun ((F.level k).map α x), SimplexHom.id m⟩ =
      Quot.mk (CoendRel F m) ⟨k, (F.level k).map α x, SimplexHom.comp (SimplexHom.id k) α⟩
    exact Quot.sound (CoendRel.step α ((F.level k).map α x) (SimplexHom.id m))

private theorem coendToDiag_diagToCoend (F : SimplicialSSet) (k : Nat)
    (x : (diagSSet F).simplex k) :
    (coendToDiag F).toFun ((diagToCoend F).toFun x) = x :=
  F.face_id k k x

private theorem diagToCoend_coendToDiag (F : SimplicialSSet) (k : Nat)
    (y : (coendRealization F).simplex k) :
    (diagToCoend F).toFun ((coendToDiag F).toFun y) = y := by
  revert y
  refine Quot.ind (fun r => ?_)
  cases r with
  | mk deg val coord =>
    exact Quot.sound (CoendRel.step coord val (SimplexHom.id k))

/-! ### Part 3: Bousfield–Kan projective cofibrant replacement & truncated coequalizer -/

private def ssetComp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  toFun x := g.toFun (f.toFun x)
  natural α x := by rw [f.natural α x, g.natural α (f.toFun x)]

private def bkAug (F : SimplicialSSet) : SimplicialSSetHom (bkReplacement F) F where
  comp p := {
    toFun := fun {k} s =>
      (F.face (SimplexHom.comp (s.nerve.mor (Nat.zero_le k)) s.anchor)).toFun s.val
    natural := fun {m k} γ s => by
      cases s with
      | mk nerve anchor val =>
        have h0m : (γ.toFun ⟨0, Nat.zero_lt_succ m⟩).val ≤
            (γ.toFun ⟨m, Nat.lt_succ_self m⟩).val :=
          γ.mono ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.zero_le m)
        have hmk : (γ.toFun ⟨m, Nat.lt_succ_self m⟩).val ≤ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val :=
          Nat.le_of_lt_succ (γ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt
        have h0k : (γ.toFun ⟨0, Nat.zero_lt_succ m⟩).val ≤ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val :=
          Nat.le_trans h0m hmk
        have hcomp1 :
            SimplexHom.comp (nerve.mor h0m) (SimplexHom.comp (nerve.mor hmk) anchor) =
            SimplexHom.comp (nerve.mor h0k) anchor := by
          rw [nerve.mor_comp (l := ⟨k, Nat.lt_succ_self k⟩) h0m hmk]
          rfl
        have hcomp2 :
            SimplexHom.comp (nerve.mor (Nat.zero_le (γ.toFun ⟨0, Nat.zero_lt_succ m⟩).val))
              (nerve.mor h0k) =
            nerve.mor (i := ⟨0, Nat.zero_lt_succ k⟩) (j := ⟨k, Nat.lt_succ_self k⟩) (Nat.zero_le k) :=
          (nerve.mor_comp (i := ⟨0, Nat.zero_lt_succ k⟩) (l := ⟨k, Nat.lt_succ_self k⟩)
            (Nat.zero_le _) h0k).symm
        change (F.face (SimplexHom.comp (nerve.mor h0m)
            (SimplexHom.comp (nerve.mor hmk) anchor))).toFun
              ((F.level _).map γ
                ((F.face (nerve.mor (Nat.zero_le (γ.toFun ⟨0, Nat.zero_lt_succ m⟩).val))).toFun val)) =
          (F.level p).map γ
            ((F.face (SimplexHom.comp (nerve.mor (Nat.zero_le k)) anchor)).toFun val)
        rw [hcomp1, (F.face _).natural γ, ← F.face_comp]
        have hfull :
            SimplexHom.comp (nerve.mor (Nat.zero_le (γ.toFun ⟨0, Nat.zero_lt_succ m⟩).val))
              (SimplexHom.comp (nerve.mor h0k) anchor) =
            SimplexHom.comp (nerve.mor (i := ⟨0, Nat.zero_lt_succ k⟩) (j := ⟨k, Nat.lt_succ_self k⟩) (Nat.zero_le k)) anchor := by
          rw [← hcomp2]
          rfl
        rw [hfull]
  }
  comm {p q} α k s := by
    exact F.face_comp (SimplexHom.comp (s.nerve.mor (Nat.zero_le k)) s.anchor) α k s.val

private def coeqMap {G H : SimplicialSSet} (η : SimplicialSSetHom G H) :
    SSetHom (truncatedCoeq G) (truncatedCoeq H) where
  toFun {k} := Quot.lift
    (fun x => Quot.mk (CoeqRel H k) ((η.comp 0).toFun x))
    (by
      intro a b h
      cases h with
      | step x =>
        rw [η.comm delta0 k x, η.comm delta1 k x]
        exact Quot.sound (CoeqRel.step ((η.comp 1).toFun x)))
  natural {m k} γ q := by
    revert q
    refine Quot.ind (fun x => ?_)
    exact congrArg (Quot.mk (CoeqRel H m)) ((η.comp 0).natural γ x)

private theorem bkRep_anchor_eq (F : SimplicialSSet) {k : Nat}
    (σ : NerveSimplex k) (u : SimplexHom 0 (σ.obj ⟨k, Nat.lt_succ_self k⟩))
    (val : (F.level (σ.obj ⟨0, Nat.zero_lt_succ k⟩)).simplex k) :
    Quot.mk (CoeqRel (bkReplacement F) k) ⟨σ, u, val⟩ =
      Quot.mk (CoeqRel (bkReplacement F) k) ⟨σ, constZero (σ.obj ⟨k, Nat.lt_succ_self k⟩), val⟩ := by
  have h := Quot.sound (CoeqRel.step (G := bkReplacement F) (k := k) ⟨σ, edgeFromZero u, val⟩)
  change Quot.mk (CoeqRel (bkReplacement F) k) ⟨σ, SimplexHom.comp (edgeFromZero u) delta0, val⟩ =
    Quot.mk (CoeqRel (bkReplacement F) k) ⟨σ, SimplexHom.comp (edgeFromZero u) delta1, val⟩ at h
  rw [edgeFromZero_delta0 u, edgeFromZero_delta1 u] at h
  exact h

private def bkCoeqToHocolim (F : SimplicialSSet) :
    SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F) where
  toFun {k} := Quot.lift
    (fun s => ⟨s.nerve, s.val⟩)
    (by
      intro a b h
      cases h with
      | step _ => rfl)
  natural {m k} γ q := by
    revert q
    refine Quot.ind (fun _ => rfl)

private def bkHocolimToCoeq (F : SimplicialSSet) :
    SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)) where
  toFun {k} s :=
    Quot.mk (CoeqRel (bkReplacement F) k)
      ⟨s.nerve, constZero (s.nerve.obj ⟨k, Nat.lt_succ_self k⟩), s.val⟩
  natural {m k} γ s := by
    exact (bkRep_anchor_eq F (s.nerve.reindex γ)
      (SimplexHom.comp
        (s.nerve.mor (Nat.le_of_lt_succ (γ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt))
        (constZero (s.nerve.obj ⟨k, Nat.lt_succ_self k⟩))) _).symm

private theorem bkCoeqToHocolim_bkHocolimToCoeq (F : SimplicialSSet) (k : Nat)
    (x : (bkHocolim F).simplex k) :
    (bkCoeqToHocolim F).toFun ((bkHocolimToCoeq F).toFun x) = x := rfl

private theorem bkHocolimToCoeq_bkCoeqToHocolim (F : SimplicialSSet) (k : Nat)
    (y : (truncatedCoeq (bkReplacement F)).simplex k) :
    (bkHocolimToCoeq F).toFun ((bkCoeqToHocolim F).toFun y) = y := by
  revert y
  refine Quot.ind (fun s => ?_)
  cases s with
  | mk nerve anchor val =>
    exact (bkRep_anchor_eq F nerve anchor val).symm

private def bkCmp (F : SimplicialSSet) : SSetHom (bkHocolim F) (truncatedCoeq F) :=
  ssetComp (coeqMap (bkAug F)) (bkHocolimToCoeq F)

private theorem bkCmp_compat (F : SimplicialSSet) (k : Nat) (s : BKRepSimplex F 0 k) :
    (bkCmp F).toFun ((bkCoeqToHocolim F).toFun (Quot.mk (CoeqRel (bkReplacement F) k) s)) =
      Quot.mk (CoeqRel F k) (((bkAug F).comp 0).toFun s) :=
  congrArg (coeqMap (bkAug F)).toFun
    (bkHocolimToCoeq_bkCoeqToHocolim F k (Quot.mk (CoeqRel (bkReplacement F) k) s))

/-! ### Part 4: Counterexample `B(ℤ/2)` showing naive coequalizer fails -/

private abbrev BZ2Level (p : Nat) : Type :=
  { f : Fin (p + 1) → Bool // f ⟨0, Nat.zero_lt_succ p⟩ = false }

private theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem bool_xor_cancel (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private def bz2Diagram : SimplicialSSet where
  level p := {
    simplex := fun _ => BZ2Level p
    map := fun _ x => x
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl
  }
  face {p q} α := {
    toFun := fun x =>
      ⟨fun i => xor (x.1 (α.toFun i)) (x.1 (α.toFun ⟨0, Nat.zero_lt_succ p⟩)),
        bool_xor_self _⟩
    natural := fun _ _ => rfl
  }
  face_id p _ x := by
    apply Subtype.ext
    funext i
    change xor (x.1 i) (x.1 ⟨0, Nat.zero_lt_succ p⟩) = x.1 i
    rw [x.2, bool_xor_false]
  face_comp g f _ x := by
    apply Subtype.ext
    funext i
    exact (bool_xor_cancel _ _ _).symm

private theorem bz2_level0_eq (a b : BZ2Level 0) : a = b := by
  apply Subtype.ext
  funext i
  cases i with
  | mk iv ih =>
    cases iv with
    | zero => rw [a.2, b.2]
    | succ iv' =>
      exfalso
      exact Nat.not_lt_zero iv' (Nat.lt_of_succ_lt_succ ih)

private theorem bz2_coeq_subsingleton (x y : (truncatedCoeq bz2Diagram).simplex 1) : x = y := by
  revert x y
  refine Quot.ind (fun a => ?_)
  refine Quot.ind (fun b => ?_)
  exact congrArg (Quot.mk (CoeqRel bz2Diagram 1)) (bz2_level0_eq a b)

private def bz2Zero : BZ2Level 1 := ⟨fun _ => false, rfl⟩

private def bz2One : BZ2Level 1 :=
  ⟨fun i => match i with | ⟨0, _⟩ => false | ⟨_ + 1, _⟩ => true, rfl⟩

private theorem bz2Zero_ne_bz2One : bz2Zero ≠ bz2One := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) ⟨1, Nat.lt_succ_self 1⟩
  cases h1

private theorem bz2_coend_nontrivial :
    ∃ u v : (coendRealization bz2Diagram).simplex 1, u ≠ v := by
  refine ⟨(diagToCoend bz2Diagram).toFun (n := 1) bz2Zero,
    (diagToCoend bz2Diagram).toFun (n := 1) bz2One, ?_⟩
  intro h
  have h' := congrArg (coendToDiag bz2Diagram).toFun h
  rw [coendToDiag_diagToCoend bz2Diagram 1 bz2Zero,
    coendToDiag_diagToCoend bz2Diagram 1 bz2One] at h'
  exact bz2Zero_ne_bz2One h'

private def constNerve (n k : Nat) : NerveSimplex k where
  obj _ := n
  mor _ := SimplexHom.id n
  mor_id _ := rfl
  mor_comp _ _ := rfl

private theorem bz2_bk_nontrivial :
    ∃ u v : (truncatedCoeq (bkReplacement bz2Diagram)).simplex 1, u ≠ v := by
  let s0 : (bkHocolim bz2Diagram).simplex 1 := ⟨constNerve 1 1, bz2Zero⟩
  let s1 : (bkHocolim bz2Diagram).simplex 1 := ⟨constNerve 1 1, bz2One⟩
  refine ⟨(bkHocolimToCoeq bz2Diagram).toFun (n := 1) s0,
    (bkHocolimToCoeq bz2Diagram).toFun (n := 1) s1, ?_⟩
  intro h
  have h' : (⟨constNerve 1 1, bz2Zero⟩ : BKSimplex bz2Diagram 1) = ⟨constNerve 1 1, bz2One⟩ :=
    congrArg (bkCoeqToHocolim bz2Diagram).toFun h
  exact bz2Zero_ne_bz2One (by injection h')

end Mo332759Proof

theorem OMA.solution : type_of% @OMA.S_mo_332759.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C X Y
    exact ⟨Mo332759Proof.coconeToFork, Mo332759Proof.forkToCocone,
      fun _ => rfl,
      Mo332759Proof.forkToCocone_coconeToFork,
      Mo332759Proof.coconeToFork_forkToCocone⟩
  · intro F
    exact ⟨Mo332759Proof.coendToDiag F, Mo332759Proof.diagToCoend F,
      Mo332759Proof.coendToDiag_diagToCoend F,
      Mo332759Proof.diagToCoend_coendToDiag F⟩
  · intro F
    exact ⟨Mo332759Proof.bkAug F, Mo332759Proof.bkCoeqToHocolim F,
      Mo332759Proof.bkHocolimToCoeq F, Mo332759Proof.bkCmp F,
      Mo332759Proof.bkCoeqToHocolim_bkHocolimToCoeq F,
      Mo332759Proof.bkHocolimToCoeq_bkCoeqToHocolim F,
      Mo332759Proof.bkCmp_compat F⟩
  · exact ⟨Mo332759Proof.bz2Diagram,
      Mo332759Proof.bz2_coeq_subsingleton,
      Mo332759Proof.bz2_coend_nontrivial,
      Mo332759Proof.bz2_bk_nontrivial⟩

