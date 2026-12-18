import OMAStatements.S_mo_401180

/-!
# Complete Constructive Proof of MathOverflow 401180:
# Classifying spaces of monoidal categories and deloopings

All helper lemmas are `private` and reachable from `OMA.solution`.
The proof is completely constructive (zero `Classical.choice`, depending only on
`[propext, Quot.sound]`).
-/

open OMA.S_mo_401180

/-! ### Section 1: General Group, Word-Evaluation, and Universal-Property Lemmas -/

private theorem group_inv_unique (G : GroupObj) {x y : G.Carrier}
    (h : G.mul x y = G.one) : y = G.inv x := by
  calc y = G.mul G.one y := (G.one_mul y).symm
    _ = G.mul (G.mul (G.inv x) x) y := by rw [G.mul_left_inv]
    _ = G.mul (G.inv x) (G.mul x y) := G.mul_assoc _ _ _
    _ = G.mul (G.inv x) G.one := by rw [h]
    _ = G.inv x := G.mul_one _

private theorem groupHom_map_inv {G H : GroupObj} (g : GroupHom G H) (x : G.Carrier) :
    g.toFun (G.inv x) = H.inv (g.toFun x) := by
  apply group_inv_unique H
  rw [← g.map_mul, G.mul_right_inv, g.map_one]

private def groupHomComp {G H K : GroupObj} (g1 : GroupHom G H) (g2 : GroupHom H K) :
    GroupHom G K where
  toFun := fun x => g2.toFun (g1.toFun x)
  map_one := by rw [g1.map_one, g2.map_one]
  map_mul := fun a b => by rw [g1.map_mul, g2.map_mul]

private def groupHomId (G : GroupObj) : GroupHom G G where
  toFun := fun x => x
  map_one := rfl
  map_mul := fun _ _ => rfl

private theorem groupIso_of_groupCompletions {M : MonoidObj} {G1 G2 : GroupObj}
    {η1 : MonoidHom M G1.toMonoidObj} {η2 : MonoidHom M G2.toMonoidObj}
    (h1 : IsGroupCompletion M G1 η1) (h2 : IsGroupCompletion M G2 η2) :
    Nonempty (GroupIso G1 G2) := by
  rcases h1 G2 η2 with ⟨f12, hf12, _⟩
  rcases h2 G1 η1 with ⟨f21, hf21, _⟩
  rcases h1 G1 η1 with ⟨id1, _, hid1_uniq⟩
  rcases h2 G2 η2 with ⟨id2, _, hid2_uniq⟩
  have hL : ∀ x, (groupHomComp f12 f21).toFun x = (groupHomId G1).toFun x := by
    have hA := hid1_uniq (groupHomComp f12 f21) (fun m => by
      show f21.toFun (f12.toFun (η1.toFun m)) = η1.toFun m
      rw [hf12, hf21])
    have hB := hid1_uniq (groupHomId G1) (fun _ => rfl)
    intro x; exact (hA x).trans (hB x).symm
  have hR : ∀ y, (groupHomComp f21 f12).toFun y = (groupHomId G2).toFun y := by
    have hA := hid2_uniq (groupHomComp f21 f12) (fun m => by
      show f12.toFun (f21.toFun (η2.toFun m)) = η2.toFun m
      rw [hf21, hf12])
    have hB := hid2_uniq (groupHomId G2) (fun _ => rfl)
    intro y; exact (hA y).trans (hB y).symm
  exact ⟨⟨f12, f21, hL, hR⟩⟩

private theorem groupCompletion_transport {M N : MonoidObj} {G : GroupObj}
    {η : MonoidHom M G.toMonoidObj} (iso : MonoidIso M N)
    (hgc : IsGroupCompletion M G η) :
    IsGroupCompletion N G {
      toFun := fun n => η.toFun (iso.invHom.toFun n)
      map_one := by rw [iso.invHom.map_one, η.map_one]
      map_mul := fun a b => by rw [iso.invHom.map_mul, η.map_mul]
    } := by
  intro H f
  let fM : MonoidHom M H.toMonoidObj := {
    toFun := fun m => f.toFun (iso.toHom.toFun m)
    map_one := by rw [iso.toHom.map_one, f.map_one]
    map_mul := fun a b => by rw [iso.toHom.map_mul, f.map_mul]
  }
  rcases hgc H fM with ⟨g, hg, huniq⟩
  refine ⟨g, ?_, ?_⟩
  · intro n
    show g.toFun (η.toFun (iso.invHom.toFun n)) = f.toFun n
    rw [hg (iso.invHom.toFun n)]
    show f.toFun (iso.toHom.toFun (iso.invHom.toFun n)) = f.toFun n
    rw [iso.right_inv]
  · intro g' hg'
    apply huniq g'
    intro m
    have := hg' (iso.toHom.toFun m)
    simpa [iso.left_inv] using this

private def evalWord {α : Type} (H : GroupObj) (f : α → H.Carrier) :
    List (SignedGen α) → H.Carrier
  | [] => H.one
  | SignedGen.pos a :: rest => H.mul (f a) (evalWord H f rest)
  | SignedGen.neg a :: rest => H.mul (H.inv (f a)) (evalWord H f rest)

private theorem evalWord_append {α : Type} (H : GroupObj) (f : α → H.Carrier)
    (u v : List (SignedGen α)) :
    evalWord H f (u ++ v) = H.mul (evalWord H f u) (evalWord H f v) := by
  induction u with
  | nil =>
    change evalWord H f v = H.mul H.one (evalWord H f v)
    exact (H.one_mul _).symm
  | cons g rest ih =>
    cases g with
    | pos a =>
      change H.mul (f a) (evalWord H f (rest ++ v)) =
        H.mul (H.mul (f a) (evalWord H f rest)) (evalWord H f v)
      rw [ih, H.mul_assoc]
    | neg a =>
      change H.mul (H.inv (f a)) (evalWord H f (rest ++ v)) =
        H.mul (H.mul (H.inv (f a)) (evalWord H f rest)) (evalWord H f v)
      rw [ih, H.mul_assoc]

private theorem pi1_hom_unique {X : SimplicialSet3} {H : GroupObj}
    (g1 g2 : GroupHom (pi1Reduced X) H)
    (hgen : ∀ a : X.S1, g1.toFun (Quot.mk (Pi1Rel X) [SignedGen.pos a]) =
                        g2.toFun (Quot.mk (Pi1Rel X) [SignedGen.pos a])) :
    ∀ x : (pi1Reduced X).Carrier, g1.toFun x = g2.toFun x := by
  intro x
  induction x using Quot.ind with
  | _ w =>
    induction w with
    | nil => exact g1.map_one.trans g2.map_one.symm
    | cons s rest ih =>
      let G := pi1Reduced X
      let gs : G.Carrier := Quot.mk (Pi1Rel X) [s]
      let gr : G.Carrier := Quot.mk (Pi1Rel X) rest
      have hsplit : (Quot.mk (Pi1Rel X) (s :: rest) : G.Carrier) = G.mul gs gr := rfl
      rw [hsplit, g1.map_mul gs gr, g2.map_mul gs gr, ih]
      cases s with
      | pos a => rw [hgen a]
      | neg a =>
        let ga : G.Carrier := Quot.mk (Pi1Rel X) [SignedGen.pos a]
        have hneg : gs = G.inv ga := rfl
        rw [hneg, groupHom_map_inv g1 ga, groupHom_map_inv g2 ga, hgen a]

private theorem pi2_hom_unique {X : SimplicialSet3} {H : GroupObj}
    (g1 g2 : GroupHom (pi2DoubleReduced X) H)
    (hgen : ∀ a : X.S2, g1.toFun (Quot.mk (Pi2Rel X) [SignedGen.pos a]) =
                        g2.toFun (Quot.mk (Pi2Rel X) [SignedGen.pos a])) :
    ∀ x : (pi2DoubleReduced X).Carrier, g1.toFun x = g2.toFun x := by
  intro x
  induction x using Quot.ind with
  | _ w =>
    induction w with
    | nil => exact g1.map_one.trans g2.map_one.symm
    | cons s rest ih =>
      let G := pi2DoubleReduced X
      let gs : G.Carrier := Quot.mk (Pi2Rel X) [s]
      let gr : G.Carrier := Quot.mk (Pi2Rel X) rest
      have hsplit : (Quot.mk (Pi2Rel X) (s :: rest) : G.Carrier) = G.mul gs gr := rfl
      rw [hsplit, g1.map_mul gs gr, g2.map_mul gs gr, ih]
      cases s with
      | pos a => rw [hgen a]
      | neg a =>
        let ga : G.Carrier := Quot.mk (Pi2Rel X) [SignedGen.pos a]
        have hneg : gs = G.inv ga := rfl
        rw [hneg, groupHom_map_inv g1 ga, groupHom_map_inv g2 ga, hgen a]

/-! ### Section 2: First Delooping (Duskin Nerve = Grothendieck Group Completion) -/

private def duskinEta (M : MonoidalCat) :
    MonoidHom (pi0Monoid M) (pi1Reduced (duskinNerve M)).toMonoidObj where
  toFun := fun x =>
    Quot.liftOn x
      (fun X => Quot.mk (Pi1Rel (duskinNerve M)) [SignedGen.pos X])
      (fun _ _ h => by
        cases h with
        | edge e =>
          let σ : Duskin2 M := ⟨M.unit, e.src, e.tgt, M.cat.comp (M.luFwd e.src) e.hom⟩
          have h1 : Quot.mk (Pi1Rel (duskinNerve M))
              [SignedGen.pos M.unit, SignedGen.pos e.src] =
              Quot.mk (Pi1Rel (duskinNerve M)) [SignedGen.pos e.tgt] :=
            Quot.sound (Pi1Rel.simplex2 (X := duskinNerve M) [] [] σ)
          have h2 : Quot.mk (Pi1Rel (duskinNerve M))
              [SignedGen.pos M.unit, SignedGen.pos e.src] =
              Quot.mk (Pi1Rel (duskinNerve M)) [SignedGen.pos e.src] :=
            Quot.sound (Pi1Rel.degen (X := duskinNerve M) [] [SignedGen.pos e.src] ())
          exact h2.symm.trans h1)
  map_one := Quot.sound (Pi1Rel.degen (X := duskinNerve M) [] [] ())
  map_mul := fun a b => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    let σ : Duskin2 M := ⟨X, Y, M.tensorObj X Y, M.cat.id (M.tensorObj X Y)⟩
    exact (Quot.sound (Pi1Rel.simplex2 (X := duskinNerve M) [] [] σ)).symm

private theorem duskin_isGroupCompletion (M : MonoidalCat) :
    IsGroupCompletion (pi0Monoid M) (pi1Reduced (duskinNerve M)) (duskinEta M) := by
  intro H f
  let fObj : (duskinNerve M).S1 → H.Carrier :=
    fun X => f.toFun (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X)
  let evalF : List (SignedGen (duskinNerve M).S1) → H.Carrier := evalWord H fObj
  let gFun : (pi1Reduced (duskinNerve M)).Carrier → H.Carrier :=
    fun x => Quot.liftOn x evalF (fun w1 w2 hr => by
      cases hr with
      | cancel_pos_neg u v e =>
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        rw [H.mul_one, H.mul_right_inv, H.mul_one]
      | cancel_neg_pos u v e =>
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        rw [H.mul_one, H.mul_left_inv, H.mul_one]
      | degen u v u0 =>
        cases u0
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        have hone : fObj ((duskinNerve M).s0_0 ()) = H.one := f.map_one
        rw [hone, H.mul_one, H.mul_one]
      | simplex2 u v σ =>
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        let t : Duskin2 M := σ
        let a1 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) t.X01
        let a2 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) t.X12
        let a3 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) t.X02
        have hrel : (pi0Monoid M).mul a1 a2 = a3 :=
          Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
            (Nerve1.mk (M.tensorObj t.X01 t.X12) t.X02 t.cell))
        have hmul : H.mul (fObj ((duskinNerve M).d2_2 σ)) (fObj ((duskinNerve M).d0_2 σ)) =
            fObj ((duskinNerve M).d1_2 σ) := by
          change H.mul (f.toFun a1) (f.toFun a2) = f.toFun a3
          rw [← f.map_mul a1 a2]
          exact congrArg f.toFun hrel
        rw [H.mul_one, H.mul_one, hmul])
  let g : GroupHom (pi1Reduced (duskinNerve M)) H := {
    toFun := gFun
    map_one := rfl
    map_mul := fun a b => by
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      exact evalWord_append H _ u v
  }
  refine ⟨g, ?_, ?_⟩
  · intro m
    induction m using Quot.ind with | _ X =>
    show H.mul (f.toFun (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X)) H.one =
      f.toFun (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X)
    exact H.mul_one _
  · intro g' hg'
    exact pi1_hom_unique g' g (fun X => by
      have h1 := hg' (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X)
      have h2 : g.toFun (Quot.mk (Pi1Rel (duskinNerve M)) [SignedGen.pos X]) =
          f.toFun (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) := H.mul_one _
      exact h1.trans h2.symm)

/-! ### Section 3: Constructive Grouplike Criterion (Zero Classical.choice) -/

private inductive EvalPi0 (M : MonoidalCat) :
    List (SignedGen (duskinNerve M).S1) → (pi0Monoid M).Carrier → Prop where
  | nil : EvalPi0 M [] (pi0Monoid M).one
  | cons_pos {X : (duskinNerve M).S1} {rest : List (SignedGen (duskinNerve M).S1)}
      {m : (pi0Monoid M).Carrier} :
      EvalPi0 M rest m →
      EvalPi0 M (SignedGen.pos X :: rest)
        ((pi0Monoid M).mul (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) m)
  | cons_neg {X : (duskinNerve M).S1} {rest : List (SignedGen (duskinNerve M).S1)}
      {m m' : (pi0Monoid M).Carrier} :
      EvalPi0 M rest m' →
      (pi0Monoid M).mul (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) m = m' →
      EvalPi0 M (SignedGen.neg X :: rest) m

private theorem monoid_left_cancel_of_grouplike {M : MonoidObj} (hgl : IsGrouplike M)
    {a x y : M.Carrier} (h : M.mul a x = M.mul a y) : x = y := by
  rcases hgl a with ⟨b, _, hba⟩
  calc x = M.mul M.one x := (M.one_mul x).symm
    _ = M.mul (M.mul b a) x := by rw [hba]
    _ = M.mul b (M.mul a x) := M.mul_assoc b a x
    _ = M.mul b (M.mul a y) := by rw [h]
    _ = M.mul (M.mul b a) y := (M.mul_assoc b a y).symm
    _ = M.mul M.one y := by rw [hba]
    _ = y := M.one_mul y

private theorem evalPi0_unique (M : MonoidalCat) (hgl : IsGrouplike (pi0Monoid M))
    {w : List (SignedGen (duskinNerve M).S1)} {m1 m2 : (pi0Monoid M).Carrier}
    (h1 : EvalPi0 M w m1) (h2 : EvalPi0 M w m2) : m1 = m2 := by
  induction h1 generalizing m2 with
  | nil =>
    cases h2; rfl
  | cons_pos hrest ih =>
    cases h2 with
    | cons_pos hrest2 => rw [ih hrest2]
  | cons_neg hrest hmul ih =>
    cases h2 with
    | cons_neg hrest2 hmul2 =>
      have heq := ih hrest2
      rw [← heq] at hmul2
      exact monoid_left_cancel_of_grouplike hgl (hmul.trans hmul2.symm)

private theorem evalPi0_exists (M : MonoidalCat) (hgl : IsGrouplike (pi0Monoid M))
    (w : List (SignedGen (duskinNerve M).S1)) : ∃ m : (pi0Monoid M).Carrier, EvalPi0 M w m := by
  induction w with
  | nil => exact ⟨(pi0Monoid M).one, EvalPi0.nil⟩
  | cons s rest ih =>
    rcases ih with ⟨m, hm⟩
    cases s with
    | pos X =>
      exact ⟨(pi0Monoid M).mul (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) m,
        EvalPi0.cons_pos hm⟩
    | neg X =>
      let x0 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X
      rcases hgl x0 with ⟨invX, hmulR, _⟩
      refine ⟨(pi0Monoid M).mul invX m, EvalPi0.cons_neg hm ?_⟩
      exact ((pi0Monoid M).mul_assoc x0 invX m).symm.trans
        ((congrArg (fun z => (pi0Monoid M).mul z m) hmulR).trans ((pi0Monoid M).one_mul m))

private theorem evalPi0_append (M : MonoidalCat)
    {u v : List (SignedGen (duskinNerve M).S1)} {m1 m2 : (pi0Monoid M).Carrier}
    (h1 : EvalPi0 M u m1) (h2 : EvalPi0 M v m2) :
    EvalPi0 M (u ++ v) ((pi0Monoid M).mul m1 m2) := by
  induction h1 with
  | nil =>
    rw [(pi0Monoid M).one_mul]
    exact h2
  | @cons_pos X rest m hrest ih =>
    change EvalPi0 M (SignedGen.pos X :: (rest ++ v)) _
    let x0 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X
    have hassoc : (pi0Monoid M).mul ((pi0Monoid M).mul x0 m) m2 =
        (pi0Monoid M).mul x0 ((pi0Monoid M).mul m m2) := (pi0Monoid M).mul_assoc x0 m m2
    rw [hassoc]
    exact EvalPi0.cons_pos ih
  | @cons_neg X rest m m' hrest hmul ih =>
    change EvalPi0 M (SignedGen.neg X :: (rest ++ v)) _
    let x0 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X
    refine EvalPi0.cons_neg ih ?_
    exact ((pi0Monoid M).mul_assoc x0 m m2).symm.trans
      (congrArg (fun z => (pi0Monoid M).mul z m2) hmul)

private theorem evalPi0_append_iff (M : MonoidalCat) (hgl : IsGrouplike (pi0Monoid M))
    (u v : List (SignedGen (duskinNerve M).S1)) (m : (pi0Monoid M).Carrier) :
    EvalPi0 M (u ++ v) m ↔
      ∃ m1 m2, EvalPi0 M u m1 ∧ EvalPi0 M v m2 ∧ m = (pi0Monoid M).mul m1 m2 := by
  constructor
  · intro h
    rcases evalPi0_exists M hgl u with ⟨m1, h1⟩
    rcases evalPi0_exists M hgl v with ⟨m2, h2⟩
    have h12 := evalPi0_append M h1 h2
    exact ⟨m1, m2, h1, h2, evalPi0_unique M hgl h h12⟩
  · rintro ⟨m1, m2, h1, h2, rfl⟩
    exact evalPi0_append M h1 h2

private theorem evalPi0_respects_pi1 (M : MonoidalCat) (hgl : IsGrouplike (pi0Monoid M))
    {w1 w2 : List (SignedGen (duskinNerve M).S1)} (hr : Pi1Rel (duskinNerve M) w1 w2) :
    ∀ m, EvalPi0 M w1 m ↔ EvalPi0 M w2 m := by
  cases hr with
  | cancel_pos_neg u v X =>
    intro m
    rw [evalPi0_append_iff M hgl (u ++ [SignedGen.pos X, SignedGen.neg X]) v,
        evalPi0_append_iff M hgl u v]
    have hmid : ∀ x, EvalPi0 M [SignedGen.pos X, SignedGen.neg X] x ↔ x = (pi0Monoid M).one := by
      intro x; constructor
      · intro hx
        cases hx with
        | cons_pos h1 =>
          cases h1 with
          | cons_neg h2 hmul =>
            cases h2; exact hmul
      · rintro rfl
        rcases hgl (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) with ⟨y, hxy, _⟩
        rw [← hxy]
        exact EvalPi0.cons_pos (EvalPi0.cons_neg EvalPi0.nil hxy)
    constructor
    · rintro ⟨m12, m3, h12, h3, rfl⟩
      rw [evalPi0_append_iff M hgl u [SignedGen.pos X, SignedGen.neg X]] at h12
      rcases h12 with ⟨m1, m2, h1, h2, rfl⟩
      rw [(hmid m2).mp h2, (pi0Monoid M).mul_one]
      exact ⟨m1, m3, h1, h3, rfl⟩
    · rintro ⟨m1, m3, h1, h3, rfl⟩
      have h1_mid : EvalPi0 M (u ++ [SignedGen.pos X, SignedGen.neg X]) m1 := by
        rw [evalPi0_append_iff M hgl]
        exact ⟨m1, (pi0Monoid M).one, h1, (hmid _).mpr rfl, ((pi0Monoid M).mul_one m1).symm⟩
      exact ⟨m1, m3, h1_mid, h3, rfl⟩
  | cancel_neg_pos u v X =>
    intro m
    rw [evalPi0_append_iff M hgl (u ++ [SignedGen.neg X, SignedGen.pos X]) v,
        evalPi0_append_iff M hgl u v]
    have hmid : ∀ x, EvalPi0 M [SignedGen.neg X, SignedGen.pos X] x ↔ x = (pi0Monoid M).one := by
      intro x; constructor
      · intro hx
        cases hx with
        | cons_neg h1 hmul =>
          cases h1 with
          | cons_pos h2 =>
            cases h2
            exact monoid_left_cancel_of_grouplike hgl hmul
      · rintro rfl
        exact EvalPi0.cons_neg (EvalPi0.cons_pos EvalPi0.nil) rfl
    constructor
    · rintro ⟨m12, m3, h12, h3, rfl⟩
      rw [evalPi0_append_iff M hgl u [SignedGen.neg X, SignedGen.pos X]] at h12
      rcases h12 with ⟨m1, m2, h1, h2, rfl⟩
      rw [(hmid m2).mp h2, (pi0Monoid M).mul_one]
      exact ⟨m1, m3, h1, h3, rfl⟩
    · rintro ⟨m1, m3, h1, h3, rfl⟩
      have h1_mid : EvalPi0 M (u ++ [SignedGen.neg X, SignedGen.pos X]) m1 := by
        rw [evalPi0_append_iff M hgl]
        exact ⟨m1, (pi0Monoid M).one, h1, (hmid _).mpr rfl, ((pi0Monoid M).mul_one m1).symm⟩
      exact ⟨m1, m3, h1_mid, h3, rfl⟩
  | degen u v u0 =>
    cases u0; intro m
    let u1 : (duskinNerve M).S1 := (duskinNerve M).s0_0 ()
    rw [evalPi0_append_iff M hgl (u ++ [SignedGen.pos u1]) v,
        evalPi0_append_iff M hgl u v]
    have hmid : ∀ x, EvalPi0 M [SignedGen.pos u1] x ↔ x = (pi0Monoid M).one := by
      intro x; constructor
      · intro hx
        cases hx with
        | cons_pos h1 =>
          cases h1; exact (pi0Monoid M).mul_one _
      · rintro rfl
        have h1 : (pi0Monoid M).mul (pi0Monoid M).one (pi0Monoid M).one = (pi0Monoid M).one :=
          (pi0Monoid M).mul_one _
        rw [← h1]
        exact EvalPi0.cons_pos (X := u1) EvalPi0.nil
    constructor
    · rintro ⟨m12, m3, h12, h3, rfl⟩
      rw [evalPi0_append_iff M hgl u [SignedGen.pos u1]] at h12
      rcases h12 with ⟨m1, m2, h1, h2, rfl⟩
      rw [(hmid m2).mp h2, (pi0Monoid M).mul_one]
      exact ⟨m1, m3, h1, h3, rfl⟩
    · rintro ⟨m1, m3, h1, h3, rfl⟩
      have h1_mid : EvalPi0 M (u ++ [SignedGen.pos u1]) m1 := by
        rw [evalPi0_append_iff M hgl]
        exact ⟨m1, (pi0Monoid M).one, h1, (hmid _).mpr rfl, ((pi0Monoid M).mul_one m1).symm⟩
      exact ⟨m1, m3, h1_mid, h3, rfl⟩
  | simplex2 u v σ =>
    intro m
    let s1 : (duskinNerve M).S1 := (duskinNerve M).d2_2 σ
    let s2 : (duskinNerve M).S1 := (duskinNerve M).d0_2 σ
    let s3 : (duskinNerve M).S1 := (duskinNerve M).d1_2 σ
    rw [evalPi0_append_iff M hgl (u ++ [SignedGen.pos s1, SignedGen.pos s2]) v,
        evalPi0_append_iff M hgl (u ++ [SignedGen.pos s3]) v]
    let t : Duskin2 M := σ
    let a1 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) t.X01
    let a2 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) t.X12
    let a3 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) t.X02
    have hrel : (pi0Monoid M).mul a1 a2 = a3 :=
      Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
        (Nerve1.mk (M.tensorObj t.X01 t.X12) t.X02 t.cell))
    have hmid : ∀ x, EvalPi0 M [SignedGen.pos s1, SignedGen.pos s2] x ↔
                     EvalPi0 M [SignedGen.pos s3] x := by
      intro x; constructor
      · intro hx
        cases hx with
        | cons_pos h1 =>
          cases h1 with
          | cons_pos h2 =>
            cases h2
            have heq : (pi0Monoid M).mul a1 ((pi0Monoid M).mul a2 (pi0Monoid M).one) =
                (pi0Monoid M).mul a3 (pi0Monoid M).one := by
              rw [(pi0Monoid M).mul_one a2, (pi0Monoid M).mul_one a3, hrel]
            change EvalPi0 M [SignedGen.pos s3]
              ((pi0Monoid M).mul a1 ((pi0Monoid M).mul a2 (pi0Monoid M).one))
            rw [heq]
            exact EvalPi0.cons_pos (X := s3) EvalPi0.nil
      · intro hx
        cases hx with
        | cons_pos h1 =>
          cases h1
          have heq : (pi0Monoid M).mul a3 (pi0Monoid M).one =
              (pi0Monoid M).mul a1 ((pi0Monoid M).mul a2 (pi0Monoid M).one) := by
            rw [(pi0Monoid M).mul_one a2, (pi0Monoid M).mul_one a3, hrel]
          change EvalPi0 M [SignedGen.pos s1, SignedGen.pos s2]
            ((pi0Monoid M).mul a3 (pi0Monoid M).one)
          rw [heq]
          exact EvalPi0.cons_pos (X := s1) (EvalPi0.cons_pos (X := s2) EvalPi0.nil)
    constructor
    · rintro ⟨m12, m3, h12, h3, rfl⟩
      rw [evalPi0_append_iff M hgl] at h12
      rcases h12 with ⟨m1, m2, h1, h2, rfl⟩
      exact ⟨(pi0Monoid M).mul m1 m2, m3,
        (evalPi0_append_iff M hgl u [SignedGen.pos s3] _).mpr ⟨m1, m2, h1, (hmid m2).mp h2, rfl⟩,
        h3, rfl⟩
    · rintro ⟨m12, m3, h12, h3, rfl⟩
      rw [evalPi0_append_iff M hgl] at h12
      rcases h12 with ⟨m1, m2, h1, h2, rfl⟩
      exact ⟨(pi0Monoid M).mul m1 m2, m3,
        (evalPi0_append_iff M hgl u [SignedGen.pos s1, SignedGen.pos s2] _).mpr
          ⟨m1, m2, h1, (hmid m2).mpr h2, rfl⟩,
        h3, rfl⟩

private theorem duskin_bijective_iff_grouplike (M : MonoidalCat) :
    IsBijective (duskinEta M).toFun ↔ IsGrouplike (pi0Monoid M) := by
  constructor
  · rintro ⟨hinj, hsurj⟩ x
    rcases hsurj ((pi1Reduced (duskinNerve M)).inv ((duskinEta M).toFun x)) with ⟨y, hy⟩
    refine ⟨y, ?_, ?_⟩
    · apply hinj
      rw [(duskinEta M).map_mul, (duskinEta M).map_one, hy,
          (pi1Reduced (duskinNerve M)).mul_right_inv]
    · apply hinj
      rw [(duskinEta M).map_mul, (duskinEta M).map_one, hy,
          (pi1Reduced (duskinNerve M)).mul_left_inv]
  · intro hgl
    constructor
    · intro x y hxy
      induction x using Quot.ind with | _ X =>
      induction y using Quot.ind with | _ Y =>
      let predLift : (pi1Reduced (duskinNerve M)).Carrier → ((pi0Monoid M).Carrier → Prop) :=
        fun q => Quot.liftOn q (fun w => EvalPi0 M w)
          (fun _ _ hr => funext (fun m => propext (evalPi0_respects_pi1 M hgl hr m)))
      have hp := congrArg (fun f => f (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X))
        (congrArg predLift hxy)
      have hX : EvalPi0 M [SignedGen.pos X] (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) := by
        have h1 : (pi0Monoid M).mul (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) (pi0Monoid M).one =
            Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X := (pi0Monoid M).mul_one _
        rw [← h1]
        exact EvalPi0.cons_pos EvalPi0.nil
      have hY : EvalPi0 M [SignedGen.pos Y] (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) Y) := by
        have h1 : (pi0Monoid M).mul (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) Y) (pi0Monoid M).one =
            Quot.mk (Pi0Rel (ordinaryNerve M.cat)) Y := (pi0Monoid M).mul_one _
        rw [← h1]
        exact EvalPi0.cons_pos EvalPi0.nil
      have hYX : EvalPi0 M [SignedGen.pos Y] (Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X) :=
        Eq.mp hp hX
      exact evalPi0_unique M hgl hYX hY
    · intro q
      induction q using Quot.ind with | _ w =>
      induction w with
      | nil => exact ⟨(pi0Monoid M).one, (duskinEta M).map_one⟩
      | cons s rest ih =>
        rcases ih with ⟨m, hm⟩
        have hsplit : Quot.mk (Pi1Rel (duskinNerve M)) (s :: rest) =
            (pi1Reduced (duskinNerve M)).mul
              (Quot.mk (Pi1Rel (duskinNerve M)) [s])
              (Quot.mk (Pi1Rel (duskinNerve M)) rest) := rfl
        rw [hsplit, ← hm]
        cases s with
        | pos X =>
          let x0 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X
          refine ⟨(pi0Monoid M).mul x0 m, ?_⟩
          exact (duskinEta M).map_mul x0 m
        | neg X =>
          let x0 : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X
          rcases hgl x0 with ⟨y, hxy, _⟩
          have hy_inv : (duskinEta M).toFun y =
              (pi1Reduced (duskinNerve M)).inv ((duskinEta M).toFun x0) := by
            apply group_inv_unique (pi1Reduced (duskinNerve M))
            rw [← (duskinEta M).map_mul x0 y, hxy, (duskinEta M).map_one]
          refine ⟨(pi0Monoid M).mul y m, ?_⟩
          rw [(duskinEta M).map_mul y m, hy_inv]; rfl

/-! ### Section 4: Second Delooping (Street Nerve of Braided Monoidal Categories) -/

private theorem pi0Monoid_comm_of_braided (B : BraidedMonoidalCat)
    (a b : (pi0Monoid B.mon).Carrier) :
    (pi0Monoid B.mon).mul a b = (pi0Monoid B.mon).mul b a := by
  induction a using Quot.ind with | _ X =>
  induction b using Quot.ind with | _ Y =>
  exact Quot.sound (Pi0Rel.edge (X := ordinaryNerve B.mon.cat)
    (Nerve1.mk (B.mon.tensorObj X Y) (B.mon.tensorObj Y X) (B.braidFwd X Y)))

private theorem street_pi1_trivial (B : BraidedMonoidalCat)
    (x y : (pi1Reduced (streetNerve B)).Carrier) : x = y := by
  let G := pi1Reduced (streetNerve B)
  have htriv : ∀ q : G.Carrier, q = G.one := by
    intro q
    induction q using Quot.ind with | _ w =>
    induction w with
    | nil => rfl
    | cons s rest ih =>
      have hsplit : (Quot.mk (Pi1Rel (streetNerve B)) (s :: rest) : G.Carrier) =
          G.mul (Quot.mk (Pi1Rel (streetNerve B)) [s])
                (Quot.mk (Pi1Rel (streetNerve B)) rest) := rfl
      have hstep : (Quot.mk (Pi1Rel (streetNerve B)) (s :: rest) : G.Carrier) =
          Quot.mk (Pi1Rel (streetNerve B)) [s] :=
        hsplit.trans ((congrArg (G.mul (Quot.mk (Pi1Rel (streetNerve B)) [s])) ih).trans
          (G.mul_one (Quot.mk (Pi1Rel (streetNerve B)) [s])))
      rw [hstep]
      cases s with
      | pos u =>
        cases u
        exact Quot.sound (Pi1Rel.degen (X := streetNerve B) [] [] ())
      | neg u =>
        cases u
        have hpos : (Quot.mk (Pi1Rel (streetNerve B)) [SignedGen.pos ()] : G.Carrier) = G.one :=
          Quot.sound (Pi1Rel.degen (X := streetNerve B) [] [] ())
        have hneg : (Quot.mk (Pi1Rel (streetNerve B)) [SignedGen.neg ()] : G.Carrier) =
            G.inv (Quot.mk (Pi1Rel (streetNerve B)) [SignedGen.pos ()]) := rfl
        rw [hneg, hpos]
        exact (group_inv_unique G (G.mul_one G.one)).symm
  exact (htriv x).trans (htriv y).symm

private def streetEta (B : BraidedMonoidalCat) :
    MonoidHom (pi0Monoid B.mon) (pi2DoubleReduced (streetNerve B)).toMonoidObj where
  toFun := fun x =>
    Quot.liftOn x
      (fun X => Quot.mk (Pi2Rel (streetNerve B)) [SignedGen.pos X])
      (fun _ _ h => by
        cases h with
        | edge e =>
          let τ : Street3 B :=
            ⟨B.mon.unit, e.src, e.tgt, B.mon.unit,
              B.mon.cat.comp (B.mon.ruFwd e.src) (B.mon.cat.comp e.hom (B.mon.ruBwd e.tgt))⟩
          have h1 : Quot.mk (Pi2Rel (streetNerve B))
              [SignedGen.pos e.src, SignedGen.pos B.mon.unit] =
              Quot.mk (Pi2Rel (streetNerve B))
              [SignedGen.pos e.tgt, SignedGen.pos B.mon.unit] :=
            Quot.sound (Pi2Rel.simplex3 (X := streetNerve B) [] [] τ)
          have hL : Quot.mk (Pi2Rel (streetNerve B))
              [SignedGen.pos e.src, SignedGen.pos B.mon.unit] =
              Quot.mk (Pi2Rel (streetNerve B)) [SignedGen.pos e.src] :=
            Quot.sound (Pi2Rel.degen0 (X := streetNerve B) [SignedGen.pos e.src] [] ())
          have hR : Quot.mk (Pi2Rel (streetNerve B))
              [SignedGen.pos e.tgt, SignedGen.pos B.mon.unit] =
              Quot.mk (Pi2Rel (streetNerve B)) [SignedGen.pos e.tgt] :=
            Quot.sound (Pi2Rel.degen0 (X := streetNerve B) [SignedGen.pos e.tgt] [] ())
          exact hL.symm.trans (h1.trans hR))
  map_one := Quot.sound (Pi2Rel.degen0 (X := streetNerve B) [] [] ())
  map_mul := fun a b => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    let τ : Street3 B :=
      ⟨Y, X, B.mon.tensorObj X Y, B.mon.unit, B.mon.ruBwd (B.mon.tensorObj X Y)⟩
    have h1 : Quot.mk (Pi2Rel (streetNerve B))
        [SignedGen.pos X, SignedGen.pos Y] =
        Quot.mk (Pi2Rel (streetNerve B))
        [SignedGen.pos (B.mon.tensorObj X Y), SignedGen.pos B.mon.unit] :=
      Quot.sound (Pi2Rel.simplex3 (X := streetNerve B) [] [] τ)
    have h2 : Quot.mk (Pi2Rel (streetNerve B))
        [SignedGen.pos (B.mon.tensorObj X Y), SignedGen.pos B.mon.unit] =
        Quot.mk (Pi2Rel (streetNerve B)) [SignedGen.pos (B.mon.tensorObj X Y)] :=
      Quot.sound (Pi2Rel.degen0 (X := streetNerve B)
        [SignedGen.pos (B.mon.tensorObj X Y)] [] ())
    exact (h1.trans h2).symm

private theorem street_isGroupCompletion (B : BraidedMonoidalCat) :
    IsGroupCompletion (pi0Monoid B.mon) (pi2DoubleReduced (streetNerve B)) (streetEta B) := by
  intro H f
  let fObj : (streetNerve B).S2 → H.Carrier :=
    fun X => f.toFun (Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) X)
  let evalF : List (SignedGen (streetNerve B).S2) → H.Carrier := evalWord H fObj
  let gFun : (pi2DoubleReduced (streetNerve B)).Carrier → H.Carrier :=
    fun x => Quot.liftOn x evalF (fun w1 w2 hr => by
      cases hr with
      | cancel_pos_neg u v σ =>
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        rw [H.mul_one, H.mul_right_inv, H.mul_one]
      | cancel_neg_pos u v σ =>
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        rw [H.mul_one, H.mul_left_inv, H.mul_one]
      | degen0 u v u0 =>
        cases u0
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        have hone : fObj ((streetNerve B).s0_1 ()) = H.one := f.map_one
        rw [hone, H.mul_one, H.mul_one]
      | degen1 u v u0 =>
        cases u0
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        have hone : fObj ((streetNerve B).s1_1 ()) = H.one := f.map_one
        rw [hone, H.mul_one, H.mul_one]
      | simplex3 u v τ =>
        dsimp only [evalF]
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        dsimp only [evalWord]
        let t : Street3 B := τ
        let a1 : (pi0Monoid B.mon).Carrier := Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) t.X023
        let a2 : (pi0Monoid B.mon).Carrier := Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) t.X012
        let a3 : (pi0Monoid B.mon).Carrier := Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) t.X013
        let a4 : (pi0Monoid B.mon).Carrier := Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) t.X123
        have hrel : (pi0Monoid B.mon).mul a1 a2 = (pi0Monoid B.mon).mul a3 a4 :=
          Quot.sound (Pi0Rel.edge (X := ordinaryNerve B.mon.cat)
            (Nerve1.mk (B.mon.tensorObj t.X023 t.X012)
              (B.mon.tensorObj t.X013 t.X123) t.cell))
        have hmul :
            H.mul (fObj ((streetNerve B).d1_3 τ)) (fObj ((streetNerve B).d3_3 τ)) =
            H.mul (fObj ((streetNerve B).d2_3 τ)) (fObj ((streetNerve B).d0_3 τ)) := by
          change H.mul (f.toFun a1) (f.toFun a2) = H.mul (f.toFun a3) (f.toFun a4)
          rw [← f.map_mul a1 a2, ← f.map_mul a3 a4]
          exact congrArg f.toFun hrel
        rw [H.mul_one, H.mul_one, hmul])
  let g : GroupHom (pi2DoubleReduced (streetNerve B)) H := {
    toFun := gFun
    map_one := rfl
    map_mul := fun a b => by
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      exact evalWord_append H _ u v
  }
  refine ⟨g, ?_, ?_⟩
  · intro m
    induction m using Quot.ind with | _ X =>
    show H.mul (f.toFun (Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) X)) H.one =
      f.toFun (Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) X)
    exact H.mul_one _
  · intro g' hg'
    exact pi2_hom_unique g' g (fun X => by
      have h1 := hg' (Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) X)
      have h2 : g.toFun (Quot.mk (Pi2Rel (streetNerve B)) [SignedGen.pos X]) =
          f.toFun (Quot.mk (Pi0Rel (ordinaryNerve B.mon.cat)) X) := H.mul_one _
      exact h1.trans h2.symm)

private theorem group_comm_inv {G : GroupObj} {x y : G.Carrier}
    (h : G.mul x y = G.mul y x) : G.mul (G.inv x) y = G.mul y (G.inv x) := by
  calc G.mul (G.inv x) y
      = G.mul (G.mul (G.inv x) y) G.one := (G.mul_one _).symm
    _ = G.mul (G.mul (G.inv x) y) (G.mul x (G.inv x)) := by rw [G.mul_right_inv]
    _ = G.mul (G.inv x) (G.mul (G.mul y x) (G.inv x)) := by rw [G.mul_assoc, G.mul_assoc]
    _ = G.mul (G.inv x) (G.mul (G.mul x y) (G.inv x)) := by rw [h]
    _ = G.mul (G.mul (G.inv x) x) (G.mul y (G.inv x)) := by
          rw [← G.mul_assoc, ← G.mul_assoc, G.mul_assoc (G.mul (G.inv x) x)]
    _ = G.mul G.one (G.mul y (G.inv x)) := by rw [G.mul_left_inv]
    _ = G.mul y (G.inv x) := G.one_mul _

private theorem street_pi2_comm (B : BraidedMonoidalCat)
    (a b : (pi2DoubleReduced (streetNerve B)).Carrier) :
    (pi2DoubleReduced (streetNerve B)).mul a b =
    (pi2DoubleReduced (streetNerve B)).mul b a := by
  let G := pi2DoubleReduced (streetNerve B)
  change G.mul a b = G.mul b a
  let mk1 : SignedGen (streetNerve B).S2 → G.Carrier :=
    fun s => Quot.mk (Pi2Rel (streetNerve B)) [s]
  have hgen_gen : ∀ X Y : (streetNerve B).S2,
      G.mul (mk1 (SignedGen.pos X)) (mk1 (SignedGen.pos Y)) =
      G.mul (mk1 (SignedGen.pos Y)) (mk1 (SignedGen.pos X)) := by
    intro X Y
    let τ : Street3 B := ⟨Y, X, Y, X, B.braidFwd X Y⟩
    exact Quot.sound (Pi2Rel.simplex3 (X := streetNerve B) [] [] τ)
  have hgen_any : ∀ (X : (streetNerve B).S2) (q : G.Carrier),
      G.mul (mk1 (SignedGen.pos X)) q = G.mul q (mk1 (SignedGen.pos X)) := by
    intro X q
    induction q using Quot.ind with | _ w =>
    induction w with
    | nil => exact (G.mul_one _).trans (G.one_mul _).symm
    | cons s rest ih =>
      have hsplit : (Quot.mk (Pi2Rel (streetNerve B)) (s :: rest) : G.Carrier) =
          G.mul (mk1 s) (Quot.mk (Pi2Rel (streetNerve B)) rest) := rfl
      have hs : G.mul (mk1 (SignedGen.pos X)) (mk1 s) =
                G.mul (mk1 s) (mk1 (SignedGen.pos X)) := by
        cases s with
        | pos Y => exact hgen_gen X Y
        | neg Y =>
          have hneg : mk1 (SignedGen.neg Y) = G.inv (mk1 (SignedGen.pos Y)) := rfl
          rw [hneg]
          exact (group_comm_inv (hgen_gen Y X)).symm
      calc G.mul (mk1 (SignedGen.pos X)) (Quot.mk (Pi2Rel (streetNerve B)) (s :: rest))
          = G.mul (mk1 (SignedGen.pos X)) (G.mul (mk1 s) (Quot.mk (Pi2Rel (streetNerve B)) rest)) := by rw [hsplit]
        _ = G.mul (G.mul (mk1 (SignedGen.pos X)) (mk1 s)) (Quot.mk (Pi2Rel (streetNerve B)) rest) := (G.mul_assoc _ _ _).symm
        _ = G.mul (G.mul (mk1 s) (mk1 (SignedGen.pos X))) (Quot.mk (Pi2Rel (streetNerve B)) rest) := by rw [hs]
        _ = G.mul (mk1 s) (G.mul (mk1 (SignedGen.pos X)) (Quot.mk (Pi2Rel (streetNerve B)) rest)) := G.mul_assoc _ _ _
        _ = G.mul (mk1 s) (G.mul (Quot.mk (Pi2Rel (streetNerve B)) rest) (mk1 (SignedGen.pos X))) := by rw [ih]
        _ = G.mul (G.mul (mk1 s) (Quot.mk (Pi2Rel (streetNerve B)) rest)) (mk1 (SignedGen.pos X)) := (G.mul_assoc _ _ _).symm
        _ = G.mul (Quot.mk (Pi2Rel (streetNerve B)) (s :: rest)) (mk1 (SignedGen.pos X)) := by rw [← hsplit]
  induction a using Quot.ind with | _ w =>
  induction w with
  | nil => exact (G.one_mul b).trans (G.mul_one b).symm
  | cons s rest ih =>
    have hsplit : (Quot.mk (Pi2Rel (streetNerve B)) (s :: rest) : G.Carrier) =
        G.mul (mk1 s) (Quot.mk (Pi2Rel (streetNerve B)) rest) := rfl
    have hs : G.mul (mk1 s) b = G.mul b (mk1 s) := by
      cases s with
      | pos X => exact hgen_any X b
      | neg X =>
        have hneg : mk1 (SignedGen.neg X) = G.inv (mk1 (SignedGen.pos X)) := rfl
        rw [hneg]
        exact group_comm_inv (hgen_any X b)
    calc G.mul (Quot.mk (Pi2Rel (streetNerve B)) (s :: rest)) b
        = G.mul (G.mul (mk1 s) (Quot.mk (Pi2Rel (streetNerve B)) rest)) b := by rw [hsplit]
      _ = G.mul (mk1 s) (G.mul (Quot.mk (Pi2Rel (streetNerve B)) rest) b) := G.mul_assoc _ _ _
      _ = G.mul (mk1 s) (G.mul b (Quot.mk (Pi2Rel (streetNerve B)) rest)) := by rw [ih]
      _ = G.mul (G.mul (mk1 s) b) (Quot.mk (Pi2Rel (streetNerve B)) rest) := (G.mul_assoc _ _ _).symm
      _ = G.mul (G.mul b (mk1 s)) (Quot.mk (Pi2Rel (streetNerve B)) rest) := by rw [hs]
      _ = G.mul b (G.mul (mk1 s) (Quot.mk (Pi2Rel (streetNerve B)) rest)) := G.mul_assoc _ _ _
      _ = G.mul b (Quot.mk (Pi2Rel (streetNerve B)) (s :: rest)) := by rw [← hsplit]

/-! ### Section 5: Discrete Monoids, (Nat, +, 0) vs Int, and Eilenberg-MacLane K(A,1), K(A,2) -/

private def pi0MonoidDiscreteIso (M : MonoidObj)
    (hcomm : ∀ a b : M.Carrier, M.mul a b = M.mul b a) :
    MonoidIso (pi0Monoid (discreteBraidedCat M hcomm).mon) M where
  toHom := {
    toFun := fun x => Quot.liftOn x id (fun _ _ h => by
      cases h with
      | edge e => exact e.hom.down)
    map_one := rfl
    map_mul := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y => rfl
  }
  invHom := {
    toFun := fun x => Quot.mk (Pi0Rel (ordinaryNerve (discreteCat M.Carrier))) x
    map_one := rfl
    map_mul := fun _ _ => rfl
  }
  left_inv := fun x => by
    induction x using Quot.ind with | _ a => rfl
  right_inv := fun _ => rfl

private theorem int_isGroupCompletion_nat :
    IsGroupCompletion natMonoid intGroup {
      toFun := fun (n : Nat) => Int.ofNat n
      map_one := rfl
      map_mul := fun _ _ => rfl
    } := by
  intro H f
  let fN : Nat → H.Carrier := f.toFun
  let gFun : Int → H.Carrier
    | Int.ofNat n => fN n
    | Int.negSucc n => H.inv (fN (n + 1))
  have hnat : ∀ a b : Nat, fN (a + b) = H.mul (fN a) (fN b) := f.map_mul
  have hsub : ∀ a b : Nat, gFun ((a : Int) - (b : Int)) = H.mul (fN a) (H.inv (fN b)) := by
    intro a b
    by_cases hle : b ≤ a
    · have hk : ∃ k : Nat, a = k + b := ⟨a - b, by omega⟩
      rcases hk with ⟨k, rfl⟩
      have h1 : ((k + b : Nat) : Int) - (b : Int) = (k : Int) := by omega
      rw [h1]
      show fN k = H.mul (fN (k + b)) (H.inv (fN b))
      rw [hnat, H.mul_assoc, H.mul_right_inv, H.mul_one]
    · have hk : ∃ k : Nat, b = (k + 1) + a := ⟨b - a - 1, by omega⟩
      rcases hk with ⟨k, rfl⟩
      have h1 : (a : Int) - (((k + 1) + a : Nat) : Int) = Int.negSucc k := by omega
      rw [h1]
      show H.inv (fN (k + 1)) = H.mul (fN a) (H.inv (fN ((k + 1) + a)))
      symm
      apply group_inv_unique H
      calc H.mul (fN (k + 1)) (H.mul (fN a) (H.inv (fN ((k + 1) + a))))
          = H.mul (H.mul (fN (k + 1)) (fN a)) (H.inv (fN ((k + 1) + a))) :=
            (H.mul_assoc _ _ _).symm
        _ = H.mul (fN ((k + 1) + a)) (H.inv (fN ((k + 1) + a))) := by rw [← hnat]
        _ = H.one := H.mul_right_inv _
  have hcomm_f : ∀ a b : Nat, H.mul (fN a) (fN b) = H.mul (fN b) (fN a) := by
    intro a b
    rw [← hnat, Nat.add_comm, hnat]
  have hmul : ∀ x y : Int, gFun (x + y) = H.mul (gFun x) (gFun y) := by
    intro x y
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b =>
        show fN (a + b) = H.mul (fN a) (fN b)
        exact hnat a b
      | negSucc b =>
        change gFun ((a : Int) + Int.negSucc b) = _
        have h1 : (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by omega
        rw [h1]
        exact hsub a (b + 1)
    | negSucc a =>
      cases y with
      | ofNat b =>
        change gFun (Int.negSucc a + (b : Int)) = _
        have h1 : Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int) := by omega
        rw [h1, hsub b (a + 1)]
        exact (group_comm_inv (hcomm_f (a + 1) b)).symm
      | negSucc b =>
        have h1 : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
        rw [h1]
        show H.inv (fN (a + b + 2)) = H.mul (H.inv (fN (a + 1))) (H.inv (fN (b + 1)))
        symm
        apply group_inv_unique H
        have hfn : fN (a + b + 2) = fN ((b + 1) + (a + 1)) :=
          congrArg fN (by omega : a + b + 2 = (b + 1) + (a + 1))
        rw [hfn, hnat, H.mul_assoc, ← H.mul_assoc (fN (a + 1)),
            H.mul_right_inv, H.one_mul, H.mul_right_inv]
  let g : GroupHom intGroup H := {
    toFun := gFun
    map_one := f.map_one
    map_mul := hmul
  }
  refine ⟨g, fun _ => rfl, ?_⟩
  intro g' hg' x
  cases x with
  | ofNat n => exact hg' n
  | negSucc n =>
    let x1 : intGroup.Carrier := Int.ofNat (n + 1)
    have h1 : (Int.negSucc n : intGroup.Carrier) = intGroup.inv x1 := by
      change Int.negSucc n = -((n + 1 : Nat) : Int)
      omega
    rw [h1, groupHom_map_inv g', groupHom_map_inv g]
    have h2 : g'.toFun x1 = g.toFun x1 := hg' (n + 1)
    rw [h2]

private theorem group_isGroupCompletion_self (G : GroupObj) :
    IsGroupCompletion G.toMonoidObj G {
      toFun := id
      map_one := rfl
      map_mul := fun _ _ => rfl
    } := by
  intro H f
  exact ⟨⟨f.toFun, f.map_one, f.map_mul⟩, fun _ => rfl, fun _ hg' x => hg' x⟩

private def duskinDiscreteIsoEMK1 (A : AbGroupObj) :
    SimplicialIso3 (duskinNerve (discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm).mon)
      (emK1 A) where
  f0 := id
  g0 := id
  f1 := id
  g1 := id
  f2 := fun σ => ⟨σ.X01, σ.X12, σ.X02, σ.cell.down⟩
  g2 := fun σ => ⟨σ.a01, σ.a12, σ.a02, ⟨σ.cocycle⟩⟩
  f3 := fun τ => ⟨τ.X01, τ.X12, τ.X23, τ.X02, τ.X13, τ.X03,
    τ.c012.down, τ.c123.down, τ.c023.down, τ.c013.down⟩
  g3 := fun τ => ⟨τ.a01, τ.a12, τ.a23, τ.a02, τ.a13, τ.a03,
    ⟨τ.c012⟩, ⟨τ.c123⟩, ⟨τ.c023⟩, ⟨τ.c013⟩, rfl⟩
  fg0 := fun _ => rfl
  gf0 := fun _ => rfl
  fg1 := fun _ => rfl
  gf1 := fun _ => rfl
  fg2 := fun _ => rfl
  gf2 := fun _ => rfl
  fg3 := fun _ => rfl
  gf3 := fun _ => rfl
  map_d0_1 := fun _ => rfl
  map_d1_1 := fun _ => rfl
  map_s0_0 := fun _ => rfl
  map_d0_2 := fun _ => rfl
  map_d1_2 := fun _ => rfl
  map_d2_2 := fun _ => rfl
  map_s0_1 := fun _ => rfl
  map_s1_1 := fun _ => rfl
  map_d0_3 := fun _ => rfl
  map_d1_3 := fun _ => rfl
  map_d2_3 := fun _ => rfl
  map_d3_3 := fun _ => rfl

private def streetDiscreteIsoEMK2 (A : AbGroupObj) :
    SimplicialIso3 (streetNerve (discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm))
      (emK2 A) where
  f0 := id
  g0 := id
  f1 := id
  g1 := id
  f2 := id
  g2 := id
  f3 := fun τ => ⟨τ.X012, τ.X023, τ.X013, τ.X123, τ.cell.down⟩
  g3 := fun τ => ⟨τ.a012, τ.a023, τ.a013, τ.a123, ⟨τ.cocycle⟩⟩
  fg0 := fun _ => rfl
  gf0 := fun _ => rfl
  fg1 := fun _ => rfl
  gf1 := fun _ => rfl
  fg2 := fun _ => rfl
  gf2 := fun _ => rfl
  fg3 := fun _ => rfl
  gf3 := fun _ => rfl
  map_d0_1 := fun _ => rfl
  map_d1_1 := fun _ => rfl
  map_s0_0 := fun _ => rfl
  map_d0_2 := fun _ => rfl
  map_d1_2 := fun _ => rfl
  map_d2_2 := fun _ => rfl
  map_s0_1 := fun _ => rfl
  map_s1_1 := fun _ => rfl
  map_d0_3 := fun _ => rfl
  map_d1_3 := fun _ => rfl
  map_d2_3 := fun _ => rfl
  map_d3_3 := fun _ => rfl

/-! ### Section 6: Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_401180.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: First delooping (Duskin nerve = Grothendieck group completion)
    intro M
    refine ⟨?_, duskinEta M, duskin_isGroupCompletion M, duskin_bijective_iff_grouplike M⟩
    intro x y
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    cases u; cases v; rfl
  · -- Part 2: Second delooping (Street nerve = exact shift for braided monoidal categories)
    intro B
    refine ⟨pi0Monoid_comm_of_braided B, ?_, street_pi1_trivial B, street_pi2_comm B,
      groupIso_of_groupCompletions (duskin_isGroupCompletion B.mon) (street_isGroupCompletion B)⟩
    intro x y
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    cases u; cases v; rfl
  · -- Part 3: Non-grouplike separation on (Nat, +, 0)
    let CN := discreteBraidedCat natMonoid Nat.add_comm
    let isoN := pi0MonoidDiscreteIso natMonoid Nat.add_comm
    refine ⟨⟨isoN⟩, ?_, ?_, ?_⟩
    · intro hgl
      rcases hgl (isoN.invHom.toFun (1 : Nat)) with ⟨y, hy, _⟩
      let yN : Nat := isoN.toHom.toFun y
      have h1 : 1 + yN = 0 := by
        have := congrArg isoN.toHom.toFun hy
        rw [isoN.toHom.map_mul, isoN.toHom.map_one] at this
        exact this
      omega
    · exact groupIso_of_groupCompletions
        (groupCompletion_transport isoN (duskin_isGroupCompletion CN.mon))
        int_isGroupCompletion_nat
    · exact groupIso_of_groupCompletions
        (groupCompletion_transport isoN (street_isGroupCompletion CN))
        int_isGroupCompletion_nat
  · -- Part 4: Exact Eilenberg-MacLane simplicial delooping for every abelian group A
    intro A
    let CA := discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm
    let isoA := pi0MonoidDiscreteIso A.toGroupObj.toMonoidObj A.mul_comm
    refine ⟨?_, ⟨duskinDiscreteIsoEMK1 A⟩, ⟨streetDiscreteIsoEMK2 A⟩, ?_, ?_⟩
    · intro x
      refine ⟨isoA.invHom.toFun (A.inv (isoA.toHom.toFun x)), ?_, ?_⟩
      · have h1 : isoA.toHom.toFun ((pi0Monoid CA.mon).mul x
            (isoA.invHom.toFun (A.inv (isoA.toHom.toFun x)))) =
            isoA.toHom.toFun (pi0Monoid CA.mon).one := by
          rw [isoA.toHom.map_mul, isoA.right_inv, A.mul_right_inv, isoA.toHom.map_one]
        have h2 := congrArg isoA.invHom.toFun h1
        simpa [isoA.left_inv] using h2
      · have h1 : isoA.toHom.toFun ((pi0Monoid CA.mon).mul
            (isoA.invHom.toFun (A.inv (isoA.toHom.toFun x))) x) =
            isoA.toHom.toFun (pi0Monoid CA.mon).one := by
          rw [isoA.toHom.map_mul, isoA.right_inv, A.mul_left_inv, isoA.toHom.map_one]
        have h2 := congrArg isoA.invHom.toFun h1
        simpa [isoA.left_inv] using h2
    · exact groupIso_of_groupCompletions
        (groupCompletion_transport isoA (duskin_isGroupCompletion CA.mon))
        (group_isGroupCompletion_self A.toGroupObj)
    · exact groupIso_of_groupCompletions
        (groupCompletion_transport isoA (street_isGroupCompletion CA))
        (group_isGroupCompletion_self A.toGroupObj)
