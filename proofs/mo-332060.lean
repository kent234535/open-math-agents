import OMAStatements.S_mo_332060

open OMA.S_mo_332060

namespace OMA.S_mo_332060.Proof

/-! ### Section 0: Core quotient helpers -/

private theorem quotExact {α : Sort _} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let P : Quot r → Prop := Quot.lift (fun z => r x z)
    (fun _ _ hrel => propext ⟨fun h1 => htrans h1 hrel, fun h2 => htrans h2 (hsymm hrel)⟩)
  have hx : P (Quot.mk r x) := hrefl x
  rw [h] at hx
  exact hx

private def quotLift2 {α : Sort _} {β : Sort _} {r : α → α → Prop}
    (f : α → α → β)
    (hr : ∀ a b1 b2, r b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, r a1 a2 → f a1 b = f a2 b) :
    Quot r → Quot r → β :=
  Quot.lift
    (fun a => Quot.lift (fun b => f a b) (fun b1 b2 hb => hr a b1 b2 hb))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with
      | _ b => exact hl a1 a2 b ha)

/-! ### Section 1: Basic commutative group and homomorphism algebra -/

private theorem ab_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add (A : AbGrp) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_add_left_cancel (A : AbGrp) {x y z : A.Carrier}
    (h : A.add z x = A.add z y) : x = y := by
  have h1 := congrArg (A.add (A.neg z)) h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_unique (A : AbGrp) {x y : A.Carrier}
    (h : A.add x y = A.zero) : y = A.neg x := by
  apply ab_add_left_cancel A (z := x)
  rw [h, A.add_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  symm
  exact ab_neg_unique A (A.zero_add A.zero)

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  symm
  exact ab_neg_unique A (ab_neg_add A x)

private theorem ab_neg_add_rev (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply ab_neg_unique A
  rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
      A.add_neg, ab_add_zero, A.add_neg]

private theorem ab_sub_eq_zero (A : AbGrp) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 := congrArg (fun t => A.add t y) h
  rw [A.add_assoc, ab_neg_add, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem ab_add_four (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.fn A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  apply ab_add_left_cancel B (z := f.fn A.zero)
  rw [ab_add_zero]
  exact h.symm

private theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.fn (A.neg x) = B.neg (f.fn x) := by
  apply ab_neg_unique B
  rw [← f.map_add, A.add_neg, hom_zero]

/-! ### Section 2: Short Five Lemma and ExtEquiv as an equivalence relation -/

private theorem short_five_lemma {A G : AbGrp} {e1 e2 : AbExt A G} (φ : ExtHom e1 e2) :
    IsInj φ.hom ∧ IsSurj φ.hom := by
  constructor
  · intro x y hxy
    have hdiff : φ.hom.fn (e1.E.add x (e1.E.neg y)) = e2.E.zero := by
      rw [φ.hom.map_add, hom_neg, hxy, e2.E.add_neg]
    have hp : e1.p.fn (e1.E.add x (e1.E.neg y)) = A.zero := by
      rw [← φ.comm_p, hdiff, hom_zero]
    obtain ⟨g, hg⟩ := (e1.exact _).mp hp
    have hi2 : e2.i.fn g = e2.i.fn G.zero := by
      rw [← φ.comm_i, hg, hdiff, hom_zero]
    have hg0 : g = G.zero := e2.i_inj g G.zero hi2
    have hxy0 : e1.E.add x (e1.E.neg y) = e1.E.zero := by
      rw [← hg, hg0, hom_zero]
    exact ab_sub_eq_zero e1.E hxy0
  · intro y
    obtain ⟨x, hx⟩ := e1.p_surj (e2.p.fn y)
    have hp : e2.p.fn (e2.E.add y (e2.E.neg (φ.hom.fn x))) = A.zero := by
      rw [e2.p.map_add, hom_neg, φ.comm_p, hx, A.add_neg]
    obtain ⟨g, hg⟩ := (e2.exact _).mp hp
    refine ⟨e1.E.add x (e1.i.fn g), ?_⟩
    rw [φ.hom.map_add, φ.comm_i, hg, e2.E.add_comm (φ.hom.fn x), e2.E.add_assoc,
        ab_neg_add, ab_add_zero]

private def extHom_refl {A G : AbGrp} (e : AbExt A G) : ExtHom e e where
  hom := { fn := fun x => x, map_add := fun _ _ => rfl }
  comm_i := fun _ => rfl
  comm_p := fun _ => rfl

private def extHom_trans {A G : AbGrp} {e1 e2 e3 : AbExt A G}
    (φ : ExtHom e1 e2) (ψ : ExtHom e2 e3) : ExtHom e1 e3 where
  hom := {
    fn := fun x => ψ.hom.fn (φ.hom.fn x)
    map_add := fun x y => by rw [φ.hom.map_add, ψ.hom.map_add]
  }
  comm_i := fun g => by dsimp only; rw [φ.comm_i, ψ.comm_i]
  comm_p := fun x => by dsimp only; rw [ψ.comm_p, φ.comm_p]

private noncomputable def extHom_symm {A G : AbGrp} {e1 e2 : AbExt A G}
    (φ : ExtHom e1 e2) : ExtHom e2 e1 :=
  have hbij := short_five_lemma φ
  let invFn : e2.E.Carrier → e1.E.Carrier := fun y => Classical.choose (hbij.2 y)
  have hright : ∀ y, φ.hom.fn (invFn y) = y := fun y => Classical.choose_spec (hbij.2 y)
  have hleft : ∀ x, invFn (φ.hom.fn x) = x := fun x => hbij.1 _ _ (hright (φ.hom.fn x))
  {
    hom := {
      fn := invFn
      map_add := fun y1 y2 => by
        apply hbij.1
        rw [hright, φ.hom.map_add, hright, hright]
    }
    comm_i := fun g => by
      dsimp only
      rw [← φ.comm_i g]
      exact hleft (e1.i.fn g)
    comm_p := fun y => by
      dsimp only
      rw [← φ.comm_p (invFn y), hright]
  }

private theorem extEquiv_refl {A G : AbGrp} (e : AbExt A G) : ExtEquiv A G e e :=
  ⟨extHom_refl e⟩

private theorem extEquiv_symm {A G : AbGrp} {e1 e2 : AbExt A G}
    (h : ExtEquiv A G e1 e2) : ExtEquiv A G e2 e1 :=
  let ⟨φ⟩ := h
  ⟨extHom_symm φ⟩

private theorem extEquiv_trans {A G : AbGrp} {e1 e2 e3 : AbExt A G}
    (h1 : ExtEquiv A G e1 e2) (h2 : ExtEquiv A G e2 e3) : ExtEquiv A G e1 e3 :=
  let ⟨φ⟩ := h1
  let ⟨ψ⟩ := h2
  ⟨extHom_trans φ ψ⟩

private theorem ext1_eq_iff {A G : AbGrp} (e1 e2 : AbExt A G) :
    (Quot.mk (ExtEquiv A G) e1 : Ext1 A G) = Quot.mk (ExtEquiv A G) e2 ↔
      ExtEquiv A G e1 e2 :=
  ⟨quotExact extEquiv_refl extEquiv_symm extEquiv_trans, Quot.sound⟩

/-! ### Section 3: Baer sum abelian group structure on `Ext^1(A, G)` -/

private def baerZeroPair {A G : AbGrp} (e1 e2 : AbExt A G) :
    { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 } :=
  ⟨(e1.E.zero, e2.E.zero), Eq.trans (hom_zero e1.p) (hom_zero e2.p).symm⟩

private def baerAddPair {A G : AbGrp} {e1 e2 : AbExt A G}
    (q1 q2 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }) :
    { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 } :=
  ⟨(e1.E.add q1.val.1 q2.val.1, e2.E.add q1.val.2 q2.val.2), by
    rw [e1.p.map_add, e2.p.map_add, q1.property, q2.property]⟩

private def baerNegPair {A G : AbGrp} {e1 e2 : AbExt A G}
    (q : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }) :
    { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 } :=
  ⟨(e1.E.neg q.val.1, e2.E.neg q.val.2), by
    rw [hom_neg e1.p, hom_neg e2.p, q.property]⟩

private theorem baerRel_refl {A G : AbGrp} {e1 e2 : AbExt A G}
    (q : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }) :
    BaerRel e1 e2 q q := by
  refine ⟨G.zero, ?_, ?_⟩
  · rw [hom_zero, ab_add_zero]
  · rw [hom_zero, ab_neg_zero, ab_add_zero]

private theorem baerRel_symm {A G : AbGrp} {e1 e2 : AbExt A G}
    {q1 q2 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }}
    (h : BaerRel e1 e2 q1 q2) : BaerRel e1 e2 q2 q1 := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨G.neg g, ?_, ?_⟩
  · rw [h1, hom_neg, e1.E.add_assoc, e1.E.add_neg, ab_add_zero]
  · rw [h2, hom_neg, ab_neg_neg, e2.E.add_assoc, ab_neg_add, ab_add_zero]

private theorem baerRel_trans {A G : AbGrp} {e1 e2 : AbExt A G}
    {q1 q2 q3 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }}
    (h12 : BaerRel e1 e2 q1 q2) (h23 : BaerRel e1 e2 q2 q3) : BaerRel e1 e2 q1 q3 := by
  obtain ⟨g1, ha1, hb1⟩ := h12
  obtain ⟨g2, ha2, hb2⟩ := h23
  refine ⟨G.add g1 g2, ?_, ?_⟩
  · rw [ha2, ha1, e1.i.map_add, e1.E.add_assoc]
  · rw [hb2, hb1, e2.i.map_add, ab_neg_add_rev, e2.E.add_assoc]

private theorem baer_quot_eq_iff {A G : AbGrp} {e1 e2 : AbExt A G}
    (q1 q2 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }) :
    (Quot.mk (BaerRel e1 e2) q1 : Quot (BaerRel e1 e2)) = Quot.mk (BaerRel e1 e2) q2 ↔
      BaerRel e1 e2 q1 q2 :=
  ⟨quotExact baerRel_refl baerRel_symm baerRel_trans, Quot.sound⟩

private abbrev baerAdd {A G : AbGrp} (e1 e2 : AbExt A G) :
    Quot (BaerRel e1 e2) → Quot (BaerRel e1 e2) → Quot (BaerRel e1 e2) :=
  quotLift2 (fun q1 q2 => Quot.mk (BaerRel e1 e2) (baerAddPair q1 q2))
    (fun q1 q2 q2' ⟨g, h1, h2⟩ => Quot.sound ⟨g, by
      change e1.E.add q1.val.1 q2'.val.1 = e1.E.add (e1.E.add q1.val.1 q2.val.1) (e1.i.fn g)
      rw [h1, e1.E.add_assoc], by
      change e2.E.add q1.val.2 q2'.val.2 = e2.E.add (e2.E.add q1.val.2 q2.val.2) (e2.E.neg (e2.i.fn g))
      rw [h2, e2.E.add_assoc]⟩)
    (fun q1 q1' q2 ⟨g, h1, h2⟩ => Quot.sound ⟨g, by
      change e1.E.add q1'.val.1 q2.val.1 = e1.E.add (e1.E.add q1.val.1 q2.val.1) (e1.i.fn g)
      rw [h1, e1.E.add_assoc, e1.E.add_comm (e1.i.fn g) q2.val.1, ← e1.E.add_assoc], by
      change e2.E.add q1'.val.2 q2.val.2 = e2.E.add (e2.E.add q1.val.2 q2.val.2) (e2.E.neg (e2.i.fn g))
      rw [h2, e2.E.add_assoc, e2.E.add_comm (e2.E.neg (e2.i.fn g)) q2.val.2, ← e2.E.add_assoc]⟩)

private abbrev baerNegOp {A G : AbGrp} (e1 e2 : AbExt A G) :
    Quot (BaerRel e1 e2) → Quot (BaerRel e1 e2) :=
  Quot.lift (fun q => Quot.mk (BaerRel e1 e2) (baerNegPair q))
    (fun q1 q2 ⟨g, h1, h2⟩ => Quot.sound ⟨G.neg g, by
      change e1.E.neg q2.val.1 = e1.E.add (e1.E.neg q1.val.1) (e1.i.fn (G.neg g))
      rw [h1, ab_neg_add_rev, hom_neg], by
      change e2.E.neg q2.val.2 = e2.E.add (e2.E.neg q1.val.2) (e2.E.neg (e2.i.fn (G.neg g)))
      rw [h2, ab_neg_add_rev, hom_neg]⟩)

private abbrev baerGrp {A G : AbGrp} (e1 e2 : AbExt A G) : AbGrp where
  Carrier := Quot (BaerRel e1 e2)
  zero := Quot.mk (BaerRel e1 e2) (baerZeroPair e1 e2)
  add := baerAdd e1 e2
  neg := baerNegOp e1 e2
  add_assoc x y z := by
    induction x using Quot.ind with | _ q1 =>
    induction y using Quot.ind with | _ q2 =>
    induction z using Quot.ind with | _ q3 =>
    exact congrArg (Quot.mk (BaerRel e1 e2))
      (Subtype.ext (Prod.ext (e1.E.add_assoc _ _ _) (e2.E.add_assoc _ _ _)))
  add_comm x y := by
    induction x using Quot.ind with | _ q1 =>
    induction y using Quot.ind with | _ q2 =>
    exact congrArg (Quot.mk (BaerRel e1 e2))
      (Subtype.ext (Prod.ext (e1.E.add_comm _ _) (e2.E.add_comm _ _)))
  zero_add x := by
    induction x using Quot.ind with | _ q =>
    exact congrArg (Quot.mk (BaerRel e1 e2))
      (Subtype.ext (Prod.ext (e1.E.zero_add _) (e2.E.zero_add _)))
  add_neg x := by
    induction x using Quot.ind with | _ q =>
    exact congrArg (Quot.mk (BaerRel e1 e2))
      (Subtype.ext (Prod.ext (e1.E.add_neg _) (e2.E.add_neg _)))

private abbrev baerSum {A G : AbGrp} (e1 e2 : AbExt A G) : AbExt A G where
  E := baerGrp e1 e2
  i := {
    fn := fun g => Quot.mk (BaerRel e1 e2)
      ⟨(e1.i.fn g, e2.E.zero), Eq.trans ((e1.exact _).mpr ⟨g, rfl⟩) (hom_zero e2.p).symm⟩
    map_add := fun g1 g2 => congrArg (Quot.mk (BaerRel e1 e2))
      (Subtype.ext (Prod.ext (e1.i.map_add g1 g2) (e2.E.zero_add e2.E.zero).symm))
  }
  p := {
    fn := Quot.lift (fun q => e1.p.fn q.val.1) (fun q1 q2 ⟨g, h1, _⟩ => by
      rw [h1, e1.p.map_add, (e1.exact _).mpr ⟨g, rfl⟩, ab_add_zero])
    map_add := fun x y => by
      induction x using Quot.ind with | _ q1 =>
      induction y using Quot.ind with | _ q2 =>
      exact e1.p.map_add q1.val.1 q2.val.1
  }
  i_inj := fun g1 g2 h => by
    obtain ⟨h0, ha, hb⟩ := (baer_quot_eq_iff _ _).mp h
    change e1.i.fn g2 = e1.E.add (e1.i.fn g1) (e1.i.fn h0) at ha
    change e2.E.zero = e2.E.add e2.E.zero (e2.E.neg (e2.i.fn h0)) at hb
    rw [e2.E.zero_add] at hb
    have hh0_zero : e2.i.fn h0 = e2.i.fn G.zero := by
      have hneg := congrArg e2.E.neg hb
      rw [ab_neg_zero, ab_neg_neg] at hneg
      rw [hom_zero]
      exact hneg.symm
    have hh0 : h0 = G.zero := e2.i_inj h0 G.zero hh0_zero
    rw [hh0, hom_zero, ab_add_zero] at ha
    exact e1.i_inj g1 g2 ha.symm
  p_surj := fun a => by
    obtain ⟨x1, hx1⟩ := e1.p_surj a
    obtain ⟨x2, hx2⟩ := e2.p_surj a
    exact ⟨Quot.mk (BaerRel e1 e2) ⟨(x1, x2), Eq.trans hx1 hx2.symm⟩, hx1⟩
  exact := fun x => by
    induction x using Quot.ind with | _ q =>
    constructor
    · intro hq
      change e1.p.fn q.val.1 = A.zero at hq
      have hq2 : e2.p.fn q.val.2 = A.zero := Eq.trans q.property.symm hq
      obtain ⟨g1, hg1⟩ := (e1.exact q.val.1).mp hq
      obtain ⟨g2, hg2⟩ := (e2.exact q.val.2).mp hq2
      refine ⟨G.add g1 g2, ?_⟩
      apply Quot.sound
      refine ⟨G.neg g2, ?_, ?_⟩
      · change q.val.1 = e1.E.add (e1.i.fn (G.add g1 g2)) (e1.i.fn (G.neg g2))
        rw [← e1.i.map_add, G.add_assoc, G.add_neg, ab_add_zero, hg1]
      · change q.val.2 = e2.E.add e2.E.zero (e2.E.neg (e2.i.fn (G.neg g2)))
        rw [e2.E.zero_add, hom_neg, ab_neg_neg, hg2]
    · rintro ⟨g, hg⟩
      obtain ⟨h0, ha, _⟩ := (baer_quot_eq_iff _ _).mp hg
      change q.val.1 = e1.E.add (e1.i.fn g) (e1.i.fn h0) at ha
      change e1.p.fn q.val.1 = A.zero
      rw [ha, e1.p.map_add, (e1.exact _).mpr ⟨g, rfl⟩, (e1.exact _).mpr ⟨h0, rfl⟩, A.zero_add]

private def baerSum_resp {A G : AbGrp} {e1 e1' e2 e2' : AbExt A G}
    (φ1 : ExtHom e1 e1') (φ2 : ExtHom e2 e2') :
    ExtHom (baerSum e1 e2) (baerSum e1' e2') where
  hom := {
    fn := Quot.lift
      (fun q => Quot.mk (BaerRel e1' e2')
        ⟨(φ1.hom.fn q.val.1, φ2.hom.fn q.val.2), by rw [φ1.comm_p, φ2.comm_p, q.property]⟩)
      (fun q1 q2 ⟨g, h1, h2⟩ => Quot.sound ⟨g, by
        change φ1.hom.fn q2.val.1 = e1'.E.add (φ1.hom.fn q1.val.1) (e1'.i.fn g)
        rw [h1, φ1.hom.map_add, φ1.comm_i], by
        change φ2.hom.fn q2.val.2 = e2'.E.add (φ2.hom.fn q1.val.2) (e2'.E.neg (e2'.i.fn g))
        rw [h2, φ2.hom.map_add, hom_neg, φ2.comm_i]⟩)
    map_add := fun x y => by
      induction x using Quot.ind with | _ q1 =>
      induction y using Quot.ind with | _ q2 =>
      exact congrArg (Quot.mk (BaerRel e1' e2'))
        (Subtype.ext (Prod.ext (φ1.hom.map_add _ _) (φ2.hom.map_add _ _)))
  }
  comm_i := fun g => congrArg (Quot.mk (BaerRel e1' e2'))
    (Subtype.ext (Prod.ext (φ1.comm_i g) (hom_zero φ2.hom)))
  comm_p := fun x => by
    induction x using Quot.ind with | _ q =>
    exact φ1.comm_p q.val.1

private def baerSum_comm_hom {A G : AbGrp} (e1 e2 : AbExt A G) :
    ExtHom (baerSum e1 e2) (baerSum e2 e1) where
  hom := {
    fn := Quot.lift
      (fun q => Quot.mk (BaerRel e2 e1) ⟨(q.val.2, q.val.1), q.property.symm⟩)
      (fun q1 q2 ⟨g, h1, h2⟩ => Quot.sound ⟨G.neg g, by
        change q2.val.2 = e2.E.add q1.val.2 (e2.i.fn (G.neg g))
        rw [h2, hom_neg], by
        change q2.val.1 = e1.E.add q1.val.1 (e1.E.neg (e1.i.fn (G.neg g)))
        rw [h1, hom_neg, ab_neg_neg]⟩)
    map_add := fun x y => by
      induction x using Quot.ind with | _ q1 =>
      induction y using Quot.ind with | _ q2 =>
      rfl
  }
  comm_i := fun g => Quot.sound ⟨g, by
    dsimp only
    rw [e2.E.zero_add], by
    dsimp only
    rw [e1.E.add_neg]⟩
  comm_p := fun x => by
    induction x using Quot.ind with | _ q =>
    exact q.property.symm

private noncomputable def baerSum_assoc_hom {A G : AbGrp} (e1 e2 e3 : AbExt A G) :
    ExtHom (baerSum (baerSum e1 e2) e3) (baerSum e1 (baerSum e2 e3)) :=
  let mkAssoc (q12 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 })
      (z : e3.E.Carrier) (hz : e1.p.fn q12.val.1 = e3.p.fn z) :
      Quot (BaerRel e1 (baerSum e2 e3)) :=
    Quot.mk (BaerRel e1 (baerSum e2 e3))
      ⟨(q12.val.1, Quot.mk (BaerRel e2 e3)
          ⟨(q12.val.2, z), Eq.trans q12.property.symm hz⟩),
        q12.property⟩
  have hmkAssoc_indep : ∀ (q12 q12' : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 })
      (z : e3.E.Carrier) (hz : e1.p.fn q12.val.1 = e3.p.fn z) (hz' : e1.p.fn q12'.val.1 = e3.p.fn z),
      Quot.mk (BaerRel e1 e2) q12 = Quot.mk (BaerRel e1 e2) q12' →
      mkAssoc q12 z hz = mkAssoc q12' z hz' := by
    intro q12 q12' z hz hz' hq
    obtain ⟨g, h1, h2⟩ := (baer_quot_eq_iff q12 q12').mp hq
    apply Quot.sound
    refine ⟨g, h1, ?_⟩
    apply Quot.sound
    refine ⟨G.zero, ?_, ?_⟩
    · dsimp only [baerAddPair, baerNegPair]
      rw [h2, hom_zero, ab_add_zero]
    · dsimp only [baerAddPair, baerNegPair]
      rw [ab_neg_zero, ab_add_zero, hom_zero, ab_neg_zero, ab_add_zero]
  let rep12 (x12 : Quot (BaerRel e1 e2)) :
      { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 } :=
    Classical.choose (Quot.exists_rep x12)
  have hrep12 : ∀ x12, Quot.mk (BaerRel e1 e2) (rep12 x12) = x12 :=
    fun x12 => Classical.choose_spec (Quot.exists_rep x12)
  let rawFn (q : { q : Quot (BaerRel e1 e2) × e3.E.Carrier // (baerSum e1 e2).p.fn q.1 = e3.p.fn q.2 }) :
      Quot (BaerRel e1 (baerSum e2 e3)) :=
    mkAssoc (rep12 q.val.1) q.val.2 (by
      have hp := congrArg (baerSum e1 e2).p.fn (hrep12 q.val.1)
      exact Eq.trans hp q.property)
  have hrawFn_mk : ∀ (q12 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 })
      (z : e3.E.Carrier) (hz : (baerSum e1 e2).p.fn (Quot.mk (BaerRel e1 e2) q12) = e3.p.fn z),
      rawFn ⟨(Quot.mk (BaerRel e1 e2) q12, z), hz⟩ = mkAssoc q12 z hz :=
    fun q12 z hz => hmkAssoc_indep _ q12 z
      (Eq.trans (congrArg (baerSum e1 e2).p.fn (hrep12 _)) hz) hz (hrep12 _)
  {
    hom := {
      fn := Quot.lift rawFn
        (fun q1 q2 ⟨g, h1, h2⟩ => by
          obtain ⟨⟨x12, z1⟩, hz1⟩ := q1
          obtain ⟨⟨x12', z2⟩, hz2⟩ := q2
          change x12' = (baerSum e1 e2).E.add x12 ((baerSum e1 e2).i.fn g) at h1
          change z2 = e3.E.add z1 (e3.E.neg (e3.i.fn g)) at h2
          subst h1
          subst h2
          induction x12 using Quot.ind with | _ q12 =>
          rw [hrawFn_mk q12 z1 hz1]
          change mkAssoc q12 z1 hz1 = rawFn ⟨(Quot.mk (BaerRel e1 e2) (baerAddPair q12
            ⟨(e1.i.fn g, e2.E.zero), Eq.trans ((e1.exact _).mpr ⟨g, rfl⟩) (hom_zero e2.p).symm⟩),
            e3.E.add z1 (e3.E.neg (e3.i.fn g))), hz2⟩
          rw [hrawFn_mk _ _ hz2]
          apply Quot.sound
          refine ⟨g, rfl, ?_⟩
          apply Quot.sound
          refine ⟨G.neg g, ?_, ?_⟩
          · dsimp only [baerAddPair, baerNegPair]
            rw [ab_add_zero, hom_neg]
          · dsimp only [baerAddPair, baerNegPair]
            rw [ab_neg_zero, ab_add_zero, hom_neg, ab_neg_neg, e3.E.add_assoc,
                ab_neg_add, ab_add_zero])
      map_add := fun u v => by
        induction u using Quot.ind with | _ q1 =>
        induction v using Quot.ind with | _ q2 =>
        obtain ⟨⟨x12, z1⟩, hz1⟩ := q1
        obtain ⟨⟨y12, z2⟩, hz2⟩ := q2
        induction x12 using Quot.ind with | _ a12 =>
        induction y12 using Quot.ind with | _ b12 =>
        have h12 : (baerSum e1 e2).p.fn (Quot.mk (BaerRel e1 e2) (baerAddPair a12 b12)) =
            e3.p.fn (e3.E.add z1 z2) := by
          rw [e3.p.map_add, ← hz1, ← hz2]
          exact e1.p.map_add a12.val.1 b12.val.1
        change rawFn ⟨(Quot.mk (BaerRel e1 e2) (baerAddPair a12 b12), e3.E.add z1 z2), h12⟩ =
          baerAdd e1 (baerSum e2 e3)
            (rawFn ⟨(Quot.mk (BaerRel e1 e2) a12, z1), hz1⟩)
            (rawFn ⟨(Quot.mk (BaerRel e1 e2) b12, z2), hz2⟩)
        rw [hrawFn_mk, hrawFn_mk, hrawFn_mk]
        rfl
    }
    comm_i := fun g => by
      change rawFn ⟨(Quot.mk (BaerRel e1 e2) _, e3.E.zero), _⟩ = _
      rw [hrawFn_mk]
      rfl
    comm_p := fun u => by
      induction u using Quot.ind with | _ q =>
      obtain ⟨⟨x12, z⟩, hz⟩ := q
      induction x12 using Quot.ind with | _ q12 =>
      change (baerSum e1 (baerSum e2 e3)).p.fn (rawFn ⟨(Quot.mk (BaerRel e1 e2) q12, z), hz⟩) =
        e1.p.fn q12.val.1
      rw [hrawFn_mk]
  }

private def baerSum_zero_left_hom {A G : AbGrp} (e : AbExt A G) :
    ExtHom (baerSum (splitExt A G) e) e where
  hom := {
    fn := Quot.lift
      (fun q => e.E.add (e.i.fn q.val.1.1) q.val.2)
      (fun q1 q2 ⟨g, h1, h2⟩ => by
        have hg1 : q2.val.1.1 = G.add q1.val.1.1 g := congrArg Prod.fst h1
        rw [hg1, h2, e.i.map_add, e.E.add_assoc, ← e.E.add_assoc (e.i.fn g),
            e.E.add_comm (e.i.fn g) q1.val.2, e.E.add_assoc q1.val.2,
            e.E.add_neg, ab_add_zero])
    map_add := fun x y => by
      induction x using Quot.ind with | _ q1 =>
      induction y using Quot.ind with | _ q2 =>
      change e.E.add (e.i.fn (G.add q1.val.1.1 q2.val.1.1)) (e.E.add q1.val.2 q2.val.2) =
        e.E.add (e.E.add (e.i.fn q1.val.1.1) q1.val.2) (e.E.add (e.i.fn q2.val.1.1) q2.val.2)
      rw [e.i.map_add, ab_add_four]
  }
  comm_i := fun g => ab_add_zero e.E (e.i.fn g)
  comm_p := fun x => by
    induction x using Quot.ind with | _ q =>
    change e.p.fn (e.E.add (e.i.fn q.val.1.1) q.val.2) = q.val.1.2
    rw [e.p.map_add, (e.exact _).mpr ⟨q.val.1.1, rfl⟩, A.zero_add, ← q.property]; rfl

private abbrev baerNeg {A G : AbGrp} (e : AbExt A G) : AbExt A G where
  E := e.E
  i := {
    fn := fun g => e.i.fn (G.neg g)
    map_add := fun g1 g2 => by rw [ab_neg_add_rev, e.i.map_add]
  }
  p := e.p
  i_inj := fun g1 g2 h => by
    have h1 := e.i_inj _ _ h
    have h2 := congrArg G.neg h1
    rw [ab_neg_neg, ab_neg_neg] at h2
    exact h2
  p_surj := e.p_surj
  exact := fun x => by
    constructor
    · intro hx
      obtain ⟨g, hg⟩ := (e.exact x).mp hx
      refine ⟨G.neg g, ?_⟩
      dsimp only
      rw [ab_neg_neg, hg]
    · rintro ⟨g, hg⟩
      exact (e.exact x).mpr ⟨G.neg g, hg⟩

private def baerNeg_resp {A G : AbGrp} {e1 e2 : AbExt A G} (φ : ExtHom e1 e2) :
    ExtHom (baerNeg e1) (baerNeg e2) where
  hom := φ.hom
  comm_i := fun g => φ.comm_i (G.neg g)
  comm_p := φ.comm_p

private noncomputable def baerSum_neg_right_hom {A G : AbGrp} (e : AbExt A G) :
    ExtHom (baerSum e (baerNeg e)) (splitExt A G) :=
  let diffG : (q : { q : e.E.Carrier × e.E.Carrier // e.p.fn q.1 = e.p.fn q.2 }) → G.Carrier :=
    fun q =>
      Classical.choose ((e.exact (e.E.add q.val.1 (e.E.neg q.val.2))).mp (by
        rw [e.p.map_add, hom_neg, q.property, A.add_neg]))
  have hdiffG : ∀ q, e.i.fn (diffG q) = e.E.add q.val.1 (e.E.neg q.val.2) :=
    fun q => Classical.choose_spec ((e.exact (e.E.add q.val.1 (e.E.neg q.val.2))).mp (by
      rw [e.p.map_add, hom_neg, q.property, A.add_neg]))
  {
    hom := {
      fn := Quot.lift
        (fun q => (diffG q, e.p.fn q.val.1))
        (fun q1 q2 ⟨g, h1, h2⟩ => by
          apply Prod.ext
          · apply e.i_inj
            rw [hdiffG, hdiffG, h1, h2]
            change e.E.add q1.val.1 (e.E.neg q1.val.2) =
              e.E.add (e.E.add q1.val.1 (e.i.fn g))
                (e.E.neg (e.E.add q1.val.2 (e.E.neg (e.i.fn (G.neg g)))))
            rw [hom_neg, ab_neg_neg, ab_neg_add_rev, ab_add_four, e.E.add_neg, ab_add_zero]
          · rw [h1, e.p.map_add, (e.exact _).mpr ⟨g, rfl⟩, ab_add_zero])
      map_add := fun x y => by
        induction x using Quot.ind with | _ q1 =>
        induction y using Quot.ind with | _ q2 =>
        apply Prod.ext
        · apply e.i_inj
          change e.i.fn (diffG (baerAddPair q1 q2)) = e.i.fn (G.add (diffG q1) (diffG q2))
          rw [e.i.map_add, hdiffG, hdiffG, hdiffG]
          change e.E.add (e.E.add q1.val.1 q2.val.1) (e.E.neg (e.E.add q1.val.2 q2.val.2)) =
            e.E.add (e.E.add q1.val.1 (e.E.neg q1.val.2)) (e.E.add q2.val.1 (e.E.neg q2.val.2))
          rw [ab_neg_add_rev, ab_add_four]
        · exact e.p.map_add q1.val.1 q2.val.1
    }
    comm_i := fun g => by
      apply Prod.ext
      · apply e.i_inj
        rw [hdiffG]
        change e.E.add (e.i.fn g) (e.E.neg e.E.zero) = e.i.fn g
        rw [ab_neg_zero, ab_add_zero]
      · exact (e.exact _).mpr ⟨g, rfl⟩
    comm_p := fun x => by
      induction x using Quot.ind with | _ q =>
      rfl
  }

private def ext1Add (A G : AbGrp) : Ext1 A G → Ext1 A G → Ext1 A G :=
  quotLift2 (fun e1 e2 => Quot.mk (ExtEquiv A G) (baerSum e1 e2))
    (fun e1 _ _ ⟨φ2⟩ => Quot.sound ⟨baerSum_resp (extHom_refl e1) φ2⟩)
    (fun _ _ e2 ⟨φ1⟩ => Quot.sound ⟨baerSum_resp φ1 (extHom_refl e2)⟩)

private def ext1Neg (A G : AbGrp) : Ext1 A G → Ext1 A G :=
  Quot.lift (fun e => Quot.mk (ExtEquiv A G) (baerNeg e))
    (fun _ _ ⟨φ⟩ => Quot.sound ⟨baerNeg_resp φ⟩)

/-! ### Section 4: Right derived functor identification `R^1 Hom(A, G) ≅ Ext^1(A, G)` -/

private theorem derB1_refl {A G : AbGrp} {res : InjResPrefix G} (f : DerZ1 A res) :
    DerB1Rel A res f f :=
  ⟨AbHom.zero A res.I0, fun a => by
    rw [res.I1.add_neg]
    exact (hom_zero res.d0).symm⟩

private theorem derB1_symm {A G : AbGrp} {res : InjResPrefix G} {f1 f2 : DerZ1 A res}
    (h : DerB1Rel A res f1 f2) : DerB1Rel A res f2 f1 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨{ fn := fun a => res.I0.neg (k.fn a),
            map_add := fun a b => by rw [k.map_add, ab_neg_add_rev] }, fun a => ?_⟩
  have h1 := congrArg res.I1.neg (hk a)
  rw [ab_neg_add_rev, ab_neg_neg, res.I1.add_comm] at h1
  rw [hom_neg]
  exact h1

private theorem derB1_trans {A G : AbGrp} {res : InjResPrefix G} {f1 f2 f3 : DerZ1 A res}
    (h12 : DerB1Rel A res f1 f2) (h23 : DerB1Rel A res f2 f3) : DerB1Rel A res f1 f3 := by
  obtain ⟨k1, hk1⟩ := h12
  obtain ⟨k2, hk2⟩ := h23
  refine ⟨{ fn := fun a => res.I0.add (k1.fn a) (k2.fn a),
            map_add := fun a b => by rw [k1.map_add, k2.map_add, ab_add_four] }, fun a => ?_⟩
  rw [res.d0.map_add, ← hk1 a, ← hk2 a, res.I1.add_assoc,
      ← res.I1.add_assoc (res.I1.neg (f2.val.fn a)), ab_neg_add, res.I1.zero_add]

private theorem r1_eq_iff {A G : AbGrp} {res : InjResPrefix G} (f1 f2 : DerZ1 A res) :
    (Quot.mk (DerB1Rel A res) f1 : R1Hom A res) = Quot.mk (DerB1Rel A res) f2 ↔
      DerB1Rel A res f1 f2 :=
  ⟨quotExact derB1_refl derB1_symm derB1_trans, Quot.sound⟩

private def derZ1Add {A G : AbGrp} {res : InjResPrefix G} (f1 f2 : DerZ1 A res) :
    DerZ1 A res :=
  ⟨{ fn := fun a => res.I1.add (f1.val.fn a) (f2.val.fn a)
     map_add := fun a b => by rw [f1.val.map_add, f2.val.map_add, ab_add_four] },
   fun a => by rw [res.d1.map_add, f1.property a, f2.property a, res.I2.zero_add]⟩

private def r1Add (A : AbGrp) {G : AbGrp} (res : InjResPrefix G) :
    R1Hom A res → R1Hom A res → R1Hom A res :=
  quotLift2 (fun f1 f2 => Quot.mk (DerB1Rel A res) (derZ1Add f1 f2))
    (fun f1 f2 f2' ⟨h, hh⟩ => Quot.sound ⟨h, fun a => by
      change res.I1.add (res.I1.add (f1.val.fn a) (f2.val.fn a))
        (res.I1.neg (res.I1.add (f1.val.fn a) (f2'.val.fn a))) = res.d0.fn (h.fn a)
      rw [ab_neg_add_rev, ab_add_four, res.I1.add_neg, res.I1.zero_add, hh a]⟩)
    (fun f1 f1' f2 ⟨h, hh⟩ => Quot.sound ⟨h, fun a => by
      change res.I1.add (res.I1.add (f1.val.fn a) (f2.val.fn a))
        (res.I1.neg (res.I1.add (f1'.val.fn a) (f2.val.fn a))) = res.d0.fn (h.fn a)
      rw [ab_neg_add_rev, ab_add_four, res.I1.add_neg, ab_add_zero, hh a]⟩)

private theorem pullbackExt_resp {A G : AbGrp} {res : InjResPrefix G} {f1 f2 : DerZ1 A res}
    (hrel : DerB1Rel A res f1 f2) :
    ExtEquiv A G (pullbackExt res f1) (pullbackExt res f2) := by
  obtain ⟨h, hh⟩ := hrel
  refine ⟨{
    hom := {
      fn := fun x => ⟨(res.I0.add x.val.1 (res.I0.neg (h.fn x.val.2)), x.val.2), by
        rw [res.d0.map_add, hom_neg, x.property, ← hh x.val.2, ab_neg_add_rev, ab_neg_neg,
            res.I1.add_comm (res.I1.neg _), ← res.I1.add_assoc,
            res.I1.add_comm (f1.val.fn _) (f2.val.fn _), res.I1.add_assoc,
            res.I1.add_neg, ab_add_zero]⟩
      map_add := fun x y => Subtype.ext (Prod.ext (by
        change res.I0.add (res.I0.add x.val.1 y.val.1) (res.I0.neg (h.fn (A.add x.val.2 y.val.2))) =
          res.I0.add (res.I0.add x.val.1 (res.I0.neg (h.fn x.val.2)))
            (res.I0.add y.val.1 (res.I0.neg (h.fn y.val.2)))
        rw [h.map_add, ab_neg_add_rev, ab_add_four]) rfl)
    }
    comm_i := fun g => Subtype.ext (Prod.ext (by
      change res.I0.add (res.eps.fn g) (res.I0.neg (h.fn A.zero)) = res.eps.fn g
      rw [hom_zero, ab_neg_zero, ab_add_zero]) rfl)
    comm_p := fun _ => rfl
  }⟩

private def psiMap (A : AbGrp) {G : AbGrp} (res : InjResPrefix G) :
    R1Hom A res → Ext1 A G :=
  Quot.lift (fun f => Quot.mk (ExtEquiv A G) (pullbackExt res f))
    (fun _ _ hrel => Quot.sound (pullbackExt_resp hrel))

private noncomputable def psiMap_zero_hom {A G : AbGrp} (res : InjResPrefix G)
    (f0 : DerZ1 A res) (hf0 : ∀ a, f0.val.fn a = res.I1.zero) :
    ExtHom (pullbackExt res f0) (splitExt A G) :=
  let liftG : (x : (pullbackExt res f0).E.Carrier) → G.Carrier :=
    fun x => Classical.choose ((res.exact0 x.val.1).mp (Eq.trans x.property (hf0 x.val.2)))
  have hliftG : ∀ x, res.eps.fn (liftG x) = x.val.1 :=
    fun x => Classical.choose_spec ((res.exact0 x.val.1).mp (Eq.trans x.property (hf0 x.val.2)))
  {
    hom := {
      fn := fun x => (liftG x, x.val.2)
      map_add := fun x y => Prod.ext (res.eps_inj _ _ (by
        change res.eps.fn (liftG ((pullbackExt res f0).E.add x y)) =
          res.eps.fn (G.add (liftG x) (liftG y))
        rw [res.eps.map_add, hliftG, hliftG, hliftG]
        rfl)) rfl
    }
    comm_i := fun g => Prod.ext (res.eps_inj _ _ (hliftG _)) rfl
    comm_p := fun _ => rfl
  }

private def psiMap_add_hom {A G : AbGrp} (res : InjResPrefix G) (f1 f2 : DerZ1 A res) :
    ExtHom (baerSum (pullbackExt res f1) (pullbackExt res f2))
      (pullbackExt res (derZ1Add f1 f2)) where
  hom := {
    fn := Quot.lift
      (fun q => ⟨(res.I0.add q.val.1.val.1 q.val.2.val.1, q.val.1.val.2), by
        have hp : q.val.1.val.2 = q.val.2.val.2 := q.property
        change res.d0.fn (res.I0.add q.val.1.val.1 q.val.2.val.1) =
          res.I1.add (f1.val.fn q.val.1.val.2) (f2.val.fn q.val.1.val.2)
        rw [res.d0.map_add, q.val.1.property, q.val.2.property, hp]⟩)
      (fun q1 q2 ⟨g, h1, h2⟩ => Subtype.ext (Prod.ext (by
        have h1a : q2.val.1.val.1 = res.I0.add q1.val.1.val.1 (res.eps.fn g) :=
          congrArg (fun t => t.val.1) h1
        have h2a : q2.val.2.val.1 = res.I0.add q1.val.2.val.1 (res.I0.neg (res.eps.fn g)) :=
          congrArg (fun t => t.val.1) h2
        dsimp only
        rw [h1a, h2a, ab_add_four, res.I0.add_neg, ab_add_zero]) (by
        have h1b : q2.val.1.val.2 = A.add q1.val.1.val.2 A.zero :=
          congrArg (fun t => t.val.2) h1
        dsimp only
        rw [h1b, ab_add_zero])))
    map_add := fun x y => by
      induction x using Quot.ind with | _ q1 =>
      induction y using Quot.ind with | _ q2 =>
      exact Subtype.ext (Prod.ext (ab_add_four res.I0 _ _ _ _) rfl)
  }
  comm_i := fun g => Subtype.ext (Prod.ext (ab_add_zero res.I0 (res.eps.fn g)) rfl)
  comm_p := fun x => by
    induction x using Quot.ind with | _ q =>
    rfl

private theorem psiMap_inj {A G : AbGrp} (res : InjResPrefix G) (x y : R1Hom A res)
    (h : psiMap A res x = psiMap A res y) : x = y := by
  induction x using Quot.ind with | _ f1 =>
  induction y using Quot.ind with | _ f2 =>
  obtain ⟨φ⟩ := (ext1_eq_iff (pullbackExt res f1) (pullbackExt res f2)).mp h
  apply (r1_eq_iff f1 f2).mpr
  let pick : A.Carrier → (pullbackExt res f1).E.Carrier :=
    fun a => Classical.choose ((pullbackExt res f1).p_surj a)
  have hpick : ∀ a, (pick a).val.2 = a :=
    fun a => Classical.choose_spec ((pullbackExt res f1).p_surj a)
  have hdiff_indep : ∀ (u v : (pullbackExt res f1).E.Carrier),
      u.val.2 = v.val.2 →
      res.I0.add u.val.1 (res.I0.neg (φ.hom.fn u).val.1) =
      res.I0.add v.val.1 (res.I0.neg (φ.hom.fn v).val.1) := by
    intro u v huv
    have hp0 : (pullbackExt res f1).p.fn ((pullbackExt res f1).E.add u ((pullbackExt res f1).E.neg v)) = A.zero := by
      change A.add u.val.2 (A.neg v.val.2) = A.zero
      rw [huv, A.add_neg]
    obtain ⟨g, hg⟩ := ((pullbackExt res f1).exact _).mp hp0
    have hφg := congrArg φ.hom.fn hg
    rw [φ.comm_i, φ.hom.map_add, hom_neg] at hφg
    have hu1 : res.I0.add u.val.1 (res.I0.neg v.val.1) = res.eps.fn g :=
      (congrArg (fun t => t.val.1) hg).symm
    have hφ1 : res.I0.add (φ.hom.fn u).val.1 (res.I0.neg (φ.hom.fn v).val.1) = res.eps.fn g :=
      (congrArg (fun t => t.val.1) hφg).symm
    have heq : res.I0.add u.val.1 (res.I0.neg v.val.1) =
        res.I0.add (φ.hom.fn u).val.1 (res.I0.neg (φ.hom.fn v).val.1) :=
      Eq.trans hu1 hφ1.symm
    apply ab_sub_eq_zero res.I0
    rw [ab_neg_add_rev, ab_neg_neg, ab_add_four,
        res.I0.add_comm (res.I0.neg (φ.hom.fn u).val.1) (φ.hom.fn v).val.1]
    have h2 : res.I0.add (res.I0.add u.val.1 (res.I0.neg v.val.1))
        (res.I0.neg (res.I0.add (φ.hom.fn u).val.1 (res.I0.neg (φ.hom.fn v).val.1))) = res.I0.zero := by
      rw [heq, res.I0.add_neg]
    rw [ab_neg_add_rev, ab_neg_neg,
        res.I0.add_comm (res.I0.neg (φ.hom.fn u).val.1) (φ.hom.fn v).val.1] at h2
    exact h2
  refine ⟨{
    fn := fun a => res.I0.add (pick a).val.1 (res.I0.neg (φ.hom.fn (pick a)).val.1)
    map_add := fun a b => by
      have hsum_p : ((pullbackExt res f1).E.add (pick a) (pick b)).val.2 = (pick (A.add a b)).val.2 := by
        change A.add (pick a).val.2 (pick b).val.2 = (pick (A.add a b)).val.2
        rw [hpick a, hpick b, hpick (A.add a b)]
      rw [← hdiff_indep _ _ hsum_p]
      rw [φ.hom.map_add]
      change res.I0.add (res.I0.add (pick a).val.1 (pick b).val.1)
        (res.I0.neg (res.I0.add (φ.hom.fn (pick a)).val.1 (φ.hom.fn (pick b)).val.1)) = _
      rw [ab_neg_add_rev, ab_add_four]
  }, fun a => ?_⟩
  rw [res.d0.map_add, hom_neg, (pick a).property, (φ.hom.fn (pick a)).property]
  have hφp : (φ.hom.fn (pick a)).val.2 = a := Eq.trans (φ.comm_p (pick a)) (hpick a)
  rw [hpick a, hφp]

private theorem psiMap_surj {A G : AbGrp} (res : InjResPrefix G) (e : Ext1 A G) :
    ∃ x : R1Hom A res, psiMap A res x = e := by
  induction e using Quot.ind with | _ ex =>
  obtain ⟨t, ht⟩ := res.I0_inj G ex.E ex.i ex.i_inj res.eps
  let sec : A.Carrier → ex.E.Carrier := fun a => Classical.choose (ex.p_surj a)
  have hsec : ∀ a, ex.p.fn (sec a) = a := fun a => Classical.choose_spec (ex.p_surj a)
  have hd0t_indep : ∀ u v : ex.E.Carrier, ex.p.fn u = ex.p.fn v →
      res.d0.fn (t.fn u) = res.d0.fn (t.fn v) := by
    intro u v huv
    have hp0 : ex.p.fn (ex.E.add u (ex.E.neg v)) = A.zero := by
      rw [ex.p.map_add, hom_neg, huv, A.add_neg]
    obtain ⟨g, hg⟩ := (ex.exact _).mp hp0
    apply ab_sub_eq_zero res.I1
    rw [← hom_neg res.d0, ← res.d0.map_add, ← hom_neg t, ← t.map_add, ← hg, ht g]
    exact (res.exact0 _).mpr ⟨g, rfl⟩
  let f : DerZ1 A res :=
    ⟨{
      fn := fun a => res.d0.fn (t.fn (sec a))
      map_add := fun a b => by
        rw [← res.d0.map_add, ← t.map_add]
        apply hd0t_indep
        rw [hsec, ex.p.map_add, hsec, hsec]
    }, fun a => (res.exact1 _).mpr ⟨t.fn (sec a), rfl⟩⟩
  refine ⟨Quot.mk (DerB1Rel A res) f, ?_⟩
  apply (ext1_eq_iff (pullbackExt res f) ex).mpr
  apply extEquiv_symm
  refine ⟨{
    hom := {
      fn := fun u => ⟨(t.fn u, ex.p.fn u), hd0t_indep u (sec (ex.p.fn u)) (hsec _).symm⟩
      map_add := fun u v => Subtype.ext (Prod.ext (t.map_add u v) (ex.p.map_add u v))
    }
    comm_i := fun g => Subtype.ext (Prod.ext (ht g) ((ex.exact _).mpr ⟨g, rfl⟩))
    comm_p := fun _ => rfl
  }⟩

/-! ### Section 5: Barsotti-Weil theorem (`Pic^0(A, G) ≅ Ext^1(A, G)`) -/

private theorem pic_unit_left {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) :
    ∀ x, P.mul P.rig x = x := by
  obtain ⟨u, hu_reg, hu⟩ := P.reg_unit_left
  have hu0 : u A.zero = G.zero := by
    apply P.act_free _ P.rig
    rw [← P.proj_rig, ← hu P.rig, P.mul_rig]
  intro x
  rw [hu x, R.rigid1 u hu_reg hu0 (P.proj x), P.act_zero]

private theorem pic_unit_right {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) :
    ∀ x, P.mul x P.rig = x := by
  obtain ⟨u, hu_reg, hu⟩ := P.reg_unit_right
  have hu0 : u A.zero = G.zero := by
    apply P.act_free _ P.rig
    rw [← P.proj_rig, ← hu P.rig, P.mul_rig]
  intro x
  rw [hu x, R.rigid1 u hu_reg hu0 (P.proj x), P.act_zero]

private theorem pic_comm {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) :
    ∀ x y, P.mul x y = P.mul y x := by
  obtain ⟨c, hc_reg, hc⟩ := P.reg_comm
  have hc0 : c A.zero A.zero = G.zero := by
    apply P.act_free _ P.rig
    have h := hc P.rig P.rig
    rw [P.proj_rig, P.mul_rig] at h
    exact h.symm
  intro x y
  rw [hc x y, R.rigid2 c hc_reg hc0 (P.proj x) (P.proj y), P.act_zero]

private theorem pic_assoc {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) :
    ∀ x y z, P.mul (P.mul x y) z = P.mul x (P.mul y z) := by
  obtain ⟨α, hα_reg, hα⟩ := P.reg_assoc
  have hα0 : α A.zero A.zero A.zero = G.zero := by
    apply P.act_free _ P.rig
    have h := hα P.rig P.rig P.rig
    rw [P.proj_rig, P.mul_rig, P.mul_rig] at h
    exact h.symm
  intro x y z
  rw [hα x y z, R.rigid3 α hα_reg hα0 (P.proj x) (P.proj y) (P.proj z), P.act_zero]

private theorem pic_inv_exists {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) :
    ∀ x, ∃ y, P.mul x y = P.rig := by
  intro x
  obtain ⟨y0, hy0⟩ := P.proj_surj (A.neg (P.proj x))
  have hp : P.proj P.rig = P.proj (P.mul x y0) := by
    rw [P.proj_rig, P.proj_mul, hy0, A.add_neg]
  obtain ⟨g, hg⟩ := P.act_trans P.rig (P.mul x y0) hp
  refine ⟨P.act (G.neg g) y0, ?_⟩
  rw [P.mul_act_right, ← hg, ← P.act_add, ab_neg_add, P.act_zero]

private theorem pic_mul_unique {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R)
    (mul' : P.Carrier → P.Carrier → P.Carrier)
    (hreg : ∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
      ∀ x y, mul' x y = P.act (δ (P.proj x) (P.proj y)) (P.mul x y))
    (hrig : mul' P.rig P.rig = P.rig) :
    ∀ x y, mul' x y = P.mul x y := by
  obtain ⟨δ, hδ_reg, hδ⟩ := hreg
  have hδ0 : δ A.zero A.zero = G.zero := by
    apply P.act_free _ P.rig
    have h := hδ P.rig P.rig
    rw [P.proj_rig, P.mul_rig, hrig] at h
    exact h.symm
  intro x y
  rw [hδ x y, R.rigid2 δ hδ_reg hδ0 (P.proj x) (P.proj y), P.act_zero]

private theorem pic_iso_preserves_mul {A G : AbGrp} {R : RigiditySystem A G}
    {P1 P2 : PicZeroObj R} (φ : PicZeroIso P1 P2) :
    ∀ x y, φ.fn (P1.mul x y) = P2.mul (φ.fn x) (φ.fn y) := by
  obtain ⟨δ, hδ_reg, hδ⟩ := φ.reg_mul_diff
  have hδ0 : δ A.zero A.zero = G.zero := by
    apply P2.act_free _ P2.rig
    have h := hδ P1.rig P1.rig
    rw [P1.proj_rig, P1.mul_rig, φ.rig_eq, P2.mul_rig] at h
    exact h.symm
  intro x y
  rw [hδ x y, R.rigid2 δ hδ_reg hδ0 (P1.proj x) (P1.proj y), P2.act_zero]

private noncomputable abbrev picToExt {A G : AbGrp} {R : RigiditySystem A G}
    (P : PicZeroObj R) : AbExt A G where
  E := {
    Carrier := P.Carrier
    zero := P.rig
    add := P.mul
    neg := fun x => Classical.choose (pic_inv_exists P x)
    add_assoc := pic_assoc P
    add_comm := pic_comm P
    zero_add := pic_unit_left P
    add_neg := fun x => Classical.choose_spec (pic_inv_exists P x)
  }
  i := {
    fn := fun g => P.act g P.rig
    map_add := fun g1 g2 => by
      change P.act (G.add g1 g2) P.rig = P.mul (P.act g1 P.rig) (P.act g2 P.rig)
      rw [P.mul_act_left, P.mul_act_right, P.mul_rig, P.act_add]
  }
  p := {
    fn := P.proj
    map_add := P.proj_mul
  }
  i_inj := fun g1 g2 h => by
    change P.act g1 P.rig = P.act g2 P.rig at h
    apply ab_sub_eq_zero G
    apply P.act_free _ P.rig
    rw [G.add_comm, P.act_add, h, ← P.act_add, ab_neg_add, P.act_zero]
  p_surj := P.proj_surj
  exact := fun x => by
    constructor
    · intro hx
      exact P.act_trans P.rig x (Eq.trans P.proj_rig hx.symm)
    · rintro ⟨g, hg⟩
      change P.act g P.rig = x at hg
      change P.proj x = A.zero
      rw [← hg, P.proj_act, P.proj_rig]

private abbrev extToPic {A G : AbGrp} (R : RigiditySystem A G) (e : AbExt A G) :
    PicZeroObj R where
  Carrier := e.E.Carrier
  proj := e.p.fn
  act := fun g x => e.E.add (e.i.fn g) x
  rig := e.E.zero
  proj_rig := hom_zero e.p
  proj_act := fun g x => by rw [e.p.map_add, (e.exact _).mpr ⟨g, rfl⟩, A.zero_add]
  act_zero := fun x => by rw [hom_zero, e.E.zero_add]
  act_add := fun g h x => by rw [e.i.map_add, e.E.add_assoc]
  proj_surj := e.p_surj
  act_free := fun g x h => by
    have h0 : e.i.fn g = e.i.fn G.zero := by
      apply ab_add_left_cancel e.E (z := x)
      rw [e.E.add_comm x (e.i.fn g), h, hom_zero, ab_add_zero]
    exact e.i_inj g G.zero h0
  act_trans := fun x y hxy => by
    have hp : e.p.fn (e.E.add y (e.E.neg x)) = A.zero := by
      rw [e.p.map_add, hom_neg, hxy, A.add_neg]
    obtain ⟨g, hg⟩ := (e.exact _).mp hp
    refine ⟨g, ?_⟩
    rw [hg, e.E.add_assoc, ab_neg_add, ab_add_zero]
  mul := e.E.add
  proj_mul := e.p.map_add
  mul_rig := e.E.zero_add e.E.zero
  mul_act_left := fun g x y => e.E.add_assoc (e.i.fn g) x y
  mul_act_right := fun g x y => by
    rw [← e.E.add_assoc, e.E.add_comm x (e.i.fn g), e.E.add_assoc]
  reg_unit_left := ⟨fun _ => G.zero, R.reg1_zero, fun x => by
    rw [hom_zero, e.E.zero_add]⟩
  reg_unit_right := ⟨fun _ => G.zero, R.reg1_zero, fun x => by
    rw [hom_zero, e.E.zero_add, ab_add_zero]⟩
  reg_comm := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => by
    rw [hom_zero, e.E.zero_add, e.E.add_comm]⟩
  reg_assoc := ⟨fun _ _ _ => G.zero, R.reg3_zero, fun x y z => by
    rw [hom_zero, e.E.zero_add, e.E.add_assoc]⟩

private def picIso_to_extHom {A G : AbGrp} {R : RigiditySystem A G}
    {P1 P2 : PicZeroObj R} (φ : PicZeroIso P1 P2) :
    ExtHom (picToExt P1) (picToExt P2) where
  hom := {
    fn := φ.fn
    map_add := pic_iso_preserves_mul φ
  }
  comm_i := fun g => by
    change φ.fn (P1.act g P1.rig) = P2.act g P2.rig
    rw [φ.act_eq, φ.rig_eq]
  comm_p := φ.proj_eq

private def extHom_to_picIso {A G : AbGrp} (R : RigiditySystem A G)
    {e1 e2 : AbExt A G} (φ : ExtHom e1 e2) :
    PicZeroIso (extToPic R e1) (extToPic R e2) where
  fn := φ.hom.fn
  proj_eq := φ.comm_p
  act_eq := fun g x => by
    dsimp only
    rw [φ.hom.map_add, φ.comm_i]
  rig_eq := hom_zero φ.hom
  reg_mul_diff := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => by
    dsimp only
    rw [hom_zero, e2.E.zero_add, φ.hom.map_add]⟩

private def extToPic_picToExt_iso {A G : AbGrp} {R : RigiditySystem A G}
    (P : PicZeroObj R) : PicZeroIso (extToPic R (picToExt P)) P where
  fn := fun x => x
  proj_eq := fun _ => rfl
  act_eq := fun g x => by
    dsimp only
    rw [P.mul_act_left, pic_unit_left P]
  rig_eq := rfl
  reg_mul_diff := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => (P.act_zero _).symm⟩

private def picToExt_extToPic_hom {A G : AbGrp} (R : RigiditySystem A G)
    (e : AbExt A G) : ExtHom (picToExt (extToPic R e)) e where
  hom := { fn := fun x => x, map_add := fun _ _ => rfl }
  comm_i := fun g => ab_add_zero e.E (e.i.fn g)
  comm_p := fun _ => rfl

private noncomputable def phiMap {A G : AbGrp} (R : RigiditySystem A G) :
    PicZero R → Ext1 A G :=
  Quot.lift (fun P => Quot.mk (ExtEquiv A G) (picToExt P))
    (fun _ _ ⟨φ⟩ => Quot.sound ⟨picIso_to_extHom φ⟩)

private def phiInvMap {A G : AbGrp} (R : RigiditySystem A G) :
    Ext1 A G → PicZero R :=
  Quot.lift (fun e => Quot.mk (PicZeroEquiv R) (extToPic R e))
    (fun _ _ ⟨φ⟩ => Quot.sound ⟨extHom_to_picIso R φ⟩)

private theorem phi_phiInv {A G : AbGrp} (R : RigiditySystem A G) (e : Ext1 A G) :
    phiMap R (phiInvMap R e) = e := by
  induction e using Quot.ind with | _ ex =>
  exact Quot.sound ⟨picToExt_extToPic_hom R ex⟩

private theorem phiInv_phi {A G : AbGrp} (R : RigiditySystem A G) (x : PicZero R) :
    phiInvMap R (phiMap R x) = x := by
  induction x using Quot.ind with | _ P =>
  exact Quot.sound ⟨extToPic_picToExt_iso P⟩

/-! ### Section 6: Concrete nontrivial realization (`A = Z/2Z`, `G = Z`) -/

private abbrev z2Grp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

private abbrev intGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

private def z2IntRigidity : RigiditySystem z2Grp intGrp where
  IsReg1 := fun f => ∀ a, f a = f false
  IsReg2 := fun f => ∀ a b, f a b = f false false
  IsReg3 := fun f => ∀ a b c, f a b c = f false false false
  reg1_zero := fun _ => rfl
  reg2_zero := fun _ _ => rfl
  reg3_zero := fun _ _ _ => rfl
  rigid1 := fun _ hf h0 a => Eq.trans (hf a) h0
  rigid2 := fun _ hf h0 a b => Eq.trans (hf a b) h0
  rigid3 := fun _ hf h0 a b c => Eq.trans (hf a b c) h0

private theorem hom_z2_int_zero (f : AbHom z2Grp intGrp) (a : z2Grp.Carrier) :
    f.fn a = intGrp.zero := by
  have hz : f.fn false = (0 : Int) := hom_zero f
  cases a with
  | false => exact hz
  | true =>
    let v : Int := f.fn true
    have h2 : v + v = 0 := by
      have hm := f.map_add true true
      change f.fn false = v + v at hm
      exact Eq.trans hm.symm hz
    change v = 0
    omega

private def parityBool (n : Int) : Bool :=
  decide (n % 2 ≠ 0)

private theorem parityBool_add (m n : Int) :
    parityBool (m + n) = xor (parityBool m) (parityBool n) := by
  unfold parityBool
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    (have hsum : (m + n) % 2 = (m % 2 + n % 2) % 2 := Int.add_emod m n 2
     rw [hm, hn] at hsum
     simp [hm, hn, hsum])

private abbrev nonSplitExt : AbExt z2Grp intGrp where
  E := intGrp
  i := {
    fn := fun (n : Int) => 2 * n
    map_add := fun (m n : Int) => by change 2 * (m + n) = 2 * m + 2 * n; omega
  }
  p := {
    fn := parityBool
    map_add := parityBool_add
  }
  i_inj := fun (m n : Int) h => by change 2 * m = 2 * n at h; change m = n; omega
  p_surj := fun b => by
    cases b with
    | false => exact ⟨(0 : Int), rfl⟩
    | true => exact ⟨(1 : Int), rfl⟩
  exact := fun (n : Int) => by
    constructor
    · intro hn
      change parityBool n = false at hn
      unfold parityBool at hn
      have heven : n % 2 = 0 := by
        by_cases h : n % 2 = 0
        · exact h
        · simp [h] at hn
      refine ⟨n / 2, ?_⟩
      change 2 * (n / 2) = n
      omega
    · rintro ⟨(k : Int), hk⟩
      change 2 * k = n at hk
      subst hk
      change parityBool (2 * k) = false
      unfold parityBool
      have h0 : (2 * k) % 2 = 0 := by omega
      simp [h0]

private theorem nonSplitExt_not_split :
    ¬ ExtEquiv z2Grp intGrp nonSplitExt (splitExt z2Grp intGrp) := by
  rintro ⟨φ⟩
  have h2 : φ.hom.fn (2 : Int) = ((1 : Int), false) := φ.comm_i (1 : Int)
  have h1p : (φ.hom.fn (1 : Int)).2 = true := φ.comm_p (1 : Int)
  have hsum : φ.hom.fn (2 : Int) =
      ((φ.hom.fn (1 : Int)).1 + (φ.hom.fn (1 : Int)).1,
       xor (φ.hom.fn (1 : Int)).2 (φ.hom.fn (1 : Int)).2) :=
    φ.hom.map_add (1 : Int) (1 : Int)
  rw [h2, h1p] at hsum
  have hfst : (1 : Int) = (φ.hom.fn (1 : Int)).1 + (φ.hom.fn (1 : Int)).1 :=
    congrArg Prod.fst hsum
  omega

private def baerSum_nonSplit_split :
    ExtHom (baerSum nonSplitExt nonSplitExt) (splitExt z2Grp intGrp) where
  hom := {
    fn := Quot.lift
      (fun q => ((q.val.1 + q.val.2) / 2, parityBool q.val.1))
      (fun q1 q2 ⟨(g : Int), h1, h2⟩ => by
        let a1 : Int := q1.val.1
        let b1 : Int := q1.val.2
        change q2.val.1 = a1 + 2 * g at h1
        change q2.val.2 = b1 + -(2 * g) at h2
        apply Prod.ext
        · dsimp only
          rw [h1, h2]
          have heq : a1 + 2 * g + (b1 + -(2 * g)) = a1 + b1 := by omega
          exact (congrArg (· / 2) heq).symm
        · dsimp only
          rw [h1, parityBool_add]
          have h0 : parityBool (2 * g) = false := by
            unfold parityBool
            have hm : (2 * g) % 2 = 0 := by omega
            simp [hm]
          rw [h0]
          cases parityBool a1 <;> rfl)
    map_add := fun x y => by
      induction x using Quot.ind with | _ q1 =>
      induction y using Quot.ind with | _ q2 =>
      let a1 : Int := q1.val.1
      let b1 : Int := q1.val.2
      let a2 : Int := q2.val.1
      let b2 : Int := q2.val.2
      have hp1 : a1 % 2 = b1 % 2 := by
        have h : parityBool a1 = parityBool b1 := q1.property
        unfold parityBool at h
        have ha : a1 % 2 = 0 ∨ a1 % 2 = 1 := by omega
        have hb : b1 % 2 = 0 ∨ b1 % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h <;> omega
      have hp2 : a2 % 2 = b2 % 2 := by
        have h : parityBool a2 = parityBool b2 := q2.property
        unfold parityBool at h
        have ha : a2 % 2 = 0 ∨ a2 % 2 = 1 := by omega
        have hb : b2 % 2 = 0 ∨ b2 % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h <;> omega
      apply Prod.ext
      · change (a1 + a2 + (b1 + b2)) / 2 = (a1 + b1) / 2 + (a2 + b2) / 2
        omega
      · exact parityBool_add a1 a2
  }
  comm_i := fun (g : Int) => by
    apply Prod.ext
    · change (2 * g + 0) / 2 = g
      omega
    · change parityBool (2 * g) = false
      unfold parityBool
      have hm : (2 * g) % 2 = 0 := by omega
      simp [hm]
  comm_p := fun x => by
    induction x using Quot.ind with | _ q =>
    rfl

/-! ### Section 7: Assembly of the main theorem -/

private theorem main_part1 :
    ∀ (A G : AbGrp),
      (∀ (e1 e2 : AbExt A G) (φ : ExtHom e1 e2), IsInj φ.hom ∧ IsSurj φ.hom) ∧
      (∃ (addE : Ext1 A G → Ext1 A G → Ext1 A G) (negE : Ext1 A G → Ext1 A G),
        (∀ e1 e2 : AbExt A G,
          ∃ e12 : AbExt A G,
            e12.E.Carrier = Quot (BaerRel e1 e2) ∧
            addE (Quot.mk _ e1) (Quot.mk _ e2) = Quot.mk _ e12) ∧
        (∀ x y z : Ext1 A G, addE (addE x y) z = addE x (addE y z)) ∧
        (∀ x y : Ext1 A G, addE x y = addE y x) ∧
        (∀ x : Ext1 A G, addE (Quot.mk _ (splitExt A G)) x = x) ∧
        (∀ x : Ext1 A G, addE x (negE x) = Quot.mk _ (splitExt A G)) ∧
        (∀ (res : InjResPrefix G),
          ∃ (addR : R1Hom A res → R1Hom A res → R1Hom A res)
            (Psi : R1Hom A res → Ext1 A G),
            (∀ f : DerZ1 A res, Psi (Quot.mk _ f) = Quot.mk _ (pullbackExt res f)) ∧
            Psi (r1Zero A res) = Quot.mk _ (splitExt A G) ∧
            (∀ x y : R1Hom A res, Psi (addR x y) = addE (Psi x) (Psi y)) ∧
            (∀ x y : R1Hom A res, Psi x = Psi y → x = y) ∧
            (∀ e : Ext1 A G, ∃ x : R1Hom A res, Psi x = e)) ∧
        (∀ (R : RigiditySystem A G),
          (∀ (P : PicZeroObj R),
            (∀ x, P.mul P.rig x = x) ∧
            (∀ x, P.mul x P.rig = x) ∧
            (∀ x y, P.mul x y = P.mul y x) ∧
            (∀ x y z, P.mul (P.mul x y) z = P.mul x (P.mul y z)) ∧
            (∀ x, ∃ y, P.mul x y = P.rig) ∧
            (∀ (mul' : P.Carrier → P.Carrier → P.Carrier),
              (∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
                ∀ x y, mul' x y = P.act (δ (P.proj x) (P.proj y)) (P.mul x y)) →
              mul' P.rig P.rig = P.rig →
              ∀ x y, mul' x y = P.mul x y)) ∧
          (∀ (P1 P2 : PicZeroObj R) (φ : PicZeroIso P1 P2),
            ∀ x y, φ.fn (P1.mul x y) = P2.mul (φ.fn x) (φ.fn y)) ∧
          (∃ (addP : PicZero R → PicZero R → PicZero R)
             (zeroP : PicZero R)
             (negP : PicZero R → PicZero R)
             (Phi : PicZero R → Ext1 A G),
            (∀ x y z : PicZero R, addP (addP x y) z = addP x (addP y z)) ∧
            (∀ x y : PicZero R, addP x y = addP y x) ∧
            (∀ x : PicZero R, addP zeroP x = x) ∧
            (∀ x : PicZero R, addP x (negP x) = zeroP) ∧
            Phi zeroP = Quot.mk _ (splitExt A G) ∧
            (∀ x y : PicZero R, Phi (addP x y) = addE (Phi x) (Phi y)) ∧
            (∀ x y : PicZero R, Phi x = Phi y → x = y) ∧
            (∀ e : Ext1 A G, ∃ x : PicZero R, Phi x = e)))) := by
  intro A G
  refine ⟨fun _ _ φ => short_five_lemma φ, ext1Add A G, ext1Neg A G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 e2
    exact ⟨baerSum e1 e2, rfl, rfl⟩
  · intro x y z
    induction x using Quot.ind with | _ e1 =>
    induction y using Quot.ind with | _ e2 =>
    induction z using Quot.ind with | _ e3 =>
    exact Quot.sound ⟨baerSum_assoc_hom e1 e2 e3⟩
  · intro x y
    induction x using Quot.ind with | _ e1 =>
    induction y using Quot.ind with | _ e2 =>
    exact Quot.sound ⟨baerSum_comm_hom e1 e2⟩
  · intro x
    induction x using Quot.ind with | _ e =>
    exact Quot.sound ⟨baerSum_zero_left_hom e⟩
  · intro x
    induction x using Quot.ind with | _ e =>
    exact Quot.sound ⟨baerSum_neg_right_hom e⟩
  · intro res
    refine ⟨r1Add A res, psiMap A res, fun _ => rfl, ?_, ?_, psiMap_inj res, psiMap_surj res⟩
    · exact Quot.sound ⟨psiMap_zero_hom res _ (fun _ => rfl)⟩
    · intro x y
      induction x using Quot.ind with | _ f1 =>
      induction y using Quot.ind with | _ f2 =>
      exact Quot.sound (extEquiv_symm ⟨psiMap_add_hom res f1 f2⟩)
  · intro R
    refine ⟨fun P => ⟨pic_unit_left P, pic_unit_right P, pic_comm P, pic_assoc P,
                      pic_inv_exists P, pic_mul_unique P⟩,
            fun _ _ φ => pic_iso_preserves_mul φ,
            fun x y => phiInvMap R (ext1Add A G (phiMap R x) (phiMap R y)),
            phiInvMap R (Quot.mk _ (splitExt A G)),
            fun x => phiInvMap R (ext1Neg A G (phiMap R x)),
            phiMap R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      dsimp only
      rw [phi_phiInv, phi_phiInv]
      congr 1
      generalize phiMap R x = ex
      generalize phiMap R y = ey
      generalize phiMap R z = ez
      induction ex using Quot.ind with | _ e1 =>
      induction ey using Quot.ind with | _ e2 =>
      induction ez using Quot.ind with | _ e3 =>
      exact Quot.sound ⟨baerSum_assoc_hom e1 e2 e3⟩
    · intro x y
      dsimp only
      congr 1
      generalize phiMap R x = ex
      generalize phiMap R y = ey
      induction ex using Quot.ind with | _ e1 =>
      induction ey using Quot.ind with | _ e2 =>
      exact Quot.sound ⟨baerSum_comm_hom e1 e2⟩
    · intro x
      dsimp only
      have hphi := phi_phiInv R (Quot.mk (ExtEquiv A G) (splitExt A G) : Ext1 A G)
      rw [hphi]
      have h0 : ext1Add A G (Quot.mk (ExtEquiv A G) (splitExt A G)) (phiMap R x) = phiMap R x := by
        generalize phiMap R x = ex
        induction ex using Quot.ind with | _ e =>
        exact Quot.sound ⟨baerSum_zero_left_hom e⟩
      rw [h0, phiInv_phi]
    · intro x
      dsimp only
      rw [phi_phiInv]
      congr 1
      generalize phiMap R x = ex
      induction ex using Quot.ind with | _ e =>
      exact Quot.sound ⟨baerSum_neg_right_hom e⟩
    · exact phi_phiInv R _
    · intro x y
      exact phi_phiInv R _
    · intro x y hxy
      have h := congrArg (phiInvMap R) hxy
      rw [phiInv_phi, phiInv_phi] at h
      exact h
    · intro e
      exact ⟨phiInvMap R e, phi_phiInv R e⟩

private theorem main_part2 :
    ∃ (A G : AbGrp) (R : RigiditySystem A G),
      (∀ f : AbHom A G, ∀ a : A.Carrier, f.fn a = G.zero) ∧
      (∃ (e : AbExt A G) (P : PicZeroObj R),
        ¬ ExtEquiv A G e (splitExt A G) ∧
        (∃ (e2 : AbExt A G),
          e2.E.Carrier = Quot (BaerRel e e) ∧
          ExtEquiv A G e2 (splitExt A G)) ∧
        (∃ (eP : AbExt A G),
          eP.E.Carrier = P.Carrier ∧
          ExtEquiv A G eP e)) := by
  refine ⟨z2Grp, intGrp, z2IntRigidity, hom_z2_int_zero,
          nonSplitExt, extToPic z2IntRigidity nonSplitExt,
          nonSplitExt_not_split,
          ⟨baerSum nonSplitExt nonSplitExt, rfl, ⟨baerSum_nonSplit_split⟩⟩,
          ⟨picToExt (extToPic z2IntRigidity nonSplitExt), rfl,
           ⟨picToExt_extToPic_hom z2IntRigidity nonSplitExt⟩⟩⟩

end OMA.S_mo_332060.Proof

theorem OMA.solution : type_of% @OMA.S_mo_332060.main :=
  ⟨OMA.S_mo_332060.Proof.main_part1, OMA.S_mo_332060.Proof.main_part2⟩
