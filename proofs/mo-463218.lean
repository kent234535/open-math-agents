import OMAStatements.S_mo_463218

open OMA.S_mo_463218

namespace OMA.P_mo_463218

/-! ## Section 1: Basic Commutative Ring & Quotient Utilities -/

section BasicAlg

private theorem ring_add_zero (R : CommRingObj) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRingObj) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_add_left_cancel (R : CommRingObj) {a b c : R.carrier}
    (h : R.add c a = R.add c b) : a = b := by
  have h1 := congrArg (R.add (R.neg c)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_neg_zero (R : CommRingObj) : R.neg R.zero = R.zero := by
  apply ring_add_left_cancel R (c := R.zero)
  rw [ring_add_right_neg R, R.zero_add]

private theorem ring_neg_neg (R : CommRingObj) (a : R.carrier) : R.neg (R.neg a) = a := by
  apply ring_add_left_cancel R (c := R.neg a)
  rw [ring_add_right_neg R, R.add_left_neg]

private theorem ring_neg_add (R : CommRingObj) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_add_left_cancel R (c := R.add a b)
  rw [ring_add_right_neg R, R.add_assoc a b, ← R.add_assoc b (R.neg a),
    R.add_comm b (R.neg a), R.add_assoc (R.neg a) b, ring_add_right_neg R,
    ring_add_zero R, ring_add_right_neg R]

private theorem ring_mul_one (R : CommRingObj) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRingObj) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CommRingObj) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (c := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero R]

private theorem ring_zero_mul (R : CommRingObj) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero R]

private theorem ring_mul_neg (R : CommRingObj) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_add_left_cancel R (c := R.mul a b)
  rw [← R.left_distrib, ring_add_right_neg R, ring_mul_zero R, ring_add_right_neg R]

private theorem ring_neg_mul (R : CommRingObj) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg R, R.mul_comm]

private theorem ringHom_map_zero {A B : CommRingObj} (f : RingHomObj A B) :
    f.toFun A.zero = B.zero := by
  apply ring_add_left_cancel B (c := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ring_add_zero B]

private theorem ringHom_map_neg {A B : CommRingObj} (f : RingHomObj A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ring_add_left_cancel B (c := f.toFun a)
  rw [← f.map_add, ring_add_right_neg A, ringHom_map_zero f, ring_add_right_neg B]

private theorem ringHom_map_pow {A B : CommRingObj} (f : RingHomObj A B) (a : A.carrier) :
    ∀ n : Nat, f.toFun (ringPow A a n) = ringPow B (f.toFun a) n
  | 0 => f.map_one
  | n + 1 => by
    change f.toFun (A.mul (ringPow A a n) a) = B.mul (ringPow B (f.toFun a) n) (f.toFun a)
    rw [f.map_mul, ringHom_map_pow f a n]

private theorem ringPow_one (R : CommRingObj) : ∀ n : Nat, ringPow R R.one n = R.one
  | 0 => rfl
  | n + 1 => by
    change R.mul (ringPow R R.one n) R.one = R.one
    rw [ringPow_one R n, R.one_mul]

private theorem ringPow_mul (R : CommRingObj) (a b : R.carrier) :
    ∀ n : Nat, ringPow R (R.mul a b) n = R.mul (ringPow R a n) (ringPow R b n)
  | 0 => (R.one_mul R.one).symm
  | n + 1 => by
    change R.mul (ringPow R (R.mul a b) n) (R.mul a b) =
      R.mul (R.mul (ringPow R a n) a) (R.mul (ringPow R b n) b)
    rw [ringPow_mul R a b n, R.mul_assoc (ringPow R a n),
      ← R.mul_assoc (ringPow R b n) a b, R.mul_comm (ringPow R b n) a,
      R.mul_assoc a (ringPow R b n) b, ← R.mul_assoc (ringPow R a n) a]

private theorem gRing_act_zero {G : GroupObj} (A : GRingObj G) (g : G.carrier) :
    A.act g A.zero = A.zero := by
  apply ring_add_left_cancel A.toCommRingObj (c := A.act g A.zero)
  rw [← A.act_add, A.zero_add, ring_add_zero A.toCommRingObj]

private theorem gRing_act_neg {G : GroupObj} (A : GRingObj G) (g : G.carrier) (a : A.carrier) :
    A.act g (A.neg a) = A.neg (A.act g a) := by
  apply ring_add_left_cancel A.toCommRingObj (c := A.act g a)
  rw [← A.act_add, ring_add_right_neg A.toCommRingObj, gRing_act_zero A g,
    ring_add_right_neg A.toCommRingObj]

private theorem gRing_act_pow {G : GroupObj} (A : GRingObj G) (g : G.carrier) (a : A.carrier) :
    ∀ n : Nat, A.act g (ringPow A.toCommRingObj a n) = ringPow A.toCommRingObj (A.act g a) n
  | 0 => A.act_one_elem g
  | n + 1 => by
    change A.act g (A.mul (ringPow A.toCommRingObj a n) a) = _
    rw [A.act_mul_elem, gRing_act_pow A g a n]; rfl

private theorem quot_exact {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x) (htrans : ∀ x y z, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop :=
    Quot.lift (fun x => r a x)
      (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy,
        fun hay => htrans a y x hay (hsym x y hxy)⟩)
  have hP : P (Quot.mk r a) = P (Quot.mk r b) := congrArg P h
  exact Eq.mp hP (hrefl a)

private def quotLift₂ {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (h2 : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (h1 : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift (fun a => Quot.lift (f a) (h2 a))
    (fun a1 a2 ha => funext (fun q => Quot.inductionOn q (fun b => h1 a1 a2 b ha)))


private theorem idealRel_refl {G : GroupObj} (A : GRingObj G) (I : GIdeal A) (x : A.carrier) :
    idealRel A I x x := by
  change I.mem (A.add x (A.neg x))
  rw [ring_add_right_neg A.toCommRingObj]
  exact I.zero_mem

private theorem idealRel_symm {G : GroupObj} (A : GRingObj G) (I : GIdeal A) {x y : A.carrier}
    (h : idealRel A I x y) : idealRel A I y x := by
  have hneg : A.neg (A.add x (A.neg y)) = A.add y (A.neg x) := by
    rw [ring_neg_add A.toCommRingObj, ring_neg_neg A.toCommRingObj, A.add_comm]
  rw [idealRel, ← hneg]
  exact I.neg_mem h

private theorem idealRel_trans {G : GroupObj} (A : GRingObj G) (I : GIdeal A) {x y z : A.carrier}
    (h1 : idealRel A I x y) (h2 : idealRel A I y z) : idealRel A I x z := by
  have hsum : A.add (A.add x (A.neg y)) (A.add y (A.neg z)) = A.add x (A.neg z) := by
    rw [A.add_assoc x (A.neg y), ← A.add_assoc (A.neg y) y (A.neg z),
      A.add_left_neg, A.zero_add]
  rw [idealRel, ← hsum]
  exact I.add_mem h1 h2

private theorem idealRel_exact {G : GroupObj} (A : GRingObj G) (I : GIdeal A) {x y : A.carrier}
    (h : Quot.mk (idealRel A I) x = Quot.mk (idealRel A I) y) : idealRel A I x y :=
  quot_exact (idealRel_refl A I) (fun _ _ => idealRel_symm A I)
    (fun _ _ _ => idealRel_trans A I) h

private theorem subIdealRel_exact {G : GroupObj} (A : GRingObj G) (I J : GIdeal A)
    {x y : {a : A.carrier // I.mem a}}
    (h : Quot.mk (subIdealRel A I J) x = Quot.mk (subIdealRel A I J) y) : subIdealRel A I J x y :=
  quot_exact (r := subIdealRel A I J) (fun a => idealRel_refl A J a.val)
    (fun _ _ => idealRel_symm A J) (fun _ _ _ => idealRel_trans A J) h

/-- Quotient G-module A / I, optionally twisted by a G-invariant character chi^m. -/
private def quotIdealGMod {G : GroupObj} (A : GRingObj G) (I : GIdeal A)
    (chi : G.carrier → A.carrier)
    (hchi1 : chi G.one = A.one)
    (hchimul : ∀ g h, chi (G.mul g h) = A.mul (chi g) (chi h))
    (hchiinv : ∀ g h, A.act g (chi h) = chi h)
    (m : Nat) : GModObj G where
  carrier := Quot (idealRel A I)
  zero := Quot.mk (idealRel A I) A.zero
  add := quotLift₂ (fun x y => Quot.mk (idealRel A I) (A.add x y))
    (fun a b1 b2 hb => Quot.sound (by
      have h : A.add (A.add a b1) (A.neg (A.add a b2)) = A.add b1 (A.neg b2) := by
        rw [ring_neg_add A.toCommRingObj, A.add_assoc a b1,
          ← A.add_assoc b1 (A.neg a), A.add_comm b1 (A.neg a),
          A.add_assoc (A.neg a) b1, ← A.add_assoc a (A.neg a),
          ring_add_right_neg A.toCommRingObj, A.zero_add]
      change I.mem (A.add (A.add a b1) (A.neg (A.add a b2)))
      rw [h]; exact hb))
    (fun a1 a2 b ha => Quot.sound (by
      have h : A.add (A.add a1 b) (A.neg (A.add a2 b)) = A.add a1 (A.neg a2) := by
        rw [ring_neg_add A.toCommRingObj, A.add_assoc a1 b,
          ← A.add_assoc b (A.neg a2), A.add_comm b (A.neg a2),
          A.add_assoc (A.neg a2) b, ring_add_right_neg A.toCommRingObj,
          ring_add_zero A.toCommRingObj]
      change I.mem (A.add (A.add a1 b) (A.neg (A.add a2 b)))
      rw [h]; exact ha))
  neg := Quot.lift (fun x => Quot.mk (idealRel A I) (A.neg x))
    (fun a b hab => Quot.sound (by
      have h : A.add (A.neg a) (A.neg (A.neg b)) = A.neg (A.add a (A.neg b)) := by
        rw [ring_neg_add A.toCommRingObj]
      change I.mem (A.add (A.neg a) (A.neg (A.neg b)))
      rw [h]; exact I.neg_mem hab))
  act g := Quot.lift (fun x => Quot.mk (idealRel A I) (A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g x)))
    (fun a b hab => Quot.sound (by
      have h : A.add (A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g a))
          (A.neg (A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g b))) =
          A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g (A.add a (A.neg b))) := by
        rw [A.act_add, gRing_act_neg A g b, A.left_distrib, ring_mul_neg A.toCommRingObj]
      change I.mem _
      rw [h]; exact I.mul_mem _ (I.act_mem g hab)))
  add_assoc := fun x y z => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => congrArg (Quot.mk _) (A.add_assoc a b c))))
  add_comm := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => congrArg (Quot.mk _) (A.add_comm a b)))
  zero_add := fun x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (A.zero_add a))
  add_left_neg := fun x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (A.add_left_neg a))
  act_one := fun x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (by
    rw [hchi1, ringPow_one A.toCommRingObj m, A.one_mul, A.act_one]))
  act_mul := fun g h x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (by
    rw [hchimul, ringPow_mul A.toCommRingObj, A.act_mul, A.act_mul_elem,
      gRing_act_pow A g (chi h) m, hchiinv, A.mul_assoc]))
  act_add := fun g x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => congrArg (Quot.mk _) (by
    rw [A.act_add, A.left_distrib])))

/-- Subquotient G-module I / J for G-stable ideals J <= I, twisted by chi^m. -/
private def subQuotGMod {G : GroupObj} (A : GRingObj G) (I J : GIdeal A)
    (chi : G.carrier → A.carrier)
    (hchi1 : chi G.one = A.one)
    (hchimul : ∀ g h, chi (G.mul g h) = A.mul (chi g) (chi h))
    (hchiinv : ∀ g h, A.act g (chi h) = chi h)
    (m : Nat) : GModObj G where
  carrier := Quot (subIdealRel A I J)
  zero := Quot.mk (subIdealRel A I J) ⟨A.zero, I.zero_mem⟩
  add := quotLift₂ (fun x y => Quot.mk (subIdealRel A I J) ⟨A.add x.val y.val, I.add_mem x.property y.property⟩)
    (fun a b1 b2 hb => Quot.sound (by
      have h : A.add (A.add a.val b1.val) (A.neg (A.add a.val b2.val)) = A.add b1.val (A.neg b2.val) := by
        rw [ring_neg_add A.toCommRingObj, A.add_assoc a.val b1.val,
          ← A.add_assoc b1.val (A.neg a.val), A.add_comm b1.val (A.neg a.val),
          A.add_assoc (A.neg a.val) b1.val, ← A.add_assoc a.val (A.neg a.val),
          ring_add_right_neg A.toCommRingObj, A.zero_add]
      change J.mem (A.add (A.add a.val b1.val) (A.neg (A.add a.val b2.val)))
      rw [h]; exact hb))
    (fun a1 a2 b ha => Quot.sound (by
      have h : A.add (A.add a1.val b.val) (A.neg (A.add a2.val b.val)) = A.add a1.val (A.neg a2.val) := by
        rw [ring_neg_add A.toCommRingObj, A.add_assoc a1.val b.val,
          ← A.add_assoc b.val (A.neg a2.val), A.add_comm b.val (A.neg a2.val),
          A.add_assoc (A.neg a2.val) b.val, ring_add_right_neg A.toCommRingObj,
          ring_add_zero A.toCommRingObj]
      change J.mem (A.add (A.add a1.val b.val) (A.neg (A.add a2.val b.val)))
      rw [h]; exact ha))
  neg := Quot.lift (fun x => Quot.mk (subIdealRel A I J) ⟨A.neg x.val, I.neg_mem x.property⟩)
    (fun a b hab => Quot.sound (by
      have h : A.add (A.neg a.val) (A.neg (A.neg b.val)) = A.neg (A.add a.val (A.neg b.val)) := by
        rw [ring_neg_add A.toCommRingObj]
      change J.mem (A.add (A.neg a.val) (A.neg (A.neg b.val)))
      rw [h]; exact J.neg_mem hab))
  act g := Quot.lift
    (fun x => Quot.mk (subIdealRel A I J)
      ⟨A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g x.val), I.mul_mem _ (I.act_mem g x.property)⟩)
    (fun a b hab => Quot.sound (by
      have h : A.add (A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g a.val))
          (A.neg (A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g b.val))) =
          A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g (A.add a.val (A.neg b.val))) := by
        rw [A.act_add, gRing_act_neg A g b.val, A.left_distrib, ring_mul_neg A.toCommRingObj]
      change J.mem _
      rw [h]; exact J.mul_mem _ (J.act_mem g hab)))
  add_assoc := fun x y z => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.val b.val c.val)))))
  add_comm := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.val b.val))))
  zero_add := fun x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.val)))
  add_left_neg := fun x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (Subtype.ext (A.add_left_neg a.val)))
  act_one := fun x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (Subtype.ext (by
    change A.mul (ringPow A.toCommRingObj (chi G.one) m) (A.act G.one a.val) = a.val
    rw [hchi1, ringPow_one A.toCommRingObj m, A.one_mul, A.act_one])))
  act_mul := fun g h x => Quot.inductionOn x (fun a => congrArg (Quot.mk _) (Subtype.ext (by
    change A.mul (ringPow A.toCommRingObj (chi (G.mul g h)) m) (A.act (G.mul g h) a.val) =
      A.mul (ringPow A.toCommRingObj (chi g) m) (A.act g (A.mul (ringPow A.toCommRingObj (chi h) m) (A.act h a.val)))
    rw [hchimul, ringPow_mul A.toCommRingObj, A.act_mul, A.act_mul_elem,
      gRing_act_pow A g (chi h) m, hchiinv, A.mul_assoc])))
  act_add := fun g x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => congrArg (Quot.mk _) (Subtype.ext (by
    change A.mul _ (A.act g (A.add a.val b.val)) = _
    rw [A.act_add, A.left_distrib]))))

end BasicAlg

/-! ## Section 2: Part 1 — General Fontaine Period Pair Theorem -/

section GeneralFontaine

/-- Principal ideal u^n A when u is a semi-invariant with g(u) = chi(g) * u. -/
private abbrev principalPowIdeal {G : GroupObj} (A : GRingObj G) (u : A.carrier)
    (chi : G.carrier → A.carrier)
    (hact : ∀ g, A.act g u = A.mul (chi g) u) (n : Nat) : GIdeal A where
  mem := principalPowMem A u n
  zero_mem := ⟨A.zero, (ring_mul_zero A.toCommRingObj _).symm⟩
  add_mem := fun ⟨y1, h1⟩ ⟨y2, h2⟩ => ⟨A.add y1 y2, by rw [h1, h2, A.left_distrib]⟩
  neg_mem := fun ⟨y, h⟩ => ⟨A.neg y, by rw [h, ring_mul_neg A.toCommRingObj]⟩
  mul_mem := fun r _ ⟨y, h⟩ => ⟨A.mul r y, by
    rw [h, ← A.mul_assoc, A.mul_comm r (ringPow A.toCommRingObj u n), A.mul_assoc]⟩
  act_mem := fun g _ ⟨y, h⟩ => ⟨A.mul (ringPow A.toCommRingObj (chi g) n) (A.act g y), by
    rw [h, A.act_mul_elem, gRing_act_pow A g u n, hact g, ringPow_mul A.toCommRingObj,
      A.mul_comm (ringPow A.toCommRingObj (chi g) n) (ringPow A.toCommRingObj u n), A.mul_assoc]⟩

/-- The induced Hodge-de Rham filtration Fil^n B_cris^+ as a G-stable ideal. -/
private abbrev filIdeal {G : GroupObj} (P : FontainePeriodPair G) (n : Nat) : GIdeal P.B_cris :=
  let IdR := principalPowIdeal P.B_dR (P.ι.toFun P.t) (fun g => P.ι.toFun (P.chi g))
    (fun g => by rw [← P.ι.map_act, P.act_t g, P.ι.map_mul]) n
  { mem := filMem P n
    zero_mem := by
      change IdR.mem (P.ι.toFun P.B_cris.zero)
      rw [ringHom_map_zero P.ι.toRingHomObj]; exact IdR.zero_mem
    add_mem := fun hx hy => by
      change IdR.mem (P.ι.toFun (P.B_cris.add _ _))
      rw [P.ι.map_add]; exact IdR.add_mem hx hy
    neg_mem := fun hx => by
      change IdR.mem (P.ι.toFun (P.B_cris.neg _))
      rw [ringHom_map_neg P.ι.toRingHomObj]; exact IdR.neg_mem hx
    mul_mem := fun r _ hx => by
      change IdR.mem (P.ι.toFun (P.B_cris.mul r _))
      rw [P.ι.map_mul]; exact IdR.mul_mem _ hx
    act_mem := fun g _ hx => by
      change IdR.mem (P.ι.toFun (P.B_cris.act g _))
      rw [P.ι.map_act]; exact IdR.act_mem g hx }

/-- Non-zero-divisor cancellation for powers of u in a commutative ring. -/
private theorem pow_nzd (R : CommRingObj) (u : R.carrier)
    (hnzd : ∀ x, R.mul u x = R.zero → x = R.zero) :
    ∀ (n : Nat) (x : R.carrier), R.mul (ringPow R u n) x = R.zero → x = R.zero
  | 0, x, h => by
    change R.mul R.one x = R.zero at h
    rw [R.one_mul] at h; exact h
  | n + 1, x, h => by
    change R.mul (R.mul (ringPow R u n) u) x = R.zero at h
    rw [R.mul_assoc] at h
    exact hnzd x (pow_nzd R u hnzd n (R.mul u x) h)

private theorem pow_cancel (R : CommRingObj) (u : R.carrier)
    (hnzd : ∀ x, R.mul u x = R.zero → x = R.zero) (n : Nat) {a b : R.carrier}
    (h : R.mul (ringPow R u n) a = R.mul (ringPow R u n) b) : a = b := by
  have hsub : R.mul (ringPow R u n) (R.add a (R.neg b)) = R.zero := by
    rw [R.left_distrib, ring_mul_neg R, h, ring_add_right_neg R]
  have hz := pow_nzd R u hnzd n _ hsub
  have h1 := congrArg (fun z => R.add z b) hz
  rw [R.add_assoc, R.add_left_neg, ring_add_zero R, R.zero_add] at h1
  exact h1

/-- Canonical short exact sequence 0 -> I/J -> A/J -> A/I -> 0 for G-stable ideals J <= I. -/
private theorem short_exact_subquot {G : GroupObj} (A : GRingObj G) (I J : GIdeal A)
    (hJI : ∀ x, J.mem x → I.mem x) :
    let Q_I := quotIdealGMod A I (fun _ => A.one) rfl (fun _ _ => (A.one_mul A.one).symm)
      (fun g _ => A.act_one_elem g) 0
    let Q_J := quotIdealGMod A J (fun _ => A.one) rfl (fun _ _ => (A.one_mul A.one).symm)
      (fun g _ => A.act_one_elem g) 0
    let G_IJ := subQuotGMod A I J (fun _ => A.one) rfl (fun _ _ => (A.one_mul A.one).symm)
      (fun g _ => A.act_one_elem g) 0
    ∃ (inc : GModHom G_IJ Q_J) (proj : GModHom Q_J Q_I), IsShortExactG inc proj := by
  intro Q_I Q_J G_IJ
  let inc : GModHom G_IJ Q_J := {
    toFun := Quot.lift (fun (x : {a : A.carrier // I.mem a}) => Quot.mk (idealRel A J) x.val)
      (fun _ _ h => Quot.sound h)
    map_add := fun x y => Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))
    map_act := fun g x => Quot.inductionOn x (fun _ => rfl)
  }
  let proj : GModHom Q_J Q_I := {
    toFun := Quot.lift (fun x => Quot.mk (idealRel A I) x)
      (fun _ _ h => Quot.sound (hJI _ h))
    map_add := fun x y => Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))
    map_act := fun g x => Quot.inductionOn x (fun _ => rfl)
  }
  refine ⟨inc, proj, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- IsInjG inc
    intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) hxy
    exact Quot.sound (idealRel_exact A J h)
  · -- proj ∘ inc = 0
    intro x
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    change I.mem (A.add a.val (A.neg A.zero))
    rw [ring_neg_zero A.toCommRingObj, ring_add_zero A.toCommRingObj]
    exact a.property
  · -- ker proj <= im inc
    intro y hy
    refine Quot.inductionOn y (fun a h => ?_) hy
    have ha : I.mem a := by
      have hr := idealRel_exact A I h
      change I.mem (A.add a (A.neg A.zero)) at hr
      rw [ring_neg_zero A.toCommRingObj, ring_add_zero A.toCommRingObj] at hr
      exact hr
    exact ⟨Quot.mk _ ⟨a, ha⟩, rfl⟩
  · -- IsSurjG proj
    intro z
    refine Quot.inductionOn z (fun a => ⟨Quot.mk _ a, rfl⟩)

/-- Helper: principalPowMem monotonicity (m+1 implies m). -/
private theorem principalPow_succ_le {G : GroupObj} (A : GRingObj G) (u : A.carrier) (m : Nat)
    {x : A.carrier} (h : principalPowMem A u (m + 1) x) : principalPowMem A u m x := by
  rcases h with ⟨y, rfl⟩
  exact ⟨A.mul u y, by
    change A.mul (A.mul (ringPow A.toCommRingObj u m) u) y = _
    rw [A.mul_assoc]⟩

private theorem part1_general (G : GroupObj) (P : FontainePeriodPair G) (m : Nat) :
    ∃ (I_dR_m I_dR_m1 : GIdeal P.B_dR)
      (I_cris_m I_cris_m1 I_cris_1 F_cris_1 F_cris_m F_cris_m1 : GIdeal P.B_cris)
      (Q_dR_m Q_dR_m1 G_dR : GModObj G)
      (Q_cris_m Q_cris_m1 G_cris : GModObj G)
      (Q1_twist K1_twist Gr_fil : GModObj G)
      (inc_dR : GModHom G_dR Q_dR_m1) (proj_dR : GModHom Q_dR_m1 Q_dR_m)
      (inc_cris : GModHom G_cris Q_cris_m1) (proj_cris : GModHom Q_cris_m1 Q_cris_m)
      (mul_dR : GModHom (twistCMod P m) G_dR) (mul_cris : GModHom Q1_twist G_cris)
      (ker_inc : GModHom K1_twist G_cris) (Phi : GModHom G_cris (twistCMod P m))
      (fil_iso : GModHom Gr_fil (twistCMod P m))
      (q_G_cris : {x : P.B_cris.carrier // I_cris_m.mem x} → G_cris.carrier),
      (∀ x, I_dR_m.mem x ↔ principalPowMem P.B_dR (P.ι.toFun P.t) m x) ∧
      (∀ x, I_dR_m1.mem x ↔ principalPowMem P.B_dR (P.ι.toFun P.t) (m + 1) x) ∧
      (∀ x, I_cris_m.mem x ↔ principalPowMem P.B_cris P.t m x) ∧
      (∀ x, I_cris_m1.mem x ↔ principalPowMem P.B_cris P.t (m + 1) x) ∧
      (∀ x, I_cris_1.mem x ↔ principalPowMem P.B_cris P.t 1 x) ∧
      (∀ x, F_cris_1.mem x ↔ filMem P 1 x) ∧
      (∀ x, F_cris_m.mem x ↔ filMem P m x) ∧
      (∀ x, F_cris_m1.mem x ↔ filMem P (m + 1) x) ∧
      (Q_dR_m.carrier = Quot (idealRel P.B_dR I_dR_m)) ∧
      (Q_dR_m1.carrier = Quot (idealRel P.B_dR I_dR_m1)) ∧
      (G_dR.carrier = Quot (subIdealRel P.B_dR I_dR_m I_dR_m1)) ∧
      (Q_cris_m.carrier = Quot (idealRel P.B_cris I_cris_m)) ∧
      (Q_cris_m1.carrier = Quot (idealRel P.B_cris I_cris_m1)) ∧
      (G_cris.carrier = Quot (subIdealRel P.B_cris I_cris_m I_cris_m1)) ∧
      (Q1_twist.carrier = Quot (idealRel P.B_cris I_cris_1)) ∧
      (K1_twist.carrier = Quot (subIdealRel P.B_cris F_cris_1 I_cris_1)) ∧
      (Gr_fil.carrier = Quot (subIdealRel P.B_cris F_cris_m F_cris_m1)) ∧
      (∀ x, q_G_cris x = G_cris.zero ↔ I_cris_m1.mem x.val) ∧
      IsShortExactG inc_dR proj_dR ∧
      IsShortExactG inc_cris proj_cris ∧
      IsGModIso mul_dR ∧
      IsGModIso mul_cris ∧
      IsShortExactG ker_inc Phi ∧
      (∀ (φ : RingHomObj P.B_cris.toCommRingObj P.B_cris.toCommRingObj)
         (p ξ : P.B_cris.carrier),
         φ.toFun P.t = P.B_cris.mul p P.t →
         filMem P 1 ξ →
         P.θ.toFun (P.ι.toFun (φ.toFun ξ)) ≠ P.C.zero →
         ∀ n : Nat,
           let elem := P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
                         (ringPow P.B_cris.toCommRingObj ξ (n + 1))
           ∃ (hmem : I_cris_m.mem elem),
             Phi.toFun (q_G_cris ⟨elem, hmem⟩) = (twistCMod P m).zero ∧
             q_G_cris ⟨elem, hmem⟩ ≠ G_cris.zero) ∧
      IsGModIso fil_iso := by
  let t_dR := P.ι.toFun P.t
  have hact_t_dR : ∀ g, P.B_dR.act g t_dR = P.B_dR.mul (P.ι.toFun (P.chi g)) t_dR := fun g => by
    change P.B_dR.act g (P.ι.toFun P.t) = _
    rw [← P.ι.map_act, P.act_t g, P.ι.map_mul]
  have ht_nzd_cris : ∀ x : P.B_cris.carrier, P.B_cris.mul P.t x = P.B_cris.zero → x = P.B_cris.zero := by
    intro x hx
    have h1 : P.B_dR.mul t_dR (P.ι.toFun x) = P.B_dR.zero := by
      rw [← P.ι.map_mul, hx, ringHom_map_zero P.ι.toRingHomObj]
    have h2 := P.t_nzd_dR (P.ι.toFun x) h1
    exact P.ι_inj x P.B_cris.zero (h2.trans (ringHom_map_zero P.ι.toRingHomObj).symm)
  let I_dR_m := principalPowIdeal P.B_dR t_dR (fun g => P.ι.toFun (P.chi g)) hact_t_dR m
  let I_dR_m1 := principalPowIdeal P.B_dR t_dR (fun g => P.ι.toFun (P.chi g)) hact_t_dR (m + 1)
  let I_cris_m := principalPowIdeal P.B_cris P.t P.chi P.act_t m
  let I_cris_m1 := principalPowIdeal P.B_cris P.t P.chi P.act_t (m + 1)
  let I_cris_1 := principalPowIdeal P.B_cris P.t P.chi P.act_t 1
  let F_cris_1 := filIdeal P 1
  let F_cris_m := filIdeal P m
  let F_cris_m1 := filIdeal P (m + 1)
  let Q_dR_m := quotIdealGMod P.B_dR I_dR_m (fun _ => P.B_dR.one) rfl
    (fun _ _ => (P.B_dR.one_mul P.B_dR.one).symm) (fun g _ => P.B_dR.act_one_elem g) 0
  let Q_dR_m1 := quotIdealGMod P.B_dR I_dR_m1 (fun _ => P.B_dR.one) rfl
    (fun _ _ => (P.B_dR.one_mul P.B_dR.one).symm) (fun g _ => P.B_dR.act_one_elem g) 0
  let G_dR := subQuotGMod P.B_dR I_dR_m I_dR_m1 (fun _ => P.B_dR.one) rfl
    (fun _ _ => (P.B_dR.one_mul P.B_dR.one).symm) (fun g _ => P.B_dR.act_one_elem g) 0
  let Q_cris_m := quotIdealGMod P.B_cris I_cris_m (fun _ => P.B_cris.one) rfl
    (fun _ _ => (P.B_cris.one_mul P.B_cris.one).symm) (fun g _ => P.B_cris.act_one_elem g) 0
  let Q_cris_m1 := quotIdealGMod P.B_cris I_cris_m1 (fun _ => P.B_cris.one) rfl
    (fun _ _ => (P.B_cris.one_mul P.B_cris.one).symm) (fun g _ => P.B_cris.act_one_elem g) 0
  let G_cris := subQuotGMod P.B_cris I_cris_m I_cris_m1 (fun _ => P.B_cris.one) rfl
    (fun _ _ => (P.B_cris.one_mul P.B_cris.one).symm) (fun g _ => P.B_cris.act_one_elem g) 0
  let Q1_twist := quotIdealGMod P.B_cris I_cris_1 P.chi P.chi_one P.chi_mul P.chi_inv m
  let K1_twist := subQuotGMod P.B_cris F_cris_1 I_cris_1 P.chi P.chi_one P.chi_mul P.chi_inv m
  let Gr_fil := subQuotGMod P.B_cris F_cris_m F_cris_m1 (fun _ => P.B_cris.one) rfl
    (fun _ _ => (P.B_cris.one_mul P.B_cris.one).symm) (fun g _ => P.B_cris.act_one_elem g) 0
  -- Short exact sequences (1)
  rcases short_exact_subquot P.B_dR I_dR_m I_dR_m1 (fun _ h => principalPow_succ_le P.B_dR t_dR m h)
    with ⟨inc_dR, proj_dR, hses_dR⟩
  rcases short_exact_subquot P.B_cris I_cris_m I_cris_m1 (fun _ h => principalPow_succ_le P.B_cris P.t m h)
    with ⟨inc_cris, proj_cris, hses_cris⟩
  -- Helper: action on t^m
  have hact_tm_cris : ∀ g, P.B_cris.act g (ringPow P.B_cris.toCommRingObj P.t m) =
      P.B_cris.mul (ringPow P.B_cris.toCommRingObj (P.chi g) m) (ringPow P.B_cris.toCommRingObj P.t m) := fun g => by
    rw [gRing_act_pow P.B_cris g P.t m, P.act_t g, ringPow_mul P.B_cris.toCommRingObj]
  have hact_tm_dR : ∀ g, P.B_dR.act g (ringPow P.B_dR.toCommRingObj t_dR m) =
      P.B_dR.mul (ringPow P.B_dR.toCommRingObj (P.ι.toFun (P.chi g)) m)
        (ringPow P.B_dR.toCommRingObj t_dR m) := fun g => by
    rw [gRing_act_pow P.B_dR g t_dR m, hact_t_dR g, ringPow_mul P.B_dR.toCommRingObj]
  -- (2a) mul_dR : C(m) -> t^m B_dR^+ / t^{m+1} B_dR^+
  let liftC (c : P.C.carrier) : P.B_dR.carrier := P.ι.toFun (Classical.choose (P.θ_surj_cris c))
  have hliftC : ∀ c, P.θ.toFun (liftC c) = c := fun c => Classical.choose_spec (P.θ_surj_cris c)
  have hmul_dR_wd : ∀ (a b : P.B_dR.carrier), P.θ.toFun a = P.θ.toFun b →
      subIdealRel P.B_dR I_dR_m I_dR_m1
        ⟨P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) a, ⟨a, rfl⟩⟩
        ⟨P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) b, ⟨b, rfl⟩⟩ := by
    intro a b hab
    have h0 : P.θ.toFun (P.B_dR.add a (P.B_dR.neg b)) = P.C.zero := by
      rw [P.θ.map_add, ringHom_map_neg P.θ.toRingHomObj, hab, ring_add_right_neg P.C.toCommRingObj]
    rcases (P.ker_θ _).mp h0 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    change P.B_dR.add (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) a)
      (P.B_dR.neg (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) b)) =
      P.B_dR.mul (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) t_dR) q
    rw [← ring_mul_neg P.B_dR.toCommRingObj, ← P.B_dR.left_distrib, hq, P.B_dR.mul_assoc]
  let mul_dR : GModHom (twistCMod P m) G_dR := {
    toFun := fun c => Quot.mk (subIdealRel P.B_dR I_dR_m I_dR_m1)
      ⟨P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c), ⟨liftC c, rfl⟩⟩
    map_add := fun c1 c2 => by
      have hsum : P.B_dR.add (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c1))
          (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c2)) =
          P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (P.B_dR.add (liftC c1) (liftC c2)) :=
        (P.B_dR.left_distrib _ _ _).symm
      have hsub : (⟨P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (P.B_dR.add (liftC c1) (liftC c2)),
            ⟨P.B_dR.add (liftC c1) (liftC c2), rfl⟩⟩ : {a : P.B_dR.carrier // I_dR_m.mem a}) =
          ⟨P.B_dR.add (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c1))
            (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c2)),
            I_dR_m.add_mem ⟨liftC c1, rfl⟩ ⟨liftC c2, rfl⟩⟩ := Subtype.ext hsum.symm
      refine Eq.trans ?_ (congrArg (Quot.mk (subIdealRel P.B_dR I_dR_m I_dR_m1)) hsub)
      apply Quot.sound
      apply hmul_dR_wd
      rw [P.θ.map_add, hliftC c1, hliftC c2]
      exact hliftC ((twistCMod P m).add c1 c2)
    map_act := fun g c => by
      have hact_eq : P.B_dR.mul (ringPow P.B_dR.toCommRingObj P.B_dR.one 0)
          (P.B_dR.act g (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c))) =
          P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m)
            (P.B_dR.mul (ringPow P.B_dR.toCommRingObj (P.ι.toFun (P.chi g)) m) (P.B_dR.act g (liftC c))) := by
        change P.B_dR.mul P.B_dR.one _ = _
        rw [P.B_dR.one_mul, P.B_dR.act_mul_elem, hact_tm_dR g,
          P.B_dR.mul_comm (ringPow P.B_dR.toCommRingObj (P.ι.toFun (P.chi g)) m)
            (ringPow P.B_dR.toCommRingObj t_dR m),
          P.B_dR.mul_assoc]
      have hsub : (⟨P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m)
            (P.B_dR.mul (ringPow P.B_dR.toCommRingObj (P.ι.toFun (P.chi g)) m) (P.B_dR.act g (liftC c))),
            ⟨_, rfl⟩⟩ : {a : P.B_dR.carrier // I_dR_m.mem a}) =
          ⟨P.B_dR.mul (ringPow P.B_dR.toCommRingObj P.B_dR.one 0)
            (P.B_dR.act g (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (liftC c))),
            I_dR_m.mul_mem _ (I_dR_m.act_mem g ⟨liftC c, rfl⟩)⟩ := Subtype.ext hact_eq.symm
      refine Eq.trans ?_ (congrArg (Quot.mk (subIdealRel P.B_dR I_dR_m I_dR_m1)) hsub)
      apply Quot.sound
      apply hmul_dR_wd
      rw [hliftC ((twistCMod P m).act g c), P.θ.map_mul, ringHom_map_pow P.θ.toRingHomObj, P.θ.map_act, hliftC c]
      rfl
  }
  have hmul_dR_iso : IsGModIso mul_dR := by
    constructor
    · intro c1 c2 h
      have hrel := subIdealRel_exact P.B_dR I_dR_m I_dR_m1 h
      rcases hrel with ⟨q, hq⟩
      have hdiff : P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m)
          (P.B_dR.add (liftC c1) (P.B_dR.neg (liftC c2))) =
          P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (P.B_dR.mul t_dR q) := by
        rw [P.B_dR.left_distrib, ring_mul_neg P.B_dR.toCommRingObj, ← P.B_dR.mul_assoc]
        exact hq
      have hcancel := pow_cancel P.B_dR.toCommRingObj t_dR P.t_nzd_dR m hdiff
      have hθ0 : P.θ.toFun (P.B_dR.add (liftC c1) (P.B_dR.neg (liftC c2))) = P.C.zero :=
        (P.ker_θ _).mpr ⟨q, hcancel⟩
      rw [P.θ.map_add, ringHom_map_neg P.θ.toRingHomObj, hliftC c1, hliftC c2] at hθ0
      have h1 : P.C.add (P.C.add c1 (P.C.neg c2)) c2 = P.C.add P.C.zero c2 := congrArg (fun z => P.C.add z c2) hθ0
      rw [P.C.add_assoc c1 (P.C.neg c2) c2, P.C.add_left_neg c2, ring_add_zero P.C.toCommRingObj c1, P.C.zero_add c2] at h1
      exact h1
    · intro y
      refine Quot.inductionOn y (fun ⟨x, hx⟩ => ?_)
      rcases hx with ⟨a, rfl⟩
      refine ⟨P.θ.toFun a, Quot.sound (hmul_dR_wd (liftC (P.θ.toFun a)) a (hliftC _))⟩
  -- (2b) mul_cris : (B_cris^+ / t B_cris^+)(m) -> t^m B_cris^+ / t^{m+1} B_cris^+
  let mul_cris : GModHom Q1_twist G_cris := {
    toFun := Quot.lift
      (fun a => Quot.mk (subIdealRel P.B_cris I_cris_m I_cris_m1)
        ⟨P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a, ⟨a, rfl⟩⟩)
      (fun a b hab => Quot.sound (by
        rcases hab with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        change P.B_cris.add (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a)
          (P.B_cris.neg (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) b)) =
          P.B_cris.mul (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) P.t) q
        rw [← ring_mul_neg P.B_cris.toCommRingObj, ← P.B_cris.left_distrib]
        have hq' : P.B_cris.add a (P.B_cris.neg b) = P.B_cris.mul P.t q := by
          have h1 : ringPow P.B_cris.toCommRingObj P.t 1 = P.t := P.B_cris.one_mul P.t
          rw [h1] at hq; exact hq
        rw [hq', P.B_cris.mul_assoc]))
    map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b =>
      congrArg (Quot.mk _) (Subtype.ext (P.B_cris.left_distrib _ a b))))
    map_act := fun g x => Quot.inductionOn x (fun a =>
      congrArg (Quot.mk _) (Subtype.ext (by
        change P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
            (P.B_cris.mul (ringPow P.B_cris.toCommRingObj (P.chi g) m) (P.B_cris.act g a)) =
          P.B_cris.mul P.B_cris.one
            (P.B_cris.act g (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a))
        rw [P.B_cris.one_mul, P.B_cris.act_mul_elem, hact_tm_cris g,
          P.B_cris.mul_comm (ringPow P.B_cris.toCommRingObj (P.chi g) m)
            (ringPow P.B_cris.toCommRingObj P.t m),
          P.B_cris.mul_assoc])))
  }
  have hmul_cris_iso : IsGModIso mul_cris := by
    constructor
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) hxy
      have hrel := subIdealRel_exact P.B_cris I_cris_m I_cris_m1 h
      rcases hrel with ⟨q, hq⟩
      have hdiff : P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
          (P.B_cris.add a (P.B_cris.neg b)) =
          P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) (P.B_cris.mul P.t q) := by
        rw [P.B_cris.left_distrib, ring_mul_neg P.B_cris.toCommRingObj, ← P.B_cris.mul_assoc]
        exact hq
      have hcancel := pow_cancel P.B_cris.toCommRingObj P.t ht_nzd_cris m hdiff
      apply Quot.sound
      exact ⟨q, by change P.B_cris.add a (P.B_cris.neg b) = P.B_cris.mul (P.B_cris.mul P.B_cris.one P.t) q; rw [P.B_cris.one_mul]; exact hcancel⟩
    · intro y
      refine Quot.inductionOn y (fun ⟨x, hx⟩ => ?_)
      rcases hx with ⟨a, rfl⟩
      exact ⟨Quot.mk _ a, rfl⟩
  -- (3) ker_inc : (Fil^1 B_cris^+ / t B_cris^+)(m) -> G_cris and Phi : G_cris -> C(m)
  let ker_inc : GModHom K1_twist G_cris := {
    toFun := Quot.lift
      (fun a => Quot.mk (subIdealRel P.B_cris I_cris_m I_cris_m1)
        ⟨P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a.val, ⟨a.val, rfl⟩⟩)
      (fun a b hab => Quot.sound (by
        rcases hab with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        change P.B_cris.add (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a.val)
          (P.B_cris.neg (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) b.val)) =
          P.B_cris.mul (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) P.t) q
        rw [← ring_mul_neg P.B_cris.toCommRingObj, ← P.B_cris.left_distrib]
        have hq' : P.B_cris.add a.val (P.B_cris.neg b.val) = P.B_cris.mul P.t q := by
          have h1 : ringPow P.B_cris.toCommRingObj P.t 1 = P.t := P.B_cris.one_mul P.t
          rw [h1] at hq; exact hq
        rw [hq', P.B_cris.mul_assoc]))
    map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b =>
      congrArg (Quot.mk _) (Subtype.ext (P.B_cris.left_distrib _ a.val b.val))))
    map_act := fun g x => Quot.inductionOn x (fun a =>
      congrArg (Quot.mk _) (Subtype.ext (by
        change P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
            (P.B_cris.mul (ringPow P.B_cris.toCommRingObj (P.chi g) m) (P.B_cris.act g a.val)) =
          P.B_cris.mul P.B_cris.one
            (P.B_cris.act g (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a.val))
        rw [P.B_cris.one_mul, P.B_cris.act_mul_elem, hact_tm_cris g,
          P.B_cris.mul_comm (ringPow P.B_cris.toCommRingObj (P.chi g) m)
            (ringPow P.B_cris.toCommRingObj P.t m),
          P.B_cris.mul_assoc])))
  }
  -- Helper: unique division by t_dR^m in B_dR^+
  let divTm_dR (x : P.B_dR.carrier) (hx : principalPowMem P.B_dR t_dR m x) : P.B_dR.carrier :=
    Classical.choose hx
  have hdivTm_dR : ∀ (x : P.B_dR.carrier) (hx : principalPowMem P.B_dR t_dR m x),
      x = P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (divTm_dR x hx) :=
    fun x hx => Classical.choose_spec hx
  have hdivTm_dR_eq : ∀ (x : P.B_dR.carrier) (hx : principalPowMem P.B_dR t_dR m x) (y : P.B_dR.carrier),
      x = P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) y → divTm_dR x hx = y := fun x hx y hy =>
    pow_cancel P.B_dR.toCommRingObj t_dR P.t_nzd_dR m ((hdivTm_dR x hx).symm.trans hy)
  -- Helper: unique division by t^m in B_cris^+
  let divTm_cris (x : P.B_cris.carrier) (hx : principalPowMem P.B_cris P.t m x) : P.B_cris.carrier :=
    Classical.choose hx
  have hdivTm_cris : ∀ (x : P.B_cris.carrier) (hx : principalPowMem P.B_cris P.t m x),
      x = P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) (divTm_cris x hx) :=
    fun x hx => Classical.choose_spec hx
  have hdivTm_cris_eq : ∀ (x : P.B_cris.carrier) (hx : principalPowMem P.B_cris P.t m x) (y : P.B_cris.carrier),
      x = P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) y → divTm_cris x hx = y := fun x hx y hy =>
    pow_cancel P.B_cris.toCommRingObj P.t ht_nzd_cris m ((hdivTm_cris x hx).symm.trans hy)
  let Phi : GModHom G_cris (twistCMod P m) := {
    toFun := Quot.lift (fun x => P.θ.toFun (P.ι.toFun (divTm_cris x.val x.property)))
      (fun a b hab => by
        rcases hab with ⟨q, hq⟩
        have hdiff : P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
            (P.B_cris.add (divTm_cris a.val a.property) (P.B_cris.neg (divTm_cris b.val b.property))) =
            P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) (P.B_cris.mul P.t q) := by
          rw [P.B_cris.left_distrib, ring_mul_neg P.B_cris.toCommRingObj,
            ← hdivTm_cris a.val a.property, ← hdivTm_cris b.val b.property, ← P.B_cris.mul_assoc]
          exact hq
        have hcancel := pow_cancel P.B_cris.toCommRingObj P.t ht_nzd_cris m hdiff
        have hθ0 : P.θ.toFun (P.ι.toFun (P.B_cris.add (divTm_cris a.val a.property)
            (P.B_cris.neg (divTm_cris b.val b.property)))) = P.C.zero :=
          (P.ker_θ _).mpr ⟨P.ι.toFun q, by rw [hcancel, P.ι.map_mul]⟩
        rw [P.ι.map_add, ringHom_map_neg P.ι.toRingHomObj, P.θ.map_add,
          ringHom_map_neg P.θ.toRingHomObj] at hθ0
        have h1 := congrArg (fun z => P.C.add z (P.θ.toFun (P.ι.toFun (divTm_cris b.val b.property)))) hθ0
        rw [P.C.add_assoc, P.C.add_left_neg, ring_add_zero P.C.toCommRingObj, P.C.zero_add] at h1
        exact h1)
    map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => by
      have hdiv : divTm_cris (P.B_cris.add a.val b.val) (I_cris_m.add_mem a.property b.property) =
          P.B_cris.add (divTm_cris a.val a.property) (divTm_cris b.val b.property) :=
        hdivTm_cris_eq _ _ _ (by rw [P.B_cris.left_distrib, ← hdivTm_cris, ← hdivTm_cris])
      change P.θ.toFun (P.ι.toFun (divTm_cris (P.B_cris.add a.val b.val) _)) = _
      rw [hdiv, P.ι.map_add, P.θ.map_add]
      rfl))
    map_act := fun g x => Quot.inductionOn x (fun a => by
      have hdiv : divTm_cris (P.B_cris.mul P.B_cris.one (P.B_cris.act g a.val))
            (I_cris_m.mul_mem _ (I_cris_m.act_mem g a.property)) =
          P.B_cris.mul (ringPow P.B_cris.toCommRingObj (P.chi g) m)
            (P.B_cris.act g (divTm_cris a.val a.property)) :=
        hdivTm_cris_eq _ _ _ (by
          rw [P.B_cris.one_mul, ← P.B_cris.mul_assoc,
            P.B_cris.mul_comm (ringPow P.B_cris.toCommRingObj P.t m)
              (ringPow P.B_cris.toCommRingObj (P.chi g) m),
            ← hact_tm_cris g, ← P.B_cris.act_mul_elem, ← hdivTm_cris])
      change P.θ.toFun (P.ι.toFun (divTm_cris (P.B_cris.mul P.B_cris.one (P.B_cris.act g a.val)) _)) = _
      rw [hdiv, P.ι.map_mul, P.θ.map_mul, ringHom_map_pow P.ι.toRingHomObj,
        ringHom_map_pow P.θ.toRingHomObj, P.ι.map_act, P.θ.map_act]
      rfl)
  }
  have hses_Phi : IsShortExactG ker_inc Phi := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · -- IsInjG ker_inc
      intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) hxy
      have hrel := subIdealRel_exact P.B_cris I_cris_m I_cris_m1 h
      rcases hrel with ⟨q, hq⟩
      have hdiff : P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
          (P.B_cris.add a.val (P.B_cris.neg b.val)) =
          P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) (P.B_cris.mul P.t q) := by
        rw [P.B_cris.left_distrib, ring_mul_neg P.B_cris.toCommRingObj, ← P.B_cris.mul_assoc]
        exact hq
      have hcancel := pow_cancel P.B_cris.toCommRingObj P.t ht_nzd_cris m hdiff
      apply Quot.sound
      exact ⟨q, by change P.B_cris.add a.val (P.B_cris.neg b.val) = P.B_cris.mul (P.B_cris.mul P.B_cris.one P.t) q; rw [P.B_cris.one_mul]; exact hcancel⟩
    · -- Phi ∘ ker_inc = 0
      intro x
      refine Quot.inductionOn x (fun a => ?_)
      change P.θ.toFun (P.ι.toFun (divTm_cris (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a.val) _)) = P.C.zero
      rw [hdivTm_cris_eq _ _ a.val rfl]
      rcases a.property with ⟨q, hq⟩
      change P.ι.toFun a.val = P.B_dR.mul (P.B_dR.mul P.B_dR.one t_dR) q at hq
      rw [P.B_dR.one_mul] at hq
      exact (P.ker_θ _).mpr ⟨q, hq⟩
    · -- ker Phi <= im ker_inc
      intro y hy
      refine Quot.inductionOn y (fun a h => ?_) hy
      have ha_fil : F_cris_1.mem (divTm_cris a.val a.property) := by
        rcases (P.ker_θ _).mp h with ⟨q, hq⟩
        exact ⟨q, by change P.ι.toFun _ = P.B_dR.mul (P.B_dR.mul P.B_dR.one t_dR) q; rw [P.B_dR.one_mul]; exact hq⟩
      refine ⟨Quot.mk _ ⟨divTm_cris a.val a.property, ha_fil⟩, ?_⟩
      exact congrArg (Quot.mk _) (Subtype.ext (hdivTm_cris a.val a.property).symm)
    · -- IsSurjG Phi
      intro c
      rcases P.θ_surj_cris c with ⟨a, ha⟩
      refine ⟨Quot.mk _ ⟨P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a, ⟨a, rfl⟩⟩, ?_⟩
      change P.θ.toFun (P.ι.toFun (divTm_cris _ _)) = c
      rw [hdivTm_cris_eq _ _ a rfl, ha]
  -- (5) fil_iso : Fil^m B_cris^+ / Fil^{m+1} B_cris^+ -> C(m)
  let fil_iso : GModHom Gr_fil (twistCMod P m) := {
    toFun := Quot.lift (fun x => P.θ.toFun (divTm_dR (P.ι.toFun x.val) x.property))
      (fun a b hab => by
        rcases hab with ⟨q, hq⟩
        have hdiff : P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m)
            (P.B_dR.add (divTm_dR (P.ι.toFun a.val) a.property)
              (P.B_dR.neg (divTm_dR (P.ι.toFun b.val) b.property))) =
            P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) (P.B_dR.mul t_dR q) := by
          rw [P.B_dR.left_distrib, ring_mul_neg P.B_dR.toCommRingObj,
            ← hdivTm_dR _ a.property, ← hdivTm_dR _ b.property,
            ← P.B_dR.mul_assoc, ← ringHom_map_neg P.ι.toRingHomObj, ← P.ι.map_add]
          exact hq
        have hcancel := pow_cancel P.B_dR.toCommRingObj t_dR P.t_nzd_dR m hdiff
        have hθ0 : P.θ.toFun (P.B_dR.add (divTm_dR (P.ι.toFun a.val) a.property)
            (P.B_dR.neg (divTm_dR (P.ι.toFun b.val) b.property))) = P.C.zero :=
          (P.ker_θ _).mpr ⟨q, hcancel⟩
        rw [P.θ.map_add, ringHom_map_neg P.θ.toRingHomObj] at hθ0
        have h1 := congrArg (fun z => P.C.add z (P.θ.toFun (divTm_dR (P.ι.toFun b.val) b.property))) hθ0
        rw [P.C.add_assoc, P.C.add_left_neg, ring_add_zero P.C.toCommRingObj, P.C.zero_add] at h1
        exact h1)
    map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => by
      have hdiv : divTm_dR (P.ι.toFun (P.B_cris.add a.val b.val)) (F_cris_m.add_mem a.property b.property) =
          P.B_dR.add (divTm_dR (P.ι.toFun a.val) a.property) (divTm_dR (P.ι.toFun b.val) b.property) :=
        hdivTm_dR_eq _ _ _ (by rw [P.B_dR.left_distrib, ← hdivTm_dR (P.ι.toFun a.val) a.property, ← hdivTm_dR (P.ι.toFun b.val) b.property, P.ι.map_add])
      change P.θ.toFun (divTm_dR (P.ι.toFun (P.B_cris.add a.val b.val)) _) = _
      rw [hdiv, P.θ.map_add]
      rfl))
    map_act := fun g x => Quot.inductionOn x (fun a => by
      have hdiv : divTm_dR (P.ι.toFun (P.B_cris.mul P.B_cris.one (P.B_cris.act g a.val)))
            (F_cris_m.mul_mem _ (F_cris_m.act_mem g a.property)) =
          P.B_dR.mul (ringPow P.B_dR.toCommRingObj (P.ι.toFun (P.chi g)) m)
            (P.B_dR.act g (divTm_dR (P.ι.toFun a.val) a.property)) :=
        hdivTm_dR_eq _ _ _ (by
          rw [P.B_cris.one_mul, P.ι.map_act, ← P.B_dR.mul_assoc,
            P.B_dR.mul_comm (ringPow P.B_dR.toCommRingObj t_dR m)
              (ringPow P.B_dR.toCommRingObj (P.ι.toFun (P.chi g)) m),
            ← hact_tm_dR g, ← P.B_dR.act_mul_elem, ← hdivTm_dR (P.ι.toFun a.val) a.property])
      change P.θ.toFun (divTm_dR (P.ι.toFun (P.B_cris.mul P.B_cris.one (P.B_cris.act g a.val))) _) = _
      rw [hdiv, P.θ.map_mul, ringHom_map_pow P.θ.toRingHomObj, P.θ.map_act]
      rfl)
  }
  have hfil_iso : IsGModIso fil_iso := by
    constructor
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) hxy
      have h' : P.θ.toFun (divTm_dR (P.ι.toFun a.val) a.property) = P.θ.toFun (divTm_dR (P.ι.toFun b.val) b.property) := h
      have hθ0 : P.θ.toFun (P.B_dR.add (divTm_dR (P.ι.toFun a.val) a.property)
          (P.B_dR.neg (divTm_dR (P.ι.toFun b.val) b.property))) = P.C.zero := by
        rw [P.θ.map_add, ringHom_map_neg P.θ.toRingHomObj, h', ring_add_right_neg P.C.toCommRingObj]
      rcases (P.ker_θ _).mp hθ0 with ⟨q, hq⟩
      apply Quot.sound
      refine ⟨q, ?_⟩
      change P.ι.toFun (P.B_cris.add a.val (P.B_cris.neg b.val)) =
        P.B_dR.mul (P.B_dR.mul (ringPow P.B_dR.toCommRingObj t_dR m) t_dR) q
      rw [P.ι.map_add, ringHom_map_neg P.ι.toRingHomObj, P.B_dR.mul_assoc, ← hq,
        P.B_dR.left_distrib, ring_mul_neg P.B_dR.toCommRingObj,
        ← hdivTm_dR (P.ι.toFun a.val) a.property, ← hdivTm_dR (P.ι.toFun b.val) b.property]
    · intro c
      rcases P.θ_surj_cris c with ⟨a, ha⟩
      have hmem : F_cris_m.mem (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a) :=
        ⟨P.ι.toFun a, by rw [P.ι.map_mul, ringHom_map_pow P.ι.toRingHomObj]⟩
      refine ⟨Quot.mk _ ⟨P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) a, hmem⟩, ?_⟩
      change P.θ.toFun (divTm_dR _ hmem) = c
      rw [hdivTm_dR_eq _ hmem (P.ι.toFun a) (by rw [P.ι.map_mul, ringHom_map_pow P.ι.toRingHomObj]), ha]
  let q_G_cris : {x : P.B_cris.carrier // I_cris_m.mem x} → G_cris.carrier :=
    Quot.mk (subIdealRel P.B_cris I_cris_m I_cris_m1)
  refine ⟨I_dR_m, I_dR_m1, I_cris_m, I_cris_m1, I_cris_1, F_cris_1, F_cris_m, F_cris_m1,
    Q_dR_m, Q_dR_m1, G_dR, Q_cris_m, Q_cris_m1, G_cris, Q1_twist, K1_twist, Gr_fil,
    inc_dR, proj_dR, inc_cris, proj_cris, mul_dR, mul_cris, ker_inc, Phi, fil_iso, q_G_cris,
    (fun _ => Iff.rfl), (fun _ => Iff.rfl), (fun _ => Iff.rfl), (fun _ => Iff.rfl),
    (fun _ => Iff.rfl), (fun _ => Iff.rfl), (fun _ => Iff.rfl), (fun _ => Iff.rfl),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    hses_dR, hses_cris, hmul_dR_iso, hmul_cris_iso, hses_Phi, ?_, hfil_iso⟩
  · -- q_G_cris x = 0 <-> I_cris_m1.mem x.val
    intro x
    constructor
    · intro h
      have hrel := subIdealRel_exact P.B_cris I_cris_m I_cris_m1 h
      change I_cris_m1.mem (P.B_cris.add x.val (P.B_cris.neg P.B_cris.zero)) at hrel
      rw [ring_neg_zero P.B_cris.toCommRingObj, ring_add_zero P.B_cris.toCommRingObj] at hrel
      exact hrel
    · intro hx
      apply Quot.sound
      change I_cris_m1.mem (P.B_cris.add x.val (P.B_cris.neg P.B_cris.zero))
      rw [ring_neg_zero P.B_cris.toCommRingObj, ring_add_zero P.B_cris.toCommRingObj]
      exact hx
  · -- (4) Frobenius obstruction to injectivity of Phi
    intro φ p ξ hφt hξ_fil hξ_nzero n
    let elem := P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m)
      (ringPow P.B_cris.toCommRingObj ξ (n + 1))
    have hmem : I_cris_m.mem elem := ⟨ringPow P.B_cris.toCommRingObj ξ (n + 1), rfl⟩
    refine ⟨hmem, ?_, ?_⟩
    · -- Phi(q_G_cris elem) = 0
      change P.θ.toFun (P.ι.toFun (divTm_cris elem hmem)) = P.C.zero
      rw [hdivTm_cris_eq elem hmem (ringPow P.B_cris.toCommRingObj ξ (n + 1)) rfl]
      change P.θ.toFun (P.ι.toFun (P.B_cris.mul (ringPow P.B_cris.toCommRingObj ξ n) ξ)) = P.C.zero
      rw [P.ι.map_mul, P.θ.map_mul]
      rcases hξ_fil with ⟨q, hq⟩
      change P.ι.toFun ξ = P.B_dR.mul (P.B_dR.mul P.B_dR.one (P.ι.toFun P.t)) q at hq
      rw [P.B_dR.one_mul] at hq
      have hθξ : P.θ.toFun (P.ι.toFun ξ) = P.C.zero := (P.ker_θ _).mpr ⟨q, hq⟩
      rw [hθξ, ring_mul_zero P.C.toCommRingObj]
    · -- q_G_cris elem != 0
      intro hzero
      have hrel := subIdealRel_exact P.B_cris I_cris_m I_cris_m1 hzero
      change I_cris_m1.mem (P.B_cris.add elem (P.B_cris.neg P.B_cris.zero)) at hrel
      rw [ring_neg_zero P.B_cris.toCommRingObj, ring_add_zero P.B_cris.toCommRingObj] at hrel
      rcases hrel with ⟨b, hb⟩
      have hdiv : ringPow P.B_cris.toCommRingObj ξ (n + 1) = P.B_cris.mul P.t b :=
        pow_cancel P.B_cris.toCommRingObj P.t ht_nzd_cris m (hb.trans (P.B_cris.mul_assoc _ _ _))
      have hφ := congrArg (fun z => P.θ.toFun (P.ι.toFun (φ.toFun z))) hdiv
      have hθt : P.θ.toFun t_dR = P.C.zero := (P.ker_θ t_dR).mpr ⟨P.B_dR.one, (ring_mul_one P.B_dR.toCommRingObj t_dR).symm⟩
      rw [ringHom_map_pow φ, ringHom_map_pow P.ι.toRingHomObj, ringHom_map_pow P.θ.toRingHomObj,
        φ.map_mul, hφt, P.ι.map_mul, P.ι.map_mul, P.θ.map_mul, P.θ.map_mul, hθt,
        ring_mul_zero P.C.toCommRingObj, ring_zero_mul P.C.toCommRingObj] at hφ
      have hpow_nz : ∀ k : Nat, ringPow P.C.toCommRingObj (P.θ.toFun (P.ι.toFun (φ.toFun ξ))) (k + 1) ≠ P.C.zero := by
        intro k
        induction k with
        | zero =>
          change P.C.mul P.C.one (P.θ.toFun (P.ι.toFun (φ.toFun ξ))) ≠ P.C.zero
          rw [P.C.one_mul]; exact hξ_nzero
        | succ k ih =>
          intro h0
          rcases P.C_domain _ _ h0 with h1 | h2
          · exact ih h1
          · exact hξ_nzero h2
      exact hpow_nz n hφ

end GeneralFontaine

/-! ## Section 3: Part 2 — Concrete Realization K[xi] subset K[[xi]] over BaseField2 -/

section ConcreteRealization

/-- Finite sum in a commutative ring: sum_{i=0}^{n-1} f i. -/
private def rSum (R : CommRingObj) (f : Nat → R.carrier) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (rSum R f n) (f n)

private theorem rSum_congr (R : CommRingObj) {f g : Nat → R.carrier} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : rSum R f n = rSum R g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (rSum R f n) (f n) = R.add (rSum R g n) (g n)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem rSum_zero (R : CommRingObj) (f : Nat → R.carrier) (n : Nat)
    (h : ∀ i, i < n → f i = R.zero) : rSum R f n = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (rSum R f n) (f n) = R.zero
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), R.zero_add]

private theorem rSum_add (R : CommRingObj) (f g : Nat → R.carrier) (n : Nat) :
    rSum R (fun i => R.add (f i) (g i)) n = R.add (rSum R f n) (rSum R g n) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih =>
    change R.add (rSum R (fun i => R.add (f i) (g i)) n) (R.add (f n) (g n)) =
      R.add (R.add (rSum R f n) (f n)) (R.add (rSum R g n) (g n))
    rw [ih, R.add_assoc (rSum R f n), ← R.add_assoc (rSum R g n) (f n),
      R.add_comm (rSum R g n) (f n), R.add_assoc (f n) (rSum R g n),
      ← R.add_assoc (rSum R f n) (f n)]

private theorem rSum_mul_left (R : CommRingObj) (c : R.carrier) (f : Nat → R.carrier) (n : Nat) :
    R.mul c (rSum R f n) = rSum R (fun i => R.mul c (f i)) n := by
  induction n with
  | zero => exact ring_mul_zero R c
  | succ n ih =>
    change R.mul c (R.add (rSum R f n) (f n)) = R.add (rSum R (fun i => R.mul c (f i)) n) (R.mul c (f n))
    rw [R.left_distrib, ih]

private theorem rSum_mul_right (R : CommRingObj) (f : Nat → R.carrier) (c : R.carrier) (n : Nat) :
    R.mul (rSum R f n) c = rSum R (fun i => R.mul (f i) c) n := by
  rw [R.mul_comm, rSum_mul_left]
  exact rSum_congr R (fun i _ => R.mul_comm c (f i))

private theorem rSum_rev (R : CommRingObj) (f : Nat → R.carrier) (n : Nat) :
    rSum R (fun i => f (n - i)) (n + 1) = rSum R f (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshift : ∀ (g : Nat → R.carrier) (m : Nat),
        rSum R g (m + 1) = R.add (g 0) (rSum R (fun i => g (i + 1)) m) := by
      intro g m
      induction m with
      | zero =>
        change R.add R.zero (g 0) = R.add (g 0) R.zero
        rw [R.zero_add, ring_add_zero R]
      | succ m ihm =>
        change R.add (rSum R g (m + 1)) (g (m + 1)) =
          R.add (g 0) (R.add (rSum R (fun i => g (i + 1)) m) (g (m + 1)))
        rw [ihm, R.add_assoc]
    have h1 : rSum R (fun i => f (n + 1 - i)) (n + 2) =
        R.add (f (n + 1)) (rSum R (fun i => f (n - i)) (n + 1)) := by
      rw [hshift (fun i => f (n + 1 - i)) (n + 1)]
      congr 1
      exact rSum_congr R (fun i _ => by
        have : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ n i
        rw [this])
    rw [h1, ih, R.add_comm]; rfl

private theorem rSum_swap (R : CommRingObj) (F : Nat → Nat → R.carrier) (n : Nat) :
    rSum R (fun i => rSum R (fun j => F i j) (n + 1 - i)) (n + 1) =
    rSum R (fun k => rSum R (fun i => F i (k - i)) (k + 1)) (n + 1) := by
  induction n with
  | zero =>
    change R.add R.zero (R.add R.zero (F 0 0)) = R.add R.zero (R.add R.zero (F 0 0))
    rfl
  | succ n ih =>
    have hsplit : rSum R (fun i => rSum R (fun j => F i j) (n + 2 - i)) (n + 2) =
        R.add (rSum R (fun i => rSum R (fun j => F i j) (n + 2 - i)) (n + 1))
          (rSum R (fun j => F (n + 1) j) 1) := by
      change R.add _ (rSum R (fun j => F (n + 1) j) (n + 2 - (n + 1))) = _
      have hsub : n + 2 - (n + 1) = 1 := by omega
      rw [hsub]
    have hstep : rSum R (fun i => rSum R (fun j => F i j) (n + 2 - i)) (n + 1) =
        R.add (rSum R (fun i => rSum R (fun j => F i j) (n + 1 - i)) (n + 1))
          (rSum R (fun i => F i (n + 1 - i)) (n + 1)) := by
      rw [← rSum_add]
      apply rSum_congr R
      intro i hi
      have hsub : n + 2 - i = (n + 1 - i) + 1 := by omega
      rw [hsub]; rfl
    rw [hsplit, hstep, ih, R.add_assoc]
    change R.add _ (R.add (rSum R (fun i => F i (n + 1 - i)) (n + 1)) (R.add R.zero (F (n + 1) 0))) =
      R.add _ (R.add (rSum R (fun i => F i (n + 1 - i)) (n + 1)) (F (n + 1) (n + 1 - (n + 1))))
    rw [R.zero_add, Nat.sub_self]

/-- Formal power series K[[xi]] = Nat -> K.carrier. -/
private def psZero (K : BaseField2) : Nat → K.carrier := fun _ => K.zero
private def psOne (K : BaseField2) : Nat → K.carrier := fun n => match n with | 0 => K.one | _ => K.zero
private def psAdd (K : BaseField2) (f g : Nat → K.carrier) : Nat → K.carrier := fun n => K.add (f n) (g n)
private def psNeg (K : BaseField2) (f : Nat → K.carrier) : Nat → K.carrier := fun n => K.neg (f n)
private def psMul (K : BaseField2) (f g : Nat → K.carrier) : Nat → K.carrier :=
  fun n => rSum K.toCommRingObj (fun i => K.mul (f i) (g (n - i))) (n + 1)

private def psAct (K : BaseField2) (g : Bool) (f : Nat → K.carrier) : Nat → K.carrier :=
  match g with
  | false => f
  | true => fun n => if n % 2 = 0 then f n else K.neg (f n)

private theorem psMul_comm (K : BaseField2) (f g : Nat → K.carrier) :
    psMul K f g = psMul K g f := by
  funext n
  change rSum K.toCommRingObj (fun i => K.mul (f i) (g (n - i))) (n + 1) =
    rSum K.toCommRingObj (fun i => K.mul (g i) (f (n - i))) (n + 1)
  rw [← rSum_rev K.toCommRingObj (fun i => K.mul (g i) (f (n - i))) n]
  apply rSum_congr K.toCommRingObj
  intro i hi
  have hsub : n - (n - i) = i := by omega
  rw [hsub, K.mul_comm]

private theorem psMul_assoc' (K : BaseField2) (f g h : Nat → K.carrier) :
    psMul K (psMul K f g) h = psMul K f (psMul K g h) := by
  funext n
  have h1 : psMul K (psMul K f g) h n =
      rSum K.toCommRingObj (fun k =>
        rSum K.toCommRingObj (fun i => K.mul (f i) (K.mul (g (k - i)) (h (n - (i + (k - i)))))) (k + 1)) (n + 1) := by
    change rSum K.toCommRingObj (fun k =>
      K.mul (rSum K.toCommRingObj (fun i => K.mul (f i) (g (k - i))) (k + 1)) (h (n - k))) (n + 1) = _
    apply rSum_congr K.toCommRingObj
    intro k _
    rw [rSum_mul_right]
    apply rSum_congr K.toCommRingObj
    intro i hi
    have hik : i + (k - i) = k := by omega
    rw [hik, K.mul_assoc]
  have h2 : psMul K f (psMul K g h) n =
      rSum K.toCommRingObj (fun i =>
        rSum K.toCommRingObj (fun j => K.mul (f i) (K.mul (g j) (h (n - (i + j))))) (n + 1 - i)) (n + 1) := by
    change rSum K.toCommRingObj (fun i =>
      K.mul (f i) (rSum K.toCommRingObj (fun j => K.mul (g j) (h (n - i - j))) (n - i + 1))) (n + 1) = _
    apply rSum_congr K.toCommRingObj
    intro i hi
    have hlen : n - i + 1 = n + 1 - i := by omega
    rw [hlen, rSum_mul_left]
    apply rSum_congr K.toCommRingObj
    intro j _
    have hsub : n - i - j = n - (i + j) := by omega
    rw [hsub]
  rw [h1, h2]
  exact (rSum_swap K.toCommRingObj (fun i j => K.mul (f i) (K.mul (g j) (h (n - (i + j))))) n).symm

private theorem psOne_mul (K : BaseField2) (f : Nat → K.carrier) :
    psMul K (psOne K) f = f := by
  funext n
  have hsplit : ∀ m : Nat, rSum K.toCommRingObj (fun i => K.mul (psOne K i) (f (n - i))) (m + 1) = f n := by
    intro m
    induction m with
    | zero =>
      change K.add K.zero (K.mul K.one (f (n - 0))) = f n
      rw [K.zero_add, K.one_mul, Nat.sub_zero]
    | succ m ih =>
      change K.add (rSum K.toCommRingObj (fun i => K.mul (psOne K i) (f (n - i))) (m + 1))
        (K.mul K.zero (f (n - (m + 1)))) = f n
      rw [ih, ring_zero_mul K.toCommRingObj, ring_add_zero K.toCommRingObj]
  exact hsplit n

private theorem psLeft_distrib (K : BaseField2) (f g h : Nat → K.carrier) :
    psMul K f (psAdd K g h) = psAdd K (psMul K f g) (psMul K f h) := by
  funext n
  change rSum K.toCommRingObj (fun i => K.mul (f i) (K.add (g (n - i)) (h (n - i)))) (n + 1) =
    K.add (rSum K.toCommRingObj (fun i => K.mul (f i) (g (n - i))) (n + 1))
      (rSum K.toCommRingObj (fun i => K.mul (f i) (h (n - i))) (n + 1))
  rw [← rSum_add]
  exact rSum_congr K.toCommRingObj (fun i _ => K.left_distrib _ _ _)

private abbrev psGRing (K : BaseField2) : GRingObj z2Group where
  carrier := Nat → K.carrier
  zero := psZero K
  one := psOne K
  add := psAdd K
  neg := psNeg K
  mul := psMul K
  add_assoc := fun a b c => funext (fun n => K.add_assoc (a n) (b n) (c n))
  add_comm := fun a b => funext (fun n => K.add_comm (a n) (b n))
  zero_add := fun a => funext (fun n => K.zero_add (a n))
  add_left_neg := fun a => funext (fun n => K.add_left_neg (a n))
  mul_assoc := psMul_assoc' K
  mul_comm := psMul_comm K
  one_mul := psOne_mul K
  left_distrib := psLeft_distrib K
  act := psAct K
  act_one := fun _ => rfl
  act_mul := fun g h f => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · funext n
      change f n = if n % 2 = 0 then (if n % 2 = 0 then f n else K.neg (f n))
        else K.neg (if n % 2 = 0 then f n else K.neg (f n))
      by_cases hn : n % 2 = 0
      · simp only [hn, ite_true]
      · simp only [hn, ite_false]
        exact (ring_neg_neg K.toCommRingObj (f n)).symm
  act_add := fun g a b => by
    cases g
    · rfl
    · funext n
      change (if n % 2 = 0 then K.add (a n) (b n) else K.neg (K.add (a n) (b n))) =
        K.add (if n % 2 = 0 then a n else K.neg (a n)) (if n % 2 = 0 then b n else K.neg (b n))
      by_cases hn : n % 2 = 0
      · simp only [hn, ite_true]
      · simp only [hn, ite_false]
        exact ring_neg_add K.toCommRingObj (a n) (b n)
  act_one_elem := fun g => by
    cases g
    · rfl
    · funext n
      cases n with
      | zero => rfl
      | succ n =>
        change (if (n + 1) % 2 = 0 then K.zero else K.neg K.zero) = K.zero
        by_cases hn : (n + 1) % 2 = 0
        · simp only [hn, ite_true]
        · simp only [hn, ite_false]; exact ring_neg_zero K.toCommRingObj
  act_mul_elem := fun g a b => by
    cases g
    · rfl
    · funext n
      have hneg_sum : ∀ (F : Nat → K.carrier) (m : Nat),
          K.neg (rSum K.toCommRingObj F m) = rSum K.toCommRingObj (fun i => K.neg (F i)) m := by
        intro F m
        induction m with
        | zero => exact ring_neg_zero K.toCommRingObj
        | succ m ih =>
          change K.neg (K.add (rSum K.toCommRingObj F m) (F m)) =
            K.add (rSum K.toCommRingObj (fun i => K.neg (F i)) m) (K.neg (F m))
          rw [ring_neg_add K.toCommRingObj, ih]
      change (if n % 2 = 0 then psMul K a b n else K.neg (psMul K a b n)) =
        rSum K.toCommRingObj (fun i =>
          K.mul (if i % 2 = 0 then a i else K.neg (a i))
            (if (n - i) % 2 = 0 then b (n - i) else K.neg (b (n - i)))) (n + 1)
      by_cases hn : n % 2 = 0
      · simp only [hn, ite_true]
        apply rSum_congr K.toCommRingObj
        intro i hi
        by_cases hi2 : i % 2 = 0
        · have hni : (n - i) % 2 = 0 := by omega
          simp only [hi2, hni, ite_true]
        · have hni : ¬ ((n - i) % 2 = 0) := by omega
          simp only [hi2, hni, ite_false]
          rw [ring_neg_mul K.toCommRingObj, ring_mul_neg K.toCommRingObj, ring_neg_neg K.toCommRingObj]
      · simp only [hn, ite_false]
        change K.neg (rSum K.toCommRingObj (fun i => K.mul (a i) (b (n - i))) (n + 1)) = _
        rw [hneg_sum]
        apply rSum_congr K.toCommRingObj
        intro i hi
        by_cases hi2 : i % 2 = 0
        · have hni : ¬ ((n - i) % 2 = 0) := by omega
          simp only [hi2, hni, ite_true, ite_false]
          exact (ring_mul_neg K.toCommRingObj (a i) (b (n - i))).symm
        · have hni : (n - i) % 2 = 0 := by omega
          simp only [hi2, hni, ite_true, ite_false]
          exact (ring_neg_mul K.toCommRingObj (a i) (b (n - i))).symm

/-- Polynomials K[xi] as finitely supported sequences Nat -> K.carrier. -/
private structure Poly (K : BaseField2) where
  coeff : Nat → K.carrier
  bound : ∃ N : Nat, ∀ i, N ≤ i → coeff i = K.zero

private theorem poly_ext {K : BaseField2} {p q : Poly K} (h : p.coeff = q.coeff) : p = q := by
  cases p; cases q; cases h; rfl

private abbrev polyGRing (K : BaseField2) : GRingObj z2Group where
  carrier := Poly K
  zero := ⟨psZero K, ⟨0, fun _ _ => rfl⟩⟩
  one := ⟨psOne K, ⟨1, fun i hi => by cases i with | zero => omega | succ _ => rfl⟩⟩
  add p q := ⟨psAdd K p.coeff q.coeff, by
    rcases p.bound with ⟨N1, h1⟩; rcases q.bound with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun i hi => ?_⟩
    change K.add (p.coeff i) (q.coeff i) = K.zero
    rw [h1 i (by omega), h2 i (by omega), K.zero_add]⟩
  neg p := ⟨psNeg K p.coeff, by
    rcases p.bound with ⟨N, h⟩
    refine ⟨N, fun i hi => ?_⟩
    change K.neg (p.coeff i) = K.zero
    rw [h i hi, ring_neg_zero K.toCommRingObj]⟩
  mul p q := ⟨psMul K p.coeff q.coeff, by
    rcases p.bound with ⟨N1, h1⟩; rcases q.bound with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun n hn => ?_⟩
    apply rSum_zero K.toCommRingObj
    intro i _
    by_cases hi : N1 ≤ i
    · rw [h1 i hi, ring_zero_mul K.toCommRingObj]
    · rw [h2 (n - i) (by omega), ring_mul_zero K.toCommRingObj]⟩
  add_assoc := fun a b c => poly_ext ((psGRing K).add_assoc a.coeff b.coeff c.coeff)
  add_comm := fun a b => poly_ext ((psGRing K).add_comm a.coeff b.coeff)
  zero_add := fun a => poly_ext ((psGRing K).zero_add a.coeff)
  add_left_neg := fun a => poly_ext ((psGRing K).add_left_neg a.coeff)
  mul_assoc := fun a b c => poly_ext ((psGRing K).mul_assoc a.coeff b.coeff c.coeff)
  mul_comm := fun a b => poly_ext ((psGRing K).mul_comm a.coeff b.coeff)
  one_mul := fun a => poly_ext ((psGRing K).one_mul a.coeff)
  left_distrib := fun a b c => poly_ext ((psGRing K).left_distrib a.coeff b.coeff c.coeff)
  act g p := ⟨psAct K g p.coeff, by
    rcases p.bound with ⟨N, h⟩
    refine ⟨N, fun i hi => ?_⟩
    cases g
    · exact h i hi
    · change (if i % 2 = 0 then p.coeff i else K.neg (p.coeff i)) = K.zero
      rw [h i hi]
      by_cases hi2 : i % 2 = 0
      · simp only [hi2, ite_true]
      · simp only [hi2, ite_false]; exact ring_neg_zero K.toCommRingObj⟩
  act_one := fun a => poly_ext ((psGRing K).act_one a.coeff)
  act_mul := fun g h a => poly_ext ((psGRing K).act_mul g h a.coeff)
  act_add := fun g a b => poly_ext ((psGRing K).act_add g a.coeff b.coeff)
  act_one_elem := fun g => poly_ext ((psGRing K).act_one_elem g)
  act_mul_elem := fun g a b => poly_ext ((psGRing K).act_mul_elem g a.coeff b.coeff)

private abbrev trivKGRing (K : BaseField2) : GRingObj z2Group where
  toCommRingObj := K.toCommRingObj
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_one_elem _ := rfl
  act_mul_elem _ _ _ := rfl

private def polyC (K : BaseField2) (c : K.carrier) : Poly K :=
  ⟨fun n => match n with | 0 => c | _ => K.zero,
    ⟨1, fun i hi => by cases i with | zero => omega | succ _ => rfl⟩⟩

private def polyX (K : BaseField2) : Poly K :=
  ⟨fun n => match n with | 1 => K.one | _ => K.zero,
    ⟨2, fun i hi => by cases i with | zero => omega | succ i => cases i with | zero => omega | succ _ => rfl⟩⟩

/-- Multiplication by xi in power series shifts coefficients by 1. -/
private theorem psMul_X (K : BaseField2) (f : Nat → K.carrier) :
    ∀ n : Nat, psMul K (polyX K).coeff f n = match n with | 0 => K.zero | m + 1 => f m := by
  intro n
  cases n with
  | zero =>
    change K.add K.zero (K.mul K.zero (f 0)) = K.zero
    rw [K.zero_add, ring_zero_mul K.toCommRingObj]
  | succ m =>
    have hstep : ∀ k : Nat, k ≤ m + 1 →
        rSum K.toCommRingObj (fun i => K.mul ((polyX K).coeff i) (f (m + 1 - i))) (k + 1) =
        if k = 0 then K.zero else f m := by
      intro k hk
      induction k with
      | zero =>
        change K.add K.zero (K.mul K.zero (f (m + 1 - 0))) = K.zero
        rw [K.zero_add, ring_zero_mul K.toCommRingObj]
      | succ k ih =>
        cases k with
        | zero =>
          change K.add (rSum K.toCommRingObj (fun i => K.mul ((polyX K).coeff i) (f (m + 1 - i))) 1)
            (K.mul K.one (f (m + 1 - 1))) = f m
          rw [ih (by omega)]
          simp only [ite_true, K.zero_add, K.one_mul, Nat.add_sub_cancel]
        | succ k' =>
          change K.add (rSum K.toCommRingObj (fun i => K.mul ((polyX K).coeff i) (f (m + 1 - i))) (k' + 2))
            (K.mul K.zero (f (m + 1 - (k' + 2)))) = f m
          rw [ih (by omega)]
          simp only [Nat.succ_ne_zero, ite_false, ring_zero_mul K.toCommRingObj, ring_add_zero K.toCommRingObj]
    have h := hstep (m + 1) (Nat.le_refl _)
    simp only [Nat.succ_ne_zero, ite_false] at h
    exact h

/-- Explicit inverse of 1 - xi^2 in K[[xi]]: sum_{k >= 0} xi^{2k}. -/
private def inv1SubX2 (K : BaseField2) : Nat → K.carrier :=
  fun n => if n % 2 = 0 then K.one else K.zero

private def oneSubX2 (K : BaseField2) : Poly K :=
  (polyGRing K).add (polyGRing K).one ((polyGRing K).neg ((polyGRing K).mul (polyX K) (polyX K)))

private theorem oneSubX2_coeff (K : BaseField2) :
    ∀ n : Nat, (oneSubX2 K).coeff n =
      match n with | 0 => K.one | 2 => K.neg K.one | _ => K.zero := by
  intro n
  change K.add (psOne K n) (K.neg (psMul K (polyX K).coeff (polyX K).coeff n)) = _
  rw [psMul_X K (polyX K).coeff n]
  cases n with
  | zero =>
    change K.add K.one (K.neg K.zero) = K.one
    rw [ring_neg_zero K.toCommRingObj, ring_add_zero K.toCommRingObj]
  | succ m =>
    cases m with
    | zero =>
      change K.add K.zero (K.neg K.zero) = K.zero
      rw [K.zero_add, ring_neg_zero K.toCommRingObj]
    | succ m' =>
      cases m' with
      | zero =>
        change K.add K.zero (K.neg K.one) = K.neg K.one
        rw [K.zero_add]
      | succ _ =>
        change K.add K.zero (K.neg K.zero) = K.zero
        rw [K.zero_add, ring_neg_zero K.toCommRingObj]

private theorem oneSubX2_mul_inv (K : BaseField2) :
    psMul K (oneSubX2 K).coeff (inv1SubX2 K) = psOne K := by
  funext n
  have hterm : ∀ i : Nat, K.mul ((oneSubX2 K).coeff i) (inv1SubX2 K (n - i)) =
      match i with
      | 0 => inv1SubX2 K n
      | 2 => K.neg (inv1SubX2 K (n - 2))
      | _ => K.zero := fun i => by
    rw [oneSubX2_coeff K i]
    cases i with
    | zero =>
      change K.mul K.one (inv1SubX2 K (n - 0)) = inv1SubX2 K n
      rw [K.one_mul, Nat.sub_zero]
    | succ i =>
      cases i with
      | zero => exact ring_zero_mul K.toCommRingObj _
      | succ i =>
        cases i with
        | zero =>
          change K.mul (K.neg K.one) (inv1SubX2 K (n - 2)) = K.neg (inv1SubX2 K (n - 2))
          rw [ring_neg_mul K.toCommRingObj, K.one_mul]
        | succ _ => exact ring_zero_mul K.toCommRingObj _
  have hstep : ∀ m : Nat, m ≤ n →
      rSum K.toCommRingObj (fun i => K.mul ((oneSubX2 K).coeff i) (inv1SubX2 K (n - i))) (m + 1) =
      if m < 2 then inv1SubX2 K n else K.add (inv1SubX2 K n) (K.neg (inv1SubX2 K (n - 2))) := by
    intro m hm
    induction m with
    | zero =>
      change K.add K.zero (K.mul ((oneSubX2 K).coeff 0) (inv1SubX2 K (n - 0))) = inv1SubX2 K n
      rw [hterm 0, K.zero_add]; rfl
    | succ m ih =>
      cases m with
      | zero =>
        change K.add (rSum K.toCommRingObj _ 1) (K.mul ((oneSubX2 K).coeff 1) (inv1SubX2 K (n - 1))) = inv1SubX2 K n
        rw [ih (by omega), hterm 1]
        simp only [show (0 : Nat) < 2 by omega, ite_true, ring_add_zero K.toCommRingObj]
      | succ m' =>
        cases m' with
        | zero =>
          change K.add (rSum K.toCommRingObj _ 2) (K.mul ((oneSubX2 K).coeff 2) (inv1SubX2 K (n - 2))) = _
          rw [ih (by omega), hterm 2]
          simp only [show (1 : Nat) < 2 by omega, show ¬ ((2 : Nat) < 2) by omega, ite_true, ite_false]
        | succ m'' =>
          change K.add (rSum K.toCommRingObj _ (m'' + 3)) (K.mul ((oneSubX2 K).coeff (m'' + 3)) (inv1SubX2 K (n - (m'' + 3)))) = _
          rw [ih (by omega), hterm (m'' + 3)]
          simp only [show ¬ (m'' + 2 < 2) by omega, show ¬ (m'' + 3 < 2) by omega, ite_false,
            ring_add_zero K.toCommRingObj]
  have h := hstep n (Nat.le_refl n)
  cases n with
  | zero =>
    simp only [show (0 : Nat) < 2 by omega, ite_true] at h
    exact h
  | succ m =>
    cases m with
    | zero =>
      simp only [show (1 : Nat) < 2 by omega, ite_true] at h
      exact h
    | succ m' =>
      simp only [show ¬ (m' + 2 < 2) by omega, ite_false] at h
      change rSum K.toCommRingObj (fun i => K.mul ((oneSubX2 K).coeff i) (inv1SubX2 K (m' + 1 + 1 - i))) (m' + 1 + 1 + 1) = K.zero
      rw [h]
      have hmod : (m' + 2) % 2 = m' % 2 := by omega
      change K.add (inv1SubX2 K (m' + 2)) (K.neg (inv1SubX2 K m')) = K.zero
      simp only [inv1SubX2, hmod]
      exact ring_add_right_neg K.toCommRingObj _

/-- Evaluation of a polynomial at a point a in K. -/
private def polyEvalAt (K : BaseField2) (p : Poly K) (a : K.carrier) (N : Nat) : K.carrier :=
  rSum K.toCommRingObj (fun i => K.mul (p.coeff i) (ringPow K.toCommRingObj a i)) N

private theorem polyEvalAt_eq (K : BaseField2) (p : Poly K) (a : K.carrier) {N1 N2 : Nat}
    (h1 : ∀ i, N1 ≤ i → p.coeff i = K.zero) (h2 : ∀ i, N2 ≤ i → p.coeff i = K.zero) :
    polyEvalAt K p a N1 = polyEvalAt K p a N2 := by
  have hext : ∀ (M N : Nat), M ≤ N → (∀ i, M ≤ i → p.coeff i = K.zero) →
      polyEvalAt K p a M = polyEvalAt K p a N := by
    intro M N hMN hM
    induction N with
    | zero =>
      have : M = 0 := by omega
      rw [this]
    | succ N ih =>
      by_cases hle : M ≤ N
      · change polyEvalAt K p a M = K.add (polyEvalAt K p a N) (K.mul (p.coeff N) (ringPow K.toCommRingObj a N))
        rw [← ih hle, hM N hle, ring_zero_mul K.toCommRingObj, ring_add_zero K.toCommRingObj]
      · have : M = N + 1 := by omega
        rw [this]
  by_cases hle : N1 ≤ N2
  · exact hext N1 N2 hle h1
  · exact (hext N2 N1 (by omega) h2).symm

private noncomputable def polyEval (K : BaseField2) (p : Poly K) (a : K.carrier) : K.carrier :=
  polyEvalAt K p a (Classical.choose p.bound)

private theorem polyEval_eq_at (K : BaseField2) (p : Poly K) (a : K.carrier) (N : Nat)
    (hN : ∀ i, N ≤ i → p.coeff i = K.zero) : polyEval K p a = polyEvalAt K p a N :=
  polyEvalAt_eq K p a (Classical.choose_spec p.bound) hN

private theorem polyEval_add (K : BaseField2) (p q : Poly K) (a : K.carrier) :
    polyEval K ((polyGRing K).add p q) a = K.add (polyEval K p a) (polyEval K q a) := by
  rcases p.bound with ⟨N1, h1⟩; rcases q.bound with ⟨N2, h2⟩
  let N := N1 + N2
  have h1' : ∀ i, N ≤ i → p.coeff i = K.zero := fun i hi => h1 i (by omega)
  have h2' : ∀ i, N ≤ i → q.coeff i = K.zero := fun i hi => h2 i (by omega)
  have h12 : ∀ i, N ≤ i → ((polyGRing K).add p q).coeff i = K.zero := fun i hi => by
    change K.add (p.coeff i) (q.coeff i) = K.zero
    rw [h1' i hi, h2' i hi, K.zero_add]
  rw [polyEval_eq_at K _ a N h12, polyEval_eq_at K p a N h1', polyEval_eq_at K q a N h2']
  change rSum K.toCommRingObj (fun i => K.mul (K.add (p.coeff i) (q.coeff i)) (ringPow K.toCommRingObj a i)) N =
    K.add (rSum K.toCommRingObj (fun i => K.mul (p.coeff i) (ringPow K.toCommRingObj a i)) N)
      (rSum K.toCommRingObj (fun i => K.mul (q.coeff i) (ringPow K.toCommRingObj a i)) N)
  rw [← rSum_add]
  exact rSum_congr K.toCommRingObj (fun i _ => ring_right_distrib K.toCommRingObj _ _ _)

private theorem polyEval_mul (K : BaseField2) (p q : Poly K) (a : K.carrier) :
    polyEval K ((polyGRing K).mul p q) a = K.mul (polyEval K p a) (polyEval K q a) := by
  rcases p.bound with ⟨N1, h1⟩; rcases q.bound with ⟨N2, h2⟩
  let N := N1 + N2 + 1
  have h1' : ∀ i, N ≤ i → p.coeff i = K.zero := fun i hi => h1 i (by omega)
  have h2' : ∀ i, N ≤ i → q.coeff i = K.zero := fun i hi => h2 i (by omega)
  have h12 : ∀ i, N ≤ i → ((polyGRing K).mul p q).coeff i = K.zero := fun i hi => by
    apply rSum_zero K.toCommRingObj
    intro j _
    by_cases hj : N1 ≤ j
    · rw [h1 j hj, ring_zero_mul K.toCommRingObj]
    · rw [h2 (i - j) (by omega), ring_mul_zero K.toCommRingObj]
  rw [polyEval_eq_at K _ a N h12, polyEval_eq_at K p a N h1', polyEval_eq_at K q a N h2']
  have hpow_add : ∀ i j : Nat, ringPow K.toCommRingObj a (i + j) =
      K.mul (ringPow K.toCommRingObj a i) (ringPow K.toCommRingObj a j) := by
    intro i j
    induction j with
    | zero => exact (ring_mul_one K.toCommRingObj _).symm
    | succ j ih =>
      change K.mul (ringPow K.toCommRingObj a (i + j)) a =
        K.mul (ringPow K.toCommRingObj a i) (K.mul (ringPow K.toCommRingObj a j) a)
      rw [ih, K.mul_assoc]
  have hL : polyEvalAt K ((polyGRing K).mul p q) a N =
      rSum K.toCommRingObj (fun k =>
        rSum K.toCommRingObj (fun i =>
          K.mul (K.mul (p.coeff i) (ringPow K.toCommRingObj a i))
            (K.mul (q.coeff (k - i)) (ringPow K.toCommRingObj a (k - i)))) (k + 1)) (N1 + N2 + 1) := by
    change rSum K.toCommRingObj (fun k =>
      K.mul (rSum K.toCommRingObj (fun i => K.mul (p.coeff i) (q.coeff (k - i))) (k + 1))
        (ringPow K.toCommRingObj a k)) (N1 + N2 + 1) = _
    apply rSum_congr K.toCommRingObj
    intro k _
    rw [rSum_mul_right]
    apply rSum_congr K.toCommRingObj
    intro i hi
    have hik : i + (k - i) = k := by omega
    have hpowk : ringPow K.toCommRingObj a k =
        K.mul (ringPow K.toCommRingObj a i) (ringPow K.toCommRingObj a (k - i)) := by
      rw [← hpow_add, hik]
    rw [hpowk, K.mul_assoc (p.coeff i), ← K.mul_assoc (q.coeff (k - i)),
      K.mul_comm (q.coeff (k - i)) (ringPow K.toCommRingObj a i),
      K.mul_assoc (ringPow K.toCommRingObj a i), ← K.mul_assoc (p.coeff i)]
  rw [hL, ← rSum_swap K.toCommRingObj (fun i j =>
    K.mul (K.mul (p.coeff i) (ringPow K.toCommRingObj a i))
      (K.mul (q.coeff j) (ringPow K.toCommRingObj a j))) (N1 + N2)]
  change rSum K.toCommRingObj (fun i =>
    rSum K.toCommRingObj (fun j =>
      K.mul (K.mul (p.coeff i) (ringPow K.toCommRingObj a i))
        (K.mul (q.coeff j) (ringPow K.toCommRingObj a j))) (N1 + N2 + 1 - i)) (N1 + N2 + 1) =
    K.mul (rSum K.toCommRingObj (fun i => K.mul (p.coeff i) (ringPow K.toCommRingObj a i)) (N1 + N2 + 1))
      (rSum K.toCommRingObj (fun j => K.mul (q.coeff j) (ringPow K.toCommRingObj a j)) (N1 + N2 + 1))
  rw [rSum_mul_right]
  apply rSum_congr K.toCommRingObj
  intro i hi
  rw [rSum_mul_left]
  by_cases hi1 : N1 ≤ i
  · have hpi : K.mul (p.coeff i) (ringPow K.toCommRingObj a i) = K.zero := by
      rw [h1 i hi1, ring_zero_mul K.toCommRingObj]
    rw [rSum_zero K.toCommRingObj _ _ (fun j _ => by rw [hpi, ring_zero_mul K.toCommRingObj]),
      rSum_zero K.toCommRingObj _ _ (fun j _ => by rw [hpi, ring_zero_mul K.toCommRingObj])]
  · have hbound : N2 ≤ N1 + N2 + 1 - i := by omega
    have hsplit : ∀ M : Nat, N2 ≤ M →
        rSum K.toCommRingObj (fun j =>
          K.mul (K.mul (p.coeff i) (ringPow K.toCommRingObj a i))
            (K.mul (q.coeff j) (ringPow K.toCommRingObj a j))) M =
        rSum K.toCommRingObj (fun j =>
          K.mul (K.mul (p.coeff i) (ringPow K.toCommRingObj a i))
            (K.mul (q.coeff j) (ringPow K.toCommRingObj a j))) N2 := by
      intro M hM
      induction M with
      | zero =>
        have hN2 : N2 = 0 := by omega
        rw [hN2]
      | succ M ih =>
        by_cases hle : N2 ≤ M
        · change K.add (rSum K.toCommRingObj _ M)
            (K.mul (K.mul (p.coeff i) (ringPow K.toCommRingObj a i))
              (K.mul (q.coeff M) (ringPow K.toCommRingObj a M))) = _
          rw [ih hle, h2 M hle, ring_zero_mul K.toCommRingObj, ring_mul_zero K.toCommRingObj,
            ring_add_zero K.toCommRingObj]
        · have hN2 : N2 = M + 1 := by omega
          rw [hN2]
    rw [hsplit (N1 + N2 + 1 - i) hbound, hsplit (N1 + N2 + 1) (by omega)]

private theorem polyEval_act_true (K : BaseField2) (p : Poly K) (a : K.carrier) :
    polyEval K ((polyGRing K).act true p) a = polyEval K p (K.neg a) := by
  rcases p.bound with ⟨N, hN⟩
  have hN' : ∀ i, N ≤ i → ((polyGRing K).act true p).coeff i = K.zero := fun i hi => by
    change (if i % 2 = 0 then p.coeff i else K.neg (p.coeff i)) = K.zero
    rw [hN i hi]
    by_cases hi2 : i % 2 = 0
    · simp only [hi2, ite_true]
    · simp only [hi2, ite_false]; exact ring_neg_zero K.toCommRingObj
  rw [polyEval_eq_at K _ a N hN', polyEval_eq_at K p (K.neg a) N hN]
  have hpow_neg : ∀ i : Nat, ringPow K.toCommRingObj (K.neg a) i =
      if i % 2 = 0 then ringPow K.toCommRingObj a i else K.neg (ringPow K.toCommRingObj a i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change K.mul (ringPow K.toCommRingObj (K.neg a) i) (K.neg a) = _
      rw [ih]
      by_cases hi : i % 2 = 0
      · have hs : ¬ ((i + 1) % 2 = 0) := by omega
        simp only [hi, hs, ite_true, ite_false]
        exact ring_mul_neg K.toCommRingObj _ _
      · have hs : (i + 1) % 2 = 0 := by omega
        simp only [hi, hs, ite_true, ite_false]
        rw [ring_neg_mul K.toCommRingObj, ring_mul_neg K.toCommRingObj, ring_neg_neg K.toCommRingObj]
        rfl
  apply rSum_congr K.toCommRingObj
  intro i _
  change K.mul (if i % 2 = 0 then p.coeff i else K.neg (p.coeff i)) (ringPow K.toCommRingObj a i) = _
  rw [hpow_neg i]
  by_cases hi : i % 2 = 0
  · simp only [hi, ite_true]
  · simp only [hi, ite_false]
    rw [ring_neg_mul K.toCommRingObj, ring_mul_neg K.toCommRingObj]

/-- Division of a polynomial by (xi - a) when p(a) = 0. -/
private theorem poly_div_linear (K : BaseField2) (p : Poly K) (a : K.carrier)
    (ha : polyEval K p a = K.zero) :
    ∃ q : Poly K, p = (polyGRing K).mul ((polyGRing K).add (polyX K) ((polyGRing K).neg (polyC K a))) q := by
  rcases p.bound with ⟨N, hN⟩
  have hrec : ∀ (M : Nat) (p : Poly K), (∀ i, M ≤ i → p.coeff i = K.zero) →
      ∃ q : Poly K, p = (polyGRing K).add
        ((polyGRing K).mul ((polyGRing K).add (polyX K) ((polyGRing K).neg (polyC K a))) q)
        (polyC K (polyEval K p a)) := by
    intro M
    induction M with
    | zero =>
      intro p h0
      refine ⟨(polyGRing K).zero, poly_ext (funext fun n => ?_)⟩
      have hpz : p = (polyGRing K).zero := poly_ext (funext fun i => h0 i (Nat.zero_le i))
      have hev : polyEval K p a = K.zero := by
        rw [polyEval_eq_at K p a 0 h0]; rfl
      rw [hev, hpz, ring_mul_zero (polyGRing K).toCommRingObj,
        (polyGRing K).zero_add (polyC K K.zero)]
      cases n <;> rfl
    | succ M ih =>
      intro p hM
      let c := p.coeff M
      let p' : Poly K := ⟨fun i => if i = M then K.zero else p.coeff i,
        ⟨M, fun i hi => by
          by_cases heq : i = M
          · simp only [heq, ite_true]
          · simp only [heq, ite_false]; exact hM i (by omega)⟩⟩
      have hp_eq : p = (polyGRing K).add p'
          ((polyGRing K).mul (polyC K c) (ringPow (polyGRing K).toCommRingObj (polyX K) M)) := by
        have hpowX : ∀ (k n : Nat),
            ((polyGRing K).mul (polyC K c) (ringPow (polyGRing K).toCommRingObj (polyX K) k)).coeff n =
            if n = k then c else K.zero := by
          intro k
          induction k with
          | zero =>
            intro n
            change psMul K (polyC K c).coeff (psOne K) n = _
            rw [psMul_comm, psOne_mul]
            cases n with
            | zero => rfl
            | succ _ => rfl
          | succ k ihk =>
            intro n
            have h1 : (polyGRing K).mul (polyC K c)
                ((polyGRing K).mul (ringPow (polyGRing K).toCommRingObj (polyX K) k) (polyX K)) =
                (polyGRing K).mul (polyX K)
                  ((polyGRing K).mul (polyC K c) (ringPow (polyGRing K).toCommRingObj (polyX K) k)) := by
              let R := (polyGRing K).toCommRingObj
              exact Eq.trans (R.mul_assoc (polyC K c) (ringPow R (polyX K) k) (polyX K)).symm
                (R.mul_comm (R.mul (polyC K c) (ringPow R (polyX K) k)) (polyX K))
            change ((polyGRing K).mul (polyC K c)
              ((polyGRing K).mul (ringPow (polyGRing K).toCommRingObj (polyX K) k) (polyX K))).coeff n = _
            rw [h1]
            change psMul K (polyX K).coeff _ n = _
            rw [psMul_X]
            cases n with
            | zero => rfl
            | succ m =>
              refine Eq.trans (ihk m) ?_
              by_cases hmk : m = k
              · simp only [hmk, ite_true]
              · have hms : ¬ (m + 1 = k + 1) := by omega
                simp only [hmk, hms, ite_false]
        apply poly_ext; funext n
        change p.coeff n = K.add (if n = M then K.zero else p.coeff n) _
        rw [hpowX M n]
        by_cases hn : n = M
        · simp only [hn, ite_true, K.zero_add]; rfl
        · simp only [hn, ite_false, ring_add_zero K.toCommRingObj]
      -- X^M - a^M is divisible by (X - a)
      have hpow_div : ∀ k : Nat, ∃ r : Poly K,
          ringPow (polyGRing K).toCommRingObj (polyX K) k =
          (polyGRing K).add
            ((polyGRing K).mul ((polyGRing K).add (polyX K) ((polyGRing K).neg (polyC K a))) r)
            (polyC K (ringPow K.toCommRingObj a k)) := by
        intro k
        induction k with
        | zero =>
          refine ⟨(polyGRing K).zero, ?_⟩
          let R := (polyGRing K).toCommRingObj
          have h0 : R.add (R.mul (R.add (polyX K) (R.neg (polyC K a))) R.zero) (polyC K K.one) = polyC K K.one :=
            Eq.trans (congrArg (fun z => R.add z (polyC K K.one)) (ring_mul_zero R _)) (R.zero_add (polyC K K.one))
          exact h0.symm
        | succ k ihk =>
          rcases ihk with ⟨r, hr⟩
          refine ⟨(polyGRing K).add ((polyGRing K).mul r (polyX K)) (polyC K (ringPow K.toCommRingObj a k)), ?_⟩
          let R := (polyGRing K).toCommRingObj
          let lin : R.carrier := R.add (polyX K) (R.neg (polyC K a))
          let ck : R.carrier := polyC K (ringPow K.toCommRingObj a k)
          change R.mul (ringPow R (polyX K) k) (polyX K) =
            R.add (R.mul lin (R.add (R.mul r (polyX K)) ck)) (polyC K (ringPow K.toCommRingObj a (k + 1)))
          rw [hr, ring_right_distrib R (R.mul lin r) ck (polyX K),
            R.left_distrib lin (R.mul r (polyX K)) ck,
            R.mul_assoc lin r (polyX K), R.add_assoc (R.mul lin (R.mul r (polyX K)))]
          congr 1
          have hCmul : (polyGRing K).mul (polyC K a) (polyC K (ringPow K.toCommRingObj a k)) =
              polyC K (ringPow K.toCommRingObj a (k + 1)) := by
            apply poly_ext; funext n
            cases n with
            | zero =>
              change K.add K.zero (K.mul a (ringPow K.toCommRingObj a k)) =
                K.mul (ringPow K.toCommRingObj a k) a
              rw [K.zero_add, K.mul_comm]
            | succ m =>
              change rSum K.toCommRingObj (fun i => K.mul ((polyC K a).coeff i)
                ((polyC K (ringPow K.toCommRingObj a k)).coeff (m + 1 - i))) (m + 2) = K.zero
              apply rSum_zero K.toCommRingObj
              intro i _
              cases i with
              | zero =>
                have : m + 1 - 0 = m + 1 := Nat.sub_zero _
                rw [this]; exact ring_mul_zero K.toCommRingObj _
              | succ _ => exact ring_zero_mul K.toCommRingObj _
          rw [ring_right_distrib (polyGRing K).toCommRingObj, ring_neg_mul (polyGRing K).toCommRingObj,
            hCmul, (polyGRing K).add_assoc, (polyGRing K).add_left_neg,
            ring_add_zero (polyGRing K).toCommRingObj, (polyGRing K).mul_comm]
      rcases ih p' (fun i hi => by
        by_cases heq : i = M
        · simp only [p', heq, ite_true]
        · simp only [p', heq, ite_false]; exact hM i (by omega)) with ⟨q', hq'⟩
      rcases hpow_div M with ⟨rM, hrM⟩
      let q := (polyGRing K).add q' ((polyGRing K).mul (polyC K c) rM)
      refine ⟨q, ?_⟩
      have hC_eval : ∀ x : K.carrier, polyEval K (polyC K x) a = x := fun x => by
        rw [polyEval_eq_at K (polyC K x) a 1 (fun i hi => by cases i with | zero => omega | succ _ => rfl)]
        change K.add K.zero (K.mul x K.one) = x
        rw [K.zero_add, ring_mul_one K.toCommRingObj]
      have hX_eval : polyEval K (polyX K) a = a := by
        rw [polyEval_eq_at K (polyX K) a 2 (fun i hi => by cases i with | zero => omega | succ i => cases i with | zero => omega | succ _ => rfl)]
        change K.add (K.add K.zero (K.mul K.zero K.one)) (K.mul K.one (K.mul K.one a)) = a
        rw [ring_zero_mul K.toCommRingObj, K.zero_add, K.zero_add, K.one_mul, K.one_mul]
      have hpow_eval : polyEval K (ringPow (polyGRing K).toCommRingObj (polyX K) M) a =
          ringPow K.toCommRingObj a M := by
        have h := ringHom_map_pow (A := (polyGRing K).toCommRingObj) (B := K.toCommRingObj)
          { toFun := fun f => polyEval K f a
            map_one := hC_eval K.one
            map_add := fun f g => polyEval_add K f g a
            map_mul := fun f g => polyEval_mul K f g a }
          (polyX K) M
        change polyEval K (ringPow (polyGRing K).toCommRingObj (polyX K) M) a =
          ringPow K.toCommRingObj (polyEval K (polyX K) a) M at h
        rw [hX_eval] at h; exact h
      have hev_p : polyEval K p a = K.add (polyEval K p' a) (K.mul c (ringPow K.toCommRingObj a M)) := by
        rw [hp_eq, polyEval_add K p' _, polyEval_mul K (polyC K c) _, hC_eval, hpow_eval]
      have hC_add : ∀ x y : K.carrier, (polyGRing K).add (polyC K x) (polyC K y) = polyC K (K.add x y) :=
        fun x y => poly_ext (funext fun n => by cases n with | zero => rfl | succ _ => exact K.zero_add K.zero)
      have hC_mul : ∀ x y : K.carrier, (polyGRing K).mul (polyC K x) (polyC K y) = polyC K (K.mul x y) :=
        fun x y => poly_ext (funext fun n => by
          cases n with
          | zero => change K.add K.zero (K.mul x y) = K.mul x y; rw [K.zero_add]
          | succ m =>
            change rSum K.toCommRingObj (fun i => K.mul ((polyC K x).coeff i) ((polyC K y).coeff (m + 1 - i))) (m + 2) = K.zero
            apply rSum_zero K.toCommRingObj
            intro i _
            cases i with
            | zero => rw [Nat.sub_zero]; exact ring_mul_zero K.toCommRingObj _
            | succ _ => exact ring_zero_mul K.toCommRingObj _)
      let R := (polyGRing K).toCommRingObj
      let lin : R.carrier := R.add (polyX K) (R.neg (polyC K a))
      let cp' : R.carrier := polyC K (polyEval K p' a)
      let cc : R.carrier := polyC K c
      let caM : R.carrier := polyC K (ringPow K.toCommRingObj a M)
      have hL : p = R.add (R.add (R.mul lin q') cp') (R.mul cc (R.add (R.mul lin rM) caM)) := by
        calc p = R.add p' (R.mul cc (ringPow R (polyX K) M)) := hp_eq
          _ = R.add (R.add (R.mul lin q') cp') (R.mul cc (R.add (R.mul lin rM) caM)) := by rw [hq', hrM]
      have hR : R.add (R.mul lin q) (polyC K (polyEval K p a)) =
          R.add (R.mul lin (R.add q' (R.mul cc rM))) (R.add cp' (polyC K (K.mul c (ringPow K.toCommRingObj a M)))) := by
        rw [hev_p, ← hC_add]
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [R.left_distrib cc (R.mul lin rM) caM, hC_mul,
        R.left_distrib lin q' (R.mul cc rM),
        R.add_assoc (R.mul lin q') cp',
        ← R.add_assoc cp' (R.mul cc (R.mul lin rM)),
        R.add_comm cp' (R.mul cc (R.mul lin rM)),
        R.add_assoc (R.mul cc (R.mul lin rM)) cp',
        ← R.add_assoc (R.mul lin q'),
        ← R.mul_assoc cc lin rM, R.mul_comm cc lin, R.mul_assoc lin cc rM]
  rcases hrec N p hN with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq, ha]
  have hz : polyC K K.zero = (polyGRing K).zero := poly_ext (funext fun n => by cases n <;> rfl)
  rw [hz, ring_add_zero (polyGRing K).toCommRingObj]

private theorem part2_concrete (K : BaseField2) :
    ∃ (P : FontainePeriodPair z2Group) (ξ : P.B_cris.carrier),
      (P.C.carrier = K.carrier) ∧
      (filMem P 1 ξ) ∧
      (∀ m : Nat,
        ¬ principalPowMem P.B_cris P.t (m + 1) (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) ξ)) ∧
      (∀ m : Nat,
        ∃ (I_m I_m1 F_m F_m1 : GIdeal P.B_cris)
          (G_cris Gr_fil : GModObj z2Group)
          (e_cris : GModHom G_cris (z2Ext3 K m))
          (e_fil : GModHom Gr_fil (z2Twist1 K m)),
          (∀ x, I_m.mem x ↔ principalPowMem P.B_cris P.t m x) ∧
          (∀ x, I_m1.mem x ↔ principalPowMem P.B_cris P.t (m + 1) x) ∧
          (∀ x, F_m.mem x ↔ filMem P m x) ∧
          (∀ x, F_m1.mem x ↔ filMem P (m + 1) x) ∧
          (G_cris.carrier = Quot (subIdealRel P.B_cris I_m I_m1)) ∧
          (Gr_fil.carrier = Quot (subIdealRel P.B_cris F_m F_m1)) ∧
          IsGModIso e_cris ∧
          IsGModIso e_fil) := by
  let tPoly : Poly K := (polyGRing K).mul (polyX K) (oneSubX2 K)
  have ht_nzd_dR : ∀ f : (psGRing K).carrier, psMul K tPoly.coeff f = psZero K → f = psZero K := by
    intro f hf
    have h1 : psMul K (polyX K).coeff f = psZero K := by
      have h2 := congrArg (fun z => psMul K z (inv1SubX2 K)) hf
      change psMul K (psMul K (psMul K (polyX K).coeff (oneSubX2 K).coeff) f) (inv1SubX2 K) =
        psMul K (psZero K) (inv1SubX2 K) at h2
      rw [psMul_assoc' K (polyX K).coeff (oneSubX2 K).coeff f,
        psMul_assoc' K (polyX K).coeff _ (inv1SubX2 K),
        psMul_assoc' K (oneSubX2 K).coeff f (inv1SubX2 K),
        psMul_comm K f (inv1SubX2 K), ← psMul_assoc' K (oneSubX2 K).coeff (inv1SubX2 K) f,
        oneSubX2_mul_inv K, psOne_mul K f] at h2
      have hz0 : psMul K (psZero K) (inv1SubX2 K) = psZero K := ring_zero_mul (psGRing K).toCommRingObj (inv1SubX2 K)
      rw [hz0] at h2
      exact h2
    funext n
    have h3 := congrFun h1 (n + 1)
    rw [psMul_X K f (n + 1)] at h3
    exact h3
  have hker_θ : ∀ f : (psGRing K).carrier, f 0 = K.zero ↔ ∃ g, f = psMul K tPoly.coeff g := by
    intro f
    constructor
    · intro hf0
      let sh : Nat → K.carrier := fun n => f (n + 1)
      refine ⟨psMul K (inv1SubX2 K) sh, ?_⟩
      change f = psMul K (psMul K (polyX K).coeff (oneSubX2 K).coeff) (psMul K (inv1SubX2 K) sh)
      rw [psMul_assoc' K (polyX K).coeff (oneSubX2 K).coeff,
        ← psMul_assoc' K (oneSubX2 K).coeff (inv1SubX2 K) sh,
        oneSubX2_mul_inv K, psOne_mul K sh]
      funext n
      rw [psMul_X K sh n]
      cases n with
      | zero => exact hf0
      | succ m => rfl
    · rintro ⟨g, rfl⟩
      change rSum K.toCommRingObj (fun i => K.mul (tPoly.coeff i) (g (0 - i))) 1 = K.zero
      have ht0 : tPoly.coeff 0 = K.zero := psMul_X K (oneSubX2 K).coeff 0
      change K.add K.zero (K.mul (tPoly.coeff 0) (g 0)) = K.zero
      rw [ht0, K.zero_add, ring_zero_mul K.toCommRingObj]
  let chi_z2 : Bool → Poly K := fun g => match g with | false => (polyGRing K).one | true => (polyGRing K).neg (polyGRing K).one
  have hact_t : ∀ g : Bool, (polyGRing K).act g tPoly = (polyGRing K).mul (chi_z2 g) tPoly := by
    intro g
    cases g
    · exact ((polyGRing K).one_mul tPoly).symm
    · rw [ring_neg_mul (polyGRing K).toCommRingObj, (polyGRing K).one_mul]
      apply poly_ext; funext n
      change (if n % 2 = 0 then tPoly.coeff n else K.neg (tPoly.coeff n)) = K.neg (tPoly.coeff n)
      by_cases hn : n % 2 = 0
      · simp only [hn, ite_true]
        have htn : tPoly.coeff n = K.zero := by
          change psMul K (polyX K).coeff (oneSubX2 K).coeff n = K.zero
          rw [psMul_X K (oneSubX2 K).coeff n]
          cases n with
          | zero => rfl
          | succ m =>
            dsimp only
            rw [oneSubX2_coeff K m]
            cases m with
            | zero => omega
            | succ m' =>
              cases m' with
              | zero => rfl
              | succ m'' =>
                cases m'' with
                | zero => omega
                | succ _ => rfl
        rw [htn, ring_neg_zero K.toCommRingObj]
      · simp only [hn, ite_false]
  let P : FontainePeriodPair z2Group := {
    B_dR := psGRing K
    B_cris := polyGRing K
    C := trivKGRing K
    C_domain := fun a b hab => by
      by_cases ha : a = K.zero
      · exact Or.inl ha
      · refine Or.inr ?_
        have h1 : K.mul (K.inv a) (K.mul a b) = K.mul (K.inv a) K.zero := congrArg (K.mul (K.inv a)) hab
        rw [← K.mul_assoc (K.inv a) a b, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul,
          ring_mul_zero K.toCommRingObj] at h1
        exact h1
    ι := { toFun := fun p => p.coeff, map_one := rfl, map_add := fun _ _ => rfl,
           map_mul := fun _ _ => rfl, map_act := fun _ _ => rfl }
    ι_inj := fun _ _ h => poly_ext h
    θ := { toFun := fun f => f 0
           map_one := rfl
           map_add := fun _ _ => rfl
           map_mul := fun a b => by
             change K.add K.zero (K.mul (a 0) (b 0)) = K.mul (a 0) (b 0)
             rw [K.zero_add]
           map_act := fun g f => by cases g <;> rfl }
    θ_surj_cris := fun c => ⟨polyC K c, rfl⟩
    t := tPoly
    t_nzd_dR := ht_nzd_dR
    ker_θ := hker_θ
    chi := chi_z2
    chi_one := rfl
    chi_mul := fun g h => by
      cases g <;> cases h
      · exact ((polyGRing K).one_mul _).symm
      · exact ((polyGRing K).one_mul _).symm
      · exact (ring_mul_one (polyGRing K).toCommRingObj _).symm
      · change (polyGRing K).one = (polyGRing K).mul ((polyGRing K).neg (polyGRing K).one) ((polyGRing K).neg (polyGRing K).one)
        rw [ring_neg_mul (polyGRing K).toCommRingObj, ring_mul_neg (polyGRing K).toCommRingObj,
          ring_neg_neg (polyGRing K).toCommRingObj, (polyGRing K).one_mul]
    chi_inv := fun g h => by
      cases g <;> cases h
      · rfl
      · rfl
      · exact (polyGRing K).act_one_elem true
      · rw [gRing_act_neg (polyGRing K) true, (polyGRing K).act_one_elem true]
    act_t := hact_t
  }
  have hξ_fil : filMem P 1 (polyX K) := by
    have h0 : (polyX K).coeff 0 = K.zero := rfl
    rcases (hker_θ (polyX K).coeff).mp h0 with ⟨g, hg⟩
    exact ⟨g, by change (polyX K).coeff = psMul K (psMul K (psOne K) tPoly.coeff) g; rw [psOne_mul]; exact hg⟩
  have ht_nzd_cris : ∀ x : Poly K, (polyGRing K).mul tPoly x = (polyGRing K).zero → x = (polyGRing K).zero :=
    fun x hx => poly_ext (ht_nzd_dR x.coeff (congrArg Poly.coeff hx))
  have hC_eval : ∀ (x a : K.carrier), polyEval K (polyC K x) a = x := fun x a => by
    rw [polyEval_eq_at K (polyC K x) a 1 (fun i hi => by cases i with | zero => omega | succ _ => rfl)]
    change K.add K.zero (K.mul x K.one) = x
    rw [K.zero_add, ring_mul_one K.toCommRingObj]
  have hX_eval : ∀ a : K.carrier, polyEval K (polyX K) a = a := fun a => by
    rw [polyEval_eq_at K (polyX K) a 2 (fun i hi => by cases i with | zero => omega | succ i => cases i with | zero => omega | succ _ => rfl)]
    change K.add (K.add K.zero (K.mul K.zero K.one)) (K.mul K.one (K.mul K.one a)) = a
    rw [ring_zero_mul K.toCommRingObj, K.zero_add, K.zero_add, K.one_mul, K.one_mul]
  have hneg_eval : ∀ (p : Poly K) (a : K.carrier), polyEval K ((polyGRing K).neg p) a = K.neg (polyEval K p a) :=
    fun p a => ringHom_map_neg (A := (polyGRing K).toCommRingObj) (B := K.toCommRingObj)
      { toFun := fun f => polyEval K f a, map_one := hC_eval K.one a,
        map_add := fun f g => polyEval_add K f g a, map_mul := fun f g => polyEval_mul K f g a } p
  have ht_eval0 : polyEval K tPoly K.zero = K.zero := by
    rw [polyEval_mul, hX_eval, ring_zero_mul K.toCommRingObj]
  have ht_eval1 : polyEval K tPoly K.one = K.zero := by
    rw [polyEval_mul, hX_eval, K.one_mul]
    change polyEval K ((polyGRing K).add (polyGRing K).one ((polyGRing K).neg ((polyGRing K).mul (polyX K) (polyX K)))) K.one = K.zero
    rw [polyEval_add, hneg_eval, polyEval_mul, hX_eval, K.one_mul]
    have h1 : polyEval K (polyGRing K).one K.one = K.one := hC_eval K.one K.one
    rw [h1, ring_add_right_neg K.toCommRingObj]
  have ht_evalm1 : polyEval K tPoly (K.neg K.one) = K.zero := by
    rw [polyEval_mul, hX_eval]
    change K.mul (K.neg K.one) (polyEval K ((polyGRing K).add (polyGRing K).one
      ((polyGRing K).neg ((polyGRing K).mul (polyX K) (polyX K)))) (K.neg K.one)) = K.zero
    rw [polyEval_add, hneg_eval, polyEval_mul, hX_eval, ring_neg_mul K.toCommRingObj,
      ring_mul_neg K.toCommRingObj, ring_neg_neg K.toCommRingObj, K.one_mul]
    have h1 : polyEval K (polyGRing K).one (K.neg K.one) = K.one := hC_eval K.one (K.neg K.one)
    rw [h1, ring_mul_one K.toCommRingObj, ring_add_right_neg K.toCommRingObj, ring_neg_zero K.toCommRingObj]
  have hnot_div_t : ∀ m : Nat, ¬ principalPowMem P.B_cris P.t (m + 1)
      (P.B_cris.mul (ringPow P.B_cris.toCommRingObj P.t m) (polyX K)) := by
    intro m ⟨q, hq⟩
    have h1 : polyX K = (polyGRing K).mul tPoly q :=
      pow_cancel (polyGRing K).toCommRingObj tPoly ht_nzd_cris m (hq.trans ((polyGRing K).mul_assoc _ _ _))
    have h2 := congrArg (fun f => polyEval K f K.one) h1
    rw [hX_eval, polyEval_mul, ht_eval1, ring_zero_mul K.toCommRingObj] at h2
    exact K.zero_ne_one h2.symm
  -- Characterize divisibility by tPoly = xi * (1 - xi^2) via vanishing at 0, 1, -1
  have hdiv_tPoly : ∀ q : Poly K,
      polyEval K q K.zero = K.zero → polyEval K q K.one = K.zero → polyEval K q (K.neg K.one) = K.zero →
      ∃ r : Poly K, q = (polyGRing K).mul tPoly r := by
    intro q h0 h1 hm1
    rcases poly_div_linear K q K.zero h0 with ⟨q1, hq1⟩
    have hX0 : (polyGRing K).add (polyX K) ((polyGRing K).neg (polyC K K.zero)) = polyX K := by
      have hz : polyC K K.zero = (polyGRing K).zero := poly_ext (funext fun n => by cases n <;> rfl)
      rw [hz, ring_neg_zero (polyGRing K).toCommRingObj, ring_add_zero (polyGRing K).toCommRingObj]
    rw [hX0] at hq1
    have hq1_1 : polyEval K q1 K.one = K.zero := by
      rw [hq1, polyEval_mul, hX_eval, K.one_mul] at h1; exact h1
    rcases poly_div_linear K q1 K.one hq1_1 with ⟨q2, hq2⟩
    have hq2_m1 : polyEval K q2 (K.neg K.one) = K.zero := by
      rw [hq1, hq2, polyEval_mul, polyEval_mul, hX_eval, polyEval_add, hneg_eval, hX_eval, hC_eval] at hm1
      have hne1 : K.neg K.one ≠ K.zero := fun h => K.zero_ne_one (by
        have := congrArg K.neg h; rw [ring_neg_neg K.toCommRingObj, ring_neg_zero K.toCommRingObj] at this; exact this.symm)
      have hne2 : K.add (K.neg K.one) (K.neg K.one) ≠ K.zero := fun h => K.two_ne_zero (by
        have := congrArg K.neg h; rw [ring_neg_add K.toCommRingObj, ring_neg_neg K.toCommRingObj, ring_neg_zero K.toCommRingObj] at this; exact this)
      rcases P.C_domain _ _ hm1 with hbad | hrest
      · exact False.elim (hne1 hbad)
      · rcases P.C_domain _ _ hrest with hbad2 | hok
        · exact False.elim (hne2 hbad2)
        · exact hok
    rcases poly_div_linear K q2 (K.neg K.one) hq2_m1 with ⟨q3, hq3⟩
    refine ⟨(polyGRing K).neg q3, ?_⟩
    rw [hq1, hq2, hq3]
    have hfac : (polyGRing K).mul ((polyGRing K).add (polyX K) ((polyGRing K).neg (polyC K K.one)))
        ((polyGRing K).add (polyX K) ((polyGRing K).neg (polyC K (K.neg K.one)))) =
        (polyGRing K).neg (oneSubX2 K) := by
      have hC1 : polyC K K.one = (polyGRing K).one := poly_ext (funext fun n => by cases n <;> rfl)
      have hCm1 : polyC K (K.neg K.one) = (polyGRing K).neg (polyGRing K).one :=
        poly_ext (funext fun n => by cases n with | zero => rfl | succ _ => exact (ring_neg_zero K.toCommRingObj).symm)
      rw [hC1, hCm1, ring_neg_neg (polyGRing K).toCommRingObj]
      change (polyGRing K).mul ((polyGRing K).add (polyX K) ((polyGRing K).neg (polyGRing K).one))
        ((polyGRing K).add (polyX K) (polyGRing K).one) =
        (polyGRing K).neg ((polyGRing K).add (polyGRing K).one ((polyGRing K).neg ((polyGRing K).mul (polyX K) (polyX K))))
      rw [ring_right_distrib (polyGRing K).toCommRingObj, (polyGRing K).left_distrib,
        (polyGRing K).left_distrib, ring_mul_one (polyGRing K).toCommRingObj,
        ring_neg_mul (polyGRing K).toCommRingObj, (polyGRing K).one_mul,
        ring_mul_one (polyGRing K).toCommRingObj,
        (polyGRing K).add_assoc, ← (polyGRing K).add_assoc (polyX K) ((polyGRing K).neg (polyX K)),
        ring_add_right_neg (polyGRing K).toCommRingObj, (polyGRing K).zero_add,
        ring_neg_add (polyGRing K).toCommRingObj, ring_neg_neg (polyGRing K).toCommRingObj,
        (polyGRing K).add_comm]
    rw [← (polyGRing K).mul_assoc ((polyGRing K).add (polyX K) _), hfac,
      ring_neg_mul (polyGRing K).toCommRingObj, ring_mul_neg (polyGRing K).toCommRingObj,
      ring_mul_neg (polyGRing K).toCommRingObj]
    exact congrArg (polyGRing K).neg ((polyGRing K).mul_assoc (polyX K) (oneSubX2 K) q3).symm
  refine ⟨P, polyX K, rfl, hξ_fil, hnot_div_t, ?_⟩
  intro m
  rcases part1_general z2Group P m with
    ⟨_, _, I_m, I_m1, _, _, F_m, F_m1, _, _, _, _, _, G_cris, _, _, Gr_fil,
     _, _, _, _, _, _, _, _, fil_iso, _,
     _, _, hIm, hIm1, _, _, hFm, hFm1, _, _, _, _, _, hGcris_car, _, _, hGrfil_car,
     _, _, _, _, _, _, _, hfil_iso⟩
  -- Build e_cris : G_cris -> z2Ext3 K m directly on the canonical quotient
  let I_m' := principalPowIdeal P.B_cris P.t P.chi P.act_t m
  let I_m1' := principalPowIdeal P.B_cris P.t P.chi P.act_t (m + 1)
  let F_m' := filIdeal P m
  let F_m1' := filIdeal P (m + 1)
  let G_cris' := subQuotGMod P.B_cris I_m' I_m1' (fun _ => P.B_cris.one) rfl
    (fun _ _ => (P.B_cris.one_mul P.B_cris.one).symm) (fun g _ => P.B_cris.act_one_elem g) 0
  let Gr_fil' := subQuotGMod P.B_cris F_m' F_m1' (fun _ => P.B_cris.one) rfl
    (fun _ _ => (P.B_cris.one_mul P.B_cris.one).symm) (fun g _ => P.B_cris.act_one_elem g) 0
  let divTm (x : Poly K) (hx : principalPowMem P.B_cris P.t m x) : Poly K := Classical.choose hx
  have hdivTm : ∀ (x : Poly K) (hx : principalPowMem P.B_cris P.t m x),
      x = (polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m) (divTm x hx) :=
    fun x hx => Classical.choose_spec hx
  have hdivTm_eq : ∀ (x : Poly K) (hx : principalPowMem P.B_cris P.t m x) (y : Poly K),
      x = (polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m) y → divTm x hx = y :=
    fun x hx y hy => pow_cancel (polyGRing K).toCommRingObj tPoly ht_nzd_cris m ((hdivTm x hx).symm.trans hy)
  have hchi_pow : ∀ k : Nat, ringPow (polyGRing K).toCommRingObj (chi_z2 true) k =
      if k % 2 = 0 then (polyGRing K).one else (polyGRing K).neg (polyGRing K).one := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (polyGRing K).mul (ringPow (polyGRing K).toCommRingObj (chi_z2 true) k) ((polyGRing K).neg (polyGRing K).one) = _
      rw [ih]
      by_cases hk : k % 2 = 0
      · have hs : ¬ ((k + 1) % 2 = 0) := by omega
        rw [if_pos hk, if_neg hs, (polyGRing K).one_mul]
      · have hs : (k + 1) % 2 = 0 := by omega
        rw [if_neg hk, if_pos hs, ring_neg_mul (polyGRing K).toCommRingObj,
          ring_mul_neg (polyGRing K).toCommRingObj, ring_neg_neg (polyGRing K).toCommRingObj,
          (polyGRing K).one_mul]
  let e_cris : GModHom G_cris' (z2Ext3 K m) := {
    toFun := Quot.lift (fun x =>
      let q := divTm x.val x.property
      (polyEval K q K.zero, polyEval K q K.one, polyEval K q (K.neg K.one)))
      (fun a b hab => by
        rcases hab with ⟨r, hr⟩
        have hdiff : (polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m)
            ((polyGRing K).add (divTm a.val a.property) ((polyGRing K).neg (divTm b.val b.property))) =
            (polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m) ((polyGRing K).mul tPoly r) := by
          rw [(polyGRing K).left_distrib, ring_mul_neg (polyGRing K).toCommRingObj,
            ← hdivTm a.val a.property, ← hdivTm b.val b.property, ← (polyGRing K).mul_assoc]
          exact hr
        have hcancel := pow_cancel (polyGRing K).toCommRingObj tPoly ht_nzd_cris m hdiff
        have hev : ∀ pt : K.carrier, polyEval K tPoly pt = K.zero →
            polyEval K (divTm a.val a.property) pt = polyEval K (divTm b.val b.property) pt := by
          intro pt hpt
          have h := congrArg (fun f => polyEval K f pt) hcancel
          rw [polyEval_add, hneg_eval, polyEval_mul, hpt, ring_zero_mul K.toCommRingObj] at h
          have h1 := congrArg (fun z => K.add z (polyEval K (divTm b.val b.property) pt)) h
          rw [K.add_assoc, K.add_left_neg, ring_add_zero K.toCommRingObj, K.zero_add] at h1
          exact h1
        exact Prod.ext (hev K.zero ht_eval0) (Prod.ext (hev K.one ht_eval1) (hev (K.neg K.one) ht_evalm1)))
    map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => by
      have hdiv : divTm ((polyGRing K).add a.val b.val) (I_m'.add_mem a.property b.property) =
          (polyGRing K).add (divTm a.val a.property) (divTm b.val b.property) :=
        hdivTm_eq _ _ _ (by rw [(polyGRing K).left_distrib, ← hdivTm, ← hdivTm])
      exact Prod.ext (by change polyEval K (divTm _ _) K.zero = _; rw [hdiv, polyEval_add]; rfl)
        (Prod.ext (by change polyEval K (divTm _ _) K.one = _; rw [hdiv, polyEval_add]; rfl)
          (by change polyEval K (divTm _ _) (K.neg K.one) = _; rw [hdiv, polyEval_add]; rfl))))
    map_act := fun g x => Quot.inductionOn x (fun a => by
      cases g
      · have hdiv : divTm ((polyGRing K).mul (polyGRing K).one a.val) (I_m'.mul_mem _ (I_m'.act_mem false a.property)) =
            divTm a.val a.property :=
          hdivTm_eq _ _ _ (by rw [(polyGRing K).one_mul, ← hdivTm])
        exact Prod.ext (by change polyEval K (divTm ((polyGRing K).mul (polyGRing K).one a.val) _) K.zero = _; rw [hdiv]; rfl)
          (Prod.ext (by change polyEval K (divTm ((polyGRing K).mul (polyGRing K).one a.val) _) K.one = _; rw [hdiv]; rfl)
            (by change polyEval K (divTm ((polyGRing K).mul (polyGRing K).one a.val) _) (K.neg K.one) = _; rw [hdiv]; rfl))
      · have hdiv : divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val))
              (I_m'.mul_mem _ (I_m'.act_mem true a.property)) =
            (polyGRing K).mul (ringPow (polyGRing K).toCommRingObj (chi_z2 true) m)
              ((polyGRing K).act true (divTm a.val a.property)) :=
          hdivTm_eq _ _ _ (by
            rw [(polyGRing K).one_mul, ← (polyGRing K).mul_assoc,
              (polyGRing K).mul_comm (ringPow (polyGRing K).toCommRingObj tPoly m),
              ← ringPow_mul (polyGRing K).toCommRingObj, ← hact_t true,
              ← gRing_act_pow (polyGRing K) true tPoly m,
              ← (polyGRing K).act_mul_elem (g := (true : z2Group.carrier)) (ringPow (polyGRing K).toCommRingObj tPoly m) (divTm a.val a.property),
              ← hdivTm])
        have h0 : polyEval K ((polyGRing K).act true (divTm a.val a.property)) K.zero =
            polyEval K (divTm a.val a.property) K.zero := by
          rw [polyEval_act_true, ring_neg_zero K.toCommRingObj]
        have h1 : polyEval K ((polyGRing K).act true (divTm a.val a.property)) K.one =
            polyEval K (divTm a.val a.property) (K.neg K.one) := polyEval_act_true K _ K.one
        have hm1 : polyEval K ((polyGRing K).act true (divTm a.val a.property)) (K.neg K.one) =
            polyEval K (divTm a.val a.property) K.one := by
          rw [polyEval_act_true, ring_neg_neg K.toCommRingObj]
        by_cases hm : m % 2 = 0
        · have hdiv' : divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val))
                (I_m'.mul_mem _ (I_m'.act_mem true a.property)) =
              (polyGRing K).act true (divTm a.val a.property) :=
            hdiv.trans (by rw [hchi_pow m, if_pos hm, (polyGRing K).one_mul])
          change (polyEval K (divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val)) _) K.zero,
            polyEval K (divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val)) _) K.one,
            polyEval K (divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val)) _) (K.neg K.one)) =
            if m % 2 = 0 then _ else _
          rw [if_pos hm, hdiv', h0, h1, hm1]
        · have hdiv' : divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val))
                (I_m'.mul_mem _ (I_m'.act_mem true a.property)) =
              (polyGRing K).neg ((polyGRing K).act true (divTm a.val a.property)) :=
            hdiv.trans (by rw [hchi_pow m, if_neg hm, ring_neg_mul (polyGRing K).toCommRingObj, (polyGRing K).one_mul])
          change (polyEval K (divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val)) _) K.zero,
            polyEval K (divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val)) _) K.one,
            polyEval K (divTm ((polyGRing K).mul (polyGRing K).one ((polyGRing K).act true a.val)) _) (K.neg K.one)) =
            if m % 2 = 0 then _ else _
          rw [if_neg hm, hdiv', hneg_eval, hneg_eval, hneg_eval, h0, h1, hm1])
  }
  have he_cris_iso : IsGModIso e_cris := by
    constructor
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) hxy
      have h0' : polyEval K (divTm a.val a.property) K.zero = polyEval K (divTm b.val b.property) K.zero := congrArg Prod.fst h
      have h1' : polyEval K (divTm a.val a.property) K.one = polyEval K (divTm b.val b.property) K.one := congrArg (fun z => z.2.1) h
      have hm1' : polyEval K (divTm a.val a.property) (K.neg K.one) = polyEval K (divTm b.val b.property) (K.neg K.one) := congrArg (fun z => z.2.2) h
      have h0 : polyEval K ((polyGRing K).add (divTm a.val a.property) ((polyGRing K).neg (divTm b.val b.property))) K.zero = K.zero := by
        rw [polyEval_add, hneg_eval, h0', ring_add_right_neg K.toCommRingObj]
      have h1 : polyEval K ((polyGRing K).add (divTm a.val a.property) ((polyGRing K).neg (divTm b.val b.property))) K.one = K.zero := by
        rw [polyEval_add, hneg_eval, h1', ring_add_right_neg K.toCommRingObj]
      have hm1 : polyEval K ((polyGRing K).add (divTm a.val a.property) ((polyGRing K).neg (divTm b.val b.property))) (K.neg K.one) = K.zero := by
        rw [polyEval_add, hneg_eval, hm1', ring_add_right_neg K.toCommRingObj]
      rcases hdiv_tPoly _ h0 h1 hm1 with ⟨r, hr⟩
      apply Quot.sound
      refine ⟨r, ?_⟩
      change (polyGRing K).add a.val ((polyGRing K).neg b.val) =
        (polyGRing K).mul ((polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m) tPoly) r
      rw [(polyGRing K).mul_assoc, ← hr, (polyGRing K).left_distrib,
        ring_mul_neg (polyGRing K).toCommRingObj, ← hdivTm, ← hdivTm]
    · intro ⟨u, v, w⟩
      -- Explicit Lagrange interpolation: q(xi) = u*(1 - xi^2) + (v/2)*xi*(1 + xi) - (w/2)*xi*(1 - xi)
      let two := K.add K.one K.one
      let half := K.inv two
      have h2h : K.mul two half = K.one := K.mul_inv two K.two_ne_zero
      let q : Poly K := (polyGRing K).add
        ((polyGRing K).add
          ((polyGRing K).mul (polyC K u) (oneSubX2 K))
          ((polyGRing K).mul (polyC K (K.mul v half))
            ((polyGRing K).mul (polyX K) ((polyGRing K).add (polyGRing K).one (polyX K)))))
        ((polyGRing K).neg
          ((polyGRing K).mul (polyC K (K.mul w half))
            ((polyGRing K).mul (polyX K) ((polyGRing K).add (polyGRing K).one ((polyGRing K).neg (polyX K))))))
      refine ⟨Quot.mk _ ⟨(polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m) q, ⟨q, rfl⟩⟩, ?_⟩
      have hdivq : divTm ((polyGRing K).mul (ringPow (polyGRing K).toCommRingObj tPoly m) q) ⟨q, rfl⟩ = q :=
        hdivTm_eq _ _ q rfl
      have h1ev : ∀ a : K.carrier, polyEval K (polyGRing K).one a = K.one := fun a => hC_eval K.one a
      have h1sub : ∀ pt : K.carrier, polyEval K (oneSubX2 K) pt = K.add K.one (K.neg (K.mul pt pt)) := fun pt => by
        change polyEval K ((polyGRing K).add (polyGRing K).one ((polyGRing K).neg ((polyGRing K).mul (polyX K) (polyX K)))) pt = _
        rw [polyEval_add, h1ev, hneg_eval, polyEval_mul, hX_eval]
      have hq_eval : ∀ pt : K.carrier, polyEval K q pt =
          K.add (K.add (K.mul u (K.add K.one (K.neg (K.mul pt pt))))
            (K.mul (K.mul v half) (K.mul pt (K.add K.one pt))))
            (K.neg (K.mul (K.mul w half) (K.mul pt (K.add K.one (K.neg pt))))) := fun pt => by
        change polyEval K ((polyGRing K).add
          ((polyGRing K).add ((polyGRing K).mul (polyC K u) (oneSubX2 K))
            ((polyGRing K).mul (polyC K (K.mul v half))
              ((polyGRing K).mul (polyX K) ((polyGRing K).add (polyGRing K).one (polyX K)))))
          ((polyGRing K).neg
            ((polyGRing K).mul (polyC K (K.mul w half))
              ((polyGRing K).mul (polyX K) ((polyGRing K).add (polyGRing K).one ((polyGRing K).neg (polyX K))))))) pt = _
        rw [polyEval_add, polyEval_add, hneg_eval, polyEval_mul, polyEval_mul, polyEval_mul,
          polyEval_mul, polyEval_mul, polyEval_add, polyEval_add, hneg_eval,
          hC_eval, hC_eval, hC_eval, h1sub, h1ev, hX_eval]
      have hq0 : polyEval K q K.zero = u := by
        rw [hq_eval, ring_mul_zero K.toCommRingObj, ring_neg_zero K.toCommRingObj,
          ring_add_zero K.toCommRingObj, ring_mul_one K.toCommRingObj,
          ring_zero_mul K.toCommRingObj, ring_mul_zero K.toCommRingObj,
          ring_add_zero K.toCommRingObj, ring_mul_zero K.toCommRingObj,
          ring_neg_zero K.toCommRingObj, ring_add_zero K.toCommRingObj]
      have hq1 : polyEval K q K.one = v := by
        rw [hq_eval, K.one_mul, ring_add_right_neg K.toCommRingObj, ring_mul_zero K.toCommRingObj,
          K.zero_add, K.one_mul, K.mul_assoc v half two, K.mul_comm half two, h2h,
          ring_mul_one K.toCommRingObj, ring_mul_zero K.toCommRingObj,
          ring_mul_zero K.toCommRingObj, ring_neg_zero K.toCommRingObj, ring_add_zero K.toCommRingObj]
      have hqm1 : polyEval K q (K.neg K.one) = w := by
        rw [hq_eval, ring_neg_mul K.toCommRingObj, ring_mul_neg K.toCommRingObj, ring_neg_neg K.toCommRingObj,
          K.one_mul, ring_add_right_neg K.toCommRingObj, ring_mul_zero K.toCommRingObj,
          K.zero_add, ring_mul_zero K.toCommRingObj, ring_mul_zero K.toCommRingObj, K.zero_add,
          ring_neg_mul K.toCommRingObj, K.one_mul, ring_mul_neg K.toCommRingObj,
          ring_neg_neg K.toCommRingObj, ring_neg_neg K.toCommRingObj,
          K.mul_assoc w half two, K.mul_comm half two, h2h,
          ring_mul_one K.toCommRingObj]
      exact Prod.ext (by change polyEval K (divTm _ _) K.zero = u; rw [hdivq, hq0])
        (Prod.ext (by change polyEval K (divTm _ _) K.one = v; rw [hdivq, hq1])
          (by change polyEval K (divTm _ _) (K.neg K.one) = w; rw [hdivq, hqm1]))
  -- Build e_fil : Gr_fil' -> z2Twist1 K m via twistCMod P m -> z2Twist1 K m
  have htwist_eq : ∀ (g : Bool) (c : K.carrier),
      (twistCMod P m).act g c = (z2Twist1 K m).act g c := by
    intro g c
    cases g
    · exact (twistCMod P m).act_one c
    · change K.mul (ringPow K.toCommRingObj (K.neg K.one) m) c = if m % 2 = 0 then c else K.neg c
      have hpowm : ringPow K.toCommRingObj (K.neg K.one) m =
          if m % 2 = 0 then K.one else K.neg K.one := by
        have h := congrArg (fun f : Poly K => f.coeff 0) (hchi_pow m)
        have hL : (ringPow (polyGRing K).toCommRingObj (chi_z2 true) m).coeff 0 =
            ringPow K.toCommRingObj (K.neg K.one) m :=
          ringHom_map_pow (A := (polyGRing K).toCommRingObj) (B := K.toCommRingObj)
            { toFun := fun f : Poly K => f.coeff 0, map_one := rfl,
              map_add := fun _ _ => rfl,
              map_mul := fun a b => by change K.add K.zero (K.mul (a.coeff 0) (b.coeff 0)) = _; rw [K.zero_add] }
            (chi_z2 true) m
        rw [hL] at h
        by_cases hm : m % 2 = 0
        · simp only [hm, ite_true] at h ⊢; exact h
        · simp only [hm, ite_false] at h ⊢; exact h
      rw [hpowm]
      by_cases hm : m % 2 = 0
      · simp only [hm, ite_true, K.one_mul]
      · simp only [hm, ite_false, ring_neg_mul K.toCommRingObj, K.one_mul]
  let id_twist : GModHom (twistCMod P m) (z2Twist1 K m) := {
    toFun := fun c => c
    map_add := fun _ _ => rfl
    map_act := htwist_eq
  }
  let e_fil : GModHom Gr_fil (z2Twist1 K m) := {
    toFun := fun x => id_twist.toFun (fil_iso.toFun x)
    map_add := fun x y => by rw [fil_iso.map_add]; rfl
    map_act := fun g x => Eq.trans (congrArg id_twist.toFun (fil_iso.map_act g x)) (id_twist.map_act g (fil_iso.toFun x))
  }
  have he_fil_iso : IsGModIso e_fil := hfil_iso
  exact ⟨I_m', I_m1', F_m, F_m1, G_cris', Gr_fil, e_cris, e_fil,
    (fun _ => Iff.rfl), (fun _ => Iff.rfl), hFm, hFm1, rfl, hGrfil_car, he_cris_iso, he_fil_iso⟩

end ConcreteRealization

end OMA.P_mo_463218

theorem OMA.solution : type_of% @OMA.S_mo_463218.main :=
  ⟨OMA.P_mo_463218.part1_general, OMA.P_mo_463218.part2_concrete⟩
