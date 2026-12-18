import OMAStatements.S_mo_495667

/-!
# Proof of MathOverflow 495667: Closed immersion of regular schemes are colimits of closed immersions of smooth schemes

First-principles, zero-`Classical.choice` proof (`[propext, Quot.sound]`) of all four parts of
`OMA.S_mo_495667.main`.
-/

namespace OMA.P_mo_495667

open OMA.S_mo_495667

/-! ## Section 1: Commutative Ring & Homomorphism Helpers -/

private theorem ring_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_neg (R : CRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add]

private theorem ring_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a (R.add R.zero R.zero) = R.add (R.mul a R.zero) (R.mul a R.zero) :=
    R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (fun t => R.add (R.neg (R.mul a R.zero)) t) h
  rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
  exact h2.symm

private theorem ring_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_neg_eq (R : CRing) (a b : R.Carrier) (h : R.add a b = R.zero) :
    a = R.neg b := by
  have h2 := congrArg (fun t => R.add t (R.neg b)) h
  rw [R.zero_add, R.add_assoc, ring_add_neg, ring_add_zero] at h2
  exact h2

private theorem ring_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  (ring_neg_eq R R.zero R.zero (R.zero_add R.zero)).symm

private theorem ring_neg_add_rev (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply ring_neg_eq
  rw [R.add_assoc, ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
      R.add_assoc a (R.neg b) b, R.neg_add, ring_add_zero, R.neg_add]

private theorem ring_neg_mul (R : CRing) (a b : R.Carrier) :
    R.neg (R.mul a b) = R.mul (R.neg a) b := by
  symm
  apply ring_neg_eq
  rw [← ring_right_distrib, R.neg_add, ring_zero_mul]

private theorem ring_mul_neg (R : CRing) (a b : R.Carrier) :
    R.neg (R.mul a b) = R.mul a (R.neg b) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

private theorem ring_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a := by
  symm
  apply ring_neg_eq
  exact ring_add_neg R a

private theorem ring_eq_of_sub_zero (R : CRing) (a b : R.Carrier)
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h2 := congrArg (fun t => R.add t b) h
  rw [R.zero_add, R.add_assoc, R.neg_add, ring_add_zero] at h2
  exact h2

private theorem hom_map_neg {R S : CRing} (f : CRingHom R S) (a : R.Carrier) :
    f.toFun (R.neg a) = S.neg (f.toFun a) := by
  apply ring_neg_eq
  rw [← f.map_add, R.neg_add, f.map_zero]

private theorem hom_map_ringSum {R S : CRing} (f : CRingHom R S) :
    ∀ (n : Nat) (g : Fin n → R.Carrier),
      f.toFun (ringSum R n g) = ringSum S n (fun k => f.toFun (g k))
  | 0, _ => f.map_zero
  | n + 1, g => by
      dsimp only [ringSum]
      rw [f.map_add, hom_map_ringSum f n]

private theorem hom_map_ringPow {R S : CRing} (f : CRingHom R S) (x : R.Carrier) :
    ∀ n : Nat, f.toFun (ringPow R x n) = ringPow S (f.toFun x) n
  | 0 => f.map_one
  | n + 1 => by
      dsimp only [ringPow]
      rw [f.map_mul, hom_map_ringPow f x n]

/-! ## Section 2: Finitely Generated Ideals & Quotient Rings -/

private theorem inFGIdeal_add {R : CRing} {gens : List R.Carrier} {a b : R.Carrier}
    (ha : InFGIdeal R gens a) (hb : InFGIdeal R gens b) :
    InFGIdeal R gens (R.add a b) := by
  induction ha with
  | zero =>
      rw [R.zero_add]
      exact hb
  | add_mul c g x hg _ ih =>
      rw [R.add_assoc]
      exact InFGIdeal.add_mul c g (R.add x b) hg ih

private theorem inFGIdeal_mul_left {R : CRing} {gens : List R.Carrier}
    (c : R.Carrier) {a : R.Carrier} (ha : InFGIdeal R gens a) :
    InFGIdeal R gens (R.mul c a) := by
  induction ha with
  | zero =>
      rw [ring_mul_zero]
      exact InFGIdeal.zero
  | add_mul d g x hg _ ih =>
      rw [R.left_distrib, ← R.mul_assoc]
      exact InFGIdeal.add_mul (R.mul c d) g (R.mul c x) hg ih

private def fgIdeal (R : CRing) (gens : List R.Carrier) : Ideal R where
  mem := InFGIdeal R gens
  zero_mem := InFGIdeal.zero
  add_mem := inFGIdeal_add
  mul_mem_left := inFGIdeal_mul_left

private theorem inFGIdeal_map {R S : CRing} (f : CRingHom R S)
    {gens : List R.Carrier} {a : R.Carrier} (ha : InFGIdeal R gens a) :
    InFGIdeal S (gens.map f.toFun) (f.toFun a) := by
  induction ha with
  | zero =>
      rw [f.map_zero]
      exact InFGIdeal.zero
  | add_mul c g x hg _ ih =>
      rw [f.map_add, f.map_mul]
      exact InFGIdeal.add_mul (f.toFun c) (f.toFun g) (f.toFun x) (List.mem_map_of_mem hg) ih

private theorem ideal_neg_mem {R : CRing} (I : Ideal R) {a : R.Carrier} (ha : I.mem a) :
    I.mem (R.neg a) := by
  have h : R.neg a = R.mul (R.neg R.one) a := by
    rw [← ring_neg_mul, R.one_mul]
  rw [h]
  exact I.mul_mem_left (R.neg R.one) ha

private def quotRel (R : CRing) (I : Ideal R) (a b : R.Carrier) : Prop :=
  I.mem (R.add a (R.neg b))

private theorem quotRel_refl (R : CRing) (I : Ideal R) (a : R.Carrier) :
    quotRel R I a a := by
  unfold quotRel
  rw [ring_add_neg]
  exact I.zero_mem

private theorem quotRel_symm {R : CRing} {I : Ideal R} {a b : R.Carrier}
    (h : quotRel R I a b) : quotRel R I b a := by
  unfold quotRel at h ⊢
  have heq : R.add b (R.neg a) = R.neg (R.add a (R.neg b)) := by
    rw [ring_neg_add_rev, ring_neg_neg, R.add_comm]
  rw [heq]
  exact ideal_neg_mem I h

private theorem quotRel_add {R : CRing} {I : Ideal R} {a1 a2 b1 b2 : R.Carrier}
    (ha : quotRel R I a1 a2) (hb : quotRel R I b1 b2) :
    quotRel R I (R.add a1 b1) (R.add a2 b2) := by
  unfold quotRel at ha hb ⊢
  have heq : R.add (R.add a1 b1) (R.neg (R.add a2 b2)) =
      R.add (R.add a1 (R.neg a2)) (R.add b1 (R.neg b2)) := by
    rw [ring_neg_add_rev, R.add_assoc a1 b1, ← R.add_assoc b1 (R.neg a2),
        R.add_comm b1 (R.neg a2), R.add_assoc (R.neg a2) b1, ← R.add_assoc a1 (R.neg a2)]
  rw [heq]
  exact I.add_mem ha hb

private theorem quotRel_neg {R : CRing} {I : Ideal R} {a b : R.Carrier}
    (h : quotRel R I a b) : quotRel R I (R.neg a) (R.neg b) := by
  unfold quotRel at h ⊢
  have heq : R.add (R.neg a) (R.neg (R.neg b)) = R.neg (R.add a (R.neg b)) := by
    rw [ring_neg_add_rev]
  rw [heq]
  exact ideal_neg_mem I h

private theorem quotRel_mul {R : CRing} {I : Ideal R} {a1 a2 b1 b2 : R.Carrier}
    (ha : quotRel R I a1 a2) (hb : quotRel R I b1 b2) :
    quotRel R I (R.mul a1 b1) (R.mul a2 b2) := by
  unfold quotRel at ha hb ⊢
  have h1 : I.mem (R.mul b1 (R.add a1 (R.neg a2))) := I.mul_mem_left b1 ha
  have h2 : I.mem (R.mul a2 (R.add b1 (R.neg b2))) := I.mul_mem_left a2 hb
  have heq : R.add (R.mul a1 b1) (R.neg (R.mul a2 b2)) =
      R.add (R.mul b1 (R.add a1 (R.neg a2))) (R.mul a2 (R.add b1 (R.neg b2))) := by
    rw [R.left_distrib, R.left_distrib, ← ring_mul_neg, ← ring_mul_neg,
        R.mul_comm b1 a1, R.mul_comm b1 a2, R.add_assoc,
        ← R.add_assoc (R.neg (R.mul a2 b1)) (R.mul a2 b1), R.neg_add, R.zero_add]
  rw [heq]
  exact I.add_mem h1 h2

private def quotRing (R : CRing) (I : Ideal R) : CRing where
  Carrier := Quot (quotRel R I)
  zero := Quot.mk _ R.zero
  one := Quot.mk _ R.one
  add := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk _ (R.add a b))
      (fun _ _ h => Quot.sound (quotRel_add (quotRel_refl R I a) h)))
    (fun a1 a2 h => funext fun q => by
      induction q using Quot.ind with
      | _ b => exact Quot.sound (quotRel_add h (quotRel_refl R I b)))
  neg := Quot.lift (fun a => Quot.mk _ (R.neg a)) (fun _ _ h => Quot.sound (quotRel_neg h))
  mul := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk _ (R.mul a b))
      (fun _ _ h => Quot.sound (quotRel_mul (quotRel_refl R I a) h)))
    (fun a1 a2 h => funext fun q => by
      induction q using Quot.ind with
      | _ b => exact Quot.sound (quotRel_mul h (quotRel_refl R I b)))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (R.add_assoc a b c)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (R.add_comm a b)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (R.zero_add a)
  neg_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (R.neg_add a)
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (R.mul_assoc a b c)
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (R.mul_comm a b)
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (R.one_mul a)
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (R.left_distrib a b c)

private def quotProj (R : CRing) (I : Ideal R) : CRingHom R (quotRing R I) where
  toFun := Quot.mk (quotRel R I)
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private theorem quotRing_isQuot (R : CRing) (I : Ideal R) :
    IsQuotRing R I (quotRing R I) (quotProj R I) where
  surj := fun q => by
    induction q using Quot.ind with | _ r =>
    exact ⟨r, rfl⟩
  ker_iff := fun r => by
    constructor
    · intro h
      have hpred : ∀ q : (quotRing R I).Carrier,
          Quot.lift (fun x => I.mem x)
            (fun a b hab => propext ⟨fun ha => by
                have hba := quotRel_symm hab
                have heq : b = R.add (R.add b (R.neg a)) a := by
                  rw [R.add_assoc, R.neg_add, ring_add_zero]
                rw [heq]; exact I.add_mem hba ha,
              fun hb => by
                have heq : a = R.add (R.add a (R.neg b)) b := by
                  rw [R.add_assoc, R.neg_add, ring_add_zero]
                rw [heq]; exact I.add_mem hab hb⟩) q →
          True := fun _ _ => trivial
      have h0 : Quot.lift (fun x => I.mem x)
          (fun a b hab => propext ⟨fun ha => by
              have hba := quotRel_symm hab
              have heq : b = R.add (R.add b (R.neg a)) a := by
                rw [R.add_assoc, R.neg_add, ring_add_zero]
              rw [heq]; exact I.add_mem hba ha,
            fun hb => by
              have heq : a = R.add (R.add a (R.neg b)) b := by
                rw [R.add_assoc, R.neg_add, ring_add_zero]
              rw [heq]; exact I.add_mem hab hb⟩) ((quotRing R I).zero) := I.zero_mem
      have _ := hpred
      rw [← h] at h0
      exact h0
    · intro hr
      apply Quot.sound
      unfold quotRel
      rw [ring_neg_zero, ring_add_zero]
      exact hr

private def quotRingLift {R T : CRing} (I : Ideal R) (f : CRingHom R T)
    (hker : ∀ r : R.Carrier, I.mem r → f.toFun r = T.zero) :
    CRingHom (quotRing R I) T where
  toFun := Quot.lift f.toFun (fun a b hab => by
    apply ring_eq_of_sub_zero
    rw [← hom_map_neg, ← f.map_add]
    exact hker _ hab)
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact f.map_add a b
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact f.map_mul a b

/-! ## Section 3: Filtered Colimit Rings -/

private def colimRel {J : DirectedPoset} (S : DirectedRingSys J)
    (p q : Sigma (fun i : J.Idx => (S.ring i).Carrier)) : Prop :=
  ∃ (k : J.Idx) (h1 : J.le p.1 k) (h2 : J.le q.1 k),
    (S.trans h1).toFun p.2 = (S.trans h2).toFun q.2

private theorem colimRel_refl {J : DirectedPoset} (S : DirectedRingSys J)
    (p : Sigma (fun i : J.Idx => (S.ring i).Carrier)) : colimRel S p p :=
  ⟨p.1, J.le_refl p.1, J.le_refl p.1, rfl⟩

private theorem colimRel_symm {J : DirectedPoset} {S : DirectedRingSys J}
    {p q : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (h : colimRel S p q) : colimRel S q p := by
  rcases h with ⟨k, h1, h2, heq⟩
  exact ⟨k, h2, h1, heq.symm⟩

private theorem colimRel_trans {J : DirectedPoset} {S : DirectedRingSys J}
    {p q r : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (h1 : colimRel S p q) (h2 : colimRel S q r) : colimRel S p r := by
  rcases h1 with ⟨k1, hp1, hq1, heq1⟩
  rcases h2 with ⟨k2, hq2, hr2, heq2⟩
  let k := J.upper k1 k2
  have hk1 : J.le k1 k := J.le_upper_left k1 k2
  have hk2 : J.le k2 k := J.le_upper_right k1 k2
  refine ⟨k, J.le_trans hp1 hk1, J.le_trans hr2 hk2, ?_⟩
  rw [← S.trans_comp hp1 hk1, heq1, S.trans_comp hq1 hk1,
      ← S.trans_comp hq2 hk2, heq2, S.trans_comp hr2 hk2]

private theorem colimRel_step {J : DirectedPoset} (S : DirectedRingSys J)
    {i j : J.Idx} (h : J.le i j) (x : (S.ring i).Carrier) :
    colimRel S ⟨j, (S.trans h).toFun x⟩ ⟨i, x⟩ :=
  ⟨j, J.le_refl j, h, S.trans_id j _⟩

private theorem colim_eq_iff {J : DirectedPoset} {S : DirectedRingSys J}
    (p q : Sigma (fun i : J.Idx => (S.ring i).Carrier)) :
    Quot.mk (colimRel S) p = Quot.mk (colimRel S) q ↔ colimRel S p q := by
  constructor
  · intro h
    have hlift : Quot.lift (fun r => colimRel S p r)
        (fun a b hab => propext ⟨fun hpa => colimRel_trans hpa hab,
          fun hpb => colimRel_trans hpb (colimRel_symm hab)⟩)
        (Quot.mk (colimRel S) p) := colimRel_refl S p
    rw [h] at hlift
    exact hlift
  · exact Quot.sound

private def colimAddRaw {J : DirectedPoset} (S : DirectedRingSys J)
    (p q : Sigma (fun i : J.Idx => (S.ring i).Carrier)) :
    Sigma (fun i : J.Idx => (S.ring i).Carrier) :=
  ⟨J.upper p.1 q.1,
    (S.ring (J.upper p.1 q.1)).add
      ((S.trans (J.le_upper_left p.1 q.1)).toFun p.2)
      ((S.trans (J.le_upper_right p.1 q.1)).toFun q.2)⟩

private def colimMulRaw {J : DirectedPoset} (S : DirectedRingSys J)
    (p q : Sigma (fun i : J.Idx => (S.ring i).Carrier)) :
    Sigma (fun i : J.Idx => (S.ring i).Carrier) :=
  ⟨J.upper p.1 q.1,
    (S.ring (J.upper p.1 q.1)).mul
      ((S.trans (J.le_upper_left p.1 q.1)).toFun p.2)
      ((S.trans (J.le_upper_right p.1 q.1)).toFun q.2)⟩

private theorem colimRel_add {J : DirectedPoset} (S : DirectedRingSys J)
    {p1 p2 q1 q2 : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (hp : colimRel S p1 p2) (hq : colimRel S q1 q2) :
    colimRel S (colimAddRaw S p1 q1) (colimAddRaw S p2 q2) := by
  rcases hp with ⟨kp, hp1, hp2, heqp⟩
  rcases hq with ⟨kq, hq1, hq2, heqq⟩
  let k1 := J.upper (J.upper p1.1 q1.1) (J.upper p2.1 q2.1)
  let k2 := J.upper kp kq
  let k := J.upper k1 k2
  have h1 : J.le (J.upper p1.1 q1.1) k :=
    J.le_trans (J.le_upper_left _ _) (J.le_upper_left k1 k2)
  have h2 : J.le (J.upper p2.1 q2.1) k :=
    J.le_trans (J.le_upper_right _ _) (J.le_upper_left k1 k2)
  have hkp : J.le kp k := J.le_trans (J.le_upper_left kp kq) (J.le_upper_right k1 k2)
  have hkq : J.le kq k := J.le_trans (J.le_upper_right kp kq) (J.le_upper_right k1 k2)
  refine ⟨k, h1, h2, ?_⟩
  dsimp only [colimAddRaw]
  rw [(S.trans h1).map_add, (S.trans h2).map_add,
      S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
  have hp' : (S.trans (J.le_trans hp1 hkp)).toFun p1.2 = (S.trans (J.le_trans hp2 hkp)).toFun p2.2 := by
    rw [← S.trans_comp hp1 hkp, heqp, S.trans_comp hp2 hkp]
  have hq' : (S.trans (J.le_trans hq1 hkq)).toFun q1.2 = (S.trans (J.le_trans hq2 hkq)).toFun q2.2 := by
    rw [← S.trans_comp hq1 hkq, heqq, S.trans_comp hq2 hkq]
  rw [hp', hq']

private theorem colimRel_mul {J : DirectedPoset} (S : DirectedRingSys J)
    {p1 p2 q1 q2 : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (hp : colimRel S p1 p2) (hq : colimRel S q1 q2) :
    colimRel S (colimMulRaw S p1 q1) (colimMulRaw S p2 q2) := by
  rcases hp with ⟨kp, hp1, hp2, heqp⟩
  rcases hq with ⟨kq, hq1, hq2, heqq⟩
  let k1 := J.upper (J.upper p1.1 q1.1) (J.upper p2.1 q2.1)
  let k2 := J.upper kp kq
  let k := J.upper k1 k2
  have h1 : J.le (J.upper p1.1 q1.1) k :=
    J.le_trans (J.le_upper_left _ _) (J.le_upper_left k1 k2)
  have h2 : J.le (J.upper p2.1 q2.1) k :=
    J.le_trans (J.le_upper_right _ _) (J.le_upper_left k1 k2)
  have hkp : J.le kp k := J.le_trans (J.le_upper_left kp kq) (J.le_upper_right k1 k2)
  have hkq : J.le kq k := J.le_trans (J.le_upper_right kp kq) (J.le_upper_right k1 k2)
  refine ⟨k, h1, h2, ?_⟩
  dsimp only [colimMulRaw]
  rw [(S.trans h1).map_mul, (S.trans h2).map_mul,
      S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
  have hp' : (S.trans (J.le_trans hp1 hkp)).toFun p1.2 = (S.trans (J.le_trans hp2 hkp)).toFun p2.2 := by
    rw [← S.trans_comp hp1 hkp, heqp, S.trans_comp hp2 hkp]
  have hq' : (S.trans (J.le_trans hq1 hkq)).toFun q1.2 = (S.trans (J.le_trans hq2 hkq)).toFun q2.2 := by
    rw [← S.trans_comp hq1 hkq, heqq, S.trans_comp hq2 hkq]
  rw [hp', hq']

private theorem colimRel_neg {J : DirectedPoset} (S : DirectedRingSys J)
    {p q : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (h : colimRel S p q) :
    colimRel S ⟨p.1, (S.ring p.1).neg p.2⟩ ⟨q.1, (S.ring q.1).neg q.2⟩ := by
  rcases h with ⟨k, h1, h2, heq⟩
  refine ⟨k, h1, h2, ?_⟩
  rw [hom_map_neg, hom_map_neg, heq]

private def colimRing {J : DirectedPoset} (S : DirectedRingSys J) : CRing where
  Carrier := Quot (colimRel S)
  zero := Quot.mk _ ⟨J.base, (S.ring J.base).zero⟩
  one := Quot.mk _ ⟨J.base, (S.ring J.base).one⟩
  add := Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (colimAddRaw S p q))
      (fun _ _ h => Quot.sound (colimRel_add S (colimRel_refl S p) h)))
    (fun p1 p2 h => funext fun y => by
      induction y using Quot.ind with
      | _ q => exact Quot.sound (colimRel_add S h (colimRel_refl S q)))
  neg := Quot.lift (fun p => Quot.mk _ ⟨p.1, (S.ring p.1).neg p.2⟩)
    (fun _ _ h => Quot.sound (colimRel_neg S h))
  mul := Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (colimMulRaw S p q))
      (fun _ _ h => Quot.sound (colimRel_mul S (colimRel_refl S p) h)))
    (fun p1 p2 h => funext fun y => by
      induction y using Quot.ind with
      | _ q => exact Quot.sound (colimRel_mul S h (colimRel_refl S q)))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    let k := J.upper (J.upper (J.upper p.1 q.1) r.1) (J.upper p.1 (J.upper q.1 r.1))
    refine ⟨k, J.le_upper_left (J.upper (J.upper p.1 q.1) r.1) (J.upper p.1 (J.upper q.1 r.1)),
               J.le_upper_right (J.upper (J.upper p.1 q.1) r.1) (J.upper p.1 (J.upper q.1 r.1)), ?_⟩
    dsimp only [colimAddRaw]
    simp only [CRingHom.map_add, S.trans_comp]
    exact (S.ring k).add_assoc _ _ _
  add_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound
    let k := J.upper (J.upper p.1 q.1) (J.upper q.1 p.1)
    refine ⟨k, J.le_upper_left (J.upper p.1 q.1) (J.upper q.1 p.1),
               J.le_upper_right (J.upper p.1 q.1) (J.upper q.1 p.1), ?_⟩
    dsimp only [colimAddRaw]
    rw [(S.trans _).map_add, (S.trans _).map_add]
    simp only [S.trans_comp]
    exact (S.ring k).add_comm _ _
  zero_add := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    refine ⟨J.upper J.base p.1, J.le_refl _, J.le_upper_right J.base p.1, ?_⟩
    dsimp only [colimAddRaw]
    rw [S.trans_id, (S.trans _).map_zero, (S.ring _).zero_add]
  neg_add := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    let k := J.upper (J.upper p.1 p.1) J.base
    refine ⟨k, J.le_upper_left (J.upper p.1 p.1) J.base,
               J.le_upper_right (J.upper p.1 p.1) J.base, ?_⟩
    dsimp only [colimAddRaw]
    simp only [CRingHom.map_add, CRingHom.map_zero, hom_map_neg, S.trans_comp]
    exact (S.ring k).neg_add _
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    let k := J.upper (J.upper (J.upper p.1 q.1) r.1) (J.upper p.1 (J.upper q.1 r.1))
    refine ⟨k, J.le_upper_left (J.upper (J.upper p.1 q.1) r.1) (J.upper p.1 (J.upper q.1 r.1)),
               J.le_upper_right (J.upper (J.upper p.1 q.1) r.1) (J.upper p.1 (J.upper q.1 r.1)), ?_⟩
    dsimp only [colimMulRaw]
    simp only [CRingHom.map_mul, S.trans_comp]
    exact (S.ring k).mul_assoc _ _ _
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound
    let k := J.upper (J.upper p.1 q.1) (J.upper q.1 p.1)
    refine ⟨k, J.le_upper_left (J.upper p.1 q.1) (J.upper q.1 p.1),
               J.le_upper_right (J.upper p.1 q.1) (J.upper q.1 p.1), ?_⟩
    dsimp only [colimMulRaw]
    rw [(S.trans _).map_mul, (S.trans _).map_mul]
    simp only [S.trans_comp]
    exact (S.ring k).mul_comm _ _
  one_mul := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    refine ⟨J.upper J.base p.1, J.le_refl _, J.le_upper_right J.base p.1, ?_⟩
    dsimp only [colimMulRaw]
    rw [S.trans_id, (S.trans _).map_one, (S.ring _).one_mul]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    let k := J.upper (J.upper p.1 (J.upper q.1 r.1))
                     (J.upper (J.upper p.1 q.1) (J.upper p.1 r.1))
    refine ⟨k, J.le_upper_left (J.upper p.1 (J.upper q.1 r.1)) (J.upper (J.upper p.1 q.1) (J.upper p.1 r.1)),
               J.le_upper_right (J.upper p.1 (J.upper q.1 r.1)) (J.upper (J.upper p.1 q.1) (J.upper p.1 r.1)), ?_⟩
    dsimp only [colimAddRaw, colimMulRaw]
    simp only [CRingHom.map_mul, CRingHom.map_add, S.trans_comp]
    exact (S.ring k).left_distrib _ _ _

private def colimIn {J : DirectedPoset} (S : DirectedRingSys J) (i : J.Idx) :
    CRingHom (S.ring i) (colimRing S) where
  toFun := fun x => Quot.mk (colimRel S) ⟨i, x⟩
  map_zero := by
    apply Quot.sound
    refine ⟨J.upper i J.base, J.le_upper_left i J.base, J.le_upper_right i J.base, ?_⟩
    rw [(S.trans _).map_zero, (S.trans _).map_zero]
  map_one := by
    apply Quot.sound
    refine ⟨J.upper i J.base, J.le_upper_left i J.base, J.le_upper_right i J.base, ?_⟩
    rw [(S.trans _).map_one, (S.trans _).map_one]
  map_add := fun a b => by
    apply Quot.sound
    refine ⟨J.upper i i, J.le_upper_left i i, J.le_refl _, ?_⟩
    dsimp only [colimAddRaw]
    rw [S.trans_id, (S.trans _).map_add]
  map_mul := fun a b => by
    apply Quot.sound
    refine ⟨J.upper i i, J.le_upper_left i i, J.le_refl _, ?_⟩
    dsimp only [colimMulRaw]
    rw [S.trans_id, (S.trans _).map_mul]

private theorem colimRing_isColim {J : DirectedPoset} (S : DirectedRingSys J) :
    IsColimitRing S (colimRing S) (colimIn S) where
  compat := fun h x => Quot.sound (colimRel_step S h x)
  surj := fun a => by
    induction a using Quot.ind with | _ p =>
    exact ⟨p.1, p.2, rfl⟩
  ker_eq := fun x y h => (colim_eq_iff ⟨_, x⟩ ⟨_, y⟩).mp h

private def colimRingLift {J : DirectedPoset} (S : DirectedRingSys J) (T : CRing)
    (f : ∀ i : J.Idx, CRingHom (S.ring i) T)
    (hcompat : ∀ {i j : J.Idx} (h : J.le i j) (x : (S.ring i).Carrier),
      (f j).toFun ((S.trans h).toFun x) = (f i).toFun x) :
    CRingHom (colimRing S) T where
  toFun := Quot.lift (fun p => (f p.1).toFun p.2) (fun p q hpq => by
    rcases hpq with ⟨k, h1, h2, heq⟩
    rw [← hcompat h1 p.2, heq, hcompat h2 q.2])
  map_zero := (f J.base).map_zero
  map_one := (f J.base).map_one
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    dsimp only [colimRing, colimAddRaw]
    rw [(f _).map_add, hcompat, hcompat]
  map_mul := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    dsimp only [colimRing, colimMulRaw]
    rw [(f _).map_mul, hcompat, hcompat]

/-! ## Section 4: Finite Lifting & Exactness of Filtered Colimits on Quotients -/

private theorem lift_list {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap) :
    ∀ xs : List A.Carrier, ∃ (i0 : J.Idx) (xs0 : List (S.ring i0).Carrier),
      xs0.map (inMap i0).toFun = xs
  | [] => ⟨J.base, [], rfl⟩
  | x :: tl => by
      rcases hColim.surj x with ⟨ix, x0, hx⟩
      rcases lift_list hColim tl with ⟨it, tl0, htl⟩
      let k := J.upper ix it
      let hx' := J.le_upper_left ix it
      let ht' := J.le_upper_right ix it
      refine ⟨k, (S.trans hx').toFun x0 :: tl0.map (S.trans ht').toFun, ?_⟩
      simp only [List.map_cons, List.map_map]
      congr 1
      · rw [hColim.compat hx' x0, hx]
      · rw [← htl]
        apply List.map_congr_left
        intro y _
        exact hColim.compat ht' y

private theorem lift_inFGIdeal {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap)
    {i0 : J.Idx} {gens0 : List (S.ring i0).Carrier} {gens : List A.Carrier}
    (hgens : gens0.map (inMap i0).toFun = gens)
    {x : A.Carrier} (hx : InFGIdeal A gens x) :
    ∃ (k : J.Idx) (h0k : J.le i0 k) (xk : (S.ring k).Carrier),
      (inMap k).toFun xk = x ∧
      InFGIdeal (S.ring k) (gens0.map (S.trans h0k).toFun) xk := by
  induction hx with
  | zero =>
      exact ⟨i0, J.le_refl i0, (S.ring i0).zero, (inMap i0).map_zero, InFGIdeal.zero⟩
  | add_mul c g y hg _ ih =>
      rw [← hgens] at hg
      rcases List.mem_map.mp hg with ⟨g0, hg0, hg0_eq⟩
      rcases hColim.surj c with ⟨ic, c0, hc0⟩
      rcases ih with ⟨iy, h0y, y0, hy0, hy_ideal⟩
      let k := J.upper ic iy
      have hck : J.le ic k := J.le_upper_left ic iy
      have hyk : J.le iy k := J.le_upper_right ic iy
      have h0k : J.le i0 k := J.le_trans h0y hyk
      let xk := (S.ring k).add
        ((S.ring k).mul ((S.trans hck).toFun c0) ((S.trans h0k).toFun g0))
        ((S.trans hyk).toFun y0)
      refine ⟨k, h0k, xk, ?_, ?_⟩
      · dsimp only [xk]
        rw [(inMap k).map_add, (inMap k).map_mul,
            hColim.compat hck c0, hColim.compat h0k g0, hColim.compat hyk y0,
            hc0, hg0_eq, hy0]
      · have hy_k : InFGIdeal (S.ring k) (gens0.map (S.trans h0k).toFun) ((S.trans hyk).toFun y0) := by
          have hmap := inFGIdeal_map (S.trans hyk) hy_ideal
          have hlist : (gens0.map (S.trans h0y).toFun).map (S.trans hyk).toFun =
              gens0.map (S.trans h0k).toFun := by
            rw [List.map_map]
            apply List.map_congr_left
            intro z _
            exact S.trans_comp h0y hyk z
          rw [hlist] at hmap
          exact hmap
        exact InFGIdeal.add_mul ((S.trans hck).toFun c0) ((S.trans h0k).toFun g0)
          ((S.trans hyk).toFun y0) (List.mem_map_of_mem hg0) hy_k

private theorem lift_inFGIdeal_at {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap)
    {i0 i : J.Idx} (h0i : J.le i0 i)
    {gens0 : List (S.ring i0).Carrier} {gens : List A.Carrier}
    (hgens : gens0.map (inMap i0).toFun = gens)
    (y : (S.ring i).Carrier) (hy : InFGIdeal A gens ((inMap i).toFun y)) :
    ∃ (k : J.Idx) (hik : J.le i k),
      InFGIdeal (S.ring k) (gens0.map (S.trans (J.le_trans h0i hik)).toFun)
        ((S.trans hik).toFun y) := by
  rcases lift_inFGIdeal hColim hgens hy with ⟨k1, h0k1, x1, hx1, hx1_ideal⟩
  rcases hColim.ker_eq x1 y hx1 with ⟨k2, h12, hi2, heq⟩
  refine ⟨k2, hi2, ?_⟩
  rw [← heq]
  have hmap := inFGIdeal_map (S.trans h12) hx1_ideal
  have hlist : (gens0.map (S.trans h0k1).toFun).map (S.trans h12).toFun =
      gens0.map (S.trans (J.le_trans h0i hi2)).toFun := by
    rw [List.map_map]
    apply List.map_congr_left
    intro z _
    exact S.trans_comp h0k1 h12 z
  rw [hlist] at hmap
  exact hmap

private def quotTailSys {J : DirectedPoset} (S : DirectedRingSys J)
    {i0 i1 : J.Idx} (h01 : J.le i0 i1) (gens0 : List (S.ring i0).Carrier) :
    DirectedRingSys (tailPoset J i1) where
  ring := fun t =>
    quotRing (S.ring t.val) (fgIdeal (S.ring t.val) (gens0.map (S.trans (J.le_trans h01 t.property)).toFun))
  trans := fun {t1 t2} h =>
    quotRingLift (fgIdeal (S.ring t1.val) (gens0.map (S.trans (J.le_trans h01 t1.property)).toFun))
      { toFun := fun x => (quotProj _ _).toFun ((S.trans h).toFun x)
        map_zero := by rw [(S.trans h).map_zero]; rfl
        map_one := by rw [(S.trans h).map_one]; rfl
        map_add := fun a b => by rw [(S.trans h).map_add]; rfl
        map_mul := fun a b => by rw [(S.trans h).map_mul]; rfl }
      (fun r hr => by
        apply ((quotRing_isQuot _ _).ker_iff _).mpr
        have hmap := inFGIdeal_map (S.trans h) hr
        have hlist : (gens0.map (S.trans (J.le_trans h01 t1.property)).toFun).map (S.trans h).toFun =
            gens0.map (S.trans (J.le_trans h01 t2.property)).toFun := by
          rw [List.map_map]
          apply List.map_congr_left
          intro z _
          exact S.trans_comp (J.le_trans h01 t1.property) h z
        rw [hlist] at hmap
        exact hmap)
  trans_id := fun t q => by
    induction q using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (S.trans_id t.val x)
  trans_comp := fun h12 h23 q => by
    induction q using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (S.trans_comp h12 h23 x)

private theorem part2_quot_colimit {J : DirectedPoset} (S : DirectedRingSys J)
    (A : CRing) (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A)
    (gens : List A.Carrier) (I : Ideal A) (Q : CRing) (proj : CRingHom A Q)
    (hColim : IsColimitRing S A inMap)
    (hI : ∀ x : A.Carrier, I.mem x ↔ InFGIdeal A gens x)
    (hQuot : IsQuotRing A I Q proj)
    {i0 i1 : J.Idx} (h01 : J.le i0 i1) (gens0 : List (S.ring i0).Carrier)
    (hgens : gens0.map (inMap i0).toFun = gens) :
    ∃ (QS : DirectedRingSys (tailPoset J i1))
      (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
      (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
      (∀ (t : (tailPoset J i1).Idx) (Ii : Ideal (S.ring t.val)),
        (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val)
          (gens0.map (S.trans (J.le_trans h01 t.property)).toFun) x) →
        IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
      (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
        (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((inMap t.val).toFun x)) ∧
      IsColimitRing QS Q qIn := by
  let QS := quotTailSys S h01 gens0
  let qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t) := fun t =>
    quotProj (S.ring t.val) (fgIdeal (S.ring t.val) (gens0.map (S.trans (J.le_trans h01 t.property)).toFun))
  let qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q := fun t =>
    quotRingLift (fgIdeal (S.ring t.val) (gens0.map (S.trans (J.le_trans h01 t.property)).toFun))
      { toFun := fun x => proj.toFun ((inMap t.val).toFun x)
        map_zero := by rw [(inMap t.val).map_zero, proj.map_zero]
        map_one := by rw [(inMap t.val).map_one, proj.map_one]
        map_add := fun a b => by rw [(inMap t.val).map_add, proj.map_add]
        map_mul := fun a b => by rw [(inMap t.val).map_mul, proj.map_mul] }
      (fun r hr => by
        apply (hQuot.ker_iff _).mpr
        apply (hI _).mpr
        have hmap := inFGIdeal_map (inMap t.val) hr
        have hlist : (gens0.map (S.trans (J.le_trans h01 t.property)).toFun).map (inMap t.val).toFun = gens := by
          rw [List.map_map, ← hgens]
          apply List.map_congr_left
          intro z _
          exact hColim.compat (J.le_trans h01 t.property) z
        rw [hlist] at hmap
        exact hmap)
  refine ⟨QS, qProj, qIn, ?_, fun _ _ => rfl, ?_⟩
  · intro t Ii hIi
    have hq := quotRing_isQuot (S.ring t.val)
      (fgIdeal (S.ring t.val) (gens0.map (S.trans (J.le_trans h01 t.property)).toFun))
    exact ⟨hq.surj, fun r => (hq.ker_iff r).trans (hIi r).symm⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t1 t2 h x
      induction x using Quot.ind with | _ r =>
      change proj.toFun ((inMap t2.val).toFun ((S.trans h).toFun r)) =
        proj.toFun ((inMap t1.val).toFun r)
      rw [hColim.compat h r]
    · intro q
      rcases hQuot.surj q with ⟨a, rfl⟩
      rcases hColim.surj a with ⟨i, r, rfl⟩
      let k := J.upper i1 i
      let tk : (tailPoset J i1).Idx := ⟨k, J.le_upper_left i1 i⟩
      refine ⟨tk, (qProj tk).toFun ((S.trans (J.le_upper_right i1 i)).toFun r), ?_⟩
      change proj.toFun ((inMap k).toFun ((S.trans (J.le_upper_right i1 i)).toFun r)) = _
      rw [hColim.compat (J.le_upper_right i1 i) r]
    · intro t1 t2 x y hxy
      rcases (quotRing_isQuot _ _).surj x with ⟨r1, rfl⟩
      rcases (quotRing_isQuot _ _).surj y with ⟨r2, rfl⟩
      let k0 := J.upper t1.val t2.val
      have h10 : J.le t1.val k0 := J.le_upper_left t1.val t2.val
      have h20 : J.le t2.val k0 := J.le_upper_right t1.val t2.val
      have h0k0 : J.le i0 k0 := J.le_trans h01 (J.le_trans t1.property h10)
      let diff := (S.ring k0).add ((S.trans h10).toFun r1) ((S.ring k0).neg ((S.trans h20).toFun r2))
      have hdiff_zero : proj.toFun ((inMap k0).toFun diff) = Q.zero := by
        dsimp only [diff]
        rw [(inMap k0).map_add, hom_map_neg, proj.map_add, hom_map_neg,
            hColim.compat h10 r1, hColim.compat h20 r2]
        have hxy' : proj.toFun ((inMap t1.val).toFun r1) = proj.toFun ((inMap t2.val).toFun r2) := hxy
        rw [hxy', ring_add_neg]
      have hdiff_ideal : InFGIdeal A gens ((inMap k0).toFun diff) :=
        (hI _).mp ((hQuot.ker_iff _).mp hdiff_zero)
      rcases lift_inFGIdeal_at hColim h0k0 hgens diff hdiff_ideal with ⟨k, hk0k, hk_ideal⟩
      let tk : (tailPoset J i1).Idx := ⟨k, J.le_trans t1.property (J.le_trans h10 hk0k)⟩
      refine ⟨tk, J.le_trans h10 hk0k, J.le_trans h20 hk0k, ?_⟩
      change Quot.mk _ ((S.trans (J.le_trans h10 hk0k)).toFun r1) =
        Quot.mk _ ((S.trans (J.le_trans h20 hk0k)).toFun r2)
      apply Quot.sound
      unfold quotRel
      change InFGIdeal (S.ring k) (gens0.map (S.trans (J.le_trans h01 tk.property)).toFun) _
      have heq_diff : (S.trans hk0k).toFun diff =
          (S.ring k).add ((S.trans (J.le_trans h10 hk0k)).toFun r1)
            ((S.ring k).neg ((S.trans (J.le_trans h20 hk0k)).toFun r2)) := by
        dsimp only [diff]
        rw [(S.trans hk0k).map_add, hom_map_neg, S.trans_comp, S.trans_comp]
      rw [← heq_diff]
      exact hk_ideal

/-! ## Section 5: Descent of Zariski-Local Jacobian Smoothness Along Filtered Colimits -/

private theorem lift_fin_fun {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap) (i0 : J.Idx) :
    ∀ (n : Nat) (f : Fin n → A.Carrier),
      ∃ (k : J.Idx) (_ : J.le i0 k) (f0 : Fin n → (S.ring k).Carrier),
        ∀ a : Fin n, (inMap k).toFun (f0 a) = f a
  | 0, _ => ⟨i0, J.le_refl i0, fun a => a.elim0, fun a => a.elim0⟩
  | n + 1, f => by
      rcases lift_fin_fun hColim i0 n (fun a => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) with
        ⟨k1, h01, f1, hf1⟩
      rcases hColim.surj (f ⟨n, Nat.lt_succ_self n⟩) with ⟨k2, x2, hx2⟩
      let k := J.upper k1 k2
      have h1k : J.le k1 k := J.le_upper_left k1 k2
      have h2k : J.le k2 k := J.le_upper_right k1 k2
      refine ⟨k, J.le_trans h01 h1k,
        fun a => if h : a.val < n then (S.trans h1k).toFun (f1 ⟨a.val, h⟩)
                 else (S.trans h2k).toFun x2, ?_⟩
      intro a
      dsimp only
      split
      · rename_i hlt
        rw [hColim.compat h1k, hf1 ⟨a.val, hlt⟩]
      · rename_i hnlt
        have heq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, hColim.compat h2k, hx2]

private theorem lift_fin_fun2 {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap) (i0 : J.Idx) :
    ∀ (n1 n2 : Nat) (f : Fin n1 → Fin n2 → A.Carrier),
      ∃ (k : J.Idx) (_ : J.le i0 k) (f0 : Fin n1 → Fin n2 → (S.ring k).Carrier),
        ∀ (a : Fin n1) (b : Fin n2), (inMap k).toFun (f0 a b) = f a b
  | 0, _, _ => ⟨i0, J.le_refl i0, fun a => a.elim0, fun a => a.elim0⟩
  | n1 + 1, n2, f => by
      rcases lift_fin_fun2 hColim i0 n1 n2 (fun a => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) with
        ⟨k1, h01, f1, hf1⟩
      rcases lift_fin_fun hColim k1 n2 (f ⟨n1, Nat.lt_succ_self n1⟩) with ⟨k2, h12, f2, hf2⟩
      refine ⟨k2, J.le_trans h01 h12,
        fun a b => if h : a.val < n1 then (S.trans h12).toFun (f1 ⟨a.val, h⟩ b) else f2 b, ?_⟩
      intro a b
      dsimp only
      split
      · rename_i hlt
        rw [hColim.compat h12, hf1 ⟨a.val, hlt⟩ b]
      · rename_i hnlt
        have heq : a = ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, hf2 b]

private theorem lift_fin_fun3 {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap) (i0 : J.Idx) :
    ∀ (n1 n2 n3 : Nat) (f : Fin n1 → Fin n2 → Fin n3 → A.Carrier),
      ∃ (k : J.Idx) (_ : J.le i0 k) (f0 : Fin n1 → Fin n2 → Fin n3 → (S.ring k).Carrier),
        ∀ (a : Fin n1) (b : Fin n2) (c : Fin n3), (inMap k).toFun (f0 a b c) = f a b c
  | 0, _, _, _ => ⟨i0, J.le_refl i0, fun a => a.elim0, fun a => a.elim0⟩
  | n1 + 1, n2, n3, f => by
      rcases lift_fin_fun3 hColim i0 n1 n2 n3 (fun a => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) with
        ⟨k1, h01, f1, hf1⟩
      rcases lift_fin_fun2 hColim k1 n2 n3 (f ⟨n1, Nat.lt_succ_self n1⟩) with ⟨k2, h12, f2, hf2⟩
      refine ⟨k2, J.le_trans h01 h12,
        fun a b c => if h : a.val < n1 then (S.trans h12).toFun (f1 ⟨a.val, h⟩ b c) else f2 b c, ?_⟩
      intro a b c
      dsimp only
      split
      · rename_i hlt
        rw [hColim.compat h12, hf1 ⟨a.val, hlt⟩ b c]
      · rename_i hnlt
        have heq : a = ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, hf2 b c]

private theorem lift_fin_ideals {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap)
    {i0 : J.Idx} {gens0 : List (S.ring i0).Carrier} {gens : List A.Carrier}
    (hgens : gens0.map (inMap i0).toFun = gens)
    (i : J.Idx) (h0i : J.le i0 i) :
    ∀ (n : Nat) (y : Fin n → (S.ring i).Carrier),
      (∀ a : Fin n, InFGIdeal A gens ((inMap i).toFun (y a))) →
      ∃ (k : J.Idx) (hik : J.le i k),
        ∀ a : Fin n,
          InFGIdeal (S.ring k) (gens0.map (S.trans (J.le_trans h0i hik)).toFun)
            ((S.trans hik).toFun (y a))
  | 0, _, _ => ⟨i, J.le_refl i, fun a => nomatch a⟩
  | n + 1, y, hy => by
      rcases lift_fin_ideals hColim hgens i h0i n
          (fun a => y ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
          (fun a => hy ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) with ⟨k1, hi1, hk1⟩
      have hlastA : InFGIdeal A gens ((inMap k1).toFun ((S.trans hi1).toFun (y ⟨n, Nat.lt_succ_self n⟩))) := by
        rw [hColim.compat hi1]
        exact hy ⟨n, Nat.lt_succ_self n⟩
      rcases lift_inFGIdeal_at hColim (J.le_trans h0i hi1) hgens
          ((S.trans hi1).toFun (y ⟨n, Nat.lt_succ_self n⟩)) hlastA with ⟨k2, h12, hk2⟩
      refine ⟨k2, J.le_trans hi1 h12, ?_⟩
      intro a
      by_cases hlt : a.val < n
      · have hprev := hk1 ⟨a.val, hlt⟩
        have hmap := inFGIdeal_map (S.trans h12) hprev
        rw [S.trans_comp hi1 h12] at hmap
        have hlist : (gens0.map (S.trans (J.le_trans h0i hi1)).toFun).map (S.trans h12).toFun =
            gens0.map (S.trans (J.le_trans h0i (J.le_trans hi1 h12))).toFun := by
          rw [List.map_map]
          apply List.map_congr_left
          intro z _
          exact S.trans_comp (J.le_trans h0i hi1) h12 z
        rw [hlist] at hmap
        exact hmap
      · have heq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        rw [S.trans_comp hi1 h12] at hk2
        exact hk2

private theorem lift_fin_ideals3 {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A}
    (hColim : IsColimitRing S A inMap)
    {i0 : J.Idx} {gens0 : List (S.ring i0).Carrier} {gens : List A.Carrier}
    (hgens : gens0.map (inMap i0).toFun = gens)
    (i : J.Idx) (h0i : J.le i0 i) (n1 n2 n3 : Nat)
    (y : Fin n1 → Fin n2 → Fin n3 → (S.ring i).Carrier)
    (hy : ∀ a b c, InFGIdeal A gens ((inMap i).toFun (y a b c))) :
    ∃ (k : J.Idx) (hik : J.le i k),
      ∀ a b c,
        InFGIdeal (S.ring k) (gens0.map (S.trans (J.le_trans h0i hik)).toFun)
          ((S.trans hik).toFun (y a b c)) := by
  induction n1 generalizing i with
  | zero => exact ⟨i, J.le_refl i, fun a => nomatch a⟩
  | succ n1 ih1 =>
      rcases ih1 i h0i (fun a => y ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
          (fun a b c => hy ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b c) with ⟨k1, hi1, hk1⟩
      have hstep2 : ∀ (m2 : Nat) (z : Fin m2 → Fin n3 → (S.ring k1).Carrier),
          (∀ b c, InFGIdeal A gens ((inMap k1).toFun (z b c))) →
          ∃ (k2 : J.Idx) (h12 : J.le k1 k2),
            ∀ b c, InFGIdeal (S.ring k2)
              (gens0.map (S.trans (J.le_trans (J.le_trans h0i hi1) h12)).toFun)
              ((S.trans h12).toFun (z b c)) := by
        intro m2
        induction m2 with
        | zero => intro _ _; exact ⟨k1, J.le_refl k1, fun b => nomatch b⟩
        | succ m2 ih2 =>
            intro z hz
            rcases ih2 (fun b => z ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩)
                (fun b c => hz ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ c) with ⟨ka, h1a, hka⟩
            rcases lift_fin_ideals hColim hgens ka (J.le_trans (J.le_trans h0i hi1) h1a) n3
                (fun c => (S.trans h1a).toFun (z ⟨m2, Nat.lt_succ_self m2⟩ c))
                (fun c => by rw [hColim.compat h1a]; exact hz ⟨m2, Nat.lt_succ_self m2⟩ c) with
              ⟨kb, hab, hkb⟩
            refine ⟨kb, J.le_trans h1a hab, ?_⟩
            intro b c
            by_cases hlt : b.val < m2
            · have hprev := hka ⟨b.val, hlt⟩ c
              have hmap := inFGIdeal_map (S.trans hab) hprev
              rw [S.trans_comp h1a hab] at hmap
              have hlist : (gens0.map (S.trans (J.le_trans (J.le_trans h0i hi1) h1a)).toFun).map (S.trans hab).toFun =
                  gens0.map (S.trans (J.le_trans (J.le_trans h0i hi1) (J.le_trans h1a hab))).toFun := by
                rw [List.map_map]; apply List.map_congr_left; intro w _; exact S.trans_comp _ hab w
              rw [hlist] at hmap; exact hmap
            · have heq : b = ⟨m2, Nat.lt_succ_self m2⟩ := Fin.ext (by dsimp only; omega)
              rw [heq]; have hc := hkb c; rw [S.trans_comp h1a hab] at hc; exact hc
      rcases hstep2 n2 (fun b c => (S.trans hi1).toFun (y ⟨n1, Nat.lt_succ_self n1⟩ b c))
          (fun b c => by rw [hColim.compat hi1]; exact hy ⟨n1, Nat.lt_succ_self n1⟩ b c) with
        ⟨k2, h12, hk2⟩
      refine ⟨k2, J.le_trans hi1 h12, ?_⟩
      intro a b c
      by_cases hlt : a.val < n1
      · have hprev := hk1 ⟨a.val, hlt⟩ b c
        have hmap := inFGIdeal_map (S.trans h12) hprev
        rw [S.trans_comp hi1 h12] at hmap
        have hlist : (gens0.map (S.trans (J.le_trans h0i hi1)).toFun).map (S.trans h12).toFun =
            gens0.map (S.trans (J.le_trans h0i (J.le_trans hi1 h12))).toFun := by
          rw [List.map_map]; apply List.map_congr_left; intro w _; exact S.trans_comp _ h12 w
        rw [hlist] at hmap; exact hmap
      · have heq : a = ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; have hbc := hk2 b c; rw [S.trans_comp hi1 h12] at hbc; exact hbc

private theorem list_get_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (n : Fin l.length),
      (l.map f).get ⟨n.val, by rw [List.length_map]; exact n.isLt⟩ = f (l.get n)
  | [], n => nomatch n
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: tl, ⟨k + 1, hk⟩ => list_get_map f tl ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem list_get_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (a : Fin l1.length) (b : Fin l2.length) (hab : a.val = b.val) :
    l1.get a = l2.get b := by
  subst h
  congr 1
  exact Fin.ext hab

private theorem smooth_pushforward {R1 R2 : CRing} (f : CRingHom R1 R2)
    (m : Nat) (D1 : Fin m → RingDeriv R1) (D2 : Fin m → RingDeriv R2)
    (hcomm : ∀ (b : Fin m) (x : R1.Carrier), (D2 b).toFun (f.toFun x) = f.toFun ((D1 b).toFun x))
    (gens : List R1.Carrier) (hs : ZariskiJacobianSmooth R1 m D1 gens) :
    ZariskiJacobianSmooth R2 m D2 (gens.map f.toFun) := by
  rcases hs with ⟨s, h, u, N, M, hpart, hjac⟩
  have hlen : (gens.map f.toFun).length = gens.length := List.length_map ..
  refine ⟨s, fun α => f.toFun (h α), fun α => f.toFun (u α), N,
    fun α b c => f.toFun (M α b ⟨c.val, hlen ▸ c.isLt⟩), ?_, ?_⟩
  · have hm := inFGIdeal_map f hpart
    rw [f.map_add, hom_map_neg, f.map_one, hom_map_ringSum] at hm
    have hsum : (fun α => f.toFun (R1.mul (u α) (h α))) = (fun α => R2.mul (f.toFun (u α)) (f.toFun (h α))) :=
      funext fun α => f.map_mul (u α) (h α)
    rw [hsum] at hm
    exact hm
  · intro α a c
    let a' : Fin gens.length := ⟨a.val, hlen ▸ a.isLt⟩
    let c' : Fin gens.length := ⟨c.val, hlen ▸ c.isLt⟩
    have hm := inFGIdeal_map f (hjac α a' c')
    rw [f.map_add, hom_map_neg, hom_map_ringSum] at hm
    have hget : (gens.map f.toFun).get a = f.toFun (gens.get a') := by
      exact list_get_map f.toFun gens a'
    have hsum : (fun b => f.toFun (R1.mul ((D1 b).toFun (gens.get a')) (M α b c'))) =
        (fun b => R2.mul ((D2 b).toFun ((gens.map f.toFun).get a)) (f.toFun (M α b c'))) := by
      funext b
      rw [f.map_mul, hget, hcomm b (gens.get a')]
    rw [hsum] at hm
    have hif : f.toFun (if a'.val = c'.val then ringPow R1 (h α) (N α) else R1.zero) =
        (if a.val = c.val then ringPow R2 (f.toFun (h α)) (N α) else R2.zero) := by
      change f.toFun (if a.val = c.val then ringPow R1 (h α) (N α) else R1.zero) = _
      split
      · exact hom_map_ringPow f (h α) (N α)
      · exact f.map_zero
    rw [hif] at hm
    exact hm

private theorem part3_smooth_descent {J : DirectedPoset} (S : DirectedRingSys J)
    (A : CRing) (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A)
    (m : Nat) (DS : CompatDerivSys S A inMap m)
    (gens : List A.Carrier) (I : Ideal A) (Q : CRing) (proj : CRingHom A Q)
    (hColim : IsColimitRing S A inMap)
    (hI : ∀ x : A.Carrier, I.mem x ↔ InFGIdeal A gens x)
    (hQuot : IsQuotRing A I Q proj)
    (hSmooth : ZariskiJacobianSmooth A m DS.derivLim gens) :
    ∃ (i1 : J.Idx) (gens1 : List (S.ring i1).Carrier),
      gens1.map (inMap i1).toFun = gens ∧
      (∀ (i : J.Idx) (h : J.le i1 i),
        ZariskiJacobianSmooth (S.ring i) m (DS.derivAt i)
          (gens1.map (S.trans h).toFun)) ∧
      ∃ (QS : DirectedRingSys (tailPoset J i1))
        (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
        (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
        (∀ (t : (tailPoset J i1).Idx) (Ii : Ideal (S.ring t.val)),
          (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val) (gens1.map (S.trans t.property).toFun) x) →
          IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
        (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
          (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((inMap t.val).toFun x)) ∧
        IsColimitRing QS Q qIn := by
  rcases lift_list hColim gens with ⟨i0, gens0, hgens0⟩
  rcases hSmooth with ⟨s, hA, uA, N, MA, hpartA, hjacA⟩
  rcases lift_fin_fun hColim i0 s hA with ⟨ih, h0h, h0, hh0⟩
  rcases lift_fin_fun hColim ih s uA with ⟨iu, hhu, u0, hu0⟩
  rcases lift_fin_fun3 hColim iu s m gens.length MA with ⟨iM, huM, M0, hM0⟩
  have h0M : J.le i0 iM := J.le_trans h0h (J.le_trans hhu huM)
  let hM : Fin s → (S.ring iM).Carrier := fun α => (S.trans (J.le_trans hhu huM)).toFun (h0 α)
  let uM : Fin s → (S.ring iM).Carrier := fun α => (S.trans huM).toFun (u0 α)
  let gensM : List (S.ring iM).Carrier := gens0.map (S.trans h0M).toFun
  have hhM : ∀ α, (inMap iM).toFun (hM α) = hA α := fun α => by
    dsimp only [hM]; rw [hColim.compat, hh0 α]
  have huM_eq : ∀ α, (inMap iM).toFun (uM α) = uA α := fun α => by
    dsimp only [uM]; rw [hColim.compat, hu0 α]
  have hgensM_map : gensM.map (inMap iM).toFun = gens := by
    dsimp only [gensM]; rw [List.map_map, ← hgens0]
    apply List.map_congr_left; intro z _; exact hColim.compat h0M z
  have hlenM : gensM.length = gens.length := by
    have := congrArg List.length hgensM_map; rw [List.length_map] at this; exact this
  -- Lift partition of unity equation
  let partRes := (S.ring iM).add (ringSum (S.ring iM) s (fun α => (S.ring iM).mul (uM α) (hM α)))
      ((S.ring iM).neg (S.ring iM).one)
  have hpartResA : InFGIdeal A gens ((inMap iM).toFun partRes) := by
    dsimp only [partRes]
    rw [(inMap iM).map_add, hom_map_neg, (inMap iM).map_one, hom_map_ringSum]
    have hsum : (fun α => (inMap iM).toFun ((S.ring iM).mul (uM α) (hM α))) =
        (fun α => A.mul (uA α) (hA α)) := by
      funext α; rw [(inMap iM).map_mul, huM_eq α, hhM α]
    rw [hsum]; exact hpartA
  rcases lift_inFGIdeal_at hColim h0M hgens0 partRes hpartResA with ⟨ip, hMp, hpart_ip⟩
  -- Lift all s * r * r Jacobian equations
  have h0p : J.le i0 ip := J.le_trans h0M hMp
  let jacRes : Fin s → Fin gens.length → Fin gens.length → (S.ring iM).Carrier :=
    fun α a c =>
      (S.ring iM).add
        (ringSum (S.ring iM) m (fun b =>
          (S.ring iM).mul ((DS.derivAt iM b).toFun (gensM.get ⟨a.val, hlenM.symm ▸ a.isLt⟩))
            (M0 α b c)))
        ((S.ring iM).neg (if a.val = c.val then ringPow (S.ring iM) (hM α) (N α) else (S.ring iM).zero))
  have hjacRes_ip : ∀ α a c, InFGIdeal A gens ((inMap ip).toFun ((S.trans hMp).toFun (jacRes α a c))) := by
    intro α a c
    rw [hColim.compat hMp]
    dsimp only [jacRes]
    rw [(inMap iM).map_add, hom_map_neg, hom_map_ringSum]
    have hget : (inMap iM).toFun (gensM.get ⟨a.val, hlenM.symm ▸ a.isLt⟩) = gens.get a := by
      rw [← list_get_map (inMap iM).toFun gensM ⟨a.val, hlenM.symm ▸ a.isLt⟩]
      exact list_get_eq hgensM_map _ _ rfl
    have hsum : (fun b => (inMap iM).toFun ((S.ring iM).mul
          ((DS.derivAt iM b).toFun (gensM.get ⟨a.val, hlenM.symm ▸ a.isLt⟩)) (M0 α b c))) =
        (fun b => A.mul ((DS.derivLim b).toFun (gens.get a)) (MA α b c)) := by
      funext b
      rw [(inMap iM).map_mul, ← DS.comm_in iM b, hget, hM0 α b c]
    rw [hsum]
    have hif : (inMap iM).toFun (if a.val = c.val then ringPow (S.ring iM) (hM α) (N α) else (S.ring iM).zero) =
        (if a.val = c.val then ringPow A (hA α) (N α) else A.zero) := by
      split
      · rw [hom_map_ringPow, hhM α]
      · exact (inMap iM).map_zero
    rw [hif]
    exact hjacA α a c
  rcases lift_fin_ideals3 hColim hgens0 ip h0p s gens.length gens.length
      (fun α a c => (S.trans hMp).toFun (jacRes α a c)) hjacRes_ip with ⟨i1, hp1, hjac_i1⟩
  have h01 : J.le i0 i1 := J.le_trans h0p hp1
  have hM1 : J.le iM i1 := J.le_trans hMp hp1
  let gens1 : List (S.ring i1).Carrier := gens0.map (S.trans h01).toFun
  have hgens1_map : gens1.map (inMap i1).toFun = gens := by
    dsimp only [gens1]; rw [List.map_map, ← hgens0]
    apply List.map_congr_left; intro z _; exact hColim.compat h01 z
  have hgens1_M : gensM.map (S.trans hM1).toFun = gens1 := by
    dsimp only [gensM, gens1]; rw [List.map_map]
    apply List.map_congr_left; intro z _; exact S.trans_comp h0M hM1 z
  have hlen1 : gens1.length = gens.length := by
    have := congrArg List.length hgens1_map; rw [List.length_map] at this; exact this
  -- Smoothness at i1
  have hSmooth_i1 : ZariskiJacobianSmooth (S.ring i1) m (DS.derivAt i1) gens1 := by
    refine ⟨s, fun α => (S.trans hM1).toFun (hM α), fun α => (S.trans hM1).toFun (uM α), N,
      fun α b c => (S.trans hM1).toFun (M0 α b ⟨c.val, hlen1 ▸ c.isLt⟩), ?_, ?_⟩
    · have hmap := inFGIdeal_map (S.trans hp1) hpart_ip
      have hlist : (gens0.map (S.trans h0p).toFun).map (S.trans hp1).toFun = gens1 := by
        dsimp only [gens1]; rw [List.map_map]
        apply List.map_congr_left; intro z _; exact S.trans_comp h0p hp1 z
      rw [hlist, S.trans_comp hMp hp1] at hmap
      dsimp only [partRes] at hmap
      rw [(S.trans hM1).map_add, hom_map_neg, (S.trans hM1).map_one, hom_map_ringSum] at hmap
      have hsum : (fun α => (S.trans hM1).toFun ((S.ring iM).mul (uM α) (hM α))) =
          (fun α => (S.ring i1).mul ((S.trans hM1).toFun (uM α)) ((S.trans hM1).toFun (hM α))) :=
        funext fun α => (S.trans hM1).map_mul (uM α) (hM α)
      rw [hsum] at hmap
      exact hmap
    · intro α a c
      let a' : Fin gens.length := ⟨a.val, hlen1 ▸ a.isLt⟩
      let c' : Fin gens.length := ⟨c.val, hlen1 ▸ c.isLt⟩
      have hji := hjac_i1 α a' c'
      rw [S.trans_comp hMp hp1] at hji
      dsimp only [jacRes] at hji
      rw [(S.trans hM1).map_add, hom_map_neg, hom_map_ringSum] at hji
      have hget : (S.trans hM1).toFun (gensM.get ⟨a.val, hlenM.symm ▸ a'.isLt⟩) = gens1.get a := by
        rw [← list_get_map (S.trans hM1).toFun gensM ⟨a.val, hlenM.symm ▸ a'.isLt⟩]
        exact list_get_eq hgens1_M _ _ rfl
      have hsum : (fun b => (S.trans hM1).toFun ((S.ring iM).mul
            ((DS.derivAt iM b).toFun (gensM.get ⟨a.val, hlenM.symm ▸ a'.isLt⟩)) (M0 α b c'))) =
          (fun b => (S.ring i1).mul ((DS.derivAt i1 b).toFun (gens1.get a)) ((S.trans hM1).toFun (M0 α b c'))) := by
        funext b
        rw [(S.trans hM1).map_mul, ← DS.comm_trans hM1 b, hget]
      rw [hsum] at hji
      have hif : (S.trans hM1).toFun (if a'.val = c'.val then ringPow (S.ring iM) (hM α) (N α) else (S.ring iM).zero) =
          (if a.val = c.val then ringPow (S.ring i1) ((S.trans hM1).toFun (hM α)) (N α) else (S.ring i1).zero) := by
        change (S.trans hM1).toFun (if a.val = c.val then ringPow (S.ring iM) (hM α) (N α) else (S.ring iM).zero) = _
        split
        · exact hom_map_ringPow (S.trans hM1) (hM α) (N α)
        · exact (S.trans hM1).map_zero
      rw [hif] at hji
      exact hji
  refine ⟨i1, gens1, hgens1_map, ?_, ?_⟩
  · intro i h1i
    exact smooth_pushforward (S.trans h1i) m (DS.derivAt i1) (DS.derivAt i)
      (fun b x => DS.comm_trans h1i b x) gens1 hSmooth_i1
  · rcases part2_quot_colimit S A inMap gens I Q proj hColim hI hQuot (J.le_refl i1) gens1 hgens1_map with
      ⟨QS, qProj, qIn, hQ, hcomm, hC⟩
    exact ⟨QS, qProj, qIn, hQ, hcomm, hC⟩

/-! ## Section 6: Concrete Non-Vacuous Realization `Z[[t]] / (t)` -/

private def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n f + f n

private theorem intSum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k : Nat, k < n → f k = g k) : intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      dsimp only [intSum]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem intSum_add (n : Nat) (f g : Nat → Int) :
    intSum n (fun k => f k + g k) = intSum n f + intSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      dsimp only [intSum]
      rw [ih]; omega

private theorem intSum_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    c * intSum n f = intSum n (fun k => c * f k) := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ m ih =>
      dsimp only [intSum]
      rw [Int.mul_add, ih]

private theorem intSum_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
    intSum n f * c = intSum n (fun k => f k * c) := by
  induction n with
  | zero => exact Int.zero_mul c
  | succ m ih =>
      dsimp only [intSum]
      rw [Int.add_mul, ih]

private theorem intSum_zero (n : Nat) : intSum n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      dsimp only [intSum]; rw [ih]; rfl

private theorem intSum_shift (n : Nat) (f : Nat → Int) :
    intSum (n + 1) f = f 0 + intSum n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
      dsimp only [intSum]; omega
  | succ m ih =>
      change intSum (m + 1) f + f (m + 1) = f 0 + (intSum m (fun k => f (k + 1)) + f (m + 1))
      rw [ih]; omega

private theorem intSum_rev (n : Nat) (f : Nat → Int) :
    intSum (n + 1) (fun k => f (n - k)) = intSum (n + 1) f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [intSum_shift]
      have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
      rw [h0]
      have htail : intSum (m + 1) (fun k => f (m + 1 - (k + 1))) = intSum (m + 1) (fun k => f (m - k)) := by
        apply intSum_congr
        intro k _
        congr 1; omega
      rw [htail, ih]
      dsimp only [intSum]; omega

private theorem intSum_swap_tri (n : Nat) (F : Nat → Nat → Int) :
    intSum (n + 1) (fun i => intSum (n - i + 1) (fun j => F i j)) =
    intSum (n + 1) (fun k => intSum (k + 1) (fun i => F i (k - i))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hL : intSum (m + 2) (fun i => intSum (m + 1 - i + 1) (fun j => F i j)) =
          intSum (m + 1) (fun i => intSum (m - i + 1) (fun j => F i j)) +
          intSum (m + 2) (fun i => F i (m + 1 - i)) := by
        have hsplit : intSum (m + 1) (fun i => intSum (m + 1 - i + 1) (fun j => F i j)) =
            intSum (m + 1) (fun i => intSum (m - i + 1) (fun j => F i j)) +
            intSum (m + 1) (fun i => F i (m + 1 - i)) := by
          rw [← intSum_add]
          apply intSum_congr
          intro i hi
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub]
          rfl
        change intSum (m + 1) (fun i => intSum (m + 1 - i + 1) (fun j => F i j)) +
            intSum (m + 1 - (m + 1) + 1) (fun j => F (m + 1) j) = _
        rw [hsplit]
        have hz : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
        simp only [hz, intSum, Int.zero_add]
        omega
      rw [hL, ih]
      rfl

private def fpsMulInt (f g : Nat → Int) : Nat → Int :=
  fun n => intSum (n + 1) (fun i => f i * g (n - i))

private def fpsIntRing : CRing where
  Carrier := Nat → Int
  zero := fun _ => 0
  one := fun n => match n with | 0 => 1 | _ + 1 => 0
  add := fun f g n => f n + g n
  neg := fun f n => -f n
  mul := fpsMulInt
  add_assoc := fun a b c => funext fun n => Int.add_assoc (a n) (b n) (c n)
  add_comm := fun a b => funext fun n => Int.add_comm (a n) (b n)
  zero_add := fun a => funext fun n => Int.zero_add (a n)
  neg_add := fun a => funext fun n => Int.add_left_neg (a n)
  mul_assoc := fun a b c => funext fun n => by
    dsimp only [fpsMulInt]
    have hL : intSum (n + 1) (fun k => intSum (k + 1) (fun i => a i * b (k - i)) * c (n - k)) =
        intSum (n + 1) (fun k => intSum (k + 1) (fun i => a i * (b (k - i) * c (n - k)))) := by
      apply intSum_congr; intro k _
      rw [intSum_mul_right]
      apply intSum_congr; intro i _; exact Int.mul_assoc _ _ _
    have hR : intSum (n + 1) (fun i => a i * intSum (n - i + 1) (fun j => b j * c (n - i - j))) =
        intSum (n + 1) (fun i => intSum (n - i + 1) (fun j => a i * (b j * c (n - i - j)))) := by
      apply intSum_congr; intro i _; exact intSum_mul_left _ _ _
    rw [hL, hR, intSum_swap_tri]
    apply intSum_congr; intro k hk
    apply intSum_congr; intro i hi
    have hsub : n - i - (k - i) = n - k := by omega
    rw [hsub]
  mul_comm := fun a b => funext fun n => by
    dsimp only [fpsMulInt]
    rw [← intSum_rev n (fun i => b i * a (n - i))]
    apply intSum_congr; intro i hi
    have hsub : n - (n - i) = i := by omega
    rw [hsub, Int.mul_comm]
  one_mul := fun a => funext fun n => by
    dsimp only [fpsMulInt]
    rw [intSum_shift]
    have h0 : (1 : Int) * a (n - 0) = a n := by rw [Nat.sub_zero, Int.one_mul]
    rw [h0]
    have htail : intSum n (fun k => (0 : Int) * a (n - (k + 1))) = 0 := by
      rw [intSum_congr n _ (fun _ => (0 : Int)) (fun k _ => Int.zero_mul _), intSum_zero]
    rw [htail, Int.add_zero]
  left_distrib := fun a b c => funext fun n => by
    dsimp only [fpsMulInt]
    rw [← intSum_add]
    apply intSum_congr; intro i _
    exact Int.mul_add (a i) (b (n - i)) (c (n - i))

private def fpsDerivInt : RingDeriv fpsIntRing where
  toFun := fun f n => ((n + 1 : Nat) : Int) * f (n + 1)
  map_add := fun a b => funext fun n => Int.mul_add ((n + 1 : Nat) : Int) (a (n + 1)) (b (n + 1))
  leibniz := fun a b => funext fun n => by
    dsimp only [fpsIntRing, fpsMulInt]
    rw [intSum_mul_left]
    have hsplit : intSum (n + 2) (fun i => ((n + 1 : Nat) : Int) * (a i * b (n + 1 - i))) =
        intSum (n + 2) (fun i => (i : Int) * a i * b (n + 1 - i) +
                                  a i * (((n + 1 - i : Nat) : Int) * b (n + 1 - i))) := by
      apply intSum_congr; intro i hi
      have hnat : ((n + 1 : Nat) : Int) = (i : Int) + ((n + 1 - i : Nat) : Int) := by omega
      rw [hnat, Int.add_mul, ← Int.mul_assoc (i : Int), ← Int.mul_assoc ((n + 1 - i : Nat) : Int),
          Int.mul_comm ((n + 1 - i : Nat) : Int) (a i), Int.mul_assoc (a i)]
    rw [hsplit, intSum_add]
    have h1 : intSum (n + 2) (fun i => (i : Int) * a i * b (n + 1 - i)) =
        intSum (n + 1) (fun j => ((j + 1 : Nat) : Int) * a (j + 1) * b (n - j)) := by
      rw [intSum_shift]
      have hz : ((0 : Nat) : Int) * a 0 * b (n + 1 - 0) = 0 := by simp
      rw [hz, Int.zero_add]
      apply intSum_congr; intro j _
      have hs : n + 1 - (j + 1) = n - j := by omega
      rw [hs]
    have h2 : intSum (n + 2) (fun i => a i * (((n + 1 - i : Nat) : Int) * b (n + 1 - i))) =
        intSum (n + 1) (fun i => a i * (((n - i + 1 : Nat) : Int) * b (n - i + 1))) := by
      change intSum (n + 1) (fun i => a i * (((n + 1 - i : Nat) : Int) * b (n + 1 - i))) +
          a (n + 1) * (((n + 1 - (n + 1) : Nat) : Int) * b (n + 1 - (n + 1))) = _
      have hz : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
      rw [hz]; simp only [Int.ofNat_zero, Int.zero_mul, Int.mul_zero, Int.add_zero]
      apply intSum_congr; intro i hi
      have hs : n + 1 - i = n - i + 1 := by omega
      rw [hs]
    rw [h1, h2, Int.add_comm]

private def fpsTInt : fpsIntRing.Carrier := fun n => match n with | 1 => 1 | _ => 0

private def idHom (R : CRing) : CRingHom R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private theorem part4_concrete_witness :
    ∃ (S : DirectedRingSys natDirectedPoset)
      (A : CRing) (inMap : ∀ i : Nat, CRingHom (S.ring i) A)
      (DS : CompatDerivSys S A inMap 1)
      (g : A.Carrier),
      IsColimitRing S A inMap ∧
      g ≠ A.zero ∧
      ZariskiJacobianSmooth A 1 DS.derivLim [g] := by
  let S : DirectedRingSys natDirectedPoset :=
    { ring := fun _ => fpsIntRing
      trans := fun _ => idHom fpsIntRing
      trans_id := fun _ _ => rfl
      trans_comp := fun _ _ _ => rfl }
  let inMap : ∀ i : Nat, CRingHom (S.ring i) fpsIntRing := fun _ => idHom fpsIntRing
  let DS : CompatDerivSys S fpsIntRing inMap 1 :=
    { derivAt := fun _ _ => fpsDerivInt
      derivLim := fun _ => fpsDerivInt
      comm_trans := fun _ _ _ => rfl
      comm_in := fun _ _ _ => rfl }
  refine ⟨S, fpsIntRing, inMap, DS, fpsTInt, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ => rfl, fun a => ⟨(0 : Nat), a, rfl⟩, fun {i j} x y h =>
      ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j, h⟩⟩
  · intro h
    have h1 := congrFun h 1
    exact nomatch h1
  · refine ⟨1, fun _ => fpsIntRing.one, fun _ => fpsIntRing.one, fun _ => 0,
      fun _ _ _ => fpsIntRing.one, ?_, ?_⟩
    · have h0 : fpsIntRing.add
          (ringSum fpsIntRing 1 (fun _ => fpsIntRing.mul fpsIntRing.one fpsIntRing.one))
          (fpsIntRing.neg fpsIntRing.one) = fpsIntRing.zero := by
        dsimp only [ringSum]
        rw [fpsIntRing.zero_add, fpsIntRing.one_mul, ring_add_neg]
      rw [h0]; exact InFGIdeal.zero
    · intro _ a c
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
      have hc : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
      subst ha; subst hc
      have hdt : fpsDerivInt.toFun fpsTInt = fpsIntRing.one := by
        funext n
        cases n with
        | zero => rfl
        | succ k =>
            dsimp only [fpsDerivInt, fpsTInt, fpsIntRing]
            exact Int.mul_zero _
      have h0 : fpsIntRing.add
          (ringSum fpsIntRing 1 (fun _ => fpsIntRing.mul (fpsDerivInt.toFun fpsTInt) fpsIntRing.one))
          (fpsIntRing.neg (if (0 : Nat) = 0 then ringPow fpsIntRing fpsIntRing.one 0 else fpsIntRing.zero)) =
          fpsIntRing.zero := by
        dsimp only [ringSum, ringPow]
        rw [hdt, if_pos rfl, fpsIntRing.zero_add, fpsIntRing.one_mul, ring_add_neg]
      dsimp only [DS, List.get]
      rw [h0]; exact InFGIdeal.zero

end OMA.P_mo_495667

theorem OMA.solution : type_of% @OMA.S_mo_495667.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro R gens
    exact ⟨OMA.P_mo_495667.fgIdeal R gens, fun _ => Iff.rfl⟩
  · intro R I
    refine ⟨OMA.P_mo_495667.quotRing R I, OMA.P_mo_495667.quotProj R I,
      OMA.P_mo_495667.quotRing_isQuot R I, ?_⟩
    intro T f hker
    refine ⟨OMA.P_mo_495667.quotRingLift I f hker, fun _ => rfl, ?_⟩
    intro g' hg' q
    induction q using Quot.ind with | _ r =>
    exact hg' r
  · intro _ S
    refine ⟨OMA.P_mo_495667.colimRing S, OMA.P_mo_495667.colimIn S,
      OMA.P_mo_495667.colimRing_isColim S, ?_⟩
    intro T f hcompat
    refine ⟨OMA.P_mo_495667.colimRingLift S T f hcompat, fun _ _ => rfl, ?_⟩
    intro g' hg' a
    induction a using Quot.ind with | _ p =>
    exact hg' p.1 p.2
  · intro _ S A inMap gens I Q proj hColim hI hQuot
    rcases OMA.P_mo_495667.lift_list hColim gens with ⟨i0, gens0, hgens0⟩
    refine ⟨i0, gens0, hgens0, fun i1 h01 =>
      OMA.P_mo_495667.part2_quot_colimit S A inMap gens I Q proj hColim hI hQuot h01 gens0 hgens0⟩
  · intro _ S A inMap m DS gens I Q proj hColim hI hQuot hSmooth
    exact OMA.P_mo_495667.part3_smooth_descent S A inMap m DS gens I Q proj hColim hI hQuot hSmooth
  · exact OMA.P_mo_495667.part4_concrete_witness
