import OMAStatements.S_mo_405574
import Mathlib.Init

open OMA.S_mo_405574

/-!
First-principles proof of MathOverflow 405574 (zero Classical.choice):
1. For every ordered field F and every smooth projective threefold X over F,
   we prove ker_L = ker(ch), no numerically trivial class has nontrivial Chern
   character, and ch descends injectively to N(X) = K(X) / ker_L.
2. We construct the exact ordered field RatQ of rational numbers and the
   non-degenerate Picard-rank-3 threefold X = P^1 x P^1 x P^1 over RatQ with
   explicit primitive rank-0 class E0 = [O(1,0,0)] - [O(0,1,0)].
-/

namespace OMA.P_mo_405574

/-! ### Section 1: OrderedField arithmetic -/

private theorem add_zero (F : OrderedField) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_neg_cancel (F : OrderedField) (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private theorem add_left_cancel (F : OrderedField) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  calc
    b = F.add F.zero b := (F.zero_add b).symm
    _ = F.add (F.add (F.neg a) a) b := by rw [F.neg_add_cancel]
    _ = F.add (F.neg a) (F.add a b) := F.add_assoc _ _ _
    _ = F.add (F.neg a) (F.add a c) := by rw [h]
    _ = F.add (F.add (F.neg a) a) c := (F.add_assoc _ _ _).symm
    _ = F.add F.zero c := by rw [F.neg_add_cancel]
    _ = c := F.zero_add c

private theorem eq_of_add_neg_eq_zero (F : OrderedField) {a b : F.Carrier}
    (h : F.add a (F.neg b) = F.zero) : a = b := by
  apply add_left_cancel F (a := F.neg b)
  rw [F.add_comm (F.neg b) a, h, F.neg_add_cancel]

private theorem neg_zero (F : OrderedField) : F.neg F.zero = F.zero := by
  apply add_left_cancel F (a := F.zero)
  rw [add_neg_cancel, add_zero]

private theorem neg_eq_zero_iff (F : OrderedField) {a : F.Carrier} :
    F.neg a = F.zero ↔ a = F.zero := by
  constructor
  · intro h
    apply add_left_cancel F (a := F.neg a)
    rw [F.neg_add_cancel, h, add_zero]
  · intro h; rw [h, neg_zero]

private theorem mul_one (F : OrderedField) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (F : OrderedField) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem mul_zero (F : OrderedField) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  apply add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, add_zero, add_zero]

private theorem zero_mul (F : OrderedField) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem neg_mul (F : OrderedField) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply add_left_cancel F (a := F.mul a b)
  rw [← right_distrib, add_neg_cancel, zero_mul, add_neg_cancel]

private theorem mul_neg (F : OrderedField) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

private theorem neg_neg (F : OrderedField) (a : F.Carrier) : F.neg (F.neg a) = a := by
  apply add_left_cancel F (a := F.neg a)
  rw [add_neg_cancel, F.neg_add_cancel]

private theorem neg_add (F : OrderedField) (a b : F.Carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply add_left_cancel F (a := F.add a b)
  rw [add_neg_cancel]
  calc
    F.zero = F.add F.zero F.zero := (add_zero F F.zero).symm
    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by rw [add_neg_cancel, add_neg_cancel]
    _ = F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
      rw [F.add_assoc, ← F.add_assoc (F.neg a) b (F.neg b), F.add_comm (F.neg a) b,
          F.add_assoc b (F.neg a) (F.neg b), ← F.add_assoc]

private theorem add_rearr (F : OrderedField) (a b c d : F.Carrier) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c,
      F.add_assoc c b d, ← F.add_assoc]

private theorem lt_irrefl (F : OrderedField) (a : F.Carrier) : ¬ F.lt a a :=
  fun h => F.lt_asymm h h

private theorem pos_ne_zero (F : OrderedField) {a : F.Carrier} (h : F.lt F.zero a) : a ≠ F.zero :=
  fun heq => lt_irrefl F F.zero (heq ▸ h)

private theorem eq_zero_of_mul_eq_zero_left (F : OrderedField) {a b : F.Carrier}
    (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero := by
  calc
    b = F.mul F.one b := (F.one_mul b).symm
    _ = F.mul (F.mul (F.inv a) a) b := by rw [F.inv_mul_cancel ha]
    _ = F.mul (F.inv a) (F.mul a b) := F.mul_assoc _ _ _
    _ = F.mul (F.inv a) F.zero := by rw [h]
    _ = F.zero := mul_zero F _

private theorem eq_zero_of_mul_eq_zero_right (F : OrderedField) {a b : F.Carrier}
    (hb : b ≠ F.zero) (h : F.mul a b = F.zero) : a = F.zero :=
  eq_zero_of_mul_eq_zero_left F hb (by rw [F.mul_comm, h])

private theorem add_pos (F : OrderedField) {a b : F.Carrier}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  have h1 : F.lt (F.add a F.zero) (F.add a b) := F.add_lt_add_left hb a
  rw [add_zero] at h1
  exact F.lt_trans ha h1

private theorem ofNat_1 (F : OrderedField) : F.ofNat 1 = F.one := by
  simp [OrderedField.ofNat, F.zero_add]

private theorem ofNat_2_eq (F : OrderedField) : F.ofNat 2 = F.add F.one F.one := by
  simp [OrderedField.ofNat, F.zero_add]

private theorem ofNat_2_pos (F : OrderedField) : F.lt F.zero (F.ofNat 2) := by
  rw [ofNat_2_eq]
  exact add_pos F F.zero_lt_one F.zero_lt_one

private theorem ofNat_2_ne_zero (F : OrderedField) : F.ofNat 2 ≠ F.zero :=
  pos_ne_zero F (ofNat_2_pos F)

private theorem ofNat_3_pos (F : OrderedField) : F.lt F.zero (F.ofNat 3) := by
  change F.lt F.zero (F.add (F.ofNat 2) F.one)
  exact add_pos F (ofNat_2_pos F) F.zero_lt_one

private theorem ofNat_6_eq (F : OrderedField) :
    F.ofNat 6 = F.mul (F.ofNat 2) (F.ofNat 3) := by
  change F.add (F.add (F.add (F.ofNat 3) F.one) F.one) F.one = F.mul (F.ofNat 2) (F.ofNat 3)
  rw [ofNat_2_eq, right_distrib, F.one_mul]
  change F.add (F.add (F.add (F.ofNat 3) F.one) F.one) F.one =
         F.add (F.ofNat 3) (F.add (F.add (F.add F.zero F.one) F.one) F.one)
  rw [F.zero_add, F.add_assoc (F.ofNat 3), F.add_assoc (F.ofNat 3), F.add_assoc F.one F.one F.one]

private theorem ofNat_6_pos (F : OrderedField) : F.lt F.zero (F.ofNat 6) := by
  rw [ofNat_6_eq]
  exact F.mul_pos (ofNat_2_pos F) (ofNat_3_pos F)

private theorem ofNat_6_ne_zero (F : OrderedField) : F.ofNat 6 ≠ F.zero :=
  pos_ne_zero F (ofNat_6_pos F)

private theorem inv_ne_zero (F : OrderedField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro h0
  have h1 := F.inv_mul_cancel ha
  rw [h0, zero_mul] at h1
  exact pos_ne_zero F F.zero_lt_one h1.symm

private theorem neg_lt_zero_of_pos (F : OrderedField) {a : F.Carrier}
    (ha : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h := F.add_lt_add_left ha (F.neg a)
  rw [add_zero, F.neg_add_cancel] at h
  exact h

private theorem zero_lt_neg_of_lt_zero (F : OrderedField) {a : F.Carrier}
    (ha : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h := F.add_lt_add_left ha (F.neg a)
  rw [F.neg_add_cancel, add_zero] at h
  exact h

private theorem zero_lt_sq_of_ne_zero (F : OrderedField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.lt F.zero (F.mul a a) := by
  rcases F.lt_trichotomy a F.zero with hneg | heq | hpos
  · have hp := zero_lt_neg_of_lt_zero F hneg
    have hsq := F.mul_pos hp hp
    rw [neg_mul, mul_neg, neg_neg] at hsq
    exact hsq
  · exact absurd heq ha
  · exact F.mul_pos hpos hpos

/-! ### Section 2: EvenCohomology3 and CohomClass lemmas -/

private theorem add2_zero {F : OrderedField} (H : EvenCohomology3 F) (x : H.H2) :
    H.add2 x H.zero2 = x := by
  rw [H.add2_comm, H.zero2_add]

private theorem add2_neg {F : OrderedField} (H : EvenCohomology3 F) (x : H.H2) :
    H.add2 x (H.neg2 x) = H.zero2 := by
  rw [H.add2_comm, H.neg2_add]

private theorem add2_left_cancel {F : OrderedField} (H : EvenCohomology3 F) {x y z : H.H2}
    (h : H.add2 x y = H.add2 x z) : y = z := by
  calc
    y = H.add2 H.zero2 y := (H.zero2_add y).symm
    _ = H.add2 (H.add2 (H.neg2 x) x) y := by rw [H.neg2_add]
    _ = H.add2 (H.neg2 x) (H.add2 x y) := H.add2_assoc _ _ _
    _ = H.add2 (H.neg2 x) (H.add2 x z) := by rw [h]
    _ = H.add2 (H.add2 (H.neg2 x) x) z := (H.add2_assoc _ _ _).symm
    _ = H.add2 H.zero2 z := by rw [H.neg2_add]
    _ = z := H.zero2_add z

private theorem eq_of_add2_neg_eq_zero {F : OrderedField} (H : EvenCohomology3 F) {x y : H.H2}
    (h : H.add2 x (H.neg2 y) = H.zero2) : x = y := by
  apply add2_left_cancel H (x := H.neg2 y)
  rw [H.add2_comm (H.neg2 y) x, h, H.neg2_add]

private theorem neg2_zero {F : OrderedField} (H : EvenCohomology3 F) :
    H.neg2 H.zero2 = H.zero2 := by
  apply add2_left_cancel H (x := H.zero2)
  rw [add2_neg, add2_zero]

private theorem neg2_eq_zero_iff {F : OrderedField} (H : EvenCohomology3 F) {x : H.H2} :
    H.neg2 x = H.zero2 ↔ x = H.zero2 := by
  constructor
  · intro h
    apply add2_left_cancel H (x := H.neg2 x)
    rw [H.neg2_add, h, add2_zero]
  · intro h; rw [h, neg2_zero]

private theorem add4_neg {F : OrderedField} (H : EvenCohomology3 F) (x : H.H4) :
    H.add4 x (H.neg4 x) = H.zero4 := by
  rw [H.add4_comm, H.neg4_add]

private theorem add4_left_cancel {F : OrderedField} (H : EvenCohomology3 F) {x y z : H.H4}
    (h : H.add4 x y = H.add4 x z) : y = z := by
  calc
    y = H.add4 H.zero4 y := (H.zero4_add y).symm
    _ = H.add4 (H.add4 (H.neg4 x) x) y := by rw [H.neg4_add]
    _ = H.add4 (H.neg4 x) (H.add4 x y) := H.add4_assoc _ _ _
    _ = H.add4 (H.neg4 x) (H.add4 x z) := by rw [h]
    _ = H.add4 (H.add4 (H.neg4 x) x) z := (H.add4_assoc _ _ _).symm
    _ = H.add4 H.zero4 z := by rw [H.neg4_add]
    _ = z := H.zero4_add z

private theorem eq_of_add4_neg_eq_zero {F : OrderedField} (H : EvenCohomology3 F) {x y : H.H4}
    (h : H.add4 x (H.neg4 y) = H.zero4) : x = y := by
  apply add4_left_cancel H (x := H.neg4 y)
  rw [H.add4_comm (H.neg4 y) x, h, H.neg4_add]

private theorem mul22_zero_left {F : OrderedField} (H : EvenCohomology3 F) (x : H.H2) :
    H.mul22 H.zero2 x = H.zero4 := by
  rw [← H.smul2_zero_scalar x, H.mul22_smul_left, H.smul4_zero_scalar]

private theorem mul22_zero_right {F : OrderedField} (H : EvenCohomology3 F) (x : H.H2) :
    H.mul22 x H.zero2 = H.zero4 := by
  rw [H.mul22_comm, mul22_zero_left]

private theorem mul22_add_right {F : OrderedField} (H : EvenCohomology3 F) (x y z : H.H2) :
    H.mul22 x (H.add2 y z) = H.add4 (H.mul22 x y) (H.mul22 x z) := by
  rw [H.mul22_comm, H.mul22_add_left, H.mul22_comm y x, H.mul22_comm z x]

private theorem mul22_smul_right {F : OrderedField} (H : EvenCohomology3 F)
    (c : F.Carrier) (x y : H.H2) : H.mul22 x (H.smul2 c y) = H.smul4 c (H.mul22 x y) := by
  rw [H.mul22_comm, H.mul22_smul_left, H.mul22_comm]

private theorem mul24_zero_left {F : OrderedField} (H : EvenCohomology3 F) (y : H.H4) :
    H.mul24 H.zero2 y = F.zero := by
  rw [← H.smul2_zero_scalar H.zero2, H.mul24_smul_left, zero_mul]

private theorem mul24_zero_right {F : OrderedField} (H : EvenCohomology3 F) (x : H.H2) :
    H.mul24 x H.zero4 = F.zero := by
  rw [← H.smul4_zero_scalar H.zero4, H.mul24_smul_right, zero_mul]

private theorem cohom_ext {F : OrderedField} {H : EvenCohomology3 F}
    {a b : CohomClass H}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) :
    a = b := by
  cases a; cases b; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

private theorem cohom_eq_of_add_neg_eq_zero {F : OrderedField} {H : EvenCohomology3 F}
    {a b : CohomClass H}
    (h : CohomClass.add a (CohomClass.neg b) = CohomClass.zero H) : a = b := by
  have h0 : F.add a.c0 (F.neg b.c0) = F.zero := congrArg CohomClass.c0 h
  have h1 : H.add2 a.c1 (H.neg2 b.c1) = H.zero2 := congrArg CohomClass.c1 h
  have h2 : H.add4 a.c2 (H.neg4 b.c2) = H.zero4 := congrArg CohomClass.c2 h
  have h3 : F.add a.c3 (F.neg b.c3) = F.zero := congrArg CohomClass.c3 h
  exact cohom_ext (eq_of_add_neg_eq_zero F h0) (eq_of_add2_neg_eq_zero H h1)
    (eq_of_add4_neg_eq_zero H h2) (eq_of_add_neg_eq_zero F h3)

private theorem cohom_add_neg_self {F : OrderedField} {H : EvenCohomology3 F}
    (a : CohomClass H) : CohomClass.add a (CohomClass.neg a) = CohomClass.zero H := by
  exact cohom_ext (add_neg_cancel F a.c0) (add2_neg H a.c1) (add4_neg H a.c2) (add_neg_cancel F a.c3)

private theorem cohom_zero_mul_c3 {F : OrderedField} {H : EvenCohomology3 F}
    (b c : CohomClass H) :
    (CohomClass.mul (CohomClass.mul (CohomClass.dual (CohomClass.zero H)) b) c).c3 = F.zero := by
  simp only [CohomClass.mul, CohomClass.dual, CohomClass.zero, neg2_zero, neg_zero,
    zero_mul, mul_zero, H.smul2_zero_scalar, H.smul2_zero_vec, H.smul4_zero_scalar,
    H.smul4_zero_vec, mul22_zero_left, mul24_zero_left, mul24_zero_right,
    H.zero2_add, H.zero4_add, F.zero_add]

private theorem add10_swap (F : OrderedField) (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : F.Carrier) :
    F.add (F.add t1 (F.add t2 t3))
      (F.add (F.add (F.add t4 t5) t6) (F.add (F.add t7 t8) (F.add t9 t10))) =
    F.add (F.add t7 (F.add t4 t8))
      (F.add (F.add (F.add t2 t5) t9) (F.add (F.add t1 t3) (F.add t6 t10))) := by
  have hb : ∀ u v w, F.add u (F.add v w) = F.add v (F.add u w) := fun u v w => by
    rw [← F.add_assoc, F.add_comm u v, F.add_assoc]
  have hL :
      F.add (F.add t1 (F.add t2 t3))
        (F.add (F.add (F.add t4 t5) t6) (F.add (F.add t7 t8) (F.add t9 t10))) =
      F.add (F.add (F.add t1 t3) (F.add t7 t8))
        (F.add (F.add t2 t6) (F.add (F.add t4 t9) (F.add t5 t10))) := by
    simp only [F.add_assoc]
    apply congrArg (F.add t1)
    rw [hb t2 t3]
    apply congrArg (F.add t3)
    rw [hb t6 t7, hb t5 t7, hb t4 t7, hb t2 t7]
    apply congrArg (F.add t7)
    rw [hb t6 t8, hb t5 t8, hb t4 t8, hb t2 t8]
    apply congrArg (F.add t8)
    apply congrArg (F.add t2)
    rw [hb t5 t6, hb t4 t6]
    apply congrArg (F.add t6)
    apply congrArg (F.add t4)
    rw [hb t5 t9]
  have hR :
      F.add (F.add t7 (F.add t4 t8))
        (F.add (F.add (F.add t2 t5) t9) (F.add (F.add t1 t3) (F.add t6 t10))) =
      F.add (F.add (F.add t1 t3) (F.add t7 t8))
        (F.add (F.add t2 t6) (F.add (F.add t4 t9) (F.add t5 t10))) := by
    rw [F.add_comm (F.add t1 t3) (F.add t7 t8)]
    simp only [F.add_assoc]
    apply congrArg (F.add t7)
    rw [hb t4 t8]
    apply congrArg (F.add t8)
    rw [hb t9 t1, hb t5 t1, hb t2 t1, hb t4 t1]
    apply congrArg (F.add t1)
    rw [hb t9 t3, hb t5 t3, hb t2 t3, hb t4 t3]
    apply congrArg (F.add t3)
    rw [hb t4 t2]
    apply congrArg (F.add t2)
    rw [hb t9 t6, hb t5 t6, hb t4 t6]
    apply congrArg (F.add t6)
    apply congrArg (F.add t4)
    rw [hb t5 t9]
  rw [hL, hR]

private theorem cohom_mul_assoc_comm_c3 {F : OrderedField} {H : EvenCohomology3 F}
    (a b c : CohomClass H) :
    (CohomClass.mul (CohomClass.mul a b) c).c3 =
    (CohomClass.mul (CohomClass.mul a c) b).c3 := by
  simp only [CohomClass.mul, H.mul24_add_left, H.mul24_add_right,
    H.mul24_smul_left, H.mul24_smul_right, F.left_distrib]
  have htri : H.mul24 c.c1 (H.mul22 a.c1 b.c1) = H.mul24 b.c1 (H.mul22 a.c1 c.c1) := by
    rw [H.mul24_mul22_comm c.c1 a.c1 b.c1, H.mul22_comm c.c1 b.c1,
        ← H.mul24_mul22_comm b.c1 a.c1 c.c1]
  have h0b3c0 : F.mul c.c0 (F.mul a.c0 b.c3) = F.mul (F.mul a.c0 c.c0) b.c3 := by
    rw [F.mul_comm c.c0 (F.mul a.c0 b.c3), F.mul_assoc, F.mul_comm b.c3 c.c0, ← F.mul_assoc]
  have h0c3b0 : F.mul b.c0 (F.mul a.c0 c.c3) = F.mul (F.mul a.c0 b.c0) c.c3 := by
    rw [F.mul_comm b.c0 (F.mul a.c0 c.c3), F.mul_assoc, F.mul_comm c.c3 b.c0, ← F.mul_assoc]
  have hba3c : F.mul c.c0 (F.mul b.c0 a.c3) = F.mul b.c0 (F.mul c.c0 a.c3) := by
    rw [← F.mul_assoc, F.mul_comm c.c0 b.c0, F.mul_assoc]
  rw [h0b3c0, h0c3b0, hba3c, htri]
  exact add10_swap F _ _ _ _ _ _ _ _ _ _

/-! ### Section 3: General Smooth Projective Threefold Theorem -/

private theorem Q_H_nondeg {F : OrderedField} (X : SmoothProjectiveThreefoldData F)
    {x : X.H.H2} (hx : X.NS x)
    (horth : ∀ D : X.H.H2, X.NS D → X.H.mul24 X.ample (X.H.mul22 x D) = F.zero) :
    x = X.H.zero2 := by
  have hperp : X.H.mul24 X.ample (X.H.mul22 X.ample x) = F.zero := by
    rw [X.H.mul22_comm]
    exact horth X.ample X.ample_mem
  have hself : X.H.mul24 X.ample (X.H.mul22 x x) = F.zero := horth x hx
  rcases X.hodge_index_neg_def x hx hperp with hneg | hzero
  · rw [hself] at hneg
    exact absurd hneg (lt_irrefl F F.zero)
  · exact hzero

private theorem rad_mul_exp2_zero {F : OrderedField} (X : SmoothProjectiveThreefoldData F)
    {E : X.K} (hE : X.inLeftRad E) {D : X.H.H2} (hD : X.NS D) :
    ∃ r : F.Carrier, r ≠ F.zero ∧
      ∀ m n : Int,
        (CohomClass.mul
          (CohomClass.mul (CohomClass.dual (X.ch E)) X.td)
          (CohomClass.exp2 X.H
            (X.H.add2 (X.H.smul2 (F.ofInt m) X.ample)
                      (X.H.smul2 (F.mul (F.ofInt n) r) D)))).c3 = F.zero := by
  rcases X.lineBundle_ch D hD with ⟨r, hr, hL⟩
  refine ⟨r, hr, fun m n => ?_⟩
  rcases hL m n with ⟨L, hchL⟩
  have hchi : X.chi E L = F.zero := hE L
  rw [X.hrr, hchL, cohom_mul_assoc_comm_c3] at hchi
  exact hchi

private theorem eval_exp2_m {F : OrderedField} (H : EvenCohomology3 F)
    (v : CohomClass H) (A : H.H2) (m : F.Carrier) :
    (CohomClass.mul v (CohomClass.exp2 H (H.smul2 m A))).c3 =
    F.add
      (F.add
        (F.mul m (F.mul m (F.mul m (F.mul v.c0 (F.mul (F.inv (F.ofNat 6)) (H.mul24 A (H.mul22 A A)))))))
        (F.mul m (F.mul m (F.mul (F.inv (F.ofNat 2)) (H.mul24 v.c1 (H.mul22 A A))))))
      (F.add (F.mul m (H.mul24 A v.c2)) v.c3) := by
  simp only [CohomClass.mul, CohomClass.exp2, H.mul22_smul_left, mul22_smul_right,
    H.mul24_smul_left, H.mul24_smul_right, F.one_mul]
  congr 1
  · congr 1
    · have hm : ∀ a b, F.mul a (F.mul m b) = F.mul m (F.mul a b) := fun a b => by
        rw [← F.mul_assoc, F.mul_comm a m, F.mul_assoc]
      rw [hm (F.inv (F.ofNat 6)), hm v.c0, hm (F.inv (F.ofNat 6)), hm v.c0,
          hm (F.inv (F.ofNat 6)), hm v.c0]
    · rw [← F.mul_assoc, F.mul_comm (F.inv (F.ofNat 2)) m, F.mul_assoc,
          ← F.mul_assoc (F.inv (F.ofNat 2)), F.mul_comm (F.inv (F.ofNat 2)) m, F.mul_assoc]

private theorem cubic_vanish_extract {F : OrderedField} (a3 a2 a1 a0 : F.Carrier)
    (h0 : a0 = F.zero)
    (h1 : F.add (F.add a3 a2) (F.add a1 a0) = F.zero)
    (hm1 : F.add (F.add (F.neg a3) a2) (F.add (F.neg a1) a0) = F.zero)
    (h2 : F.add
            (F.add (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) a3)))
                   (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) a2)))
            (F.add (F.mul (F.ofNat 2) a1) a0) = F.zero) :
    a3 = F.zero := by
  rw [h0, add_zero] at h1 hm1 h2
  have h2a2 : F.mul (F.ofNat 2) a2 = F.zero := by
    have hsum : F.add (F.add (F.add a3 a2) a1) (F.add (F.add (F.neg a3) a2) (F.neg a1)) = F.zero := by
      rw [h1, hm1, add_zero]
    have hrearr :
        F.add (F.add (F.add a3 a2) a1) (F.add (F.add (F.neg a3) a2) (F.neg a1)) =
        F.add a2 a2 := by
      have ha1 : F.add (F.add a3 a2) a1 = F.add (F.add a3 a1) a2 := by
        rw [F.add_assoc, F.add_comm a2 a1, ← F.add_assoc]
      have ha2 : F.add (F.add (F.neg a3) a2) (F.neg a1) = F.add (F.add (F.neg a3) (F.neg a1)) a2 := by
        rw [F.add_assoc, F.add_comm a2 (F.neg a1), ← F.add_assoc]
      rw [ha1, ha2, ← neg_add F a3 a1, add_rearr, add_neg_cancel, F.zero_add]
    rw [hrearr] at hsum
    rw [ofNat_2_eq, right_distrib, F.one_mul]
    exact hsum
  have ha2 : a2 = F.zero := eq_zero_of_mul_eq_zero_left F (ofNat_2_ne_zero F) h2a2
  rw [ha2, add_zero] at h1
  rw [ha2, mul_zero, mul_zero, add_zero] at h2
  have h2h1 : F.add (F.mul (F.ofNat 2) a3) (F.mul (F.ofNat 2) a1) = F.zero := by
    rw [← F.left_distrib, h1, mul_zero]
  have h6a3 : F.mul (F.ofNat 6) a3 = F.zero := by
    have hdiff : F.add (F.mul (F.ofNat 6) a3) (F.add (F.mul (F.ofNat 2) a3) (F.mul (F.ofNat 2) a1)) =
                 F.add (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) a3)))
                       (F.mul (F.ofNat 2) a1) := by
      rw [← F.add_assoc]
      congr 1
      rw [← right_distrib, ← F.mul_assoc, ← F.mul_assoc]
      congr 1
      rw [ofNat_6_eq]
      change F.add (F.mul (F.ofNat 2) (F.add (F.ofNat 2) F.one)) (F.ofNat 2) =
             F.mul (F.mul (F.ofNat 2) (F.ofNat 2)) (F.ofNat 2)
      rw [F.left_distrib, mul_one, F.add_assoc]
      have h22 : F.mul (F.ofNat 2) (F.ofNat 2) = F.add (F.ofNat 2) (F.ofNat 2) := by
        rw [ofNat_2_eq, right_distrib, F.one_mul, ← ofNat_2_eq]
      rw [← h22, ← F.one_mul (F.mul (F.ofNat 2) (F.ofNat 2)), ← right_distrib,
          ← ofNat_2_eq, F.mul_comm, F.one_mul]
    rw [h2h1, add_zero, h2] at hdiff
    exact hdiff
  exact eq_zero_of_mul_eq_zero_left F (ofNat_6_ne_zero F) h6a3

private theorem quad_cross_extract {F : OrderedField} (H : EvenCohomology3 F)
    (v : CohomClass H) (hv0 : v.c0 = F.zero) (hv3 : v.c3 = F.zero)
    (A B : H.H2)
    (h10 : (CohomClass.mul v (CohomClass.exp2 H A)).c3 = F.zero)
    (h01 : (CohomClass.mul v (CohomClass.exp2 H B)).c3 = F.zero)
    (h11 : (CohomClass.mul v (CohomClass.exp2 H (H.add2 A B))).c3 = F.zero) :
    H.mul24 v.c1 (H.mul22 A B) = F.zero := by
  simp only [CohomClass.mul, CohomClass.exp2, hv0, hv3, zero_mul,
    F.one_mul, F.zero_add, add_zero] at h10 h01 h11
  rw [H.mul22_add_left, mul22_add_right, mul22_add_right,
      H.mul24_smul_right, H.mul24_add_right, H.mul24_add_right, H.mul24_add_right,
      H.mul24_add_left, H.mul22_comm B A] at h11
  rw [H.mul24_smul_right] at h10 h01
  let pA := F.mul (F.inv (F.ofNat 2)) (H.mul24 v.c1 (H.mul22 A A))
  let pB := F.mul (F.inv (F.ofNat 2)) (H.mul24 v.c1 (H.mul22 B B))
  let qA := H.mul24 A v.c2
  let qB := H.mul24 B v.c2
  let cross := H.mul24 v.c1 (H.mul22 A B)
  have hexp :
      F.add (F.mul (F.inv (F.ofNat 2))
              (F.add (F.add (H.mul24 v.c1 (H.mul22 A A)) cross)
                     (F.add cross (H.mul24 v.c1 (H.mul22 B B)))))
            (F.add qA qB) =
      F.add (F.add (F.add pA qA) (F.add pB qB)) cross := by
    rw [F.left_distrib, F.left_distrib, F.left_distrib]
    have h2cross : F.add (F.mul (F.inv (F.ofNat 2)) cross) (F.mul (F.inv (F.ofNat 2)) cross) = cross := by
      rw [← F.left_distrib, ← F.one_mul cross, ← right_distrib, ← ofNat_2_eq,
          ← F.mul_assoc, F.inv_mul_cancel (ofNat_2_ne_zero F), F.one_mul]
    let hc := F.mul (F.inv (F.ofNat 2)) cross
    calc
      F.add (F.add (F.add pA hc) (F.add hc pB)) (F.add qA qB)
        = F.add (F.add (F.add pA pB) (F.add hc hc)) (F.add qA qB) := by
          congr 1
          rw [F.add_comm hc pB, add_rearr]
      _ = F.add (F.add (F.add pA pB) cross) (F.add qA qB) := by rw [h2cross]
      _ = F.add (F.add (F.add pA pB) (F.add qA qB)) cross := by
          rw [F.add_assoc, F.add_comm cross (F.add qA qB), ← F.add_assoc]
      _ = F.add (F.add (F.add pA qA) (F.add pB qB)) cross := by
          congr 1
          exact add_rearr F pA pB qA qB
  rw [hexp, h10, h01, add_zero, F.zero_add] at h11
  exact h11

private theorem rad_implies_ch_zero {F : OrderedField} (X : SmoothProjectiveThreefoldData F)
    {E : X.K} (hE : X.inLeftRad E) : X.ch E = CohomClass.zero X.H := by
  let v := CohomClass.mul (CohomClass.dual (X.ch E)) X.td
  rcases rad_mul_exp2_zero X hE X.NS_zero with ⟨_, _, hmn0⟩
  have hvan : ∀ m : Int,
      (CohomClass.mul v (CohomClass.exp2 X.H (X.H.smul2 (F.ofInt m) X.ample))).c3 = F.zero := by
    intro m
    have hm := hmn0 m 0
    have h0 : F.ofInt 0 = F.zero := rfl
    rw [h0, zero_mul, X.H.smul2_zero_scalar, add2_zero] at hm
    exact hm
  have hv3 : v.c3 = F.zero := by
    have h0 := hvan 0
    rw [eval_exp2_m] at h0
    have h0' : F.ofInt 0 = F.zero := rfl
    rw [h0', zero_mul, zero_mul, zero_mul, add_zero, F.zero_add, F.zero_add] at h0
    exact h0
  have hv0_term :
      F.mul v.c0 (F.mul (F.inv (F.ofNat 6)) (X.H.mul24 X.ample (X.H.mul22 X.ample X.ample))) =
      F.zero := by
    have h1 := hvan 1
    have hm1 := hvan (-1)
    have h2 := hvan 2
    rw [eval_exp2_m] at h1 hm1 h2
    have hof1 : F.ofInt 1 = F.one := ofNat_1 F
    have hofm1 : F.ofInt (-1) = F.neg F.one := by
      change F.neg (F.ofNat 1) = F.neg F.one; rw [ofNat_1]
    have hof2 : F.ofInt 2 = F.ofNat 2 := rfl
    rw [hof1, F.one_mul, F.one_mul, F.one_mul, F.one_mul, F.one_mul, F.one_mul] at h1
    rw [hofm1, neg_mul, F.one_mul, neg_mul, F.one_mul, neg_mul, F.one_mul, neg_neg,
        neg_mul, F.one_mul, neg_mul, F.one_mul, neg_neg, neg_mul, F.one_mul] at hm1
    rw [hof2] at h2
    exact cubic_vanish_extract _ _ _ _ hv3 h1 hm1 h2
  have h6H3_ne : F.mul (F.inv (F.ofNat 6)) (X.H.mul24 X.ample (X.H.mul22 X.ample X.ample)) ≠ F.zero := by
    intro h0
    have hcube := eq_zero_of_mul_eq_zero_left F (inv_ne_zero F (ofNat_6_ne_zero F)) h0
    exact pos_ne_zero F X.ample_cube_pos hcube
  have hv0 : v.c0 = F.zero := eq_zero_of_mul_eq_zero_right F h6H3_ne hv0_term
  have hch0 : (X.ch E).c0 = F.zero := by
    have hv0_def : v.c0 = F.mul (X.ch E).c0 X.td.c0 := rfl
    rw [X.td_c0, mul_one] at hv0_def
    rw [← hv0_def]
    exact hv0
  have hv1_eq : v.c1 = X.H.neg2 (X.ch E).c1 := by
    change X.H.add2 (X.H.smul2 (X.ch E).c0 X.td.c1) (X.H.smul2 X.td.c0 (X.H.neg2 (X.ch E).c1)) =
           X.H.neg2 (X.ch E).c1
    rw [hch0, X.H.smul2_zero_scalar, X.H.zero2_add, X.td_c0, X.H.smul2_one]
  have hv1_mem : X.NS v.c1 := by
    rw [hv1_eq]
    exact X.NS_neg (X.ch1_mem_NS E)
  have hv1_orth : ∀ D : X.H.H2, X.NS D → X.H.mul24 X.ample (X.H.mul22 v.c1 D) = F.zero := by
    intro D hD
    rcases rad_mul_exp2_zero X hE hD with ⟨r, hr, hmn⟩
    have h10 := hmn 1 0
    have h01 := hmn 0 1
    have h11 := hmn 1 1
    have hof0 : F.ofInt 0 = F.zero := rfl
    have hof1 : F.ofInt 1 = F.one := ofNat_1 F
    rw [hof1, hof0, X.H.smul2_one, zero_mul, X.H.smul2_zero_scalar, add2_zero] at h10
    rw [hof0, hof1, X.H.smul2_zero_scalar, X.H.zero2_add, F.one_mul] at h01
    rw [hof1, X.H.smul2_one, F.one_mul] at h11
    have hcross := quad_cross_extract X.H v hv0 hv3 X.ample (X.H.smul2 r D) h10 h01 h11
    rw [mul22_smul_right, X.H.mul24_smul_right] at hcross
    have h0 := eq_zero_of_mul_eq_zero_left F hr hcross
    rw [X.H.mul24_mul22_comm]
    exact h0
  have hv1 : v.c1 = X.H.zero2 := Q_H_nondeg X hv1_mem hv1_orth
  have hch1 : (X.ch E).c1 = X.H.zero2 := (neg2_eq_zero_iff X.H).mp (hv1_eq ▸ hv1)
  have hv2_eq : v.c2 = (X.ch E).c2 := by
    change X.H.add4
             (X.H.add4 (X.H.smul4 (X.ch E).c0 X.td.c2) (X.H.mul22 (X.H.neg2 (X.ch E).c1) X.td.c1))
             (X.H.smul4 X.td.c0 (X.ch E).c2) = (X.ch E).c2
    rw [hch0, hch1, neg2_zero, X.H.smul4_zero_scalar, mul22_zero_left,
        X.H.zero4_add, X.H.zero4_add, X.td_c0, X.H.smul4_one]
  have hv2_orth : ∀ D : X.H.H2, X.NS D → X.H.mul24 D v.c2 = F.zero := by
    intro D hD
    rcases rad_mul_exp2_zero X hE hD with ⟨r, hr, hmn⟩
    have h01 := hmn 0 1
    have hof0 : F.ofInt 0 = F.zero := rfl
    have hof1 : F.ofInt 1 = F.one := ofNat_1 F
    rw [hof0, hof1, X.H.smul2_zero_scalar, X.H.zero2_add, F.one_mul] at h01
    change (CohomClass.mul v (CohomClass.exp2 X.H (X.H.smul2 r D))).c3 = F.zero at h01
    have hexp : (CohomClass.mul v (CohomClass.exp2 X.H (X.H.smul2 r D))).c3 =
        F.mul r (X.H.mul24 D v.c2) := by
      simp only [CohomClass.mul, CohomClass.exp2, hv0, hv1, hv3, zero_mul,
        mul24_zero_left, F.one_mul, F.zero_add, add_zero, X.H.mul24_smul_left]
    rw [hexp] at h01
    exact eq_zero_of_mul_eq_zero_left F hr h01
  rcases X.ch2_in_lefschetz_NS E with ⟨w, hwNS, hwEq⟩
  have hw_orth : ∀ D : X.H.H2, X.NS D → X.H.mul24 X.ample (X.H.mul22 w D) = F.zero := by
    intro D hD
    have hDv2 := hv2_orth D hD
    rw [hv2_eq, hwEq] at hDv2
    rw [X.H.mul22_comm w D, X.H.mul24_mul22_comm X.ample D w]
    exact hDv2
  have hw0 : w = X.H.zero2 := Q_H_nondeg X hwNS hw_orth
  have hch2 : (X.ch E).c2 = X.H.zero4 := by
    rw [hwEq, hw0, mul22_zero_right]
  have hv3_eq : v.c3 = F.neg (X.ch E).c3 := by
    change F.add (F.add (F.mul (X.ch E).c0 X.td.c3) (X.H.mul24 (X.H.neg2 (X.ch E).c1) X.td.c2))
                 (F.add (X.H.mul24 X.td.c1 (X.ch E).c2) (F.mul X.td.c0 (F.neg (X.ch E).c3))) =
           F.neg (X.ch E).c3
    rw [hch0, hch1, hch2, neg2_zero, zero_mul, mul24_zero_left, mul24_zero_right,
        X.td_c0, F.one_mul, F.zero_add, F.zero_add, F.zero_add]
  have hch3 : (X.ch E).c3 = F.zero := (neg_eq_zero_iff F).mp (hv3_eq ▸ hv3)
  exact cohom_ext hch0 hch1 hch2 hch3

private theorem ch_zero_implies_rad {F : OrderedField} (X : SmoothProjectiveThreefoldData F)
    {E : X.K} (hch : X.ch E = CohomClass.zero X.H) : X.inLeftRad E := by
  intro G
  rw [X.hrr, hch]
  exact cohom_zero_mul_c3 (X.ch G) X.td

private theorem threefold_general_theorem (F : OrderedField) (X : SmoothProjectiveThreefoldData F) :
    (∀ E : X.K, X.inLeftRad E ↔ X.ch E = CohomClass.zero X.H) ∧
    (¬ ∃ E : X.K, X.inLeftRad E ∧ X.ch E ≠ CohomClass.zero X.H) ∧
    (∃ chN : NumGrothendieck X → CohomClass X.H,
      (∀ E : X.K, chN (Quot.mk _ E) = X.ch E) ∧
      (∀ a b : NumGrothendieck X, chN a = chN b → a = b)) := by
  have hiff : ∀ E : X.K, X.inLeftRad E ↔ X.ch E = CohomClass.zero X.H :=
    fun E => ⟨rad_implies_ch_zero X, ch_zero_implies_rad X⟩
  refine ⟨hiff, ?_, ?_⟩
  · rintro ⟨E, hrad, hne⟩
    exact hne ((hiff E).mp hrad)
  · have hresp : ∀ E1 E2 : X.K, X.numEquiv E1 E2 → X.ch E1 = X.ch E2 := by
      intro E1 E2 heq
      have h0 : X.ch (X.kAdd E1 (X.kNeg E2)) = CohomClass.zero X.H := (hiff _).mp heq
      rw [X.ch_add, X.ch_neg] at h0
      exact cohom_eq_of_add_neg_eq_zero h0
    refine ⟨Quot.lift X.ch hresp, fun _ => rfl, ?_⟩
    intro a b
    refine Quot.inductionOn a fun E1 => Quot.inductionOn b fun E2 hab => ?_
    change X.ch E1 = X.ch E2 at hab
    apply Quot.sound
    change X.inLeftRad (X.kAdd E1 (X.kNeg E2))
    apply (hiff _).mpr
    rw [X.ch_add, X.ch_neg, hab]
    exact cohom_add_neg_self (X.ch E2)

/-! ### Section 4: Exact OrderedField RatQ and Concrete Witness P^1 x P^1 x P^1 -/

private structure QFrac where
  num : Int
  den : Int
  den_pos : 0 < den

private def qEquiv (a b : QFrac) : Prop :=
  a.num * b.den = b.num * a.den

private def RatQCarrier : Type := Quot qEquiv

private def qMk (n d : Int) (hd : 0 < d) : RatQCarrier := Quot.mk qEquiv ⟨n, d, hd⟩

private def qZero : RatQCarrier := qMk 0 1 (by omega)
private def qOne : RatQCarrier := qMk 1 1 (by omega)

private def qAddFrac (a b : QFrac) : QFrac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def qNegFrac (a : QFrac) : QFrac :=
  ⟨-a.num, a.den, a.den_pos⟩

private def qMulFrac (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def qInvFrac (a : QFrac) : QFrac :=
  if hpos : 0 < a.num then ⟨a.den, a.num, hpos⟩
  else if hneg : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private def qLtFrac (a b : QFrac) : Prop :=
  a.num * b.den < b.num * a.den

private theorem int_mul4 (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]

private theorem qEquiv_refl (a : QFrac) : qEquiv a a := rfl

private theorem qEquiv_trans {a b c : QFrac} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
        rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by
        rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by
        rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private theorem qEquiv_symm {a b : QFrac} (h : qEquiv a b) : qEquiv b a := h.symm

private theorem qSound {a b : QFrac} (h : qEquiv a b) :
    Quot.mk qEquiv a = Quot.mk qEquiv b := Quot.sound h

private theorem qExact {a b : QFrac} (h : Quot.mk qEquiv a = Quot.mk qEquiv b) : qEquiv a b := by
  let f : RatQCarrier → Prop :=
    Quot.lift (fun y : QFrac => qEquiv a y)
      (fun _ _ hy => propext ⟨fun h1 => qEquiv_trans h1 hy, fun h2 => qEquiv_trans h2 (qEquiv_symm hy)⟩)
  have hfn : qEquiv a a = qEquiv a b := congrArg f h
  exact hfn ▸ qEquiv_refl a

private def qAdd : RatQCarrier → RatQCarrier → RatQCarrier :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk qEquiv (qAddFrac a b))
      (fun b1 b2 hb => qSound (by
        change (a.num * b1.den + b1.num * a.den) * (a.den * b2.den) =
               (a.num * b2.den + b2.num * a.den) * (a.den * b1.den)
        rw [Int.add_mul, Int.add_mul]
        congr 1
        · rw [int_mul4 a.num b1.den a.den b2.den, int_mul4 a.num b2.den a.den b1.den,
              Int.mul_comm b1.den b2.den]
        · rw [Int.mul_comm b1.num a.den, Int.mul_comm b2.num a.den,
              int_mul4 a.den b1.num a.den b2.den, int_mul4 a.den b2.num a.den b1.den, hb])))
    (fun a1 a2 ha => funext (Quot.ind (fun b => qSound (by
      change (a1.num * b.den + b.num * a1.den) * (a2.den * b.den) =
             (a2.num * b.den + b.num * a2.den) * (a1.den * b.den)
      rw [Int.add_mul, Int.add_mul]
      congr 1
      · rw [int_mul4 a1.num b.den a2.den b.den, int_mul4 a2.num b.den a1.den b.den, ha]
      · rw [Int.mul_comm a2.den b.den, Int.mul_comm a1.den b.den,
            int_mul4 b.num a1.den b.den a2.den, int_mul4 b.num a2.den b.den a1.den,
            Int.mul_comm a1.den a2.den]))))

private def qNeg : RatQCarrier → RatQCarrier :=
  Quot.lift (fun a => Quot.mk qEquiv (qNegFrac a))
    (fun a1 a2 ha => qSound (by
      change (-a1.num) * a2.den = (-a2.num) * a1.den
      rw [Int.neg_mul, Int.neg_mul, ha]))

private def qMul : RatQCarrier → RatQCarrier → RatQCarrier :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk qEquiv (qMulFrac a b))
      (fun b1 b2 hb => qSound (by
        change (a.num * b1.num) * (a.den * b2.den) = (a.num * b2.num) * (a.den * b1.den)
        rw [int_mul4 a.num b1.num a.den b2.den, int_mul4 a.num b2.num a.den b1.den, hb])))
    (fun a1 a2 ha => funext (Quot.ind (fun b => qSound (by
      change (a1.num * b.num) * (a2.den * b.den) = (a2.num * b.num) * (a1.den * b.den)
      rw [int_mul4 a1.num b.num a2.den b.den, int_mul4 a2.num b.num a1.den b.den, ha]))))

private def qInv : RatQCarrier → RatQCarrier :=
  Quot.lift (fun a => Quot.mk qEquiv (qInvFrac a))
    (fun a1 a2 ha => qSound (by
      have hd1 := a1.den_pos
      have hd2 := a2.den_pos
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      unfold qInvFrac
      by_cases hp1 : 0 < a1.num
      · have hp2 : 0 < a2.num := by
          have hmul : 0 < a2.num * a1.den := ha' ▸ Int.mul_pos hp1 hd2
          by_cases hpos : 0 < a2.num
          · exact hpos
          · have hle : a2.num ≤ 0 := by omega
            have hnp : a2.num * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
            omega
        simp only [hp1, hp2, dite_true]
        change a1.den * a2.num = a2.den * a1.num
        rw [Int.mul_comm a1.den a2.num, Int.mul_comm a2.den a1.num, ha']
      · by_cases hn1 : a1.num < 0
        · have hp2 : ¬ (0 < a2.num) := by
            intro hp2
            have h1 : a1.num * a2.den < 0 := Int.mul_neg_of_neg_of_pos hn1 hd2
            have h2 : 0 < a2.num * a1.den := Int.mul_pos hp2 hd1
            omega
          have hn2 : a2.num < 0 := by
            have h1 : a2.num * a1.den < 0 := ha' ▸ Int.mul_neg_of_neg_of_pos hn1 hd2
            by_cases hneg : a2.num < 0
            · exact hneg
            · have hge : 0 ≤ a2.num := by omega
              have hnn : 0 ≤ a2.num * a1.den := Int.mul_nonneg hge (by omega)
              omega
          simp only [hp1, hn1, hp2, hn2, dite_false, dite_true]
          change (-a1.den) * (-a2.num) = (-a2.den) * (-a1.num)
          rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a1.den a2.num,
              Int.mul_comm a2.den a1.num, ha']
        · have hz1 : a1.num = 0 := by omega
          have hz2 : a2.num = 0 := by
            rw [hz1, Int.zero_mul] at ha'
            rcases Int.mul_eq_zero.mp ha'.symm with h | h
            · exact h
            · omega
          have hp2 : ¬ (0 < a2.num) := by omega
          have hn2 : ¬ (a2.num < 0) := by omega
          simp only [hp1, hn1, hp2, hn2, dite_false]
          rfl))

private theorem qLtFrac_compat_right {a b1 b2 : QFrac} (hb : qEquiv b1 b2) :
    qLtFrac a b1 ↔ qLtFrac a b2 := by
  have hd1 := b1.den_pos
  have hd2 := b2.den_pos
  constructor <;> intro h
  · have hmul : (a.num * b1.den) * b2.den < (b1.num * a.den) * b2.den :=
      Int.mul_lt_mul_of_pos_right h hd2
    have hL : (a.num * b1.den) * b2.den = (a.num * b2.den) * b1.den := by
      rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, ← Int.mul_assoc]
    have hR : (b1.num * a.den) * b2.den = (b2.num * a.den) * b1.den := by
      calc
        b1.num * a.den * b2.den = (b1.num * b2.den) * a.den := by
          rw [Int.mul_assoc, Int.mul_comm a.den b2.den, ← Int.mul_assoc]
        _ = (b2.num * b1.den) * a.den := by rw [hb]
        _ = (b2.num * a.den) * b1.den := by
          rw [Int.mul_assoc, Int.mul_comm b1.den a.den, ← Int.mul_assoc]
    rw [hL, hR] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (by omega)
  · have hmul : (a.num * b2.den) * b1.den < (b2.num * a.den) * b1.den :=
      Int.mul_lt_mul_of_pos_right h hd1
    have hL : (a.num * b2.den) * b1.den = (a.num * b1.den) * b2.den := by
      rw [Int.mul_assoc, Int.mul_comm b2.den b1.den, ← Int.mul_assoc]
    have hR : (b2.num * a.den) * b1.den = (b1.num * a.den) * b2.den := by
      calc
        b2.num * a.den * b1.den = (b2.num * b1.den) * a.den := by
          rw [Int.mul_assoc, Int.mul_comm a.den b1.den, ← Int.mul_assoc]
        _ = (b1.num * b2.den) * a.den := by rw [hb]
        _ = (b1.num * a.den) * b2.den := by
          rw [Int.mul_assoc, Int.mul_comm b2.den a.den, ← Int.mul_assoc]
    rw [hL, hR] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (by omega)

private theorem qLtFrac_compat_left {a1 a2 b : QFrac} (ha : qEquiv a1 a2) :
    qLtFrac a1 b ↔ qLtFrac a2 b := by
  have hd1 := a1.den_pos
  have hd2 := a2.den_pos
  constructor <;> intro h
  · have hmul : (a1.num * b.den) * a2.den < (b.num * a1.den) * a2.den :=
      Int.mul_lt_mul_of_pos_right h hd2
    have hL : (a1.num * b.den) * a2.den = (a2.num * b.den) * a1.den := by
      calc
        a1.num * b.den * a2.den = (a1.num * a2.den) * b.den := by
          rw [Int.mul_assoc, Int.mul_comm b.den a2.den, ← Int.mul_assoc]
        _ = (a2.num * a1.den) * b.den := by rw [ha]
        _ = (a2.num * b.den) * a1.den := by
          rw [Int.mul_assoc, Int.mul_comm a1.den b.den, ← Int.mul_assoc]
    have hR : (b.num * a1.den) * a2.den = (b.num * a2.den) * a1.den := by
      rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, ← Int.mul_assoc]
    rw [hL, hR] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (by omega)
  · have hmul : (a2.num * b.den) * a1.den < (b.num * a2.den) * a1.den :=
      Int.mul_lt_mul_of_pos_right h hd1
    have hL : (a2.num * b.den) * a1.den = (a1.num * b.den) * a2.den := by
      calc
        a2.num * b.den * a1.den = (a2.num * a1.den) * b.den := by
          rw [Int.mul_assoc, Int.mul_comm b.den a1.den, ← Int.mul_assoc]
        _ = (a1.num * a2.den) * b.den := by rw [ha]
        _ = (a1.num * b.den) * a2.den := by
          rw [Int.mul_assoc, Int.mul_comm a2.den b.den, ← Int.mul_assoc]
    have hR : (b.num * a2.den) * a1.den = (b.num * a1.den) * a2.den := by
      rw [Int.mul_assoc, Int.mul_comm a2.den a1.den, ← Int.mul_assoc]
    rw [hL, hR] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (by omega)

private def qLt : RatQCarrier → RatQCarrier → Prop :=
  Quot.lift
    (fun a => Quot.lift (fun b => qLtFrac a b)
      (fun _ _ hb => propext (qLtFrac_compat_right hb)))
    (fun _ _ ha => funext (Quot.ind (fun _ => propext (qLtFrac_compat_left ha))))

private def RatQ : OrderedField where
  Carrier := RatQCarrier
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  lt := qLt
  add_comm := fun a b => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => qSound ?_
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    rw [Int.add_comm (x.num * y.den), Int.mul_comm y.den x.den]
  add_assoc := fun a b c => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => qSound ?_
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
           (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.den y.den z.den]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc x.num y.den z.den,
        Int.mul_assoc y.num x.den z.den, Int.mul_comm x.den z.den,
        ← Int.mul_assoc y.num z.den x.den, Int.add_assoc]
    congr 1
    congr 1
    rw [Int.mul_comm x.den y.den, ← Int.mul_assoc]
  zero_add := fun a => by
    refine Quot.inductionOn a fun x => qSound ?_
    change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    simp
  neg_add_cancel := fun a => by
    refine Quot.inductionOn a fun x => qSound ?_
    change ((-x.num) * x.den + x.num * x.den) * 1 = 0 * (x.den * x.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := fun a b => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => qSound ?_
    change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Int.mul_comm y.den x.den]
  mul_assoc := fun a b c => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => qSound ?_
    change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc x.den y.den z.den]
  one_mul := fun a => by
    refine Quot.inductionOn a fun x => qSound ?_
    change (1 * x.num) * x.den = x.num * (1 * x.den)
    simp
  left_distrib := fun a b c => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => qSound ?_
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
           ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · rw [← Int.mul_assoc x.num y.num z.den, Int.mul_assoc (x.num * y.num), Int.mul_assoc (x.num * y.num)]
      congr 1
      rw [Int.mul_comm (x.den * y.den) (x.den * z.den), ← Int.mul_assoc,
          Int.mul_comm z.den (x.den * z.den), Int.mul_assoc]
      congr 1
      rw [Int.mul_comm z.den (x.den * y.den), Int.mul_assoc]
    · rw [← Int.mul_assoc x.num z.num y.den, Int.mul_assoc (x.num * z.num), Int.mul_assoc (x.num * z.num)]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm y.den (x.den * y.den), Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm y.den x.den, Int.mul_assoc]
  inv_mul_cancel := fun {a} ha => by
    refine Quot.inductionOn a (fun x hx => qSound ?_) ha
    have hne : x.num ≠ 0 := by
      intro h0
      apply hx
      exact qSound (by change x.num * 1 = 0 * x.den; rw [h0]; simp)
    change (qInvFrac x).num * x.num * 1 = 1 * ((qInvFrac x).den * x.den)
    unfold qInvFrac
    by_cases hp : 0 < x.num
    · simp only [hp, dite_true]
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, dite_false, dite_true]
      rw [Int.mul_one, Int.one_mul, Int.neg_mul, Int.neg_mul, Int.mul_comm]
  zero_lt_one := by change (0 : Int) * 1 < 1 * 1; omega
  lt_asymm := fun {a b} => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y h1 h2 => ?_
    change x.num * y.den < y.num * x.den at h1
    change y.num * x.den < x.num * y.den at h2
    omega
  lt_trans := fun {a b c} => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z h1 h2 => ?_
    change x.num * y.den < y.num * x.den at h1
    change y.num * z.den < z.num * y.den at h2
    change x.num * z.den < z.num * x.den
    have m1 : (x.num * y.den) * z.den < (y.num * x.den) * z.den :=
      Int.mul_lt_mul_of_pos_right h1 z.den_pos
    have m2 : (y.num * z.den) * x.den < (z.num * y.den) * x.den :=
      Int.mul_lt_mul_of_pos_right h2 x.den_pos
    have eq1 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
    have m3 : (x.num * y.den) * z.den < (z.num * y.den) * x.den :=
      Int.lt_trans m1 (eq1 ▸ m2)
    have hL : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by
      rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
    have hR : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by
      rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
    rw [hL, hR] at m3
    exact Int.lt_of_mul_lt_mul_right m3 (by have := y.den_pos; omega)
  lt_trichotomy := fun a b => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
    by_cases h1 : x.num * y.den < y.num * x.den
    · exact Or.inl h1
    · by_cases h2 : y.num * x.den < x.num * y.den
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (qSound (by change x.num * y.den = y.num * x.den; omega)))
  add_lt_add_left := fun {a b} hab c => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c fun z h => ?_)) hab
    change x.num * y.den < y.num * x.den at h
    change (z.num * x.den + x.num * z.den) * (z.den * y.den) <
           (z.num * y.den + y.num * z.den) * (z.den * x.den)
    rw [Int.add_mul, Int.add_mul]
    have heq : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by
      rw [int_mul4 z.num x.den z.den y.den, int_mul4 z.num y.den z.den x.den, Int.mul_comm x.den y.den]
    rw [heq]
    have hpos : 0 < z.den * z.den := Int.mul_pos z.den_pos z.den_pos
    have hlt : (x.num * y.den) * (z.den * z.den) < (y.num * x.den) * (z.den * z.den) :=
      Int.mul_lt_mul_of_pos_right h hpos
    have hL : x.num * z.den * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by
      rw [Int.mul_comm z.den y.den, int_mul4 x.num z.den y.den z.den]
    have hR : y.num * z.den * (z.den * x.den) = (y.num * x.den) * (z.den * z.den) := by
      rw [Int.mul_comm z.den x.den, int_mul4 y.num z.den x.den z.den]
    rw [hL, hR]
    exact Int.add_lt_add_left hlt _
  mul_pos := fun {a b} => by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y hx hy => ?_
    change 0 * x.den < x.num * 1 at hx
    change 0 * y.den < y.num * 1 at hy
    change 0 * (x.den * y.den) < (x.num * y.num) * 1
    have hx' : 0 < x.num := by omega
    have hy' : 0 < y.num := by omega
    have hm := Int.mul_pos hx' hy'
    omega

private theorem ratQ_ofNat (n : Nat) :
    RatQ.ofNat n = qMk (Int.ofNat n) 1 (by omega) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change qAdd (RatQ.ofNat k) qOne = qMk (Int.ofNat (k + 1)) 1 (by omega)
    rw [ih]
    apply qSound
    change (Int.ofNat k * 1 + 1 * 1) * 1 = Int.ofNat (k + 1) * (1 * 1)
    simp only [Int.mul_one]
    rfl

private theorem ratQ_ofInt (z : Int) :
    RatQ.ofInt z = qMk z 1 (by omega) := by
  cases z with
  | ofNat n => exact ratQ_ofNat n
  | negSucc n =>
    change qNeg (RatQ.ofNat (n + 1)) = qMk (Int.negSucc n) 1 (by omega)
    rw [ratQ_ofNat]
    apply qSound
    change (-Int.ofNat (n + 1)) * 1 = Int.negSucc n * 1
    rfl

/-! ### Concrete Witness: X = P^1 x P^1 x P^1 over RatQ (Picard rank 3) -/

private abbrev Q3 := RatQ.Carrier × RatQ.Carrier × RatQ.Carrier

private def q3Zero : Q3 := (RatQ.zero, RatQ.zero, RatQ.zero)

private def q3Add (a b : Q3) : Q3 :=
  (RatQ.add a.1 b.1, RatQ.add a.2.1 b.2.1, RatQ.add a.2.2 b.2.2)

private def q3Neg (a : Q3) : Q3 :=
  (RatQ.neg a.1, RatQ.neg a.2.1, RatQ.neg a.2.2)

private def q3Smul (c : RatQ.Carrier) (a : Q3) : Q3 :=
  (RatQ.mul c a.1, RatQ.mul c a.2.1, RatQ.mul c a.2.2)

private def p111Mul22 (a b : Q3) : Q3 :=
  (RatQ.add (RatQ.mul a.2.1 b.2.2) (RatQ.mul a.2.2 b.2.1),
   RatQ.add (RatQ.mul a.1 b.2.2) (RatQ.mul a.2.2 b.1),
   RatQ.add (RatQ.mul a.1 b.2.1) (RatQ.mul a.2.1 b.1))

private def p111Mul24 (a u : Q3) : RatQ.Carrier :=
  RatQ.add (RatQ.add (RatQ.mul a.1 u.1) (RatQ.mul a.2.1 u.2.1)) (RatQ.mul a.2.2 u.2.2)

private theorem q3_ext {a b : Q3} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) :
    a = b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  simp only at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

private theorem p111_add6 (t1 t2 t3 t4 t5 t6 : RatQ.Carrier) :
    RatQ.add (RatQ.add (RatQ.add t3 t5) (RatQ.add t1 t6)) (RatQ.add t2 t4) =
    RatQ.add (RatQ.add (RatQ.add t1 t2) (RatQ.add t3 t4)) (RatQ.add t5 t6) := by
  have hb : ∀ u v w, RatQ.add u (RatQ.add v w) = RatQ.add v (RatQ.add u w) := fun u v w => by
    rw [← RatQ.add_assoc, RatQ.add_comm u v, RatQ.add_assoc]
  simp only [RatQ.add_assoc]
  rw [hb t5 t1, hb t3 t1]
  apply congrArg (RatQ.add t1)
  rw [hb t6 t2, hb t5 t2, hb t3 t2]
  apply congrArg (RatQ.add t2)
  apply congrArg (RatQ.add t3)
  rw [RatQ.add_comm t6 t4, hb t5 t4]

private def p111Cohom : EvenCohomology3 RatQ where
  H2 := Q3
  H4 := Q3
  zero2 := q3Zero
  add2 := q3Add
  neg2 := q3Neg
  smul2 := q3Smul
  zero4 := q3Zero
  add4 := q3Add
  neg4 := q3Neg
  smul4 := q3Smul
  mul22 := p111Mul22
  mul24 := p111Mul24
  add2_comm := fun x y => by simp only [q3Add, RatQ.add_comm]
  add2_assoc := fun x y z => by simp only [q3Add, RatQ.add_assoc]
  zero2_add := fun x => by simp only [q3Add, q3Zero, RatQ.zero_add]
  neg2_add := fun x => by simp only [q3Add, q3Neg, q3Zero, RatQ.neg_add_cancel]
  smul2_one := fun x => by simp only [q3Smul, RatQ.one_mul]
  smul2_zero_scalar := fun x => by simp only [q3Smul, q3Zero, zero_mul]
  smul2_zero_vec := fun c => by simp only [q3Smul, q3Zero, mul_zero]
  smul2_add := fun c x y => by simp only [q3Smul, q3Add, RatQ.left_distrib]
  add_smul2 := fun a b x => by simp only [q3Smul, q3Add, right_distrib]
  smul2_mul := fun a b x => by simp only [q3Smul, RatQ.mul_assoc]
  add4_comm := fun x y => by simp only [q3Add, RatQ.add_comm]
  add4_assoc := fun x y z => by simp only [q3Add, RatQ.add_assoc]
  zero4_add := fun x => by simp only [q3Add, q3Zero, RatQ.zero_add]
  neg4_add := fun x => by simp only [q3Add, q3Neg, q3Zero, RatQ.neg_add_cancel]
  smul4_one := fun x => by simp only [q3Smul, RatQ.one_mul]
  smul4_zero_scalar := fun x => by simp only [q3Smul, q3Zero, zero_mul]
  smul4_zero_vec := fun c => by simp only [q3Smul, q3Zero, mul_zero]
  smul4_add := fun c x y => by simp only [q3Smul, q3Add, RatQ.left_distrib]
  add_smul4 := fun a b x => by simp only [q3Smul, q3Add, right_distrib]
  smul4_mul := fun a b x => by simp only [q3Smul, RatQ.mul_assoc]
  mul22_comm := fun x y => by
    apply q3_ext
    · change RatQ.add (RatQ.mul x.2.1 y.2.2) (RatQ.mul x.2.2 y.2.1) =
             RatQ.add (RatQ.mul y.2.1 x.2.2) (RatQ.mul y.2.2 x.2.1)
      rw [RatQ.mul_comm x.2.1 y.2.2, RatQ.mul_comm x.2.2 y.2.1, RatQ.add_comm]
    · change RatQ.add (RatQ.mul x.1 y.2.2) (RatQ.mul x.2.2 y.1) =
             RatQ.add (RatQ.mul y.1 x.2.2) (RatQ.mul y.2.2 x.1)
      rw [RatQ.mul_comm x.1 y.2.2, RatQ.mul_comm x.2.2 y.1, RatQ.add_comm]
    · change RatQ.add (RatQ.mul x.1 y.2.1) (RatQ.mul x.2.1 y.1) =
             RatQ.add (RatQ.mul y.1 x.2.1) (RatQ.mul y.2.1 x.1)
      rw [RatQ.mul_comm x.1 y.2.1, RatQ.mul_comm x.2.1 y.1, RatQ.add_comm]
  mul22_add_left := fun x y z => by
    apply q3_ext
    · simp only [p111Mul22, q3Add, right_distrib]; exact add_rearr RatQ _ _ _ _
    · simp only [p111Mul22, q3Add, right_distrib]; exact add_rearr RatQ _ _ _ _
    · simp only [p111Mul22, q3Add, right_distrib]; exact add_rearr RatQ _ _ _ _
  mul22_smul_left := fun c x y => by
    simp only [p111Mul22, q3Smul, RatQ.left_distrib, RatQ.mul_assoc]
  mul24_add_left := fun x y z => by
    simp only [p111Mul24, q3Add, right_distrib]
    rw [add_rearr RatQ (RatQ.mul x.1 z.1) (RatQ.mul y.1 z.1),
        add_rearr RatQ (RatQ.add (RatQ.mul x.1 z.1) (RatQ.mul x.2.1 z.2.1))]
  mul24_add_right := fun x y z => by
    simp only [p111Mul24, q3Add, RatQ.left_distrib]
    rw [add_rearr RatQ (RatQ.mul x.1 y.1) (RatQ.mul x.1 z.1),
        add_rearr RatQ (RatQ.add (RatQ.mul x.1 y.1) (RatQ.mul x.2.1 y.2.1))]
  mul24_smul_left := fun c x y => by
    simp only [p111Mul24, q3Smul, RatQ.left_distrib, RatQ.mul_assoc]
  mul24_smul_right := fun c x y => by
    simp only [p111Mul24, q3Smul, RatQ.left_distrib]
    have hm : ∀ a b, RatQ.mul a (RatQ.mul c b) = RatQ.mul c (RatQ.mul a b) := fun a b => by
      rw [← RatQ.mul_assoc, RatQ.mul_comm a c, RatQ.mul_assoc]
    rw [hm, hm, hm]
  mul24_mul22_comm := fun x y z => by
    simp only [p111Mul24, p111Mul22, RatQ.left_distrib]
    have mc : ∀ a b c, RatQ.mul a (RatQ.mul b c) = RatQ.mul b (RatQ.mul a c) := fun a b c => by
      rw [← RatQ.mul_assoc, RatQ.mul_comm a b, RatQ.mul_assoc]
    rw [mc x.1 y.2.1 z.2.2, mc x.1 y.2.2 z.2.1, mc x.2.1 y.1 z.2.2,
        mc x.2.1 y.2.2 z.1, mc x.2.2 y.1 z.2.1, mc x.2.2 y.2.1 z.1]
    exact p111_add6 _ _ _ _ _ _

private abbrev P111K := Int × (Int × Int × Int) × (Int × Int × Int) × Int

private def p111KZero : P111K := (0, (0, 0, 0), (0, 0, 0), 0)

private def p111KAdd (a b : P111K) : P111K :=
  (a.1 + b.1,
   (a.2.1.1 + b.2.1.1, a.2.1.2.1 + b.2.1.2.1, a.2.1.2.2 + b.2.1.2.2),
   (a.2.2.1.1 + b.2.2.1.1, a.2.2.1.2.1 + b.2.2.1.2.1, a.2.2.1.2.2 + b.2.2.1.2.2),
   a.2.2.2 + b.2.2.2)

private def p111KNeg (a : P111K) : P111K :=
  (-a.1, (-a.2.1.1, -a.2.1.2.1, -a.2.1.2.2), (-a.2.2.1.1, -a.2.2.1.2.1, -a.2.2.1.2.2), -a.2.2.2)

private def p111Ch (e : P111K) : CohomClass p111Cohom where
  c0 := RatQ.ofInt e.1
  c1 := (RatQ.ofInt e.2.1.1, RatQ.ofInt e.2.1.2.1, RatQ.ofInt e.2.1.2.2)
  c2 := (RatQ.ofInt e.2.2.1.1, RatQ.ofInt e.2.2.1.2.1, RatQ.ofInt e.2.2.1.2.2)
  c3 := RatQ.ofInt e.2.2.2

private def p111Td : CohomClass p111Cohom where
  c0 := RatQ.one
  c1 := (RatQ.one, RatQ.one, RatQ.one)
  c2 := (RatQ.one, RatQ.one, RatQ.one)
  c3 := RatQ.one

private def p111Ample : Q3 := (RatQ.one, RatQ.one, RatQ.one)

private theorem ratQ_ofInt_add (a b : Int) :
    RatQ.ofInt (a + b) = RatQ.add (RatQ.ofInt a) (RatQ.ofInt b) := by
  rw [ratQ_ofInt, ratQ_ofInt, ratQ_ofInt]
  apply qSound
  change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
  omega

private theorem ratQ_ofInt_neg (a : Int) :
    RatQ.ofInt (-a) = RatQ.neg (RatQ.ofInt a) := by
  rw [ratQ_ofInt, ratQ_ofInt]
  apply qSound
  change (-a) * 1 = (-a) * 1
  rfl

private theorem ratQ_ofInt_mul (a b : Int) :
    RatQ.ofInt (a * b) = RatQ.mul (RatQ.ofInt a) (RatQ.ofInt b) := by
  rw [ratQ_ofInt, ratQ_ofInt, ratQ_ofInt]
  apply qSound
  change (a * b) * (1 * 1) = (a * b) * 1
  simp

private theorem p111_exp2_int (a b c : Int) :
    p111Ch (1, (a, b, c), (b * c, a * c, a * b), a * b * c) =
    CohomClass.exp2 p111Cohom (RatQ.ofInt a, RatQ.ofInt b, RatQ.ofInt c) := by
  have h2 : RatQ.mul (RatQ.inv (RatQ.ofNat 2)) (RatQ.ofNat 2) = RatQ.one :=
    RatQ.inv_mul_cancel (ofNat_2_ne_zero RatQ)
  have h6 : RatQ.mul (RatQ.inv (RatQ.ofNat 6)) (RatQ.ofNat 6) = RatQ.one :=
    RatQ.inv_mul_cancel (ofNat_6_ne_zero RatQ)
  have hhalf : ∀ x : RatQ.Carrier, RatQ.mul (RatQ.inv (RatQ.ofNat 2)) (RatQ.add x x) = x := fun x => by
    rw [← RatQ.one_mul x, ← right_distrib, ← ofNat_2_eq, ← RatQ.mul_assoc, h2, RatQ.one_mul]
  apply cohom_ext
  · exact ofNat_1 RatQ
  · rfl
  · apply q3_ext
    · change RatQ.ofInt (b * c) =
        RatQ.mul (RatQ.inv (RatQ.ofNat 2)) (RatQ.add (RatQ.mul (RatQ.ofInt b) (RatQ.ofInt c)) (RatQ.mul (RatQ.ofInt c) (RatQ.ofInt b)))
      rw [ratQ_ofInt_mul, RatQ.mul_comm (RatQ.ofInt c) (RatQ.ofInt b), hhalf]
    · change RatQ.ofInt (a * c) =
        RatQ.mul (RatQ.inv (RatQ.ofNat 2)) (RatQ.add (RatQ.mul (RatQ.ofInt a) (RatQ.ofInt c)) (RatQ.mul (RatQ.ofInt c) (RatQ.ofInt a)))
      rw [ratQ_ofInt_mul, RatQ.mul_comm (RatQ.ofInt c) (RatQ.ofInt a), hhalf]
    · change RatQ.ofInt (a * b) =
        RatQ.mul (RatQ.inv (RatQ.ofNat 2)) (RatQ.add (RatQ.mul (RatQ.ofInt a) (RatQ.ofInt b)) (RatQ.mul (RatQ.ofInt b) (RatQ.ofInt a)))
      rw [ratQ_ofInt_mul, RatQ.mul_comm (RatQ.ofInt b) (RatQ.ofInt a), hhalf]
  · simp only [p111Ch, CohomClass.exp2, p111Cohom, p111Mul24, p111Mul22]
    rw [ratQ_ofInt_mul, ratQ_ofInt_mul]
    let qa := RatQ.ofInt a
    let qb := RatQ.ofInt b
    let qc := RatQ.ofInt c
    let p := RatQ.mul (RatQ.mul qa qb) qc
    have hp1 : RatQ.mul qa (RatQ.add (RatQ.mul qb qc) (RatQ.mul qc qb)) = RatQ.add p p := by
      rw [RatQ.mul_comm qc qb, RatQ.left_distrib, ← RatQ.mul_assoc]
    have hp2 : RatQ.mul qb (RatQ.add (RatQ.mul qa qc) (RatQ.mul qc qa)) = RatQ.add p p := by
      rw [RatQ.mul_comm qc qa, RatQ.left_distrib, ← RatQ.mul_assoc, RatQ.mul_comm qb qa]
    have hp3 : RatQ.mul qc (RatQ.add (RatQ.mul qa qb) (RatQ.mul qb qa)) = RatQ.add p p := by
      rw [RatQ.mul_comm qb qa, RatQ.left_distrib, RatQ.mul_comm qc (RatQ.mul qa qb)]
    rw [hp1, hp2, hp3]
    have h6p : RatQ.add (RatQ.add (RatQ.add p p) (RatQ.add p p)) (RatQ.add p p) =
               RatQ.mul (RatQ.ofNat 6) p := by
      rw [ofNat_6_eq]
      change RatQ.add (RatQ.add (RatQ.add p p) (RatQ.add p p)) (RatQ.add p p) =
             RatQ.mul (RatQ.mul (RatQ.ofNat 2) (RatQ.add (RatQ.ofNat 2) RatQ.one)) p
      rw [RatQ.mul_assoc, right_distrib, RatQ.one_mul,
          ofNat_2_eq, right_distrib, RatQ.one_mul, right_distrib, RatQ.one_mul]
      exact (add_rearr RatQ (RatQ.add p p) p (RatQ.add p p) p).symm
    rw [h6p, ← RatQ.mul_assoc, h6, RatQ.one_mul]

private theorem ratQ_clear_den (x : RatQ.Carrier) :
    ∃ (d : Int), 0 < d ∧ ∃ (n : Int), RatQ.mul (RatQ.ofInt d) x = RatQ.ofInt n := by
  refine Quot.inductionOn x fun f => ⟨f.den, f.den_pos, f.num, ?_⟩
  rw [ratQ_ofInt, ratQ_ofInt]
  apply qSound
  change (f.den * f.num) * 1 = f.num * (1 * f.den)
  rw [Int.mul_one, Int.one_mul, Int.mul_comm]

private theorem p111_hodge_index (x : Q3)
    (hperp : p111Cohom.mul24 p111Ample (p111Cohom.mul22 p111Ample x) = RatQ.zero) :
    RatQ.lt (p111Cohom.mul24 p111Ample (p111Cohom.mul22 x x)) RatQ.zero ∨ x = p111Cohom.zero2 := by
  rcases x with ⟨a, b, c⟩
  have hsum0 : RatQ.add (RatQ.add a b) c = RatQ.zero := by
    simp only [p111Cohom, p111Mul24, p111Mul22, p111Ample, RatQ.one_mul] at hperp
    have h2s : RatQ.mul (RatQ.ofNat 2) (RatQ.add (RatQ.add a b) c) = RatQ.zero := by
      rw [ofNat_2_eq, right_distrib, RatQ.one_mul]
      have hre : RatQ.add (RatQ.add (RatQ.add c b) (RatQ.add c a)) (RatQ.add b a) =
                 RatQ.add (RatQ.add (RatQ.add a b) c) (RatQ.add (RatQ.add a b) c) := by
        rw [RatQ.add_comm c b, RatQ.add_comm c a, RatQ.add_comm b a,
            add_rearr RatQ b c a c, RatQ.add_comm b a,
            RatQ.add_assoc (RatQ.add a b) (RatQ.add c c) (RatQ.add a b),
            RatQ.add_comm (RatQ.add c c) (RatQ.add a b), ← RatQ.add_assoc,
            add_rearr RatQ (RatQ.add a b) (RatQ.add a b) c c]
      rw [← hre]
      exact hperp
    exact eq_zero_of_mul_eq_zero_left RatQ (ofNat_2_ne_zero RatQ) h2s
  have hsq : p111Cohom.mul24 p111Ample (p111Cohom.mul22 (a, b, c) (a, b, c)) =
             RatQ.neg (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul b b)) (RatQ.mul c c)) := by
    simp only [p111Cohom, p111Mul24, p111Mul22, p111Ample, RatQ.one_mul]
    apply add_left_cancel RatQ (a := RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul b b)) (RatQ.mul c c))
    rw [add_neg_cancel]
    have h0sq : RatQ.mul (RatQ.add (RatQ.add a b) c) (RatQ.add (RatQ.add a b) c) = RatQ.zero := by
      rw [hsum0, zero_mul]
    rw [← h0sq, right_distrib, right_distrib, RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib,
        RatQ.left_distrib, RatQ.left_distrib, RatQ.left_distrib]
    let aa := RatQ.mul a a
    let bb := RatQ.mul b b
    let cc := RatQ.mul c c
    let ab := RatQ.mul a b
    let ac := RatQ.mul a c
    let bc := RatQ.mul b c
    have hba : RatQ.mul b a = ab := RatQ.mul_comm b a
    have hca : RatQ.mul c a = ac := RatQ.mul_comm c a
    have hcb : RatQ.mul c b = bc := RatQ.mul_comm c b
    rw [hba, hca, hcb]
    have hR : RatQ.add (RatQ.add (RatQ.add (RatQ.add aa ab) ac) (RatQ.add (RatQ.add ab bb) bc))
                       (RatQ.add (RatQ.add ac bc) cc) =
              RatQ.add (RatQ.add (RatQ.add aa bb) cc)
                       (RatQ.add (RatQ.add (RatQ.add bc bc) (RatQ.add ac ac)) (RatQ.add ab ab)) := by
      have s1 : RatQ.add (RatQ.add (RatQ.add aa ab) ac) (RatQ.add (RatQ.add ab bb) bc) =
                RatQ.add (RatQ.add aa bb) (RatQ.add (RatQ.add ab ab) (RatQ.add ac bc)) := by
        rw [add_rearr RatQ (RatQ.add aa ab) ac (RatQ.add ab bb) bc,
            RatQ.add_comm ab bb, add_rearr RatQ aa ab bb ab, RatQ.add_assoc]
      rw [s1, RatQ.add_assoc (RatQ.add aa bb),
          ← RatQ.add_assoc (RatQ.add (RatQ.add ab ab) (RatQ.add ac bc)) (RatQ.add ac bc) cc,
          RatQ.add_comm (RatQ.add (RatQ.add (RatQ.add ab ab) (RatQ.add ac bc)) (RatQ.add ac bc)) cc,
          ← RatQ.add_assoc (RatQ.add aa bb) cc]
      congr 1
      rw [RatQ.add_assoc (RatQ.add ab ab) (RatQ.add ac bc) (RatQ.add ac bc),
          add_rearr RatQ ac bc ac bc, RatQ.add_comm (RatQ.add ac ac) (RatQ.add bc bc),
          RatQ.add_comm (RatQ.add ab ab)]
    exact hR.symm
  rw [hsq]
  have hnn : ∀ u : RatQ.Carrier, RatQ.lt RatQ.zero (RatQ.mul u u) ∨ RatQ.mul u u = RatQ.zero := fun u =>
    match RatQ.lt_trichotomy u RatQ.zero with
    | Or.inl h => Or.inl (zero_lt_sq_of_ne_zero RatQ (fun hz => lt_irrefl RatQ RatQ.zero (by rw [hz] at h; exact h)))
    | Or.inr (Or.inl hz) => Or.inr (by rw [hz, zero_mul])
    | Or.inr (Or.inr h) => Or.inl (zero_lt_sq_of_ne_zero RatQ (pos_ne_zero RatQ h))
  have pos_sum : ∀ u v : RatQ.Carrier,
      RatQ.lt RatQ.zero u → (RatQ.lt RatQ.zero v ∨ v = RatQ.zero) → RatQ.lt RatQ.zero (RatQ.add u v) := by
    intro u v hu hv
    rcases hv with hv | hv
    · exact add_pos RatQ hu hv
    · rw [hv, add_zero]; exact hu
  rcases RatQ.lt_trichotomy a RatQ.zero with ha | ha | ha
  · left
    apply neg_lt_zero_of_pos RatQ
    have ha2 := zero_lt_sq_of_ne_zero RatQ (a := a) (fun hz => lt_irrefl RatQ RatQ.zero (by rw [hz] at ha; exact ha))
    exact pos_sum _ _ (pos_sum _ _ ha2 (hnn b)) (hnn c)
  · rcases RatQ.lt_trichotomy b RatQ.zero with hb | hb | hb
    · left
      apply neg_lt_zero_of_pos RatQ
      have hb2 := zero_lt_sq_of_ne_zero RatQ (a := b) (fun hz => lt_irrefl RatQ RatQ.zero (by rw [hz] at hb; exact hb))
      rw [ha, zero_mul, RatQ.zero_add]
      exact pos_sum _ _ hb2 (hnn c)
    · rcases RatQ.lt_trichotomy c RatQ.zero with hc | hc | hc
      · left
        apply neg_lt_zero_of_pos RatQ
        have hc2 := zero_lt_sq_of_ne_zero RatQ (a := c) (fun hz => lt_irrefl RatQ RatQ.zero (by rw [hz] at hc; exact hc))
        rw [ha, hb, zero_mul, RatQ.zero_add, RatQ.zero_add]
        exact hc2
      · right
        rw [ha, hb, hc]; rfl
      · left
        apply neg_lt_zero_of_pos RatQ
        have hc2 := zero_lt_sq_of_ne_zero RatQ (pos_ne_zero RatQ hc)
        rw [ha, hb, zero_mul, RatQ.zero_add, RatQ.zero_add]
        exact hc2
    · left
      apply neg_lt_zero_of_pos RatQ
      have hb2 := zero_lt_sq_of_ne_zero RatQ (pos_ne_zero RatQ hb)
      rw [ha, zero_mul, RatQ.zero_add]
      exact pos_sum _ _ hb2 (hnn c)
  · left
    apply neg_lt_zero_of_pos RatQ
    have ha2 := zero_lt_sq_of_ne_zero RatQ (pos_ne_zero RatQ ha)
    exact pos_sum _ _ (pos_sum _ _ ha2 (hnn b)) (hnn c)

private def P1xP1xP1 : SmoothProjectiveThreefoldData RatQ where
  H := p111Cohom
  K := P111K
  kZero := p111KZero
  kAdd := p111KAdd
  kNeg := p111KNeg
  kAdd_comm := fun a b => by simp only [p111KAdd, Int.add_comm]
  kAdd_assoc := fun a b c => by simp only [p111KAdd, Int.add_assoc]
  kZero_add := fun a => by simp only [p111KAdd, p111KZero, Int.zero_add]
  kNeg_add := fun a => by simp only [p111KAdd, p111KNeg, p111KZero, Int.add_left_neg]
  ch := p111Ch
  ch_zero := rfl
  ch_add := fun a b => by
    apply cohom_ext
    · exact ratQ_ofInt_add _ _
    · simp only [p111Ch, p111KAdd, CohomClass.add, p111Cohom, q3Add, ratQ_ofInt_add]
    · simp only [p111Ch, p111KAdd, CohomClass.add, p111Cohom, q3Add, ratQ_ofInt_add]
    · exact ratQ_ofInt_add _ _
  ch_neg := fun a => by
    apply cohom_ext
    · exact ratQ_ofInt_neg _
    · simp only [p111Ch, p111KNeg, CohomClass.neg, p111Cohom, q3Neg, ratQ_ofInt_neg]
    · simp only [p111Ch, p111KNeg, CohomClass.neg, p111Cohom, q3Neg, ratQ_ofInt_neg]
    · exact ratQ_ofInt_neg _
  td := p111Td
  td_c0 := rfl
  chi := fun E G => (CohomClass.mul (CohomClass.mul (CohomClass.dual (p111Ch E)) (p111Ch G)) p111Td).c3
  hrr := fun _ _ => rfl
  NS := fun _ => True
  NS_zero := trivial
  NS_add := fun _ _ => trivial
  NS_neg := fun _ => trivial
  NS_smul := fun _ _ _ => trivial
  ample := p111Ample
  ample_mem := trivial
  lineBundle_ch := fun D _ => by
    rcases D with ⟨x1, x2, x3⟩
    rcases ratQ_clear_den x1 with ⟨d1, hd1, n1, hn1⟩
    rcases ratQ_clear_den x2 with ⟨d2, hd2, n2, hn2⟩
    rcases ratQ_clear_den x3 with ⟨d3, hd3, n3, hn3⟩
    have hd_pos : 0 < d1 * d2 * d3 := Int.mul_pos (Int.mul_pos hd1 hd2) hd3
    have hr_ne : RatQ.ofInt (d1 * d2 * d3) ≠ RatQ.zero := by
      intro h0
      rw [ratQ_ofInt] at h0
      have hq := qExact h0
      change (d1 * d2 * d3) * 1 = 0 * 1 at hq
      omega
    refine ⟨RatQ.ofInt (d1 * d2 * d3), hr_ne, fun m n => ?_⟩
    let k1 := m + n * (d2 * d3 * n1)
    let k2 := m + n * (d1 * d3 * n2)
    let k3 := m + n * (d1 * d2 * n3)
    refine ⟨(1, (k1, k2, k3), (k2 * k3, k1 * k3, k1 * k2), k1 * k2 * k3), ?_⟩
    rw [p111_exp2_int]
    congr 1
    have mc : ∀ p q r, RatQ.mul p (RatQ.mul q r) = RatQ.mul q (RatQ.mul p r) := fun p q r => by
      rw [← RatQ.mul_assoc, RatQ.mul_comm p q, RatQ.mul_assoc]
    apply q3_ext
    · change RatQ.ofInt k1 = RatQ.add (RatQ.mul (RatQ.ofInt m) RatQ.one)
        (RatQ.mul (RatQ.mul (RatQ.ofInt n) (RatQ.ofInt (d1 * d2 * d3))) x1)
      rw [mul_one, ratQ_ofInt_add, ratQ_ofInt_mul, ratQ_ofInt_mul, ratQ_ofInt_mul,
          ← hn1, RatQ.mul_assoc (RatQ.ofInt n)]
      congr 2
      simp only [ratQ_ofInt_mul, RatQ.mul_assoc]
      rw [mc (RatQ.ofInt d3) (RatQ.ofInt d1), mc (RatQ.ofInt d2) (RatQ.ofInt d1)]
    · change RatQ.ofInt k2 = RatQ.add (RatQ.mul (RatQ.ofInt m) RatQ.one)
        (RatQ.mul (RatQ.mul (RatQ.ofInt n) (RatQ.ofInt (d1 * d2 * d3))) x2)
      rw [mul_one, ratQ_ofInt_add, ratQ_ofInt_mul, ratQ_ofInt_mul, ratQ_ofInt_mul,
          ← hn2, RatQ.mul_assoc (RatQ.ofInt n)]
      congr 2
      simp only [ratQ_ofInt_mul, RatQ.mul_assoc]
      rw [mc (RatQ.ofInt d3) (RatQ.ofInt d2)]
    · change RatQ.ofInt k3 = RatQ.add (RatQ.mul (RatQ.ofInt m) RatQ.one)
        (RatQ.mul (RatQ.mul (RatQ.ofInt n) (RatQ.ofInt (d1 * d2 * d3))) x3)
      rw [mul_one, ratQ_ofInt_add, ratQ_ofInt_mul, ratQ_ofInt_mul, ratQ_ofInt_mul,
          ← hn3, RatQ.mul_assoc (RatQ.ofInt n)]
      congr 2
      simp only [ratQ_ofInt_mul, RatQ.mul_assoc]
  ch1_mem_NS := fun _ => trivial
  ch2_in_lefschetz_NS := fun E => by
    let u := (p111Ch E).c2.1
    let v := (p111Ch E).c2.2.1
    let w := (p111Ch E).c2.2.2
    let half := RatQ.inv (RatQ.ofNat 2)
    let w1 := RatQ.mul half (RatQ.add (RatQ.add (RatQ.neg u) v) w)
    let w2 := RatQ.mul half (RatQ.add (RatQ.add u (RatQ.neg v)) w)
    let w3 := RatQ.mul half (RatQ.add (RatQ.add u v) (RatQ.neg w))
    refine ⟨(w1, w2, w3), trivial, ?_⟩
    have h2 : RatQ.mul half (RatQ.ofNat 2) = RatQ.one :=
      RatQ.inv_mul_cancel (ofNat_2_ne_zero RatQ)
    have hhalf2 : ∀ x : RatQ.Carrier, RatQ.mul half (RatQ.add x x) = x := fun x => by
      rw [← RatQ.one_mul x, ← right_distrib, ← ofNat_2_eq, ← RatQ.mul_assoc, h2, RatQ.one_mul]
    apply q3_ext
    · change u = RatQ.add (RatQ.mul RatQ.one w3) (RatQ.mul RatQ.one w2)
      rw [RatQ.one_mul, RatQ.one_mul, RatQ.add_comm w3 w2, ← RatQ.left_distrib]
      have hsum : RatQ.add (RatQ.add (RatQ.add u (RatQ.neg v)) w)
                           (RatQ.add (RatQ.add u v) (RatQ.neg w)) = RatQ.add u u := by
        rw [add_rearr RatQ (RatQ.add u (RatQ.neg v)) w (RatQ.add u v) (RatQ.neg w),
            add_neg_cancel, add_zero, add_rearr RatQ u (RatQ.neg v) u v,
            RatQ.neg_add_cancel, add_zero]
      rw [hsum, hhalf2]
    · change v = RatQ.add (RatQ.mul RatQ.one w3) (RatQ.mul RatQ.one w1)
      rw [RatQ.one_mul, RatQ.one_mul, RatQ.add_comm w3 w1, ← RatQ.left_distrib]
      have hsum : RatQ.add (RatQ.add (RatQ.add (RatQ.neg u) v) w)
                           (RatQ.add (RatQ.add u v) (RatQ.neg w)) = RatQ.add v v := by
        rw [add_rearr RatQ (RatQ.add (RatQ.neg u) v) w (RatQ.add u v) (RatQ.neg w),
            add_neg_cancel, add_zero, add_rearr RatQ (RatQ.neg u) v u v,
            RatQ.neg_add_cancel, RatQ.zero_add]
      rw [hsum, hhalf2]
    · change w = RatQ.add (RatQ.mul RatQ.one w2) (RatQ.mul RatQ.one w1)
      rw [RatQ.one_mul, RatQ.one_mul, RatQ.add_comm w2 w1, ← RatQ.left_distrib]
      have hsum : RatQ.add (RatQ.add (RatQ.add (RatQ.neg u) v) w)
                           (RatQ.add (RatQ.add u (RatQ.neg v)) w) = RatQ.add w w := by
        rw [add_rearr RatQ (RatQ.add (RatQ.neg u) v) w (RatQ.add u (RatQ.neg v)) w,
            add_rearr RatQ (RatQ.neg u) v u (RatQ.neg v),
            RatQ.neg_add_cancel, add_neg_cancel, add_zero, RatQ.zero_add]
      rw [hsum, hhalf2]
  ample_cube_pos := by
    simp only [p111Cohom, p111Mul24, p111Mul22, p111Ample, RatQ.one_mul]
    have h2 := ofNat_2_pos RatQ
    rw [ofNat_2_eq] at h2
    exact add_pos RatQ (add_pos RatQ h2 h2) h2
  hodge_index_neg_def := fun x _ hperp => p111_hodge_index x hperp

private theorem p111_witness :
    ∃ (F : OrderedField) (X : SmoothProjectiveThreefoldData F) (E0 : X.K),
      (X.ch E0).c0 = F.zero ∧
      (X.ch E0).c1 ≠ X.H.zero2 ∧
      X.H.mul24 X.ample (X.H.mul22 X.ample (X.ch E0).c1) = F.zero ∧
      F.lt (X.H.mul24 X.ample (X.H.mul22 (X.ch E0).c1 (X.ch E0).c1)) F.zero ∧
      ¬ X.inLeftRad E0 := by
  let E0 : P111K := (0, (1, -1, 0), (0, 0, 0), 0)
  refine ⟨RatQ, P1xP1xP1, E0, rfl, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 : RatQ.ofNat 1 = RatQ.zero := congrArg Prod.fst heq
    rw [ofNat_1] at h1
    exact pos_ne_zero RatQ RatQ.zero_lt_one h1
  · simp only [P1xP1xP1, p111Ch, p111Cohom, p111Mul24, p111Mul22, p111Ample, RatQ.one_mul]
    have h1 : RatQ.ofInt 1 = RatQ.one := ofNat_1 RatQ
    have hm1 : RatQ.ofInt (-1) = RatQ.neg RatQ.one := by
      change RatQ.neg (RatQ.ofNat 1) = RatQ.neg RatQ.one; rw [ofNat_1]
    have h0 : RatQ.ofInt 0 = RatQ.zero := rfl
    rw [h1, hm1, h0]; simp only [RatQ.zero_add, RatQ.neg_add_cancel]
  · simp only [P1xP1xP1, p111Ch, p111Cohom, p111Mul24, p111Mul22, p111Ample, RatQ.one_mul]
    have h1 : RatQ.ofInt 1 = RatQ.one := ofNat_1 RatQ
    have hm1 : RatQ.ofInt (-1) = RatQ.neg RatQ.one := by
      change RatQ.neg (RatQ.ofNat 1) = RatQ.neg RatQ.one; rw [ofNat_1]
    have h0 : RatQ.ofInt 0 = RatQ.zero := rfl
    rw [h1, hm1, h0]; simp only [zero_mul, mul_zero, RatQ.zero_add, mul_neg, neg_mul, RatQ.one_mul]
    rw [← neg_add, ← ofNat_2_eq]
    exact neg_lt_zero_of_pos RatQ (ofNat_2_pos RatQ)
  · intro hrad
    have hch0 := rad_implies_ch_zero P1xP1xP1 hrad
    have h1 : RatQ.ofNat 1 = RatQ.zero := congrArg (fun c => c.c1.1) hch0
    rw [ofNat_1] at h1
    exact pos_ne_zero RatQ RatQ.zero_lt_one h1

end OMA.P_mo_405574

theorem OMA.solution : type_of% @OMA.S_mo_405574.main := by
  exact ⟨OMA.P_mo_405574.threefold_general_theorem, OMA.P_mo_405574.p111_witness⟩
