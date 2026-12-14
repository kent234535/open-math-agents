import OMAStatements.S_mo_143511

namespace OMA.S_mo_143511

/-! ### Section 1: Componentwise Group & Super-DGA Algebraic Helpers -/

private theorem neg_zero_g {G : Type} [AddCommGroup G] : -(0 : G) = 0 := by
  have h := neg_add_cancel (0 : G); rw [add_zero] at h; exact h

private theorem sub_zero_g {G : Type} [AddCommGroup G] (a : G) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_g, add_zero]

private theorem zero_sub_g {G : Type} [AddCommGroup G] (a : G) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem sub_self_g {G : Type} [AddCommGroup G] (a : G) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]


private theorem add_add_add_comm_g {G : Type} [AddCommGroup G] (a b c d : G) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc, ← add_assoc]

private theorem add4_abba_g {G : Type} [AddCommGroup G] (a b : G) :
    (-a + b) + (-b + a) = 0 := by
  rw [add_comm (-b) a, add_add_add_comm_g, neg_add_cancel, add_neg_cancel, add_zero]

private theorem add4_aabb_g {G : Type} [AddCommGroup G] (a b : G) :
    (a + b) + (-b + -a) = 0 := by
  rw [add_comm (-b) (-a), add_add_add_comm_g, add_neg_cancel, add_neg_cancel, add_zero]

private theorem add4_ab_ba_g {G : Type} [AddCommGroup G] (a b : G) :
    a + (-a + b) + -b = 0 := by
  rw [← add_assoc a (-a), add_neg_cancel, zero_add, add_neg_cancel]

private theorem add4_ba_ab_g {G : Type} [AddCommGroup G] (a b : G) :
    -a + (a + b) + -b = 0 := by
  rw [← add_assoc (-a) a, neg_add_cancel, zero_add, add_neg_cancel]

private theorem prodAdd_comm {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x y : A0 × A1) : prodAdd x y = prodAdd y x := by
  cases x with | mk x0 x1 => cases y with | mk y0 y1 => dsimp [prodAdd]; rw [add_comm x0 y0, add_comm x1 y1]

private theorem prodAdd_assoc {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x y z : A0 × A1) : prodAdd (prodAdd x y) z = prodAdd x (prodAdd y z) := by
  cases x; cases y; cases z; dsimp [prodAdd]; rw [add_assoc, add_assoc]

private theorem prodAdd_zero {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x : A0 × A1) : prodAdd x (0, 0) = x := by
  cases x; dsimp [prodAdd]; rw [add_zero, add_zero]

private theorem prodZero_add {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x : A0 × A1) : prodAdd (0, 0) x = x := by
  cases x; dsimp [prodAdd]; rw [zero_add, zero_add]

private theorem prodNeg_add_cancel {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x : A0 × A1) : prodAdd (prodNeg x) x = (0, 0) := by
  cases x; dsimp [prodAdd, prodNeg]; rw [neg_add_cancel, neg_add_cancel]

private theorem prodAdd_neg_cancel {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x : A0 × A1) : prodAdd x (prodNeg x) = (0, 0) := by
  rw [prodAdd_comm, prodNeg_add_cancel]

private theorem prodSub_eq_add_neg {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x y : A0 × A1) : prodSub x y = prodAdd x (prodNeg y) := by
  cases x; cases y; dsimp [prodSub, prodAdd, prodNeg]; rw [sub_eq_add_neg, sub_eq_add_neg]

private theorem neg_add_group {G : Type} [AddCommGroup G] (a b : G) : -(a + b) = -a + -b := by
  have h : (-a + -b) + (a + b) = 0 := by
    rw [add_assoc, ← add_assoc (-b), add_comm (-b) a, add_assoc a, ← add_assoc (-a),
        neg_add_cancel, zero_add, neg_add_cancel]
  exact (eq_neg_of_add_eq_zero_left h).symm

private theorem prodNeg_add {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x y : A0 × A1) : prodNeg (prodAdd x y) = prodAdd (prodNeg x) (prodNeg y) := by
  cases x; cases y; dsimp [prodNeg, prodAdd]; rw [neg_add_group, neg_add_group]

private theorem prodNeg_neg {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x : A0 × A1) : prodNeg (prodNeg x) = x := by
  cases x; dsimp [prodNeg]; rw [neg_neg, neg_neg]

private theorem prodNeg_zero {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1] :
    prodNeg ((0 : A0), (0 : A1)) = (0, 0) := by
  dsimp [prodNeg]; rw [neg_zero_g, neg_zero_g]

private theorem prodSgn_zero {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1] (b : Bool) :
    prodSgn b ((0 : A0), (0 : A1)) = (0, 0) := by
  cases b
  · rfl
  · exact prodNeg_zero

private theorem prodSgn_add {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x y : A0 × A1) :
    prodSgn b (prodAdd x y) = prodAdd (prodSgn b x) (prodSgn b y) := by
  cases b
  · rfl
  · exact prodNeg_add x y

private theorem prodSgn_neg {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x : A0 × A1) : prodSgn b (prodNeg x) = prodNeg (prodSgn b x) := by
  cases b <;> rfl

private theorem prodSgn_sub {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x y : A0 × A1) :
    prodSgn b (prodSub x y) = prodSub (prodSgn b x) (prodSgn b y) := by
  rw [prodSub_eq_add_neg, prodSgn_add, prodSgn_neg, ← prodSub_eq_add_neg]

private theorem prodSgn_xor {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b1 b2 : Bool) (x : A0 × A1) :
    prodSgn (b1 ^^ b2) x = prodSgn b1 (prodSgn b2 x) := by
  cases b1 <;> cases b2
  · rfl
  · rfl
  · rfl
  · exact (prodNeg_neg x).symm

private theorem prodSgn_not {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x : A0 × A1) : prodSgn (!b) x = prodNeg (prodSgn b x) := by
  cases b
  · rfl
  · exact (prodNeg_neg x).symm

private theorem prodAdd_add_add_comm {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (a b c d : A0 × A1) :
    prodAdd (prodAdd a b) (prodAdd c d) = prodAdd (prodAdd a c) (prodAdd b d) := by
  rw [prodAdd_assoc, ← prodAdd_assoc b, prodAdd_comm b c, prodAdd_assoc, ← prodAdd_assoc]


private theorem prodAdd3_add3 {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (a1 a2 b1 b2 c1 c2 : A0 × A1) :
    prodAdd (prodAdd (prodAdd a1 a2) (prodAdd b1 b2)) (prodAdd c1 c2) =
    prodAdd (prodAdd (prodAdd a1 b1) c1) (prodAdd (prodAdd a2 b2) c2) := by
  rw [prodAdd_add_add_comm a1 a2 b1 b2, prodAdd_add_add_comm (prodAdd a1 b1) (prodAdd a2 b2) c1 c2]

private theorem prodEq_of_add_eq_zero {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    {x y : A0 × A1} (h : prodAdd x y = (0, 0)) : x = prodNeg y := by
  have h1 := congrArg (fun t => prodAdd t (prodNeg y)) h
  rw [prodZero_add, prodAdd_assoc, prodAdd_neg_cancel, prodAdd_zero] at h1
  exact h1

private theorem smul0_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) : A.smul0 r 0 = 0 := by
  have h := A.smul0_add r 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => -(A.smul0 r 0) + t) h
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

private theorem smul1_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) : A.smul1 r 0 = 0 := by
  have h := A.smul1_add r 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => -(A.smul1 r 0) + t) h
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

private theorem smul0_neg_one {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) : A.smul0 (-1) x = -x := by
  have h : A.smul0 (-1) x + x = 0 := by
    calc A.smul0 (-1) x + x = A.smul0 (-1) x + A.smul0 1 x := by rw [A.smul0_one]
      _ = A.smul0 (-1 + 1) x := (A.smul0_add_left (-1) 1 x).symm
      _ = 0 := by rw [neg_add_cancel, A.smul0_zero]
  exact eq_neg_of_add_eq_zero_left h

private theorem smul1_neg_one {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A1) : A.smul1 (-1) y = -y := by
  have h : A.smul1 (-1) y + y = 0 := by
    calc A.smul1 (-1) y + y = A.smul1 (-1) y + A.smul1 1 y := by rw [A.smul1_one]
      _ = A.smul1 (-1 + 1) y := (A.smul1_add_left (-1) 1 y).symm
      _ = 0 := by rw [neg_add_cancel, A.smul1_zero]
  exact eq_neg_of_add_eq_zero_left h

private theorem smul0_neg_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x : A0) : A.smul0 r (-x) = -(A.smul0 r x) := by
  have h : A.smul0 r (-x) + A.smul0 r x = 0 := by
    rw [← A.smul0_add, neg_add_cancel, smul0_zero_right]
  exact eq_neg_of_add_eq_zero_left h

private theorem smul1_neg_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (y : A1) : A.smul1 r (-y) = -(A.smul1 r y) := by
  have h : A.smul1 r (-y) + A.smul1 r y = 0 := by
    rw [← A.smul1_add, neg_add_cancel, smul1_zero_right]
  exact eq_neg_of_add_eq_zero_left h

private theorem prodSmul_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0 × A1) : prodSmul A 0 x = (0, 0) := by
  cases x; dsimp [prodSmul]; rw [A.smul0_zero, A.smul1_zero]

private theorem prodSmul_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) : prodSmul A r (0, 0) = (0, 0) := by
  dsimp [prodSmul]; rw [smul0_zero_right, smul1_zero_right]

private theorem prodSmul_neg_one {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0 × A1) : prodSmul A (-1) x = prodNeg x := by
  cases x; dsimp [prodSmul, prodNeg]; rw [smul0_neg_one, smul1_neg_one]

private theorem prodSmul_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x y : A0 × A1) :
    prodSmul A r (prodAdd x y) = prodAdd (prodSmul A r x) (prodSmul A r y) := by
  cases x; cases y; dsimp [prodSmul, prodAdd]; rw [A.smul0_add, A.smul1_add]

private theorem prodSmul_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x : A0 × A1) :
    prodSmul A r (prodNeg x) = prodNeg (prodSmul A r x) := by
  cases x; dsimp [prodSmul, prodNeg]; rw [smul0_neg_right, smul1_neg_right]

private theorem prodSmul_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x y : A0 × A1) :
    prodSmul A r (prodSub x y) = prodSub (prodSmul A r x) (prodSmul A r y) := by
  rw [prodSub_eq_add_neg, prodSmul_add, prodSmul_neg, ← prodSub_eq_add_neg]

private theorem prodSmul_sgn {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (b : Bool) (x : A0 × A1) :
    prodSmul A r (prodSgn b x) = prodSgn b (prodSmul A r x) := by
  cases b
  · rfl
  · exact prodSmul_neg A r x

private theorem mul00_add_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y z : A0) :
    A.mul00 x (y + z) = A.mul00 x y + A.mul00 x z := by
  rw [A.mul00_comm, A.mul00_add_left, A.mul00_comm y, A.mul00_comm z]

private theorem mul11_add_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y z : A1) :
    A.mul11 x (y + z) = A.mul11 x y + A.mul11 x z := by
  rw [A.mul11_anticomm, A.mul11_add_left, neg_add_group,
      ← A.mul11_anticomm x y, ← A.mul11_anticomm x z]

private theorem mul00_zero_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) : A.mul00 0 x = 0 := by
  have h := A.mul00_smul_left 0 0 x; rw [A.smul0_zero, A.smul0_zero] at h; exact h

private theorem mul00_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) : A.mul00 x 0 = 0 := by
  rw [A.mul00_comm, mul00_zero_left]

private theorem mul01_zero_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A1) : A.mul01 0 y = 0 := by
  have h := A.mul01_smul_left 0 0 y; rw [A.smul0_zero, A.smul1_zero] at h; exact h

private theorem mul01_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) : A.mul01 x 0 = 0 := by
  have h := A.mul01_smul_right 0 x 0; rw [A.smul1_zero, A.smul1_zero] at h; exact h

private theorem mul11_zero_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A1) : A.mul11 0 y = 0 := by
  have h := A.mul11_smul_left 0 0 y; rw [A.smul1_zero, A.smul0_zero] at h; exact h

private theorem mul11_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A1) : A.mul11 x 0 = 0 := by
  rw [A.mul11_anticomm, mul11_zero_left, neg_zero_g]

private theorem mul00_neg_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0) : A.mul00 (-x) y = -(A.mul00 x y) := by
  rw [← smul0_neg_one A x, A.mul00_smul_left, smul0_neg_one]

private theorem mul00_neg_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0) : A.mul00 x (-y) = -(A.mul00 x y) := by
  rw [A.mul00_comm, mul00_neg_left, A.mul00_comm]

private theorem mul01_neg_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) (y : A1) : A.mul01 (-x) y = -(A.mul01 x y) := by
  rw [← smul0_neg_one A x, A.mul01_smul_left, smul1_neg_one]

private theorem mul01_neg_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) (y : A1) : A.mul01 x (-y) = -(A.mul01 x y) := by
  rw [← smul1_neg_one A y, A.mul01_smul_right, smul1_neg_one]

private theorem mul11_neg_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A1) : A.mul11 (-x) y = -(A.mul11 x y) := by
  rw [← smul1_neg_one A x, A.mul11_smul_left, smul0_neg_one]

private theorem mul11_neg_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A1) : A.mul11 x (-y) = -(A.mul11 x y) := by
  rw [A.mul11_anticomm, mul11_neg_left, neg_neg, A.mul11_anticomm y x]

private theorem mul11_smul_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x y : A1) :
    A.mul11 x (A.smul1 r y) = A.smul0 r (A.mul11 x y) := by
  rw [A.mul11_anticomm, A.mul11_smul_left, ← smul0_neg_right, ← A.mul11_anticomm]

private theorem mul00_smul_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x y : A0) :
    A.mul00 x (A.smul0 r y) = A.smul0 r (A.mul00 x y) := by
  rw [A.mul00_comm, A.mul00_smul_left, A.mul00_comm]

private theorem d0_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) : A.d0 0 = 0 := by
  have h := A.d0_smul 0 0; rw [A.smul0_zero, A.smul1_zero] at h; exact h

private theorem d1_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) : A.d1 0 = 0 := by
  have h := A.d1_smul 0 0; rw [A.smul1_zero, A.smul0_zero] at h; exact h

private theorem d0_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0) : A.d0 (-x) = -(A.d0 x) := by
  rw [← smul0_neg_one A x, A.d0_smul, smul1_neg_one]

private theorem d1_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A1) : A.d1 (-y) = -(A.d1 y) := by
  rw [← smul1_neg_one A y, A.d1_smul, smul0_neg_one]

private theorem dsProd_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0 × A1) :
    dsProd A (prodAdd x y) = prodAdd (dsProd A x) (dsProd A y) := by
  cases x; cases y; dsimp [dsProd, prodAdd]; rw [A.d1_add, A.d0_add, neg_add_group, neg_add_group]

private theorem dsProd_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0 × A1) :
    dsProd A (prodNeg x) = prodNeg (dsProd A x) := by
  cases x; dsimp [dsProd, prodNeg]; rw [d1_neg, d0_neg]

private theorem dsProd_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0 × A1) :
    dsProd A (prodSub x y) = prodSub (dsProd A x) (dsProd A y) := by
  rw [prodSub_eq_add_neg, dsProd_add, dsProd_neg, ← prodSub_eq_add_neg]

private theorem dsProd_sgn {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (b : Bool) (x : A0 × A1) :
    dsProd A (prodSgn b x) = prodSgn b (dsProd A x) := by
  cases b
  · rfl
  · exact dsProd_neg A x

private theorem dsProd_dsProd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0 × A1) : dsProd A (dsProd A x) = (0, 0) := by
  cases x; dsimp [dsProd]; rw [d1_neg, A.d1_d0, neg_zero_g, neg_zero_g, d0_neg, A.d0_d1, neg_zero_g, neg_zero_g]

private theorem mProd_add_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y z : A0 × A1) :
    mProd A (prodAdd x y) z = prodAdd (mProd A x z) (mProd A y z) := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  cases z with | mk z0 z1 =>
  dsimp [mProd, prodAdd]
  rw [A.mul00_add_left, A.mul11_add_left, A.mul01_add_left, A.mul01_add_right]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add_group, neg_add_group]
  congr 1 <;> exact add_add_add_comm_g _ _ _ _

private theorem mProd_add_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y z : A0 × A1) :
    mProd A x (prodAdd y z) = prodAdd (mProd A x y) (mProd A x z) := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  cases z with | mk z0 z1 =>
  dsimp [mProd, prodAdd]
  rw [mul00_add_right, mul11_add_right, A.mul01_add_right, A.mul01_add_left]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add_group, neg_add_group]
  congr 1 <;> exact add_add_add_comm_g _ _ _ _

private theorem mProd_neg_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0 × A1) :
    mProd A (prodNeg x) y = prodNeg (mProd A x y) := by
  cases x; cases y; dsimp [mProd, prodNeg]
  rw [mul00_neg_left, mul11_neg_left, mul01_neg_left, mul01_neg_right,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add_group, neg_add_group]

private theorem mProd_neg_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0 × A1) :
    mProd A x (prodNeg y) = prodNeg (mProd A x y) := by
  cases x; cases y; dsimp [mProd, prodNeg]
  rw [mul00_neg_right, mul11_neg_right, mul01_neg_right, mul01_neg_left,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add_group, neg_add_group]

private theorem mProd_sub_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y z : A0 × A1) :
    mProd A x (prodSub y z) = prodSub (mProd A x y) (mProd A x z) := by
  rw [prodSub_eq_add_neg, mProd_add_right, mProd_neg_right, ← prodSub_eq_add_neg]

private theorem mProd_sgn_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (b : Bool) (x y : A0 × A1) :
    mProd A (prodSgn b x) y = prodSgn b (mProd A x y) := by
  cases b
  · rfl
  · exact mProd_neg_left A x y

private theorem mProd_sgn_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (b : Bool) (x y : A0 × A1) :
    mProd A x (prodSgn b y) = prodSgn b (mProd A x y) := by
  cases b
  · rfl
  · exact mProd_neg_right A x y

private theorem mProd_smul_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x y : A0 × A1) :
    mProd A (prodSmul A r x) y = prodSmul A r (mProd A x y) := by
  cases x; cases y; dsimp [mProd, prodSmul]
  rw [A.mul00_smul_left, A.mul11_smul_left, A.mul01_smul_left, A.mul01_smul_right,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      A.smul0_add, A.smul1_add, smul0_neg_right, smul1_neg_right]

private theorem mProd_smul_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x y : A0 × A1) :
    mProd A x (prodSmul A r y) = prodSmul A r (mProd A x y) := by
  cases x; cases y; dsimp [mProd, prodSmul]
  rw [mul00_smul_right, mul11_smul_right, A.mul01_smul_right, A.mul01_smul_left,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      A.smul0_add, A.smul1_add, smul0_neg_right, smul1_neg_right]

private theorem mProd_zero_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A0 × A1) : mProd A (0, 0) y = (0, 0) := by
  cases y; dsimp [mProd]
  rw [mul00_zero_left, mul11_zero_left, mul01_zero_left, mul01_zero_right, sub_self_g, sub_self_g]

private theorem mProd_zero_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0 × A1) : mProd A x (0, 0) = (0, 0) := by
  cases x; dsimp [mProd]
  rw [mul00_zero_right, mul11_zero_right, mul01_zero_right, mul01_zero_left, sub_self_g, sub_self_g]

private theorem mProd_supercomm {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (u : Abar A) (y : A0 × A1) (q : Bool)
    (hy : if q then y.2 = 0 else y.1 = 0) :
    prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) y)) (mProd A y (abarVal u)) = (0, 0) := by
  cases u with
  | inl x =>
    cases q <;> cases y with | mk y0 y1 =>
      dsimp at hy; subst hy
      dsimp [prodAdd, prodSgn, prodNeg, sPar, abarPar, mProd, abarVal]
      simp only [mul00_zero_right, mul01_zero_right,
        mul11_zero_left, mul11_zero_right, sub_zero_g, zero_sub_g, sub_self_g, neg_zero_g,
        add_zero, A.mul00_comm _ x.1, neg_add_cancel, add_neg_cancel]
  | inr x =>
    cases q <;> cases y with | mk y0 y1 =>
      dsimp at hy; subst hy
      dsimp [prodAdd, prodSgn, prodNeg, sPar, abarPar, mProd, abarVal]
      simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
        mul11_zero_right, sub_zero_g, zero_sub_g, sub_self_g, neg_zero_g,
        add_zero, A.mul11_anticomm _ x, neg_neg, neg_add_cancel]

private theorem mProd_assoc_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (u : Abar A) (y z : A0 × A1) :
    prodAdd (mProd A (mProd A (abarVal u) y) z)
            (prodSgn (sPar u) (mProd A (abarVal u) (mProd A y z))) = (0, 0) := by
  cases u with
  | inl x =>
    cases y with | mk y0 y1 =>
    cases z with | mk z0 z1 =>
    dsimp [prodAdd, prodSgn, prodNeg, sPar, abarPar, mProd, abarVal]
    simp only [mul01_zero_right,
      mul11_zero_left, neg_zero_g,
      add_zero, A.mul00_assoc, A.mul011_assoc, A.mul001_assoc,
      mul00_add_right, A.mul01_add_right, mul00_neg_right, mul01_neg_right,
      sub_eq_add_neg, neg_add_group, neg_neg]
    congr 1
    · rw [add_add_add_comm_g, add_neg_cancel, zero_add, neg_add_cancel]
    · rw [add_add_add_comm_g, add_neg_cancel, zero_add,
          ← A.mul001_assoc z0 x.1, A.mul00_comm z0 x.1, A.mul001_assoc, neg_add_cancel]
  | inr x =>
    cases y with | mk y0 y1 =>
    cases z with | mk z0 z1 =>
    dsimp [prodAdd, prodSgn, sPar, abarPar, mProd, abarVal]
    simp only [mul00_zero_left, mul01_zero_left,             zero_add, mul00_neg_left, mul01_neg_left, mul01_neg_right, mul11_neg_left,
      mul11_add_right, A.mul01_add_left, mul11_neg_right, sub_eq_add_neg, neg_add_group, neg_neg]
    congr 1
    · have h1 : A.mul00 (A.mul11 x y1) z0 = A.mul00 z0 (A.mul11 x y1) := A.mul00_comm _ _
      have h2 : A.mul11 x (A.mul01 z0 y1) = A.mul00 z0 (A.mul11 x y1) := by
        rw [A.mul11_anticomm, A.mul011_assoc, A.mul11_anticomm y1 x, mul00_neg_right, neg_neg]
      have h3 : A.mul11 (A.mul01 y0 x) z1 = A.mul00 y0 (A.mul11 x z1) := A.mul011_assoc y0 x z1
      have h4 : A.mul11 x (A.mul01 y0 z1) = A.mul00 y0 (A.mul11 x z1) := by
        rw [A.mul11_anticomm, A.mul011_assoc, A.mul11_anticomm z1 x, mul00_neg_right, neg_neg]
      rw [h1, h2, h3, h4]; exact add4_abba_g _ _
    · rw [A.mul111_assoc x y1 z1, ← A.mul001_assoc z0 y0 x, A.mul00_comm z0 y0,
          add_comm (-A.mul01 (A.mul00 y0 z0) x), add_add_add_comm_g, neg_add_cancel, zero_add, add_neg_cancel]

private theorem mProd_assoc_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A0 × A1) (qy : Bool)
    (hy : if qy then y.2 = 0 else y.1 = 0) (u v : Abar A) :
    prodAdd (mProd A (mProd A y (abarVal u)) (abarVal v))
            (prodSgn qy (mProd A y (abarVal (mBar u v)))) = (0, 0) := by
  cases y with | mk y0 y1 =>
  cases qy
  · dsimp at hy; subst hy
    cases u with
    | inl x =>
      cases v with
      | inl z =>
        dsimp [prodAdd, prodSgn, mProd, abarVal, mBar]
        simp only [mul00_zero_left, mul01_zero_right, mul11_zero_right, zero_sub_g, sub_self_g,
          add_zero, mul01_neg_right, neg_neg, ← A.mul001_assoc, A.mul00_comm z.1 x.1, add_neg_cancel]
      | inr z =>
        dsimp [prodAdd, prodSgn, mProd, abarVal, mBar]
        simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
          mul11_zero_right, zero_sub_g, sub_self_g,           add_zero, mul11_neg_left, neg_neg, A.mul011_assoc]
        congr 1
        rw [A.mul11_anticomm y1 (A.mul01 x.1 z), A.mul011_assoc, A.mul11_anticomm z y1,
            mul00_neg_right, neg_neg, add_neg_cancel]
    | inr x =>
      cases v with
      | inl z =>
        dsimp [prodAdd, prodSgn, mProd, abarVal, mBar]
        simp only [mul00_zero_right, mul01_zero_left, mul01_zero_right,
          mul11_zero_right, sub_zero_g, zero_sub_g, sub_self_g,           add_zero, mul00_neg_left, mul11_neg_right, neg_neg]
        congr 1
        rw [A.mul00_comm (A.mul11 y1 x) z.1, A.mul11_anticomm y1 (A.mul01 z.1 x),
            A.mul011_assoc, A.mul11_anticomm x y1, mul00_neg_right, neg_neg, neg_add_cancel]
      | inr z =>
        dsimp [prodAdd, prodSgn, mProd, abarVal, mBar]
        simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
          mul11_zero_left, mul11_zero_right, sub_zero_g, zero_sub_g, sub_self_g,           add_zero, mul01_neg_left, neg_neg, A.mul111_assoc y1 x z, neg_add_cancel]
  · dsimp at hy; subst hy
    cases u with
    | inl x =>
      cases v with
      | inl z =>
        dsimp [prodAdd, prodSgn, prodNeg, mProd, abarVal, mBar]
        simp only [mul01_zero_right,
          mul11_zero_right, sub_zero_g, sub_self_g, neg_zero_g,
          add_zero, A.mul00_assoc, add_neg_cancel]
      | inr z =>
        dsimp [prodAdd, prodSgn, prodNeg, mProd, abarVal, mBar]
        simp only [mul00_zero_right, mul01_zero_right,
          mul11_zero_left, mul11_zero_right, sub_zero_g, sub_self_g, neg_zero_g,
          add_zero, A.mul001_assoc, add_neg_cancel]
    | inr x =>
      cases v with
      | inl z =>
        dsimp [prodAdd, prodSgn, prodNeg, mProd, abarVal, mBar]
        simp only [mul00_zero_left, mul00_zero_right, mul01_zero_right, mul11_zero_left,
          mul11_zero_right, sub_zero_g, zero_sub_g, sub_self_g, neg_zero_g, add_zero,
          mul01_neg_right, neg_neg, ← A.mul001_assoc, A.mul00_comm z.1 y0, neg_add_cancel]
      | inr z =>
        dsimp [prodAdd, prodSgn, prodNeg, mProd, abarVal, mBar]
        simp only [mul00_zero_right, mul01_zero_left, mul01_zero_right,
          mul11_zero_left, mul11_zero_right, sub_zero_g, zero_sub_g, sub_self_g, neg_zero_g,
          add_zero, mul00_neg_right, neg_neg, A.mul011_assoc, neg_add_cancel]

private theorem abarVal_mBar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (u v : Abar A) :
    abarVal (mBar u v) = mProd A (abarVal u) (abarVal v) := by
  cases u <;> cases v <;>
    (dsimp [abarVal, mBar, mProd];
     simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
       mul11_zero_left, mul11_zero_right, sub_self_g, sub_eq_add_neg, neg_zero_g, add_zero, zero_add])

private theorem abarVal_dsBar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (u : Abar A) :
    abarVal (dsBar u) = dsProd A (abarVal u) := by
  cases u <;>
    (dsimp [abarVal, dsBar, dsProd]; simp only [d0_zero, d1_zero, neg_zero_g])

private theorem sPar_dsBar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u : Abar A) : sPar (dsBar u) = !(sPar u) := by
  cases u <;> rfl

private theorem sPar_mBar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u v : Abar A) : sPar (mBar u v) = !(sPar u ^^ sPar v) := by
  cases u <;> cases v <;> rfl

private theorem dsProd_mProd_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (u : Abar A) (y : A0 × A1) :
    prodAdd (dsProd A (mProd A (abarVal u) y))
            (prodAdd (mProd A (abarVal (dsBar u)) y)
                     (prodSgn (sPar u) (mProd A (abarVal u) (dsProd A y)))) = (0, 0) := by
  cases u with
  | inl x =>
    cases y with | mk y0 y1 =>
    dsimp [prodAdd, prodSgn, prodNeg, sPar, abarPar, dsProd, mProd, abarVal, dsBar]
    simp only [mul00_zero_left, mul01_zero_left, mul01_zero_right,
      mul11_zero_left, sub_zero_g, zero_sub_g,       mul11_neg_left, mul01_neg_right, mul00_neg_right,
      A.d1_mul01, A.d0_mul00, neg_add_group, neg_neg]
    congr 1
    · rw [add_add_add_comm_g, neg_add_cancel, zero_add, neg_add_cancel]
    · rw [add_add_add_comm_g, neg_add_cancel, zero_add, neg_add_cancel]
  | inr x =>
    cases y with | mk y0 y1 =>
    dsimp [prodAdd, prodSgn, sPar, abarPar, dsProd, mProd, abarVal, dsBar]
    simp only [mul00_zero_left, mul01_zero_left, mul01_zero_right,
      mul11_zero_left,       neg_zero_g, add_zero, zero_add, d1_neg, d0_neg, mul00_neg_left, mul01_neg_left,
      mul11_neg_right, A.d1_mul01, A.d0_mul11, sub_eq_add_neg, neg_add_group, neg_neg]
    congr 1
    · rw [A.mul00_comm (A.d1 x) y0, A.mul11_anticomm x (A.d0 y0)]
      exact add4_aabb_g _ _
    · rw [add_assoc (A.mul01 (A.d1 x) y1), add_comm (-A.mul01 (A.d1 y1) x), ← add_assoc (A.mul01 (A.d1 x) y1)]
      exact add4_ab_ba_g _ _

private theorem dsProd_mProd_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A0 × A1) (qy : Bool)
    (hy : if qy then y.2 = 0 else y.1 = 0) (u : Abar A) :
    prodAdd (dsProd A (mProd A y (abarVal u)))
            (prodAdd (mProd A (dsProd A y) (abarVal u))
                     (prodSgn qy (mProd A y (abarVal (dsBar u))))) = (0, 0) := by
  cases y with | mk y0 y1 =>
  cases qy
  · dsimp at hy; subst hy
    cases u with
    | inl x =>
      dsimp [prodAdd, prodSgn, dsProd, mProd, abarVal, dsBar]
      simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
        mul11_zero_right, d0_zero, sub_zero_g, zero_sub_g, sub_self_g,
        neg_zero_g, add_zero, d1_neg, mul00_neg_left, mul11_neg_right,
        A.d1_mul01, neg_neg, neg_add_group]
      congr 1
      rw [A.mul11_anticomm y1 (A.d0 x.1), A.mul00_comm (A.d1 y1) x.1]
      exact add4_aabb_g _ _
    | inr x =>
      dsimp [prodAdd, prodSgn, dsProd, mProd, abarVal, dsBar]
      simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
        mul11_zero_left, mul11_zero_right, d0_zero, d1_zero, sub_self_g,
        neg_zero_g, add_zero, zero_add, d0_neg, mul01_neg_left, A.d0_mul11, sub_eq_add_neg,
        neg_neg, neg_add_group]
      congr 1
      rw [add_assoc (A.mul01 (A.d1 y1) x), add_comm (-A.mul01 (A.d1 x) y1), ← add_assoc (A.mul01 (A.d1 y1) x)]
      exact add4_ab_ba_g _ _
  · dsimp at hy; subst hy
    cases u with
    | inl x =>
      dsimp [prodAdd, prodSgn, prodNeg, dsProd, mProd, abarVal, dsBar]
      simp only [mul00_zero_left, mul00_zero_right, mul01_zero_right,
        mul11_zero_left, mul11_zero_right, d1_zero, sub_zero_g, zero_sub_g, sub_self_g,
        neg_zero_g, add_zero, mul01_neg_right, A.d0_mul00, neg_add_group, neg_neg]
      congr 1
      rw [add_assoc, add_comm (-A.mul01 y0 (A.d0 x.1)), ← add_assoc]
      exact add4_ba_ab_g _ _
    | inr x =>
      dsimp [prodAdd, prodSgn, prodNeg, dsProd, mProd, abarVal, dsBar]
      simp only [mul00_zero_right, mul01_zero_left, mul01_zero_right,
        mul11_zero_left, mul11_zero_right, d0_zero, d1_zero, sub_zero_g, zero_sub_g, sub_self_g,
        neg_zero_g, add_zero, mul11_neg_left, mul00_neg_right, A.d1_mul01,
        neg_add_group, neg_neg]
      congr 1
      rw [add_assoc, add_comm (-A.mul00 y0 (A.d1 x)), ← add_assoc]
      exact add4_ba_ab_g _ _

/-! ### Section 2: Multilinearity & Part 1 (`dInt^2 = 0`, `bHoch^2 = 0`, `dInt ∘ bHoch + bHoch ∘ dInt = 0`) -/

private structure IsMultilin {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (F : List (Abar A) → A0 × A1) : Prop where
  add_slot : ∀ (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v),
    F (pre ++ abarAdd u v h :: suf) = prodAdd (F (pre ++ u :: suf)) (F (pre ++ v :: suf))
  smul_slot : ∀ (pre suf : List (Abar A)) (r : R) (u : Abar A),
    F (pre ++ abarSmul r u :: suf) = prodSmul A r (F (pre ++ u :: suf))

private theorem IsMultilin.of_cochain {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F : HochCochain A q) : IsMultilin A F.eval :=
  ⟨F.eval_add_slot, F.eval_smul_slot⟩


private theorem IsMultilin.add_head {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (u v : Abar A) (h : abarPar u = abarPar v) (suf : List (Abar A)) :
    F (abarAdd u v h :: suf) = prodAdd (F (u :: suf)) (F (v :: suf)) :=
  hF.add_slot [] suf u v h

private theorem IsMultilin.smul_head {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (r : R) (u : Abar A) (suf : List (Abar A)) :
    F (abarSmul r u :: suf) = prodSmul A r (F (u :: suf)) :=
  hF.smul_slot [] suf r u

private theorem IsMultilin.add_cons {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (w : Abar A) (pre suf : List (Abar A))
    (u v : Abar A) (h : abarPar u = abarPar v) :
    F (w :: (pre ++ abarAdd u v h :: suf)) =
      prodAdd (F (w :: (pre ++ u :: suf))) (F (w :: (pre ++ v :: suf))) :=
  hF.add_slot (w :: pre) suf u v h

private theorem IsMultilin.smul_cons {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (w : Abar A) (pre suf : List (Abar A)) (r : R) (u : Abar A) :
    F (w :: (pre ++ abarSmul r u :: suf)) =
      prodSmul A r (F (w :: (pre ++ u :: suf))) :=
  hF.smul_slot (w :: pre) suf r u

private theorem IsMultilin.cons {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (u : Abar A) : IsMultilin A (fun xs => F (u :: xs)) where
  add_slot pre suf v w h := hF.add_slot (u :: pre) suf v w h
  smul_slot pre suf r v := hF.smul_slot (u :: pre) suf r v

private theorem IsMultilin.zero_head {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (u : Abar A) (hu : abarVal u = (0, 0)) (suf : List (Abar A)) :
    F (u :: suf) = (0, 0) := by
  have heq : u = abarSmul (0 : R) u := by
    cases u with
    | inl x =>
      cases x with | mk x0 hx =>
      dsimp [abarVal] at hu
      have hx0 : x0 = 0 := congrArg Prod.fst hu
      subst hx0
      dsimp [abarSmul]; congr 1; apply Subtype.ext; exact (A.smul0_zero 0).symm
    | inr y =>
      dsimp [abarVal] at hu
      have hy0 : y = 0 := congrArg Prod.snd hu
      subst hy0
      dsimp [abarSmul]; congr 1; exact (A.smul1_zero 0).symm
  rw [heq]
  have h := hF.smul_slot [] suf 0 u
  dsimp at h
  rw [h, prodSmul_zero]

private theorem IsMultilin.add_head_eq_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (u v : Abar A) (hpar : abarPar u = abarPar v)
    (hsum : prodAdd (abarVal u) (abarVal v) = (0, 0)) (suf : List (Abar A)) :
    prodAdd (F (u :: suf)) (F (v :: suf)) = (0, 0) := by
  have ha := hF.add_slot [] suf u v hpar; dsimp at ha; rw [← ha]
  apply hF.zero_head
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      dsimp [abarAdd, abarVal, prodAdd] at hsum ⊢
      have h1 : x.1 + y.1 = 0 := congrArg Prod.fst hsum
      rw [h1]
    | inr _ => exact Bool.noConfusion hpar
  | inr x =>
    cases v with
    | inl _ => exact Bool.noConfusion hpar
    | inr y =>
      dsimp [abarAdd, abarVal, prodAdd] at hsum ⊢
      have h2 : x + y = 0 := congrArg Prod.snd hsum
      rw [h2]

private theorem IsMultilin.sum3_head_eq_zero {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (u v w : Abar A) (h1 : abarPar u = abarPar v) (h2 : abarPar v = abarPar w)
    (hsum : prodAdd (abarVal u) (prodAdd (abarVal v) (abarVal w)) = (0, 0))
    (suf : List (Abar A)) :
    prodAdd (F (u :: suf)) (prodAdd (F (v :: suf)) (F (w :: suf))) = (0, 0) := by
  have hpar_vw : abarPar (abarAdd v w h2) = abarPar v := by
    cases v <;> cases w <;> first | rfl | exact Bool.noConfusion h2
  have ha := hF.add_slot [] suf v w h2; dsimp at ha; rw [← ha]
  apply hF.add_head_eq_zero u (abarAdd v w h2) (h1.trans hpar_vw.symm)
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      cases w with
      | inl z => dsimp [abarAdd, abarVal, prodAdd] at hsum ⊢; rw [add_zero] at hsum; exact hsum
      | inr _ => exact Bool.noConfusion h2
    | inr _ => exact Bool.noConfusion h1
  | inr x =>
    cases v with
    | inl _ => exact Bool.noConfusion h1
    | inr y =>
      cases w with
      | inl _ => exact Bool.noConfusion h2
      | inr z => dsimp [abarAdd, abarVal, prodAdd] at hsum ⊢; rw [add_zero] at hsum; exact hsum

private theorem d1Rec_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun l => prodAdd (F l) (G l)) xs = prodAdd (d1Rec F xs) (d1Rec G xs) := by
  induction xs generalizing F G with
  | nil => dsimp [d1Rec, prodAdd]; rw [add_zero, add_zero]
  | cons u us ih =>
    dsimp [d1Rec]
    rw [ih (fun ws => F (u :: ws)) (fun ws => G (u :: ws)), prodSgn_add, prodAdd_add_add_comm]

private theorem d1Rec_sgn {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (b : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun l => prodSgn b (F l)) xs = prodSgn b (d1Rec F xs) := by
  induction xs generalizing F with
  | nil => dsimp [d1Rec]; exact (prodSgn_zero b).symm
  | cons u us ih =>
    dsimp [d1Rec]
    rw [ih (fun ws => F (u :: ws)), ← prodSgn_xor, Bool.xor_comm (sPar u) b, prodSgn_xor, prodSgn_add]

private theorem d1Rec_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun l => prodNeg (F l)) xs = prodNeg (d1Rec F xs) :=
  d1Rec_sgn true F xs

private theorem d1Rec_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun l => prodSub (F l) (G l)) xs = prodSub (d1Rec F xs) (d1Rec G xs) := by
  have h : (fun l => prodSub (F l) (G l)) = (fun l => prodAdd (F l) (prodNeg (G l))) := by
    funext l; exact prodSub_eq_add_neg _ _
  rw [h, d1Rec_add, d1Rec_neg, ← prodSub_eq_add_neg]

private theorem d2Rec_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun l => prodAdd (F l) (G l)) xs = prodAdd (d2Rec F xs) (d2Rec G xs) := by
  induction xs generalizing F G with
  | nil => dsimp [d2Rec, prodAdd]; rw [add_zero, add_zero]
  | cons u us ih =>
    cases us with
    | nil => dsimp [d2Rec, prodAdd]; rw [add_zero, add_zero]
    | cons v ws =>
      dsimp [d2Rec]
      rw [ih (fun l => F (u :: l)) (fun l => G (u :: l)), prodSgn_add, prodAdd_add_add_comm]

private theorem d2Rec_sgn {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (b : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun l => prodSgn b (F l)) xs = prodSgn b (d2Rec F xs) := by
  induction xs generalizing F with
  | nil => dsimp [d2Rec]; exact (prodSgn_zero b).symm
  | cons u us ih =>
    cases us with
    | nil => dsimp [d2Rec]; exact (prodSgn_zero b).symm
    | cons v ws =>
      dsimp [d2Rec]
      rw [ih (fun l => F (u :: l)), ← prodSgn_xor, Bool.xor_comm (sPar u) b, prodSgn_xor, prodSgn_add]

private theorem d2Rec_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun l => prodNeg (F l)) xs = prodNeg (d2Rec F xs) :=
  d2Rec_sgn true F xs

private theorem d2Rec_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun l => prodSub (F l) (G l)) xs = prodSub (d2Rec F xs) (d2Rec G xs) := by
  have h : (fun l => prodSub (F l) (G l)) = (fun l => prodAdd (F l) (prodNeg (G l))) := by
    funext l; exact prodSub_eq_add_neg _ _
  rw [h, d2Rec_add, d2Rec_neg, ← prodSub_eq_add_neg]

private theorem rightOuter_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun l => prodAdd (F l) (G l)) xs = prodAdd (rightOuter F xs) (rightOuter G xs) := by
  induction xs generalizing F G with
  | nil => dsimp [rightOuter, prodAdd]; rw [add_zero, add_zero]
  | cons u us ih =>
    cases us with
    | nil => exact mProd_add_left A (F []) (G []) (abarVal u)
    | cons v ws => exact ih (fun l => F (u :: l)) (fun l => G (u :: l))

private theorem rightOuter_sgn {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (b : Bool) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun l => prodSgn b (F l)) xs = prodSgn b (rightOuter F xs) := by
  induction xs generalizing F with
  | nil => dsimp [rightOuter]; exact (prodSgn_zero b).symm
  | cons u us ih =>
    cases us with
    | nil => exact mProd_sgn_left A b (F []) (abarVal u)
    | cons v ws => exact ih (fun l => F (u :: l))

private theorem rightOuter_neg {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun l => prodNeg (F l)) xs = prodNeg (rightOuter F xs) :=
  rightOuter_sgn true F xs

private theorem rightOuter_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun l => prodSub (F l) (G l)) xs = prodSub (rightOuter F xs) (rightOuter G xs) := by
  have h : (fun l => prodSub (F l) (G l)) = (fun l => prodAdd (F l) (prodNeg (G l))) := by
    funext l; exact prodSub_eq_add_neg _ _
  rw [h, rightOuter_add, rightOuter_neg, ← prodSub_eq_add_neg]

private theorem d1Rec_dsProd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun l => dsProd A (F l)) xs = dsProd A (d1Rec F xs) := by
  induction xs generalizing F with
  | nil => dsimp [d1Rec, dsProd]; rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g]
  | cons u us ih =>
    dsimp [d1Rec]
    rw [ih (fun ws => F (u :: ws)), dsProd_add, dsProd_sgn]

private theorem d2Rec_dsProd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun l => dsProd A (F l)) xs = dsProd A (d2Rec F xs) := by
  induction xs generalizing F with
  | nil => dsimp [d2Rec, dsProd]; rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g]
  | cons u us ih =>
    cases us with
    | nil => dsimp [d2Rec, dsProd]; rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g]
    | cons v ws =>
      dsimp [d2Rec]
      rw [ih (fun l => F (u :: l)), dsProd_add, dsProd_sgn]

private theorem d1Rec_mProd_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (x : A0 × A1) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d1Rec (fun l => mProd A x (F l)) xs = mProd A x (d1Rec F xs) := by
  induction xs generalizing F with
  | nil => dsimp [d1Rec]; exact (mProd_zero_right A x).symm
  | cons u us ih =>
    dsimp [d1Rec]
    rw [ih (fun ws => F (u :: ws)), mProd_add_right, mProd_sgn_right]

private theorem d2Rec_mProd_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (x : A0 × A1) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun l => mProd A x (F l)) xs = mProd A x (d2Rec F xs) := by
  induction xs generalizing F with
  | nil => dsimp [d2Rec]; exact (mProd_zero_right A x).symm
  | cons u us ih =>
    cases us with
    | nil => dsimp [d2Rec]; exact (mProd_zero_right A x).symm
    | cons v ws =>
      dsimp [d2Rec]
      rw [ih (fun l => F (u :: l)), mProd_add_right, mProd_sgn_right]

private theorem d1Rec_d1Rec {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (hF : IsMultilin A F)
    (xs : List (Abar A)) : d1Rec (d1Rec F) xs = (0, 0) := by
  induction xs generalizing F with
  | nil => rfl
  | cons u us ih =>
    dsimp [d1Rec]
    have hdd : F (dsBar (dsBar u) :: us) = (0, 0) := by
      apply hF.zero_head
      rw [abarVal_dsBar, abarVal_dsBar, dsProd_dsProd]
    rw [hdd, prodZero_add, sPar_dsBar, d1Rec_add, d1Rec_sgn, ih (fun ws => F (u :: ws)) (hF.cons u),
        prodSgn_zero, prodAdd_zero, prodSgn_not, prodNeg_add_cancel]

private theorem d2Rec_d2Rec {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (hF : IsMultilin A F)
    (xs : List (Abar A)) : d2Rec (d2Rec F) xs = (0, 0) := by
  induction xs generalizing F with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v ws =>
      cases ws with
      | nil => dsimp [d2Rec]; rw [prodSgn_zero, prodAdd_zero]
      | cons w zs =>
        -- Unfold outer d2Rec on (u :: v :: w :: zs):
        change prodAdd (d2Rec F (mBar u v :: w :: zs))
          (prodSgn (sPar u) (d2Rec (fun l => d2Rec F (u :: l)) (v :: w :: zs))) = (0, 0)
        -- Unfold inner d2Rec on (mBar u v :: w :: zs) and one step on (v :: w :: zs):
        change prodAdd
          (prodAdd (F (mBar (mBar u v) w :: zs))
            (prodSgn (sPar (mBar u v)) (d2Rec (fun l => F (mBar u v :: l)) (w :: zs))))
          (prodSgn (sPar u)
            (prodAdd (d2Rec F (u :: mBar v w :: zs))
              (prodSgn (sPar v) (d2Rec (fun y => d2Rec F (u :: v :: y)) (w :: zs))))) = (0, 0)
        -- Unfold d2Rec F (u :: mBar v w :: zs) and d2Rec F (u :: v :: y):
        have hstep1 : d2Rec F (u :: mBar v w :: zs) =
            prodAdd (F (mBar u (mBar v w) :: zs))
              (prodSgn (sPar u) (d2Rec (fun x => F (u :: x)) (mBar v w :: zs))) := rfl
        have hstep2 : (fun y => d2Rec F (u :: v :: y)) =
            (fun y => prodAdd (F (mBar u v :: y))
              (prodSgn (sPar u) (d2Rec (fun x => F (u :: x)) (v :: y)))) := rfl
        rw [hstep1, hstep2, d2Rec_add, d2Rec_sgn]
        have hassoc : prodAdd (F (mBar (mBar u v) w :: zs))
                              (prodSgn (sPar u) (F (mBar u (mBar v w) :: zs))) = (0, 0) := by
          have hp : abarPar (mBar (mBar u v) w) = abarPar (mBar u (mBar v w)) := by
            cases u <;> cases v <;> cases w <;> rfl
          have hval : prodAdd (abarVal (mBar (mBar u v) w))
                              (prodSgn (sPar u) (abarVal (mBar u (mBar v w)))) = (0, 0) := by
            rw [abarVal_mBar, abarVal_mBar, abarVal_mBar, abarVal_mBar]
            exact mProd_assoc_left A u (abarVal v) (abarVal w)
          cases hs : sPar u
          · rw [hs] at hval; dsimp [prodSgn] at hval ⊢
            exact hF.add_head_eq_zero _ _ hp hval zs
          · rw [hs] at hval; dsimp [prodSgn] at hval ⊢
            have hneg : abarVal (mBar (mBar u v) w) = abarVal (mBar u (mBar v w)) := by
              have h := prodEq_of_add_eq_zero hval
              rw [prodNeg_neg] at h; exact h
            have hneg2 : abarVal (mBar (mBar u v) w) = prodNeg (prodNeg (abarVal (mBar u (mBar v w)))) := by
              rw [prodNeg_neg]; exact hneg
            -- Wait: if sPar u = true, prodSgn true x = prodNeg x, so hval says abarVal lhs + (- abarVal rhs) = 0,
            -- hence abarVal lhs = abarVal rhs, so F lhs + (- F rhs) = 0!
            have heq : mBar (mBar u v) w = mBar u (mBar v w) := by
              cases h1 : mBar (mBar u v) w with
              | inl a =>
                cases h2 : mBar u (mBar v w) with
                | inl b =>
                  rw [h1, h2] at hneg; dsimp [abarVal] at hneg
                  congr 1; apply Subtype.ext; exact congrArg Prod.fst hneg
                | inr _ => rw [h1, h2] at hp; exact Bool.noConfusion hp
              | inr a =>
                cases h2 : mBar u (mBar v w) with
                | inl _ => rw [h1, h2] at hp; exact Bool.noConfusion hp
                | inr b =>
                  rw [h1, h2] at hneg; dsimp [abarVal] at hneg
                  congr 1; exact congrArg Prod.snd hneg
            rw [heq, prodAdd_neg_cancel]
        have hih : d2Rec (d2Rec (fun x => F (u :: x))) (v :: w :: zs) = (0, 0) :=
          ih (fun x => F (u :: x)) (hF.cons u)
        change prodAdd (d2Rec (fun x => F (u :: x)) (mBar v w :: zs))
          (prodSgn (sPar v) (d2Rec (fun y => d2Rec (fun x => F (u :: x)) (v :: y)) (w :: zs))) = (0, 0) at hih
        simp only [sPar_mBar, prodSgn_add, ← prodSgn_xor, Bool.xor_self]
        have hb1 : (sPar u ^^ (sPar v ^^ sPar u)) = sPar v := by cases sPar u <;> cases sPar v <;> rfl
        rw [hb1]
        -- Simplify prodSgn false x = x
        have hsf : ∀ x : A0 × A1, prodSgn false x = x := fun _ => rfl
        rw [hsf]
        -- Group the 4 terms: (T1 + T2) + ((T3 + T4) + (T5 + T6))
        -- T1 + T3 = hassoc = 0
        -- T2 + T5 = prodSgn (!(sPar u ^^ sPar v)) X + prodSgn (sPar u ^^ sPar v) X = 0
        -- T4 + T6 = hih = 0
        rw [prodAdd_add_add_comm (prodSgn (sPar u) (F (mBar u (mBar v w) :: zs))) _ (prodSgn (sPar u ^^ sPar v) _),
            ← prodAdd_assoc (prodAdd (F (mBar (mBar u v) w :: zs)) _),
            prodAdd_add_add_comm (F (mBar (mBar u v) w :: zs)),
            hassoc, prodSgn_not, prodNeg_add_cancel, prodZero_add, prodZero_add]
        exact hih

private theorem d1Rec_d2Rec_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) (hF : IsMultilin A F)
    (xs : List (Abar A)) :
    prodAdd (d1Rec (d2Rec F) xs) (d2Rec (d1Rec F) xs) = (0, 0) := by
  induction xs generalizing F with
  | nil => dsimp [d1Rec, d2Rec, prodAdd]; rw [add_zero, add_zero]
  | cons u us ih =>
    cases us with
    | nil => dsimp [d1Rec, d2Rec, prodAdd]; rw [prodSgn_zero, add_zero, add_zero, add_zero, add_zero]
    | cons v ws =>
      change prodAdd
        (prodAdd (d2Rec F (dsBar u :: v :: ws))
          (prodSgn (sPar u) (d1Rec (fun l => d2Rec F (u :: l)) (v :: ws))))
        (prodAdd (d1Rec F (mBar u v :: ws))
          (prodSgn (sPar u) (d2Rec (fun l => d1Rec F (u :: l)) (v :: ws)))) = (0, 0)
      have h1 : d2Rec F (dsBar u :: v :: ws) =
          prodAdd (F (mBar (dsBar u) v :: ws))
            (prodSgn (sPar (dsBar u)) (d2Rec (fun l => F (dsBar u :: l)) (v :: ws))) := rfl
      have h2 : d1Rec (fun l => d2Rec F (u :: l)) (v :: ws) =
          prodAdd (d2Rec F (u :: dsBar v :: ws))
            (prodSgn (sPar v) (d1Rec (fun y => d2Rec F (u :: v :: y)) ws)) := rfl
      have h2a : d2Rec F (u :: dsBar v :: ws) =
          prodAdd (F (mBar u (dsBar v) :: ws))
            (prodSgn (sPar u) (d2Rec (fun x => F (u :: x)) (dsBar v :: ws))) := rfl
      have h2b : (fun y => d2Rec F (u :: v :: y)) =
          (fun y => prodAdd (F (mBar u v :: y))
            (prodSgn (sPar u) (d2Rec (fun x => F (u :: x)) (v :: y)))) := rfl
      have h3 : d1Rec F (mBar u v :: ws) =
          prodAdd (F (dsBar (mBar u v) :: ws))
            (prodSgn (sPar (mBar u v)) (d1Rec (fun l => F (mBar u v :: l)) ws)) := rfl
      have h4 : (fun l => d1Rec F (u :: l)) =
          (fun l => prodAdd (F (dsBar u :: l))
            (prodSgn (sPar u) (d1Rec (fun x => F (u :: x)) l))) := rfl
      rw [h1, h2, h2a, h2b, h3, h4, d1Rec_add, d1Rec_sgn, d2Rec_add, d2Rec_sgn,
          sPar_dsBar, sPar_mBar]
      -- Leibniz cancellation on the 3 head terms:
      have hleib : prodAdd (F (dsBar (mBar u v) :: ws))
          (prodAdd (F (mBar (dsBar u) v :: ws))
                   (prodSgn (sPar u) (F (mBar u (dsBar v) :: ws)))) = (0, 0) := by
        have hp1 : abarPar (dsBar (mBar u v)) = abarPar (mBar (dsBar u) v) := by
          cases u <;> cases v <;> rfl
        have hp2 : abarPar (mBar (dsBar u) v) = abarPar (mBar u (dsBar v)) := by
          cases u <;> cases v <;> rfl
        have hval := dsProd_mProd_left A u (abarVal v)
        rw [← abarVal_mBar, ← abarVal_dsBar, ← abarVal_mBar, ← abarVal_dsBar, ← abarVal_mBar] at hval
        cases hs : sPar u
        · rw [hs] at hval; dsimp [prodSgn] at hval ⊢
          exact hF.sum3_head_eq_zero _ _ _ hp1 hp2 hval ws
        · rw [hs] at hval; dsimp [prodSgn] at hval ⊢
          have hpar_neg : abarPar (abarSmul (-1 : R) (mBar u (dsBar v))) = abarPar (mBar u (dsBar v)) := by
            cases mBar u (dsBar v) <;> rfl
          have hval_neg : abarVal (abarSmul (-1 : R) (mBar u (dsBar v))) =
              prodNeg (abarVal (mBar u (dsBar v))) := by
            cases mBar u (dsBar v) with
            | inl x => dsimp [abarSmul, abarVal, prodNeg]; rw [smul0_neg_one, neg_zero_g]
            | inr y => dsimp [abarSmul, abarVal, prodNeg]; rw [smul1_neg_one, neg_zero_g]
          have hsm := hF.smul_slot [] ws (-1 : R) (mBar u (dsBar v))
          dsimp at hsm
          rw [prodSmul_neg_one] at hsm
          rw [← hsm]
          apply hF.sum3_head_eq_zero _ _ _ hp1 (hp2.trans hpar_neg.symm)
          rw [hval_neg]; exact hval
      have hih : prodAdd (d1Rec (d2Rec (fun x => F (u :: x))) (v :: ws))
                         (d2Rec (d1Rec (fun x => F (u :: x))) (v :: ws)) = (0, 0) :=
        ih (fun x => F (u :: x)) (hF.cons u)
      have hih_unfold : d1Rec (d2Rec (fun x => F (u :: x))) (v :: ws) =
          prodAdd (d2Rec (fun x => F (u :: x)) (dsBar v :: ws))
            (prodSgn (sPar v) (d1Rec (fun y => d2Rec (fun x => F (u :: x)) (v :: y)) ws)) := rfl
      rw [hih_unfold] at hih
      -- Simplify signs:
      simp only [prodSgn_add, ← prodSgn_xor, Bool.xor_self]
      have hb1 : (sPar u ^^ (sPar v ^^ sPar u)) = sPar v := by cases sPar u <;> cases sPar v <;> rfl
      rw [hb1]
      have hsf : ∀ x : A0 × A1, prodSgn false x = x := fun _ => rfl
      simp only [hsf, prodSgn_not]
      -- Now we have 8 terms that cancel in 4 clean pairs/triples:
      -- Let's name the 8 terms to combine cleanly!
      let A1 := F (mBar (dsBar u) v :: ws)
      let B1 := prodSgn (sPar u) (d2Rec (fun l => F (dsBar u :: l)) (v :: ws))
      let A2 := prodSgn (sPar u) (F (mBar u (dsBar v) :: ws))
      let C1 := d2Rec (fun x => F (u :: x)) (dsBar v :: ws)
      let D1 := prodSgn (sPar u ^^ sPar v) (d1Rec (fun l => F (mBar u v :: l)) ws)
      let C2 := prodSgn (sPar v) (d1Rec (fun y => d2Rec (fun x => F (u :: x)) (v :: y)) ws)
      let A3 := F (dsBar (mBar u v) :: ws)
      let C3 := d2Rec (d1Rec (fun x => F (u :: x))) (v :: ws)
      -- Goal is: ((A1 + -B1) + ((A2 + C1) + (D1 + C2))) + ((A3 + -D1) + (B1 + C3)) = (0, 0)
      -- where A3 + (A1 + A2) = 0, (C1 + C2) + C3 = 0, -B1 + B1 = 0, D1 + -D1 = 0!
      have hsum8 : prodAdd
          (prodAdd (prodAdd A1 (prodNeg B1)) (prodAdd (prodAdd A2 C1) (prodAdd D1 C2)))
          (prodAdd (prodAdd A3 (prodNeg D1)) (prodAdd B1 C3)) =
          prodAdd
            (prodAdd (prodAdd A3 (prodAdd A1 A2)) (prodAdd (prodAdd C1 C2) C3))
            (prodAdd (prodAdd (prodNeg B1) B1) (prodAdd D1 (prodNeg D1))) := by
        calc
          prodAdd (prodAdd (prodAdd A1 (prodNeg B1)) (prodAdd (prodAdd A2 C1) (prodAdd D1 C2)))
                  (prodAdd (prodAdd A3 (prodNeg D1)) (prodAdd B1 C3))
            = prodAdd (prodAdd (prodAdd A1 (prodNeg B1)) (prodAdd (prodAdd A2 D1) (prodAdd C1 C2)))
                      (prodAdd (prodAdd A3 (prodAdd B1 (prodNeg D1))) C3) := by
                rw [prodAdd_add_add_comm A2 C1 D1 C2, prodAdd_add_add_comm A3 (prodNeg D1) B1 C3,
                    prodAdd_comm (prodNeg D1) C3, prodAdd_comm C3 (prodNeg D1),
                    ← prodAdd_assoc (prodAdd A3 B1) (prodNeg D1) C3, prodAdd_assoc A3 B1 (prodNeg D1)]
          _ = prodAdd (prodAdd (prodAdd (prodAdd A1 A2) (prodAdd (prodNeg B1) D1)) (prodAdd C1 C2))
                      (prodAdd (prodAdd A3 (prodAdd B1 (prodNeg D1))) C3) := by
                rw [← prodAdd_assoc (prodAdd A1 (prodNeg B1)) (prodAdd A2 D1) (prodAdd C1 C2),
                    prodAdd_add_add_comm A1 (prodNeg B1) A2 D1]
          _ = prodAdd (prodAdd (prodAdd (prodAdd A1 A2) (prodAdd (prodNeg B1) D1))
                               (prodAdd A3 (prodAdd B1 (prodNeg D1))))
                      (prodAdd (prodAdd C1 C2) C3) := by
                rw [prodAdd_add_add_comm]
          _ = prodAdd (prodAdd (prodAdd (prodAdd A1 A2) A3)
                               (prodAdd (prodAdd (prodNeg B1) D1) (prodAdd B1 (prodNeg D1))))
                      (prodAdd (prodAdd C1 C2) C3) := by
                rw [prodAdd_add_add_comm (prodAdd A1 A2) (prodAdd (prodNeg B1) D1) A3]
          _ = prodAdd (prodAdd (prodAdd A3 (prodAdd A1 A2))
                               (prodAdd (prodAdd (prodNeg B1) B1) (prodAdd D1 (prodNeg D1))))
                      (prodAdd (prodAdd C1 C2) C3) := by
                rw [prodAdd_comm (prodAdd A1 A2) A3, prodAdd_add_add_comm (prodNeg B1) D1 B1 (prodNeg D1)]
          _ = prodAdd (prodAdd (prodAdd A3 (prodAdd A1 A2)) (prodAdd (prodAdd C1 C2) C3))
                      (prodAdd (prodAdd (prodNeg B1) B1) (prodAdd D1 (prodNeg D1))) := by
                rw [prodAdd_assoc (prodAdd A3 (prodAdd A1 A2)),
                    prodAdd_comm (prodAdd (prodAdd (prodNeg B1) B1) (prodAdd D1 (prodNeg D1))),
                    ← prodAdd_assoc (prodAdd A3 (prodAdd A1 A2))]
      rw [hsum8, hleib, hih, prodNeg_add_cancel, prodAdd_neg_cancel, prodAdd_zero, prodAdd_zero]

private theorem dInt_dInt {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1) (hF : IsMultilin A F)
    (xs : List (Abar A)) :
    dIntEval (q := !q) (dIntEval (q := q) F) xs = (0, 0) := by
  have hdi : dIntEval (q := q) F = fun l => prodSub (dsProd A (F l)) (prodSgn q (d1Rec F l)) := rfl
  dsimp [dIntEval]
  rw [hdi, dsProd_sub, dsProd_dsProd, dsProd_sgn, d1Rec_sub, d1Rec_dsProd, d1Rec_sgn,
      d1Rec_d1Rec F hF xs, prodSgn_zero, prodSub_eq_add_neg, prodSub_eq_add_neg, prodSub_eq_add_neg,
      prodNeg_zero, prodAdd_zero, prodZero_add, prodSgn_not, prodNeg_neg, prodNeg_add_cancel]

private theorem rightOuter_rightOuter_d2 {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    prodAdd (rightOuter (rightOuter F) xs)
            (prodSub (prodSgn q (d2Rec (rightOuter F) xs))
                     (prodSgn q (rightOuter (d2Rec F) xs))) = (0, 0) := by
  induction xs generalizing q F with
  | nil => dsimp [rightOuter, d2Rec]; rw [prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero, prodAdd_zero]
  | cons u us ih =>
    cases us with
    | nil =>
      dsimp [rightOuter, d2Rec]
      rw [mProd_zero_left, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero, prodAdd_zero]
    | cons v ws =>
      cases ws with
      | nil =>
        dsimp [rightOuter, d2Rec]
        rw [mProd_zero_left, prodSgn_zero, prodAdd_zero, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
        have hp0 := hpar []
        simp only [listSPar, Bool.xor_false] at hp0
        exact mProd_assoc_right A (F []) q hp0 u v
      | cons w zs =>
        have h1 : rightOuter (rightOuter F) (u :: v :: w :: zs) =
            rightOuter (rightOuter (fun l => F (u :: l))) (v :: w :: zs) := rfl
        have h2 : d2Rec (rightOuter F) (u :: v :: w :: zs) =
            prodAdd (rightOuter (fun l => F (mBar u v :: l)) (w :: zs))
                    (prodSgn (sPar u) (d2Rec (rightOuter (fun l => F (u :: l))) (v :: w :: zs))) := rfl
        have h3 : rightOuter (d2Rec F) (u :: v :: w :: zs) =
            prodAdd (rightOuter (fun l => F (mBar u v :: l)) (w :: zs))
                    (prodSgn (sPar u) (rightOuter (d2Rec (fun l => F (u :: l))) (v :: w :: zs))) := by
          have hs : (fun l => d2Rec F (u :: v :: l)) =
              (fun l => prodAdd (F (mBar u v :: l))
                (prodSgn (sPar u) (d2Rec (fun x => F (u :: x)) (v :: l)))) := rfl
          change rightOuter (fun l => d2Rec F (u :: v :: l)) (w :: zs) = _
          rw [hs, rightOuter_add, rightOuter_sgn]
          rfl
        rw [h1, h2, h3, prodSgn_add, prodSgn_add,
            prodSub_eq_add_neg, prodNeg_add, prodAdd_add_add_comm, prodAdd_neg_cancel, prodZero_add,
            ← prodSub_eq_add_neg, ← prodSgn_xor, ← prodSgn_xor]
        apply ih (q ^^ sPar u) (fun l => F (u :: l))
        intro l
        have hp := hpar (u :: l)
        dsimp [listSPar] at hp
        rw [Bool.xor_assoc]
        exact hp

private theorem rightOuter_mProd_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u : Abar A) (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    prodAdd (rightOuter (fun l => mProd A (abarVal u) (F l)) xs)
            (prodSgn (sPar u) (mProd A (abarVal u) (rightOuter F xs))) = (0, 0) := by
  induction xs generalizing F with
  | nil => dsimp [rightOuter]; rw [mProd_zero_right, prodSgn_zero, prodAdd_zero]
  | cons v vs ih =>
    cases vs with
    | nil => exact mProd_assoc_left A u (F []) (abarVal v)
    | cons w ws => exact ih (fun l => F (v :: l))

private theorem d2Rec_congr_nonempty {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F G : List (Abar A) → A0 × A1}
    (h : ∀ l, l ≠ [] → F l = G l) (xs : List (Abar A)) :
    d2Rec F xs = d2Rec G xs := by
  induction xs generalizing F G with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v ws =>
      dsimp [d2Rec]
      rw [h (mBar u v :: ws) (List.cons_ne_nil _ _)]
      congr 2
      exact ih (fun l _ => h (u :: l) (List.cons_ne_nil _ _))

private theorem bHoch_bHoch {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hF : IsMultilin A F)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    bHochEval (q := !q) (bHochEval (q := q) F) xs = (0, 0) := by
  cases xs with
  | nil => rfl
  | cons u us =>
    cases us with
    | nil =>
      dsimp [bHochEval, rightOuter, d2Rec]
      rw [mProd_zero_right, mProd_zero_left, prodSgn_zero, prodSgn_zero,
          prodAdd_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
    | cons v ws =>
      dsimp [bHochEval]
      have hR_unfold : rightOuter (bHochEval (q := q) F) (u :: v :: ws) =
          prodSub (prodAdd (prodSgn (q && sPar u) (rightOuter (fun l => mProd A (abarVal u) (F l)) (v :: ws)))
                           (rightOuter (rightOuter F) (u :: v :: ws)))
                  (prodSgn q (rightOuter (d2Rec F) (u :: v :: ws))) := by
        have hstep : (fun l => bHochEval (q := q) F (u :: l)) =
            (fun l => prodSub
              (prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (F l)))
                       (rightOuter F (u :: l)))
              (prodSgn q (d2Rec F (u :: l)))) := rfl
        change rightOuter (fun l => bHochEval (q := q) F (u :: l)) (v :: ws) = _
        rw [hstep, rightOuter_sub, rightOuter_add, rightOuter_sgn, rightOuter_sgn]
        rfl
      have hD_unfold : d2Rec (bHochEval (q := q) F) (u :: v :: ws) =
          prodAdd
            (prodSub (prodAdd (prodSgn (q && sPar (mBar u v)) (mProd A (abarVal (mBar u v)) (F ws)))
                              (rightOuter F (mBar u v :: ws)))
                     (prodSgn q (d2Rec F (mBar u v :: ws))))
            (prodSgn (sPar u)
              (prodSub (prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (d2Rec F (v :: ws))))
                                (d2Rec (rightOuter (fun x => F (u :: x))) (v :: ws)))
                       (prodSgn q (d2Rec (fun l => d2Rec F (u :: l)) (v :: ws))))) := by
        have hstep : (fun l => bHochEval (q := q) F (u :: l)) =
            (fun l => prodSub
              (prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (F l)))
                       (rightOuter F (u :: l)))
              (prodSgn q (d2Rec F (u :: l)))) := rfl
        have hro : d2Rec (fun l => rightOuter F (u :: l)) (v :: ws) =
            d2Rec (rightOuter (fun x => F (u :: x))) (v :: ws) := by
          apply d2Rec_congr_nonempty
          intro l hl
          cases l with
          | nil => exact absurd rfl hl
          | cons _ _ => rfl
        change prodAdd (bHochEval (q := q) F (mBar u v :: ws))
          (prodSgn (sPar u) (d2Rec (fun l => bHochEval (q := q) F (u :: l)) (v :: ws))) = _
        rw [hstep, d2Rec_sub, d2Rec_add, d2Rec_sgn, d2Rec_sgn, d2Rec_mProd_left, hro]
        rfl
      rw [hR_unfold, hD_unfold, mProd_sub_right, mProd_add_right, mProd_sgn_right, mProd_sgn_right,
          prodSgn_sub, prodSgn_add, prodSgn_add, prodSgn_sub, prodSgn_add, prodSgn_sub, prodSgn_add]
      have hLL : prodAdd
          (prodSgn (!q && sPar u) (prodSgn (q && sPar v) (mProd A (abarVal u) (mProd A (abarVal v) (F ws)))))
          (prodNeg (prodSgn (!q) (prodSgn (q && sPar (mBar u v)) (mProd A (abarVal (mBar u v)) (F ws))))) = (0, 0) := by
        rw [← prodSgn_xor, ← prodSgn_xor, ← prodSgn_not, sPar_mBar]
        have h := mProd_assoc_left A u (abarVal v) (F ws)
        rw [← abarVal_mBar] at h
        have hbool : ((!q && sPar u) ^^ (q && sPar v)) = ((!((!q) ^^ (q && !(sPar u ^^ sPar v)))) ^^ sPar u) := by
          cases q <;> cases sPar u <;> cases sPar v <;> rfl
        rw [hbool, prodSgn_xor, ← prodSgn_add, prodAdd_comm, h, prodSgn_zero]
      have hLR : prodAdd
          (prodSgn (!q && sPar u) (mProd A (abarVal u) (rightOuter F (v :: ws))))
          (prodSgn (q && sPar u) (rightOuter (fun l => mProd A (abarVal u) (F l)) (v :: ws))) = (0, 0) := by
        have h := rightOuter_mProd_left u F (v :: ws)
        have hbool : (!q && sPar u) = ((q && sPar u) ^^ sPar u) := by
          cases q <;> cases sPar u <;> rfl
        rw [hbool, prodSgn_xor, ← prodSgn_add, prodAdd_comm, h, prodSgn_zero]
      have hLD : prodAdd
          (prodNeg (prodSgn (!q && sPar u) (prodSgn q (mProd A (abarVal u) (d2Rec F (v :: ws))))))
          (prodNeg (prodSgn (!q) (prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d2Rec F (v :: ws))))))) = (0, 0) := by
        rw [← prodSgn_xor, ← prodSgn_xor, ← prodSgn_xor, ← prodSgn_not, ← prodSgn_not]
        have hbool : (!((!q && sPar u) ^^ q)) = !(!((!q) ^^ sPar u ^^ (q && sPar u))) := by
          cases q <;> cases sPar u <;> rfl
        rw [hbool, prodSgn_not, prodNeg_add_cancel]
      have hRR := rightOuter_rightOuter_d2 q F hpar (u :: v :: ws)
      have hRR_d2 : d2Rec (rightOuter F) (u :: v :: ws) =
          prodAdd (rightOuter F (mBar u v :: ws))
                  (prodSgn (sPar u) (d2Rec (rightOuter (fun x => F (u :: x))) (v :: ws))) := by
        change prodAdd (rightOuter F (mBar u v :: ws))
          (prodSgn (sPar u) (d2Rec (fun l => rightOuter F (u :: l)) (v :: ws))) = _
        congr 2
        exact d2Rec_congr_nonempty (fun l hl => by cases l with | nil => exact absurd rfl hl | cons _ _ => rfl) (v :: ws)
      rw [hRR_d2] at hRR
      have hDD := d2Rec_d2Rec F hF (u :: v :: ws)
      have hDD_unfold : d2Rec (d2Rec F) (u :: v :: ws) =
          prodAdd (d2Rec F (mBar u v :: ws))
                  (prodSgn (sPar u) (d2Rec (fun l => d2Rec F (u :: l)) (v :: ws))) := rfl
      rw [hDD_unfold] at hDD
      simp only [prodSub_eq_add_neg, prodNeg_add, prodNeg_neg, prodSgn_neg, prodSgn_add]
      have hsq1 : prodSgn (!q) (prodSgn q (d2Rec F (mBar u v :: ws))) = prodNeg (d2Rec F (mBar u v :: ws)) := by
        rw [← prodSgn_xor, Bool.not_xor_self]; rfl
      have hsq2 : prodNeg (prodSgn (!q) (rightOuter F (mBar u v :: ws))) = prodSgn q (rightOuter F (mBar u v :: ws)) := by
        rw [prodSgn_not, prodNeg_neg]
      have hsq3 : prodNeg (prodSgn (!q) (prodSgn (sPar u) (d2Rec (rightOuter (fun x => F (u :: x))) (v :: ws)))) =
                  prodSgn q (prodSgn (sPar u) (d2Rec (rightOuter (fun x => F (u :: x))) (v :: ws))) := by
        rw [prodSgn_not, prodNeg_neg]
      have hsq4 : prodSgn (!q) (prodSgn (sPar u) (prodSgn q (d2Rec (fun l => d2Rec F (u :: l)) (v :: ws)))) =
                  prodNeg (prodSgn (sPar u) (d2Rec (fun l => d2Rec F (u :: l)) (v :: ws))) := by
        rw [← prodSgn_xor, ← prodSgn_xor]
        have hb : (((!q) ^^ sPar u) ^^ q) = !(sPar u) := by cases q <;> cases sPar u <;> rfl
        rw [hb, prodSgn_not]
      rw [hsq1, hsq2, hsq3, hsq4]
      rw [prodSgn_add, prodSub_eq_add_neg] at hRR
      let X1 := prodSgn (!q && sPar u) (prodSgn (q && sPar v) (mProd A (abarVal u) (mProd A (abarVal v) (F ws))))
      let X2 := prodSgn (!q && sPar u) (mProd A (abarVal u) (rightOuter F (v :: ws)))
      let X3 := prodNeg (prodSgn (!q && sPar u) (prodSgn q (mProd A (abarVal u) (d2Rec F (v :: ws)))))
      let X4 := prodSgn (q && sPar u) (rightOuter (fun l => mProd A (abarVal u) (F l)) (v :: ws))
      let X5 := rightOuter (rightOuter F) (u :: v :: ws)
      let X6 := prodNeg (prodSgn q (rightOuter (d2Rec F) (u :: v :: ws)))
      let Y1 := prodNeg (prodSgn (!q) (prodSgn (q && sPar (mBar u v)) (mProd A (abarVal (mBar u v)) (F ws))))
      let Y2 := prodSgn q (rightOuter F (mBar u v :: ws))
      let Y3 := prodNeg (d2Rec F (mBar u v :: ws))
      let Y4 := prodNeg (prodSgn (!q) (prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d2Rec F (v :: ws))))))
      let Y5 := prodSgn q (prodSgn (sPar u) (d2Rec (rightOuter (fun x => F (u :: x))) (v :: ws)))
      let Y6 := prodNeg (prodSgn (sPar u) (d2Rec (fun l => d2Rec F (u :: l)) (v :: ws)))
      have hDD_neg : prodAdd Y3 Y6 = (0, 0) := by
        rw [← prodNeg_add, hDD, prodNeg_zero]
      have hL_simp : prodAdd (prodAdd (prodAdd X1 X2) X3) (prodAdd (prodAdd X4 X5) X6) =
          prodAdd (prodAdd X1 X3) (prodAdd X5 X6) := by
        rw [prodAdd_add_add_comm (prodAdd X1 X2) X3 (prodAdd X4 X5) X6,
            prodAdd_comm X4 X5, prodAdd_add_add_comm X1 X2 X5 X4, hLR, prodAdd_zero,
            prodAdd_add_add_comm X1 X5 X3 X6]
      have hR_simp : prodAdd (prodAdd (prodAdd Y1 Y2) Y3) (prodAdd (prodAdd Y4 Y5) Y6) =
          prodAdd (prodAdd Y1 Y4) (prodAdd Y2 Y5) := by
        rw [prodAdd_add_add_comm (prodAdd Y1 Y2) Y3 (prodAdd Y4 Y5) Y6, hDD_neg, prodAdd_zero,
            prodAdd_add_add_comm Y1 Y2 Y4 Y5]
      rw [hL_simp, hR_simp, prodAdd_add_add_comm (prodAdd X1 X3) (prodAdd X5 X6),
          prodAdd_add_add_comm X1 X3 Y1 Y4, hLL, hLD, prodAdd_zero, prodZero_add,
          prodAdd_comm (prodAdd X5 X6), prodAdd_comm X5 X6, ← prodAdd_assoc (prodAdd Y2 Y5) X6 X5,
          prodAdd_comm (prodAdd (prodAdd Y2 Y5) X6) X5, hRR]

private theorem d1Rec_rightOuter_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    prodAdd (dsProd A (rightOuter F xs))
            (prodAdd (rightOuter (fun l => dsProd A (F l)) xs)
                     (prodSub (prodSgn q (d1Rec (rightOuter F) xs))
                              (prodSgn q (rightOuter (d1Rec F) xs)))) = (0, 0) := by
  induction xs generalizing q F with
  | nil =>
    dsimp [rightOuter, d1Rec, dsProd]
    simp only [d1_zero, d0_zero, neg_zero_g, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
  | cons u us ih =>
    cases us with
    | nil =>
      dsimp [rightOuter, d1Rec]
      rw [mProd_zero_left, prodSgn_zero, prodAdd_zero, prodSgn_zero,
          prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
      have hp0 := hpar []
      simp only [listSPar, Bool.xor_false] at hp0
      exact dsProd_mProd_right A (F []) q hp0 u
    | cons v ws =>
      have h1 : dsProd A (rightOuter F (u :: v :: ws)) =
          dsProd A (rightOuter (fun l => F (u :: l)) (v :: ws)) := rfl
      have h2 : rightOuter (fun l => dsProd A (F l)) (u :: v :: ws) =
          rightOuter (fun l => dsProd A (F (u :: l))) (v :: ws) := rfl
      have h3 : d1Rec (rightOuter F) (u :: v :: ws) =
          prodAdd (rightOuter F (dsBar u :: v :: ws))
                  (prodSgn (sPar u) (d1Rec (rightOuter (fun l => F (u :: l))) (v :: ws))) := by
        change prodAdd (rightOuter F (dsBar u :: v :: ws))
          (prodSgn (sPar u) (d1Rec (fun l => rightOuter F (u :: l)) (v :: ws))) = _
        congr 2
      have h4 : rightOuter (d1Rec F) (u :: v :: ws) =
          prodAdd (rightOuter F (dsBar u :: v :: ws))
                  (prodSgn (sPar u) (rightOuter (d1Rec (fun l => F (u :: l))) (v :: ws))) := by
        have hstep : (fun l => d1Rec F (u :: l)) =
            (fun l => prodAdd (F (dsBar u :: l)) (prodSgn (sPar u) (d1Rec (fun x => F (u :: x)) l))) := rfl
        change rightOuter (fun l => d1Rec F (u :: l)) (v :: ws) = _
        rw [hstep, rightOuter_add, rightOuter_sgn]
        rfl
      rw [h1, h2, h3, h4, prodSgn_add, prodSgn_add,
          prodSub_eq_add_neg, prodNeg_add, prodAdd_add_add_comm, prodAdd_neg_cancel, prodZero_add,
          ← prodSub_eq_add_neg, ← prodSgn_xor, ← prodSgn_xor]
      apply ih (q ^^ sPar u) (fun l => F (u :: l))
      intro l
      have hp := hpar (u :: l)
      dsimp [listSPar] at hp
      rw [Bool.xor_assoc]
      exact hp

private theorem dInt_bHoch_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hF : IsMultilin A F)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    prodAdd (dIntEval (q := !q) (bHochEval (q := q) F) xs)
            (bHochEval (q := !q) (dIntEval (q := q) F) xs) = (0, 0) := by
  cases xs with
  | nil =>
    dsimp [dIntEval, bHochEval, d1Rec, dsProd]
    simp only [d1_zero, d0_zero, neg_zero_g, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
  | cons u us =>
    dsimp [dIntEval, bHochEval]
    have hD1_unfold : d1Rec (bHochEval (q := q) F) (u :: us) =
        prodAdd
          (prodSub (prodAdd (prodSgn (q && sPar (dsBar u)) (mProd A (abarVal (dsBar u)) (F us)))
                            (rightOuter F (dsBar u :: us)))
                   (prodSgn q (d2Rec F (dsBar u :: us))))
          (prodSgn (sPar u)
            (prodSub (prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (d1Rec F us)))
                              (d1Rec (fun l => rightOuter F (u :: l)) us))
                     (prodSgn q (d1Rec (fun l => d2Rec F (u :: l)) us)))) := by
      have hstep : (fun l => bHochEval (q := q) F (u :: l)) =
          (fun l => prodSub
            (prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (F l)))
                     (rightOuter F (u :: l)))
            (prodSgn q (d2Rec F (u :: l)))) := rfl
      change prodAdd (bHochEval (q := q) F (dsBar u :: us))
        (prodSgn (sPar u) (d1Rec (fun l => bHochEval (q := q) F (u :: l)) us)) = _
      rw [hstep, d1Rec_sub, d1Rec_add, d1Rec_sgn, d1Rec_sgn, d1Rec_mProd_left]
      rfl
    have hR_dInt : rightOuter (dIntEval (q := q) F) (u :: us) =
        prodSub (rightOuter (fun l => dsProd A (F l)) (u :: us))
                (prodSgn q (rightOuter (d1Rec F) (u :: us))) := by
      have hstep : dIntEval (q := q) F =
          fun l => prodSub (dsProd A (F l)) (prodSgn q (d1Rec F l)) := rfl
      rw [hstep, rightOuter_sub, rightOuter_sgn]
    have hD2_dInt : d2Rec (dIntEval (q := q) F) (u :: us) =
        prodSub (dsProd A (d2Rec F (u :: us)))
                (prodSgn q (d2Rec (d1Rec F) (u :: us))) := by
      have hstep : dIntEval (q := q) F =
          fun l => prodSub (dsProd A (F l)) (prodSgn q (d1Rec F l)) := rfl
      rw [hstep, d2Rec_sub, d2Rec_dsProd, d2Rec_sgn]
    have hD1_R : d1Rec (rightOuter F) (u :: us) =
        prodAdd (rightOuter F (dsBar u :: us))
                (prodSgn (sPar u) (d1Rec (fun l => rightOuter F (u :: l)) us)) := rfl
    have hD1_D2 : d1Rec (d2Rec F) (u :: us) =
        prodAdd (d2Rec F (dsBar u :: us))
                (prodSgn (sPar u) (d1Rec (fun l => d2Rec F (u :: l)) us)) := rfl
    rw [hD1_unfold, hR_dInt, hD2_dInt]
    simp only [dsProd_sub, dsProd_add, dsProd_sgn, mProd_sub_right, mProd_sgn_right,
      prodSgn_sub, prodSgn_add]
    simp only [prodSub_eq_add_neg, prodNeg_add, prodNeg_neg, prodSgn_not q]
    -- Cancellation 1: Left outer Leibniz (3 terms)
    have hL3 : prodAdd (prodSgn (q && sPar u) (dsProd A (mProd A (abarVal u) (F us))))
        (prodAdd (prodSgn q (prodSgn (q && sPar (dsBar u)) (mProd A (abarVal (dsBar u)) (F us))))
                 (prodSgn (!q && sPar u) (mProd A (abarVal u) (dsProd A (F us))))) = (0, 0) := by
      rw [← prodSgn_xor, sPar_dsBar]
      have hb1 : (q ^^ (q && !(sPar u))) = (q && sPar u) := by cases q <;> cases sPar u <;> rfl
      have hb2 : (!q && sPar u) = ((q && sPar u) ^^ sPar u) := by cases q <;> cases sPar u <;> rfl
      rw [hb1, hb2, prodSgn_xor (q && sPar u) (sPar u), ← prodSgn_add, ← prodSgn_add,
          dsProd_mProd_left, prodSgn_zero]
    -- Cancellation 2: Left outer d1Rec (2 terms)
    have hL2 : prodAdd
        (prodSgn q (prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d1Rec F us)))))
        (prodNeg (prodSgn (!q && sPar u) (prodSgn q (mProd A (abarVal u) (d1Rec F us))))) = (0, 0) := by
      rw [← prodSgn_xor, ← prodSgn_xor, ← prodSgn_xor, ← prodSgn_not]
      have hb : ((q ^^ sPar u) ^^ (q && sPar u)) = (!(!((!q && sPar u) ^^ q))) := by
        cases q <;> cases sPar u <;> rfl
      rw [hb, prodSgn_not, prodNeg_add_cancel]
    -- Cancellation 3: Right outer (from d1Rec_rightOuter_add)
    have hR := d1Rec_rightOuter_add q F hpar (u :: us)
    rw [hD1_R, prodSgn_add, prodSub_eq_add_neg] at hR
    -- Cancellation 4: d2Rec vs dsProd (2 terms)
    have hD2ds : prodAdd (prodNeg (prodSgn q (dsProd A (d2Rec F (u :: us)))))
                         (prodSgn q (dsProd A (d2Rec F (u :: us)))) = (0, 0) :=
      prodNeg_add_cancel _
    -- Cancellation 5: d1Rec_d2Rec_add (3 terms)
    have hD12 := d1Rec_d2Rec_add F hF (u :: us)
    rw [hD1_D2] at hD12
    have hD12_neg : prodAdd
        (prodAdd (prodNeg (d2Rec F (dsBar u :: us)))
                 (prodNeg (prodSgn (sPar u) (d1Rec (fun l => d2Rec F (u :: l)) us))))
        (prodNeg (d2Rec (d1Rec F) (u :: us))) = (0, 0) := by
      rw [← prodNeg_add, ← prodNeg_add, hD12, prodNeg_zero]
    -- Simplify the remaining `prodSgn q (prodSgn q ...)` and `prodSgn q (prodSgn (sPar u) (prodSgn q ...))`
    have hq1 : prodSgn q (prodSgn q (d2Rec F (dsBar u :: us))) = d2Rec F (dsBar u :: us) := by
      rw [← prodSgn_xor, Bool.xor_self]; rfl
    have hq2 : prodSgn q (prodSgn (sPar u) (prodSgn q (d1Rec (fun l => d2Rec F (u :: l)) us))) =
               prodSgn (sPar u) (d1Rec (fun l => d2Rec F (u :: l)) us) := by
      rw [← prodSgn_xor, ← prodSgn_xor]
      have hb : ((q ^^ sPar u) ^^ q) = sPar u := by cases q <;> cases sPar u <;> rfl
      rw [hb]
    have hq3 : prodSgn q (prodSgn q (d2Rec (d1Rec F) (u :: us))) = d2Rec (d1Rec F) (u :: us) := by
      rw [← prodSgn_xor, Bool.xor_self]; rfl
    rw [hq1, hq2, hq3]
    -- Name the 12 terms cleanly:
    let A1 := prodSgn (q && sPar u) (dsProd A (mProd A (abarVal u) (F us)))
    let R1 := dsProd A (rightOuter F (u :: us))
    let M1 := prodNeg (prodSgn q (dsProd A (d2Rec F (u :: us))))
    let A2 := prodSgn q (prodSgn (q && sPar (dsBar u)) (mProd A (abarVal (dsBar u)) (F us)))
    let R3 := prodSgn q (rightOuter F (dsBar u :: us))
    let D1 := prodNeg (d2Rec F (dsBar u :: us))
    let B1 := prodSgn q (prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d1Rec F us))))
    let R4 := prodSgn q (prodSgn (sPar u) (d1Rec (fun l => rightOuter F (u :: l)) us))
    let D2 := prodNeg (prodSgn (sPar u) (d1Rec (fun l => d2Rec F (u :: l)) us))
    let A3 := prodSgn (!q && sPar u) (mProd A (abarVal u) (dsProd A (F us)))
    let B2 := prodNeg (prodSgn (!q && sPar u) (prodSgn q (mProd A (abarVal u) (d1Rec F us))))
    let R2 := rightOuter (fun l => dsProd A (F l)) (u :: us)
    let R5 := prodNeg (prodSgn q (rightOuter (d1Rec F) (u :: us)))
    let M2 := prodSgn q (dsProd A (d2Rec F (u :: us)))
    let D3 := prodNeg (d2Rec (d1Rec F) (u :: us))
    -- Note: `prodSgn (sPar u ^^ q)` appeared once where we did `Bool.xor_comm`; restore `prodSgn q (prodSgn (sPar u) ...)`
    -- Actually `R4` matches directly after `prodSgn_xor q (sPar u)`!
    -- Group Left half: ((A1 + R1) + M1) + (((A2 + R3) + D1) + ((B1 + R4) + D2))
    -- Group Right half: (((A3 + B2) + (R2 + R5)) + (M2 + D3))
    have hL : prodAdd (prodAdd (prodAdd A1 R1) M1)
                      (prodAdd (prodAdd (prodAdd A2 R3) D1) (prodAdd (prodAdd B1 R4) D2)) =
        prodAdd (prodAdd (prodAdd (prodAdd A1 A2) B1) (prodAdd (prodAdd R1 (prodAdd R3 R4)) M1))
                (prodAdd D1 D2) := by
      calc
        prodAdd (prodAdd (prodAdd A1 R1) M1)
                (prodAdd (prodAdd (prodAdd A2 R3) D1) (prodAdd (prodAdd B1 R4) D2))
          = prodAdd (prodAdd (prodAdd A1 R1) M1)
                    (prodAdd (prodAdd (prodAdd A2 R3) (prodAdd B1 R4)) (prodAdd D1 D2)) := by
              rw [prodAdd_add_add_comm (prodAdd A2 R3) D1 (prodAdd B1 R4) D2]
        _ = prodAdd (prodAdd (prodAdd (prodAdd A1 R1) M1) (prodAdd (prodAdd A2 B1) (prodAdd R3 R4)))
                    (prodAdd D1 D2) := by
              rw [prodAdd_add_add_comm A2 R3 B1 R4, ← prodAdd_assoc]
        _ = prodAdd (prodAdd (prodAdd (prodAdd A1 R1) (prodAdd A2 B1)) (prodAdd M1 (prodAdd R3 R4)))
                    (prodAdd D1 D2) := by
              rw [prodAdd_add_add_comm (prodAdd A1 R1) M1 (prodAdd A2 B1) (prodAdd R3 R4)]
        _ = prodAdd (prodAdd (prodAdd (prodAdd A1 A2) (prodAdd R1 B1)) (prodAdd (prodAdd R3 R4) M1))
                    (prodAdd D1 D2) := by
              rw [prodAdd_add_add_comm A1 R1 A2 B1, prodAdd_comm M1 (prodAdd R3 R4)]
        _ = prodAdd (prodAdd (prodAdd (prodAdd A1 A2) B1) (prodAdd (prodAdd R1 (prodAdd R3 R4)) M1))
                    (prodAdd D1 D2) := by
              rw [prodAdd_comm R1 B1, ← prodAdd_assoc (prodAdd A1 A2) B1 R1,
                  prodAdd_assoc (prodAdd (prodAdd A1 A2) B1) R1 (prodAdd (prodAdd R3 R4) M1),
                  ← prodAdd_assoc R1 (prodAdd R3 R4) M1]
    have hR_grp : prodAdd (prodAdd (prodAdd A3 B2) (prodAdd R2 R5)) (prodAdd M2 D3) =
        prodAdd (prodAdd (prodAdd A3 B2) (prodAdd (prodAdd R2 R5) M2)) D3 := by
      rw [← prodAdd_assoc, prodAdd_assoc (prodAdd A3 B2) (prodAdd R2 R5) M2]
    rw [hL, hR_grp,
        prodAdd_add_add_comm (prodAdd (prodAdd (prodAdd A1 A2) B1) (prodAdd (prodAdd R1 (prodAdd R3 R4)) M1))
          (prodAdd D1 D2) (prodAdd (prodAdd A3 B2) (prodAdd (prodAdd R2 R5) M2)) D3,
        hD12_neg, prodAdd_zero,
        prodAdd_add_add_comm (prodAdd (prodAdd A1 A2) B1) (prodAdd (prodAdd R1 (prodAdd R3 R4)) M1)
          (prodAdd A3 B2) (prodAdd (prodAdd R2 R5) M2),
        prodAdd_add_add_comm (prodAdd A1 A2) B1 A3 B2, hL2, prodAdd_zero,
        prodAdd_comm (prodAdd A1 A2) A3, prodAdd_comm A1 A2, ← prodAdd_assoc A3 A2 A1,
        prodAdd_comm (prodAdd A3 A2) A1, prodAdd_comm A3 A2, hL3, prodZero_add,
        prodAdd_add_add_comm (prodAdd R1 (prodAdd R3 R4)) M1 (prodAdd R2 R5) M2,
        hD2ds, prodAdd_zero,
        prodAdd_assoc R1 (prodAdd R3 R4) (prodAdd R2 R5),
        prodAdd_comm (prodAdd R3 R4) (prodAdd R2 R5),
        prodAdd_assoc R2 R5 (prodAdd R3 R4),
        prodAdd_comm R5 (prodAdd R3 R4), hR]

private theorem dIntEval_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    dIntEval (q := q) (fun l => prodAdd (F l) (G l)) xs =
      prodAdd (dIntEval (q := q) F xs) (dIntEval (q := q) G xs) := by
  dsimp [dIntEval]
  rw [dsProd_add, d1Rec_add, prodSgn_add, prodSub_eq_add_neg, prodSub_eq_add_neg, prodSub_eq_add_neg,
      prodNeg_add, prodAdd_add_add_comm]

private theorem bHochEval_add {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    bHochEval (q := q) (fun l => prodAdd (F l) (G l)) xs =
      prodAdd (bHochEval (q := q) F xs) (bHochEval (q := q) G xs) := by
  cases xs with
  | nil => dsimp [bHochEval, prodAdd]; rw [add_zero, add_zero]
  | cons u us =>
    dsimp [bHochEval]
    simp only [mProd_add_right, prodSgn_add, rightOuter_add, d2Rec_add,
      prodSub_eq_add_neg, prodNeg_add]
    exact prodAdd3_add3 _ _ _ _ _ _

private theorem totalDiff_totalDiff {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    totalDiffEval (q := !q) (totalDiffEval (q := q) F.eval) xs = (0, 0) := by
  have htd : totalDiffEval (q := q) F.eval =
      fun l => prodAdd (dIntEval (q := q) F.eval l) (bHochEval (q := q) F.eval l) := rfl
  dsimp [totalDiffEval]
  rw [htd, dIntEval_add, bHochEval_add,
      dInt_dInt q F.eval (IsMultilin.of_cochain F) xs,
      bHoch_bHoch q F.eval (IsMultilin.of_cochain F) F.eval_parity xs,
      prodZero_add, prodAdd_zero,
      dInt_bHoch_add q F.eval (IsMultilin.of_cochain F) F.eval_parity xs]

private theorem embed0Even_chain {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (a : A0) (xs : List (Abar A)) :
    bHochEval (q := true) (embed0Even (A := A) a).eval xs = (0, 0) ∧
    totalDiffEval (q := true) (embed0Even (A := A) a).eval xs =
      (embed0Odd (A := A) (-(A.d0 a))).eval xs := by
  cases xs with
  | nil =>
    refine ⟨rfl, ?_⟩
    dsimp [totalDiffEval, dIntEval, bHochEval, embed0Even, embed0Odd, dsProd, d1Rec, prodSub, prodAdd]
    rw [d1_zero, neg_zero_g, prodSgn_zero, sub_zero_g, sub_zero_g, add_zero, add_zero]
  | cons u us =>
    cases us with
    | nil =>
      have hb : bHochEval (q := true) (embed0Even (A := A) a).eval [u] = (0, 0) := by
        dsimp [bHochEval, rightOuter, d2Rec, embed0Even]
        rw [prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
        exact mProd_supercomm A u (a, 0) true rfl
      refine ⟨hb, ?_⟩
      dsimp [totalDiffEval]
      rw [hb, prodAdd_zero]
      dsimp [dIntEval, d1Rec, embed0Even, embed0Odd, dsProd]
      rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g, prodSgn_zero, prodAdd_zero, prodSgn_zero,
          prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
    | cons v ws =>
      have hb : bHochEval (q := true) (embed0Even (A := A) a).eval (u :: v :: ws) = (0, 0) := by
        have hro : ∀ (y : Abar A) (ys : List (Abar A)),
            rightOuter (embed0Even (A := A) a).eval (u :: y :: ys) = (0, 0) := by
          intro y ys
          induction ys generalizing u y with
          | nil => dsimp [rightOuter, embed0Even]; exact mProd_zero_left A (abarVal y)
          | cons z zs ih => exact ih y z
        have hd2 : ∀ (l : List (Abar A)), d2Rec (embed0Even (A := A) a).eval l = (0, 0) := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ih =>
            cases xs with
            | nil => rfl
            | cons y ys =>
              change prodAdd (0, 0) (prodSgn (sPar x) (d2Rec (fun _ => (0, 0)) (y :: ys))) = (0, 0)
              have hz : ∀ m, d2Rec (A := A) (fun _ => (0, 0)) m = (0, 0) := by
                intro m
                induction m with
                | nil => rfl
                | cons _ ms ihm =>
                  cases ms with
                  | nil => rfl
                  | cons _ _ => dsimp [d2Rec]; rw [ihm, prodSgn_zero, prodAdd_zero]
              rw [hz, prodSgn_zero, prodAdd_zero]
        dsimp [bHochEval]
        rw [hro v ws, hd2 (u :: v :: ws)]
        change prodSub (prodAdd (prodSgn (true && sPar u) (mProd A (abarVal u) (0, 0))) (0, 0))
          (prodSgn true (0, 0)) = (0, 0)
        rw [mProd_zero_right, prodSgn_zero, prodAdd_zero, prodSgn_zero,
            prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
      refine ⟨hb, ?_⟩
      dsimp [totalDiffEval]
      rw [hb, prodAdd_zero]
      have hd1 : d1Rec (embed0Even (A := A) a).eval (u :: v :: ws) = (0, 0) := by
        change prodAdd (0, 0) (prodSgn (sPar u) (d1Rec (fun _ => (0, 0)) (v :: ws))) = (0, 0)
        have hz : ∀ m, d1Rec (A := A) (fun _ => (0, 0)) m = (0, 0) := by
          intro m
          induction m with
          | nil => rfl
          | cons _ ms ihm => dsimp [d1Rec]; rw [ihm, prodSgn_zero, prodAdd_zero]
        rw [hz, prodSgn_zero, prodAdd_zero]
      dsimp [dIntEval]
      rw [hd1, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
      dsimp [embed0Even, embed0Odd]
      dsimp [dsProd]; rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g]

private theorem embed0Odd_chain {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (b : A1) (xs : List (Abar A)) :
    bHochEval (q := false) (embed0Odd (A := A) b).eval xs = (0, 0) ∧
    totalDiffEval (q := false) (embed0Odd (A := A) b).eval xs =
      (embed0Even (A := A) (-(A.d1 b))).eval xs := by
  cases xs with
  | nil =>
    refine ⟨rfl, ?_⟩
    dsimp [totalDiffEval, dIntEval, bHochEval, embed0Even, embed0Odd, dsProd, d1Rec, prodSub, prodAdd]
    rw [d0_zero, neg_zero_g, prodSgn_zero, sub_zero_g, sub_zero_g, add_zero, add_zero]
  | cons u us =>
    cases us with
    | nil =>
      have hb : bHochEval (q := false) (embed0Odd (A := A) b).eval [u] = (0, 0) := by
        dsimp [bHochEval, rightOuter, d2Rec, embed0Odd]
        rw [prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
        exact mProd_supercomm A u (0, b) false rfl
      refine ⟨hb, ?_⟩
      dsimp [totalDiffEval]
      rw [hb, prodAdd_zero]
      dsimp [dIntEval, d1Rec, embed0Even, embed0Odd, dsProd]
      rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g, prodSgn_zero, prodAdd_zero, prodSgn_zero,
          prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
    | cons v ws =>
      have hb : bHochEval (q := false) (embed0Odd (A := A) b).eval (u :: v :: ws) = (0, 0) := by
        have hro : ∀ (y : Abar A) (ys : List (Abar A)),
            rightOuter (embed0Odd (A := A) b).eval (u :: y :: ys) = (0, 0) := by
          intro y ys
          induction ys generalizing u y with
          | nil => dsimp [rightOuter, embed0Odd]; exact mProd_zero_left A (abarVal y)
          | cons z zs ih => exact ih y z
        have hd2 : ∀ (l : List (Abar A)), d2Rec (embed0Odd (A := A) b).eval l = (0, 0) := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ih =>
            cases xs with
            | nil => rfl
            | cons y ys =>
              change prodAdd (0, 0) (prodSgn (sPar x) (d2Rec (fun _ => (0, 0)) (y :: ys))) = (0, 0)
              have hz : ∀ m, d2Rec (A := A) (fun _ => (0, 0)) m = (0, 0) := by
                intro m
                induction m with
                | nil => rfl
                | cons _ ms ihm =>
                  cases ms with
                  | nil => rfl
                  | cons _ _ => dsimp [d2Rec]; rw [ihm, prodSgn_zero, prodAdd_zero]
              rw [hz, prodSgn_zero, prodAdd_zero]
        dsimp [bHochEval]
        rw [hro v ws, hd2 (u :: v :: ws)]
        change prodSub (prodAdd (prodSgn (false && sPar u) (mProd A (abarVal u) (0, 0))) (0, 0))
          (prodSgn false (0, 0)) = (0, 0)
        rw [mProd_zero_right, prodSgn_zero, prodAdd_zero, prodSgn_zero,
            prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
      refine ⟨hb, ?_⟩
      dsimp [totalDiffEval]
      rw [hb, prodAdd_zero]
      have hd1 : d1Rec (embed0Odd (A := A) b).eval (u :: v :: ws) = (0, 0) := by
        change prodAdd (0, 0) (prodSgn (sPar u) (d1Rec (fun _ => (0, 0)) (v :: ws))) = (0, 0)
        have hz : ∀ m, d1Rec (A := A) (fun _ => (0, 0)) m = (0, 0) := by
          intro m
          induction m with
          | nil => rfl
          | cons _ ms ihm => dsimp [d1Rec]; rw [ihm, prodSgn_zero, prodAdd_zero]
        rw [hz, prodSgn_zero, prodAdd_zero]
      dsimp [dIntEval]
      rw [hd1, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
      dsimp [embed0Even, embed0Odd]
      dsimp [dsProd]; rw [d1_zero, d0_zero, neg_zero_g, neg_zero_g]

/-! ### Section 3: Polynomial de Rham DGA $\Omega^\bullet(\mathbb{A}^1)$ & HPL Acyclicity -/

private theorem poly_ext {R : Type} [CommRing R] {p q : Poly R}
    (h : ∀ n : Nat, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; simp only [Poly.mk.injEq]; funext n; exact h n

private theorem natSum_ext {R : Type} [CommRing R] {f g : Nat → R} (n : Nat)
    (h : ∀ i, i ≤ n → f i = g i) : natSum f n = natSum g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    dsimp [natSum]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (m + 1) (Nat.le_refl _)]

private theorem natSum_add {R : Type} [CommRing R] (f g : Nat → R) (n : Nat) :
    natSum (fun i => f i + g i) n = natSum f n + natSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [natSum]
    rw [ih, add_assoc, ← add_assoc (natSum g m), add_comm (natSum g m) (f (m + 1)),
        add_assoc, ← add_assoc]

private theorem natSum_zero {R : Type} [CommRing R] (n : Nat) :
    natSum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [natSum]; rw [ih, add_zero]

private theorem natSum_mul_left {R : Type} [CommRing R] (r : R) (f : Nat → R) (n : Nat) :
    r * natSum f n = natSum (fun i => r * f i) n := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [natSum]; rw [mul_add, ih]

private theorem natSum_mul_right {R : Type} [CommRing R] (f : Nat → R) (r : R) (n : Nat) :
    natSum f n * r = natSum (fun i => f i * r) n := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [natSum]; rw [add_mul, ih]

private theorem natSum_shift {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    natSum f (n + 1) = f 0 + natSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change natSum f (m + 1) + f (m + 1 + 1) = f 0 + (natSum (fun i => f (i + 1)) m + f (m + 1 + 1))
    rw [ih, add_assoc]

private theorem natSum_rev {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    natSum (fun i => f (n - i)) n = natSum f n := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [natSum_shift (fun i => f (m + 1 - i)) m]
    have h1 : natSum (fun i => f (m + 1 - (i + 1))) m = natSum (fun i => f (m - i)) m := by
      apply natSum_ext; intro i _; rw [Nat.succ_sub_succ_eq_sub]
    rw [h1, ih f, Nat.sub_zero, add_comm]
    rfl

private theorem natSum_triangle {R : Type} [CommRing R] (g : Nat → Nat → R) (n : Nat) :
    natSum (fun i => natSum (fun j => g i j) (n - i)) n =
    natSum (fun k => natSum (fun i => g i (k - i)) k) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : ∀ i, i ≤ m →
        natSum (fun j => g i j) (m + 1 - i) =
        natSum (fun j => g i j) (m - i) + g i (m + 1 - i) := by
      intro i hi
      have hsub : m + 1 - i = (m - i) + 1 := Nat.succ_sub hi
      rw [hsub]; rfl
    dsimp [natSum]
    rw [Nat.sub_self]
    have hsplit : natSum (fun i => natSum (fun j => g i j) (m + 1 - i)) m =
        natSum (fun i => natSum (fun j => g i j) (m - i) + g i (m + 1 - i)) m :=
      natSum_ext m hstep
    rw [hsplit, natSum_add, ih, add_assoc]
    congr 1

private def polySmul {R : Type} [CommRing R] (r : R) (p : Poly R) : Poly R where
  coeff n := r * p.coeff n
  fin_supp :=
    let ⟨N, hN⟩ := p.fin_supp
    ⟨N, fun k hk => by rw [hN k hk, mul_zero]⟩

private theorem polyMul_comm {R : Type} [CommRing R] (p q : Poly R) :
    polyMul p q = polyMul q p := by
  apply poly_ext; intro n
  dsimp [polyMul]
  rw [← natSum_rev (fun i => q.coeff i * p.coeff (n - i)) n]
  apply natSum_ext; intro i hi
  rw [Nat.sub_sub_self hi, mul_comm]

private theorem polyMul_assoc {R : Type} [CommRing R] (p q r : Poly R) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  apply poly_ext; intro n
  dsimp [polyMul]
  have hL : natSum (fun k => natSum (fun i => p.coeff i * q.coeff (k - i)) k * r.coeff (n - k)) n =
      natSum (fun k => natSum (fun i => p.coeff i * (q.coeff (k - i) * r.coeff (n - k))) k) n := by
    apply natSum_ext; intro k _
    rw [natSum_mul_right]
    apply natSum_ext; intro i _
    exact mul_assoc _ _ _
  have hR : natSum (fun i => p.coeff i * natSum (fun j => q.coeff j * r.coeff (n - i - j)) (n - i)) n =
      natSum (fun i => natSum (fun j => p.coeff i * (q.coeff j * r.coeff (n - i - j))) (n - i)) n := by
    apply natSum_ext; intro i _
    exact natSum_mul_left _ _ _
  rw [hL, hR]
  let g : Nat → Nat → R := fun i j => p.coeff i * (q.coeff j * r.coeff (n - (i + j)))
  have h1 : natSum (fun k => natSum (fun i => p.coeff i * (q.coeff (k - i) * r.coeff (n - k))) k) n =
      natSum (fun k => natSum (fun i => g i (k - i)) k) n := by
    apply natSum_ext; intro k _
    apply natSum_ext; intro i hik
    dsimp [g]; rw [Nat.add_sub_of_le hik]
  have h2 : natSum (fun i => natSum (fun j => p.coeff i * (q.coeff j * r.coeff (n - i - j))) (n - i)) n =
      natSum (fun i => natSum (fun j => g i j) (n - i)) n := by
    apply natSum_ext; intro i _
    apply natSum_ext; intro j _
    dsimp [g]; rw [Nat.sub_sub]
  rw [h1, h2, ← natSum_triangle g n]

private theorem polyOne_mul {R : Type} [CommRing R] (p : Poly R) :
    polyMul (polyConst 1) p = p := by
  apply poly_ext; intro n
  dsimp [polyMul]
  cases n with
  | zero => dsimp [natSum, polyConst]; exact one_mul _
  | succ m =>
    rw [natSum_shift]
    have hz : natSum (fun i => (polyConst (1 : R)).coeff (i + 1) * p.coeff (m + 1 - (i + 1))) m = 0 := by
      rw [← natSum_zero (R := R) m]
      apply natSum_ext; intro i _; dsimp [polyConst]; exact zero_mul _
    rw [hz, add_zero, Nat.sub_zero]; dsimp [polyConst]; exact one_mul _

private theorem polyMul_add_left {R : Type} [CommRing R] (p q r : Poly R) :
    polyMul (p + q) r = polyMul p r + polyMul q r := by
  apply poly_ext; intro n
  change natSum (fun i => (p.coeff i + q.coeff i) * r.coeff (n - i)) n =
    natSum (fun i => p.coeff i * r.coeff (n - i)) n + natSum (fun i => q.coeff i * r.coeff (n - i)) n
  rw [← natSum_add]
  apply natSum_ext; intro i _; exact add_mul _ _ _

private theorem polyMul_smul_left {R : Type} [CommRing R] (r : R) (p q : Poly R) :
    polyMul (polySmul r p) q = polySmul r (polyMul p q) := by
  apply poly_ext; intro n
  dsimp [polyMul, polySmul]
  rw [natSum_mul_left]
  apply natSum_ext; intro i _; exact mul_assoc _ _ _

private theorem natCast_add_ring {R : Type} [CommRing R] (a b : Nat) :
    ((a + b : Nat) : R) = (a : R) + (b : R) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih, add_assoc]

private theorem polyDeriv_polyMul {R : Type} [CommRing R] (p q : Poly R) :
    polyDeriv (polyMul p q) = polyMul q (polyDeriv p) + polyMul p (polyDeriv q) := by
  rw [polyMul_comm q (polyDeriv p)]
  apply poly_ext; intro n
  change ((n + 1 : Nat) : R) * natSum (fun i => p.coeff i * q.coeff (n + 1 - i)) (n + 1) =
    natSum (fun i => ((i + 1 : Nat) : R) * p.coeff (i + 1) * q.coeff (n - i)) n +
    natSum (fun i => p.coeff i * (((n - i + 1 : Nat) : R) * q.coeff (n - i + 1))) n
  rw [natSum_mul_left]
  have hsplit : natSum (fun i => ((n + 1 : Nat) : R) * (p.coeff i * q.coeff (n + 1 - i))) (n + 1) =
      natSum (fun i => ((i : R) * p.coeff i * q.coeff (n + 1 - i)) +
                        (p.coeff i * (((n + 1 - i : Nat) : R) * q.coeff (n + 1 - i)))) (n + 1) := by
    apply natSum_ext; intro i hi
    have hnat : ((n + 1 : Nat) : R) = (i : R) + ((n + 1 - i : Nat) : R) := by
      rw [← natCast_add_ring, Nat.add_sub_of_le hi]
    rw [hnat, add_mul, ← mul_assoc (i : R), ← mul_assoc (((n + 1 - i : Nat) : R)), mul_comm (((n + 1 - i : Nat) : R)) (p.coeff i), mul_assoc (p.coeff i)]
  rw [hsplit, natSum_add]
  congr 1
  · rw [natSum_shift]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply natSum_ext; intro i _; rw [Nat.succ_sub_succ_eq_sub]
  · dsimp [natSum]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply natSum_ext; intro i hi
    rw [Nat.succ_sub hi]

/-- The polynomial de Rham dg-algebra $\Omega^\bullet(\mathbb{A}^1)$ over `R`. -/
private def deRhamA1 (R : Type) [CommRing R] : AugSuperDGA R (Poly R) (Poly R) where
  smul0 := polySmul
  smul1 := polySmul
  smul0_zero x := by apply poly_ext; intro n; dsimp [polySmul]; rw [zero_mul]; cases n <;> rfl
  smul0_one x := by apply poly_ext; intro n; dsimp [polySmul]; exact one_mul _
  smul0_add r x y := by apply poly_ext; intro n; exact mul_add r (x.coeff n) (y.coeff n)
  smul0_add_left r s x := by apply poly_ext; intro n; exact add_mul r s (x.coeff n)
  smul0_mul r s x := by apply poly_ext; intro n; exact mul_assoc r s (x.coeff n)
  smul1_zero x := by apply poly_ext; intro n; dsimp [polySmul]; rw [zero_mul]; cases n <;> rfl
  smul1_one x := by apply poly_ext; intro n; dsimp [polySmul]; exact one_mul _
  smul1_add r x y := by apply poly_ext; intro n; exact mul_add r (x.coeff n) (y.coeff n)
  smul1_add_left r s x := by apply poly_ext; intro n; exact add_mul r s (x.coeff n)
  smul1_mul r s x := by apply poly_ext; intro n; exact mul_assoc r s (x.coeff n)
  one := polyConst 1
  mul00 := polyMul
  mul01 := polyMul
  mul11 _ _ := 0
  mul00_comm := polyMul_comm
  mul11_anticomm _ _ := neg_zero_g.symm
  mul00_assoc := polyMul_assoc
  mul001_assoc := polyMul_assoc
  mul011_assoc x _ _ := by
    apply poly_ext; intro n
    change (polyConst (0 : R)).coeff n = natSum (fun i => x.coeff i * (polyConst (0 : R)).coeff (n - i)) n
    have hz : natSum (fun i => x.coeff i * (polyConst (0 : R)).coeff (n - i)) n = 0 := by
      trans (natSum (fun _ => (0 : R)) n)
      · apply natSum_ext; intro i _; cases (n - i) <;> (dsimp [polyConst]; exact mul_zero (x.coeff i))
      · exact natSum_zero n
    rw [hz]; cases n <;> rfl
  mul111_assoc _ _ _ := by
    apply poly_ext; intro n
    have hz : ∀ p : Poly R, (polyMul (0 : Poly R) p).coeff n = 0 := fun p => by
      dsimp [polyMul]; rw [← natSum_zero (R := R) n]
      apply natSum_ext; intro i _
      change (polyConst (0 : R)).coeff i * p.coeff (n - i) = 0
      cases i <;> (dsimp [polyConst]; exact zero_mul _)
    rw [hz, hz]
  one_mul00 := polyOne_mul
  one_mul01 := polyOne_mul
  mul00_add_left := polyMul_add_left
  mul01_add_left := polyMul_add_left
  mul01_add_right x y z := by rw [polyMul_comm, polyMul_add_left, polyMul_comm y, polyMul_comm z]
  mul11_add_left _ _ _ := (add_zero 0).symm
  mul00_smul_left := polyMul_smul_left
  mul01_smul_left := polyMul_smul_left
  mul01_smul_right r x y := by rw [polyMul_comm, polyMul_smul_left, polyMul_comm]
  mul11_smul_left r _ _ := by
    apply poly_ext; intro n
    change (polyConst (0 : R)).coeff n = r * (polyConst (0 : R)).coeff n
    cases n <;> (dsimp [polyConst]; exact (mul_zero r).symm)
  d0 := polyDeriv
  d1 _ := 0
  d0_add x y := by apply poly_ext; intro n; exact mul_add _ (x.coeff (n + 1)) (y.coeff (n + 1))
  d0_smul r x := by
    apply poly_ext; intro n; dsimp [polyDeriv, polySmul]
    rw [← mul_assoc, mul_comm ((n + 1 : Nat) : R) r, mul_assoc]
  d1_add _ _ := (add_zero 0).symm
  d1_smul r _ := by
    apply poly_ext; intro n
    change (polyConst (0 : R)).coeff n = r * (polyConst (0 : R)).coeff n
    cases n <;> (dsimp [polyConst]; exact (mul_zero r).symm)
  d1_d0 _ := rfl
  d0_d1 _ := by
    apply poly_ext; intro n
    change ((n + 1 : Nat) : R) * (polyConst (0 : R)).coeff (n + 1) = (polyConst (0 : R)).coeff n
    dsimp [polyConst]; rw [mul_zero]; cases n <;> rfl
  d0_mul00 := polyDeriv_polyMul
  d1_mul01 x _ := by
    have hz : polyMul x (0 : Poly R) = 0 := by
      apply poly_ext; intro n; dsimp [polyMul]
      change natSum (fun i => x.coeff i * (polyConst (0 : R)).coeff (n - i)) n = (polyConst (0 : R)).coeff n
      have h0 : natSum (fun i => x.coeff i * (polyConst (0 : R)).coeff (n - i)) n = 0 := by
        trans (natSum (fun _ => (0 : R)) n)
        · apply natSum_ext; intro i _; cases (n - i) <;> (dsimp [polyConst]; exact mul_zero _)
        · exact natSum_zero n
      rw [h0]; cases n <;> rfl
    rw [hz, add_zero]
  d0_mul11 a b := by
    have hz : ∀ p : Poly R, polyMul (0 : Poly R) p = 0 := fun p => by
      apply poly_ext; intro n; dsimp [polyMul]
      change natSum (fun i => (polyConst (0 : R)).coeff i * p.coeff (n - i)) n = (polyConst (0 : R)).coeff n
      have h0 : natSum (fun i => (polyConst (0 : R)).coeff i * p.coeff (n - i)) n = 0 := by
        trans (natSum (fun _ => (0 : R)) n)
        · apply natSum_ext; intro i _; cases i <;> (dsimp [polyConst]; exact zero_mul _)
        · exact natSum_zero n
      rw [h0]; cases n <;> rfl
    rw [hz, hz, sub_self_g]
    apply poly_ext; intro n
    change ((n + 1 : Nat) : R) * (polyConst (0 : R)).coeff (n + 1) = (polyConst (0 : R)).coeff n
    dsimp [polyConst]; rw [mul_zero]; cases n <;> rfl
  eps f := f.coeff 0
  eps_one := rfl
  eps_add _ _ := rfl
  eps_smul _ _ := rfl
  eps_mul _ _ := rfl
  eps_mul11 _ _ := rfl
  eps_d1 _ := rfl

private theorem isDeRhamA1_deRhamA1 (R : Type) [CommRing R] : IsDeRhamA1 (deRhamA1 R) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Formal antiderivative `∫_0^t ω` on `Poly R` using natural-number inverses `invNat`. -/
private def polyInt {R : Type} [CommRing R] (invNat : Nat → R) (p : Poly R) : Poly R where
  coeff
    | 0 => 0
    | n + 1 => invNat n * p.coeff n
  fin_supp :=
    let ⟨N, hN⟩ := p.fin_supp
    ⟨N + 1, fun k hk => by
      cases k with
      | zero => rfl
      | succ m =>
        have hm : N ≤ m := Nat.le_of_succ_le_succ hk
        dsimp; rw [hN m hm, mul_zero]⟩

private theorem polyInt_zero {R : Type} [CommRing R] (invNat : Nat → R) :
    polyInt invNat (0 : Poly R) = 0 := by
  apply poly_ext; intro n
  cases n with
  | zero => rfl
  | succ m =>
    change invNat m * (polyConst (0 : R)).coeff m = 0
    cases m <;> (dsimp [polyConst]; exact mul_zero _)

private theorem polyInt_add {R : Type} [CommRing R] (invNat : Nat → R) (p q : Poly R) :
    polyInt invNat (p + q) = polyInt invNat p + polyInt invNat q := by
  apply poly_ext; intro n
  cases n with
  | zero => exact (add_zero 0).symm
  | succ m => exact mul_add (invNat m) (p.coeff m) (q.coeff m)

private theorem polyInt_neg {R : Type} [CommRing R] (invNat : Nat → R) (p : Poly R) :
    polyInt invNat (-p) = -(polyInt invNat p) := by
  apply poly_ext; intro n
  cases n with
  | zero => exact neg_zero_g.symm
  | succ m =>
    change invNat m * -(p.coeff m) = -(invNat m * p.coeff m)
    exact mul_neg (invNat m) (p.coeff m)

private theorem polyInt_smul {R : Type} [CommRing R] (invNat : Nat → R) (r : R) (p : Poly R) :
    polyInt invNat (polySmul r p) = polySmul r (polyInt invNat p) := by
  apply poly_ext; intro n
  cases n with
  | zero => exact (mul_zero r).symm
  | succ m =>
    dsimp [polyInt, polySmul]
    rw [← mul_assoc, mul_comm (invNat m) r, mul_assoc]

private theorem polyDeriv_polyInt {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (p : Poly R) :
    polyDeriv (polyInt invNat p) = p := by
  apply poly_ext; intro n
  dsimp [polyDeriv, polyInt]
  rw [← mul_assoc, hinv n, one_mul]

private theorem polyInt_polyDeriv {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (p : Poly R) :
    polyInt invNat (polyDeriv p) = p - polyConst (p.coeff 0) := by
  apply poly_ext; intro n
  cases n with
  | zero =>
    rw [sub_eq_add_neg]
    change (0 : R) = p.coeff 0 + -(p.coeff 0)
    exact (add_neg_cancel _).symm
  | succ m =>
    rw [sub_eq_add_neg]
    change invNat m * (((m + 1 : Nat) : R) * p.coeff (m + 1)) = p.coeff (m + 1) + -(0 : R)
    rw [← mul_assoc, mul_comm (invNat m), hinv m, one_mul, neg_zero_g, add_zero]

private theorem deRhamA1_poincare0 {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (f : Poly R) :
    (deRhamA1 R).d0 f = 0 ↔ f = (deRhamA1 R).smul0 ((deRhamA1 R).eps f) (deRhamA1 R).one := by
  constructor
  · intro hd
    have h1 := polyInt_polyDeriv invNat hinv f
    change polyDeriv f = 0 at hd
    rw [hd, polyInt_zero] at h1
    have h2 : f = polyConst (f.coeff 0) := by
      have h3 := congrArg (fun t => t + polyConst (f.coeff 0)) h1.symm
      rw [sub_add_cancel, zero_add] at h3
      exact h3
    rw [h2]
    apply poly_ext; intro n
    cases n with
    | zero => dsimp [deRhamA1, polySmul, polyConst]; exact (mul_one _).symm
    | succ m => dsimp [deRhamA1, polySmul, polyConst]; exact (mul_zero _).symm
  · intro hf
    rw [hf, (deRhamA1 R).d0_smul]
    have h1 : (deRhamA1 R).d0 (deRhamA1 R).one = 0 := by
      apply poly_ext; intro n
      change ((n + 1 : Nat) : R) * (polyConst (1 : R)).coeff (n + 1) = (polyConst (0 : R)).coeff n
      dsimp [polyConst]; rw [mul_zero]; cases n <;> rfl
    rw [h1, smul1_zero_right]

/-- Contracting homotopy on `Poly R × Poly R` for `dsProd (deRhamA1 R)`. -/
private def hProdA1 {R : Type} [CommRing R] (invNat : Nat → R)
    (x : Poly R × Poly R) : Poly R × Poly R :=
  (-(polyInt invNat x.2), 0)

/-- Contracting homotopy on `Abar (deRhamA1 R)` for `dsBar`. -/
private def hBarA1 {R : Type} [CommRing R] (invNat : Nat → R) :
    Abar (deRhamA1 R) → Abar (deRhamA1 R)
  | Sum.inl _ => Sum.inr 0
  | Sum.inr y =>
      Sum.inl ⟨-(polyInt invNat y), by
        change -(polyInt invNat y).coeff 0 = 0
        dsimp [polyInt]; exact neg_zero_g⟩

/-- Internal contracting homotopy `hInt` on `List (Abar (deRhamA1 R))`. -/
private def hIntA1 {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R) :
    List (Abar (deRhamA1 R)) → Poly R × Poly R
  | [] => hProdA1 invNat (F [])
  | u :: us => prodSgn q (F (hBarA1 invNat u :: us))

private theorem sPar_hBarA1 {R : Type} [CommRing R] (invNat : Nat → R)
    (u : Abar (deRhamA1 R)) : sPar (hBarA1 invNat u) = !(sPar u) := by
  cases u <;> rfl

private theorem abarPar_hBarA1 {R : Type} [CommRing R] (invNat : Nat → R)
    {u v : Abar (deRhamA1 R)} (h : abarPar u = abarPar v) :
    abarPar (hBarA1 invNat u) = abarPar (hBarA1 invNat v) := by
  cases u <;> cases v <;> first | rfl | exact Bool.noConfusion h

private theorem hBarA1_add {R : Type} [CommRing R] (invNat : Nat → R)
    (u v : Abar (deRhamA1 R)) (h : abarPar u = abarPar v) :
    hBarA1 invNat (abarAdd u v h) = abarAdd (hBarA1 invNat u) (hBarA1 invNat v) (abarPar_hBarA1 invNat h) := by
  cases u with
  | inl x =>
    cases v with
    | inl y => dsimp [hBarA1, abarAdd]; congr 1; exact (add_zero 0).symm
    | inr _ => exact Bool.noConfusion h
  | inr x =>
    cases v with
    | inl _ => exact Bool.noConfusion h
    | inr y =>
      dsimp [hBarA1, abarAdd]; congr 1; apply Subtype.ext; dsimp
      rw [polyInt_add, neg_add_group]

private theorem hBarA1_smul {R : Type} [CommRing R] (invNat : Nat → R)
    (r : R) (u : Abar (deRhamA1 R)) :
    hBarA1 invNat (abarSmul r u) = abarSmul r (hBarA1 invNat u) := by
  cases u with
  | inl x =>
    dsimp [hBarA1, abarSmul]; congr 1; exact (smul1_zero_right (deRhamA1 R) r).symm
  | inr y =>
    dsimp [hBarA1, abarSmul]; congr 1; apply Subtype.ext; dsimp
    change -(polyInt invNat (polySmul r y)) = polySmul r (-(polyInt invNat y))
    rw [polyInt_smul]
    exact (smul0_neg_right (deRhamA1 R) r _).symm

private theorem hIntA1_multilin {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    {F : List (Abar (deRhamA1 R)) → Poly R × Poly R} (hF : IsMultilin (deRhamA1 R) F) :
    IsMultilin (deRhamA1 R) (hIntA1 invNat q F) where
  add_slot pre suf u v h := by
    cases pre with
    | nil =>
      dsimp [hIntA1]
      rw [hBarA1_add, hF.add_head, prodSgn_add]
    | cons w ws =>
      dsimp [hIntA1]
      rw [hF.add_cons, prodSgn_add]
  smul_slot pre suf r u := by
    cases pre with
    | nil =>
      dsimp [hIntA1]
      rw [hBarA1_smul, hF.smul_head, prodSmul_sgn]
    | cons w ws =>
      dsimp [hIntA1]
      rw [hF.smul_cons, prodSmul_sgn]

private theorem parity_prodSgn {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (s b : Bool) (x : A0 × A1) (hx : if b then x.2 = 0 else x.1 = 0) :
    if b then (prodSgn s x).2 = 0 else (prodSgn s x).1 = 0 := by
  cases b <;> cases s <;> (dsimp [prodSgn, prodNeg] at hx ⊢; first | exact hx | (rw [hx]; exact neg_zero_g))

private theorem hIntA1_parity {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    {F : List (Abar (deRhamA1 R)) → Poly R × Poly R}
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0) :
    ∀ xs, if (!q) ^^ listSPar xs then (hIntA1 invNat q F xs).2 = 0 else (hIntA1 invNat q F xs).1 = 0 := by
  intro xs
  cases xs with
  | nil =>
    have hp0 := hpar []
    dsimp [listSPar, hIntA1, hProdA1] at hp0 ⊢
    cases q
    · rfl
    · dsimp at hp0 ⊢
      rw [hp0, polyInt_zero, neg_zero_g]
  | cons u us =>
    have hp := hpar (hBarA1 invNat u :: us)
    have hb : (q ^^ listSPar (hBarA1 invNat u :: us)) = ((!q) ^^ listSPar (u :: us)) := by
      dsimp [listSPar]; rw [sPar_hBarA1]; cases q <;> cases sPar u <;> cases listSPar us <;> rfl
    simp only [hb] at hp
    dsimp [hIntA1]
    exact parity_prodSgn q ((!q) ^^ listSPar (u :: us)) _ hp

private theorem dInt_hIntA1_nil {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (q : Bool)
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R) :
    prodAdd (dIntEval (q := !q) (hIntA1 invNat q F) [])
            (hIntA1 invNat (!q) (dIntEval (q := q) F) []) =
    prodSub (F []) (polyConst ((F []).1.coeff 0), 0) := by
  cases hF0 : F [] with | mk f0 f1 =>
  dsimp [dIntEval, hIntA1, hProdA1, dsProd, d1Rec, prodSub, prodAdd]
  rw [hF0]
  dsimp [deRhamA1]
  have hd0n : polyDeriv (-(polyInt invNat f1)) = -(polyDeriv (polyInt invNat f1)) := d0_neg (deRhamA1 R) _
  rw [prodSgn_zero, prodSgn_zero, sub_zero_g, sub_zero_g, sub_zero_g, sub_zero_g,
      neg_zero_g, zero_add, add_zero, hd0n, polyInt_neg, neg_neg, neg_neg]
  rw [polyInt_polyDeriv invNat hinv, polyDeriv_polyInt invNat hinv]

private theorem dInt_hIntA1_cons {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (q : Bool)
    {F : List (Abar (deRhamA1 R)) → Poly R × Poly R} (hF : IsMultilin (deRhamA1 R) F)
    (u : Abar (deRhamA1 R)) (us : List (Abar (deRhamA1 R))) :
    prodAdd (dIntEval (q := !q) (hIntA1 invNat q F) (u :: us))
            (hIntA1 invNat (!q) (dIntEval (q := q) F) (u :: us)) = F (u :: us) := by
  dsimp [dIntEval, hIntA1, d1Rec]
  simp only [d1Rec_sgn, dsProd_sgn, prodSgn_add, prodSgn_not q,
    prodSub_eq_add_neg, prodNeg_neg, prodNeg_add, prodSgn_neg,
    ← prodSgn_xor, Bool.xor_self, sPar_hBarA1, prodSgn_not (sPar u)]
  have hb1 : (q ^^ (sPar u ^^ q)) = sPar u := by cases q <;> cases sPar u <;> rfl
  have hb2 : (q ^^ (q ^^ sPar u)) = sPar u := by cases q <;> cases sPar u <;> rfl
  rw [hb1, hb2]
  have hsf : ∀ x : Poly R × Poly R, prodSgn false x = x := fun _ => rfl
  simp only [hsf]
  let P := prodSgn q (dsProd (deRhamA1 R) (F (hBarA1 invNat u :: us)))
  let Q1 := F (hBarA1 invNat (dsBar u) :: us)
  let Q2 := F (dsBar (hBarA1 invNat u) :: us)
  let T := prodSgn (sPar u) (d1Rec (fun ws => F (hBarA1 invNat u :: ws)) us)
  have hrearr : prodAdd (prodAdd P (prodAdd Q1 T)) (prodAdd (prodNeg P) (prodAdd Q2 (prodNeg T))) =
      prodAdd Q1 Q2 := by
    rw [prodAdd_add_add_comm P (prodAdd Q1 T) (prodNeg P) (prodAdd Q2 (prodNeg T)),
        prodAdd_neg_cancel, prodZero_add,
        prodAdd_add_add_comm Q1 T Q2 (prodNeg T), prodAdd_neg_cancel, prodAdd_zero]
  rw [hrearr]
  cases u with
  | inl x =>
    have hq2 : Q2 = (0, 0) := by
      apply hF.zero_head
      dsimp [hBarA1, dsBar, abarVal, deRhamA1]
      rw [neg_zero_g]
    have hq1 : hBarA1 invNat (dsBar (Sum.inl x)) = Sum.inl x := by
      dsimp [hBarA1, dsBar, deRhamA1]
      congr 1; apply Subtype.ext; dsimp
      have hx : x.1.coeff 0 = 0 := x.2
      have h0 : polyConst (0 : R) = 0 := poly_ext (fun n => by cases n <;> rfl)
      rw [polyInt_neg, neg_neg, polyInt_polyDeriv invNat hinv, hx, h0]
      exact sub_zero_g x.1
    change prodAdd (F (hBarA1 invNat (dsBar (Sum.inl x)) :: us)) Q2 = F (Sum.inl x :: us)
    rw [hq1, hq2, prodAdd_zero]
  | inr y =>
    have hq1 : Q1 = (0, 0) := by
      apply hF.zero_head
      dsimp [hBarA1, dsBar, abarVal, deRhamA1]
    have hq2 : dsBar (hBarA1 invNat (Sum.inr y)) = Sum.inr y := by
      dsimp [hBarA1, dsBar, deRhamA1]
      congr 1
      have hd0n : polyDeriv (-(polyInt invNat y)) = -(polyDeriv (polyInt invNat y)) := d0_neg (deRhamA1 R) _
      rw [hd0n, neg_neg]
      exact polyDeriv_polyInt invNat hinv y
    change prodAdd Q1 (F (dsBar (hBarA1 invNat (Sum.inr y)) :: us)) = F (Sum.inr y :: us)
    rw [hq1, hq2, prodZero_add]

/-! Multilinearity and parity preservation for `bHochEval` on any `AugSuperDGA` -/

private theorem mBar_add_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u v w : Abar A) (h : abarPar u = abarPar v) :
    mBar (abarAdd u v h) w =
      abarAdd (mBar u w) (mBar v w) (by cases u <;> cases v <;> cases w <;> first | rfl | exact Bool.noConfusion h) := by
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      cases w with
      | inl z => dsimp [mBar, abarAdd]; congr 1; apply Subtype.ext; exact A.mul00_add_left x.1 y.1 z.1
      | inr z => dsimp [mBar, abarAdd]; congr 1; exact A.mul01_add_left x.1 y.1 z
    | inr _ => exact Bool.noConfusion h
  | inr x =>
    cases v with
    | inl _ => exact Bool.noConfusion h
    | inr y =>
      cases w with
      | inl z => dsimp [mBar, abarAdd]; congr 1; rw [A.mul01_add_right, neg_add_group]
      | inr z => dsimp [mBar, abarAdd]; congr 1; apply Subtype.ext; dsimp; rw [A.mul11_add_left, neg_add_group]

private theorem mBar_add_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (w u v : Abar A) (h : abarPar u = abarPar v) :
    mBar w (abarAdd u v h) =
      abarAdd (mBar w u) (mBar w v) (by cases w <;> cases u <;> cases v <;> first | rfl | exact Bool.noConfusion h) := by
  cases w with
  | inl z =>
    cases u with
    | inl x =>
      cases v with
      | inl y => dsimp [mBar, abarAdd]; congr 1; apply Subtype.ext; exact mul00_add_right A z.1 x.1 y.1
      | inr _ => exact Bool.noConfusion h
    | inr x =>
      cases v with
      | inl _ => exact Bool.noConfusion h
      | inr y => dsimp [mBar, abarAdd]; congr 1; exact A.mul01_add_right z.1 x y
  | inr z =>
    cases u with
    | inl x =>
      cases v with
      | inl y => dsimp [mBar, abarAdd]; congr 1; rw [A.mul01_add_left, neg_add_group]
      | inr _ => exact Bool.noConfusion h
    | inr x =>
      cases v with
      | inl _ => exact Bool.noConfusion h
      | inr y => dsimp [mBar, abarAdd]; congr 1; apply Subtype.ext; dsimp; rw [mul11_add_right, neg_add_group]

private theorem mBar_smul_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (r : R) (u w : Abar A) :
    mBar (abarSmul r u) w = abarSmul r (mBar u w) := by
  cases u <;> cases w
  · dsimp [mBar, abarSmul]; congr 1; apply Subtype.ext; exact A.mul00_smul_left r _ _
  · dsimp [mBar, abarSmul]; congr 1; exact A.mul01_smul_left r _ _
  · dsimp [mBar, abarSmul]; congr 1; rw [A.mul01_smul_right, smul1_neg_right]
  · dsimp [mBar, abarSmul]; congr 1; apply Subtype.ext; dsimp; rw [A.mul11_smul_left, smul0_neg_right]

private theorem mBar_smul_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (r : R) (w u : Abar A) :
    mBar w (abarSmul r u) = abarSmul r (mBar w u) := by
  cases w <;> cases u
  · dsimp [mBar, abarSmul]; congr 1; apply Subtype.ext; exact mul00_smul_right A r _ _
  · dsimp [mBar, abarSmul]; congr 1; exact A.mul01_smul_right r _ _
  · dsimp [mBar, abarSmul]; congr 1; rw [A.mul01_smul_left, smul1_neg_right]
  · dsimp [mBar, abarSmul]; congr 1; apply Subtype.ext; dsimp; rw [mul11_smul_right, smul0_neg_right]

private theorem sPar_abarAdd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u v : Abar A) (h : abarPar u = abarPar v) :
    sPar (abarAdd u v h) = sPar u := by
  cases u <;> cases v <;> first | rfl | exact Bool.noConfusion h

private theorem sPar_abarSmul {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (r : R) (u : Abar A) : sPar (abarSmul r u) = sPar u := by
  cases u <;> rfl

private theorem abarVal_abarAdd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u v : Abar A) (h : abarPar u = abarPar v) :
    abarVal (abarAdd u v h) = prodAdd (abarVal u) (abarVal v) := by
  cases u <;> cases v
  · dsimp [abarAdd, abarVal, prodAdd]; rw [add_zero]
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · dsimp [abarAdd, abarVal, prodAdd]; rw [add_zero]

private theorem abarVal_abarSmul {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (r : R) (u : Abar A) :
    abarVal (abarSmul r u) = prodSmul A r (abarVal u) := by
  cases u
  · dsimp [abarSmul, abarVal, prodSmul]; rw [smul1_zero_right]
  · dsimp [abarSmul, abarVal, prodSmul]; rw [smul0_zero_right]

private theorem d2Rec_multilin {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1} (hF : IsMultilin A F) :
    IsMultilin A (d2Rec F) where
  add_slot pre suf u v h := by
    induction pre generalizing F with
    | nil =>
      cases suf with
      | nil => dsimp [d2Rec, prodAdd]; rw [add_zero, add_zero]
      | cons w ws =>
        dsimp [d2Rec]
        have hpar : sPar u = sPar v := by cases u <;> cases v <;> first | rfl | exact Bool.noConfusion h
        rw [mBar_add_left, hF.add_head, sPar_abarAdd, hpar]
        have htail : d2Rec (fun xs => F (abarAdd u v h :: xs)) (w :: ws) =
            prodAdd (d2Rec (fun xs => F (u :: xs)) (w :: ws)) (d2Rec (fun xs => F (v :: xs)) (w :: ws)) := by
          have hfn : (fun xs => F (abarAdd u v h :: xs)) =
              (fun xs => prodAdd (F (u :: xs)) (F (v :: xs))) := by
            funext xs; exact hF.add_slot [] xs u v h
          rw [hfn, d2Rec_add]
        rw [htail, prodSgn_add, prodAdd_add_add_comm]
    | cons w ws ih =>
      cases ws with
      | nil =>
        dsimp [d2Rec]
        have hih := ih (hF.cons w); dsimp at hih; rw [mBar_add_right, hF.add_head, hih, prodSgn_add, prodAdd_add_add_comm]
      | cons w2 ws2 =>
        dsimp [d2Rec]
        have hih := ih (hF.cons w); dsimp at hih; rw [hF.add_cons, hih, prodSgn_add, prodAdd_add_add_comm]
  smul_slot pre suf r u := by
    induction pre generalizing F with
    | nil =>
      cases suf with
      | nil => dsimp [d2Rec]; exact (prodSmul_zero_right A r).symm
      | cons w ws =>
        dsimp [d2Rec]
        rw [mBar_smul_left, hF.smul_head, sPar_abarSmul]
        have htail : d2Rec (fun xs => F (abarSmul r u :: xs)) (w :: ws) =
            prodSmul A r (d2Rec (fun xs => F (u :: xs)) (w :: ws)) := by
          have hfn : (fun xs => F (abarSmul r u :: xs)) =
              (fun xs => prodSmul A r (F (u :: xs))) := by
            funext xs; exact hF.smul_slot [] xs r u
          rw [hfn]
          have hsm : ∀ (G : List (Abar A) → A0 × A1) (l : List (Abar A)),
              d2Rec (fun xs => prodSmul A r (G xs)) l = prodSmul A r (d2Rec G l) := by
            intro G l
            induction l generalizing G with
            | nil => dsimp [d2Rec]; exact (prodSmul_zero_right A r).symm
            | cons a as iha =>
              cases as with
              | nil => dsimp [d2Rec]; exact (prodSmul_zero_right A r).symm
              | cons b bs => dsimp [d2Rec]; rw [iha, ← prodSmul_sgn, ← prodSmul_add]
          exact hsm _ _
        rw [htail, ← prodSmul_sgn, ← prodSmul_add]
    | cons w ws ih =>
      cases ws with
      | nil =>
        dsimp [d2Rec]
        have hih := ih (hF.cons w); dsimp at hih; rw [mBar_smul_right, hF.smul_head, hih, ← prodSmul_sgn, ← prodSmul_add]
      | cons w2 ws2 =>
        dsimp [d2Rec]
        have hih := ih (hF.cons w); dsimp at hih; rw [hF.smul_cons, hih, ← prodSmul_sgn, ← prodSmul_add]

private theorem rightOuter_multilin {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F : List (Abar A) → A0 × A1} (hF : IsMultilin A F) :
    IsMultilin A (rightOuter F) where
  add_slot pre suf u v h := by
    induction pre generalizing F with
    | nil =>
      cases suf with
      | nil => dsimp [rightOuter]; rw [abarVal_abarAdd, mProd_add_right]
      | cons w ws =>
        dsimp [rightOuter]
        have hfn : (fun xs => F (abarAdd u v h :: xs)) =
            (fun xs => prodAdd (F (u :: xs)) (F (v :: xs))) := by
          funext xs; exact hF.add_slot [] xs u v h
        rw [hfn, rightOuter_add]
    | cons w ws ih =>
      cases ws with
      | nil => exact ih (hF.cons w)
      | cons w2 ws2 => exact ih (hF.cons w)
  smul_slot pre suf r u := by
    induction pre generalizing F with
    | nil =>
      cases suf with
      | nil => dsimp [rightOuter]; rw [abarVal_abarSmul, mProd_smul_right]
      | cons w ws =>
        dsimp [rightOuter]
        have hfn : (fun xs => F (abarSmul r u :: xs)) =
            (fun xs => prodSmul A r (F (u :: xs))) := by
          funext xs; exact hF.smul_slot [] xs r u
        rw [hfn]
        have hsm : ∀ (G : List (Abar A) → A0 × A1) (l : List (Abar A)),
            rightOuter (fun xs => prodSmul A r (G xs)) l = prodSmul A r (rightOuter G l) := by
          intro G l
          induction l generalizing G with
          | nil => dsimp [rightOuter]; exact (prodSmul_zero_right A r).symm
          | cons a as iha =>
            cases as with
            | nil => exact mProd_smul_left A r (G []) (abarVal a)
            | cons b bs => exact iha (fun xs => G (a :: xs))
        exact hsm _ _
    | cons w ws ih =>
      cases ws with
      | nil => exact ih (hF.cons w)
      | cons w2 ws2 => exact ih (hF.cons w)

private theorem bHoch_multilin {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} {F : List (Abar A) → A0 × A1} (hF : IsMultilin A F) :
    IsMultilin A (bHochEval (q := q) F) where
  add_slot pre suf u v h := by
    cases pre with
    | nil =>
      have hro := (rightOuter_multilin hF).add_head u v h suf
      have hd2 := (d2Rec_multilin hF).add_head u v h suf
      dsimp [bHochEval]
      have hpar : sPar u = sPar v := by cases u <;> cases v <;> first | rfl | exact Bool.noConfusion h
      rw [sPar_abarAdd, hpar, abarVal_abarAdd, mProd_add_left, prodSgn_add, hro, hd2, prodSgn_add,
          prodSub_eq_add_neg, prodSub_eq_add_neg, prodSub_eq_add_neg, prodNeg_add]
      exact prodAdd3_add3 _ _ _ _ _ _
    | cons w ws =>
      have hro := (rightOuter_multilin hF).add_cons w ws suf u v h
      have hd2 := (d2Rec_multilin hF).add_cons w ws suf u v h
      dsimp [bHochEval]
      rw [hF.add_slot ws suf u v h, mProd_add_right, prodSgn_add, hro, hd2, prodSgn_add,
          prodSub_eq_add_neg, prodSub_eq_add_neg, prodSub_eq_add_neg, prodNeg_add]
      exact prodAdd3_add3 _ _ _ _ _ _
  smul_slot pre suf r u := by
    cases pre with
    | nil =>
      have hro := (rightOuter_multilin hF).smul_head r u suf
      have hd2 := (d2Rec_multilin hF).smul_head r u suf
      dsimp [bHochEval]
      rw [sPar_abarSmul, abarVal_abarSmul, mProd_smul_left, ← prodSmul_sgn, hro, hd2,
          ← prodSmul_sgn, ← prodSmul_add, ← prodSmul_sub]
    | cons w ws =>
      have hro := (rightOuter_multilin hF).smul_cons w ws suf r u
      have hd2 := (d2Rec_multilin hF).smul_cons w ws suf r u
      dsimp [bHochEval]
      rw [hF.smul_slot ws suf r u, mProd_smul_right, ← prodSmul_sgn, hro, hd2,
          ← prodSmul_sgn, ← prodSmul_add, ← prodSmul_sub]

private theorem mProd_parity_left {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (u : Abar A) (y : A0 × A1) (b : Bool)
    (hy : if b then y.2 = 0 else y.1 = 0) :
    if !(sPar u ^^ b) then (mProd A (abarVal u) y).2 = 0 else (mProd A (abarVal u) y).1 = 0 := by
  cases u <;> cases b <;> cases y with | mk y0 y1 =>
    dsimp [sPar, abarPar, mProd, abarVal] at hy ⊢
    subst hy
    simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
      mul11_zero_left, mul11_zero_right, sub_self_g]

private theorem mProd_parity_right {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (y : A0 × A1) (b : Bool) (u : Abar A)
    (hy : if b then y.2 = 0 else y.1 = 0) :
    if !(b ^^ sPar u) then (mProd A y (abarVal u)).2 = 0 else (mProd A y (abarVal u)).1 = 0 := by
  cases u <;> cases b <;> cases y with | mk y0 y1 =>
    dsimp [sPar, abarPar, mProd, abarVal] at hy ⊢
    subst hy
    simp only [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right,
      mul11_zero_left, mul11_zero_right, sub_self_g]

private theorem parity_prodAdd {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x y : A0 × A1)
    (hx : if b then x.2 = 0 else x.1 = 0) (hy : if b then y.2 = 0 else y.1 = 0) :
    if b then (prodAdd x y).2 = 0 else (prodAdd x y).1 = 0 := by
  cases b <;> (dsimp [prodAdd] at hx hy ⊢; rw [hx, hy, add_zero])

private theorem parity_prodSub {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x y : A0 × A1)
    (hx : if b then x.2 = 0 else x.1 = 0) (hy : if b then y.2 = 0 else y.1 = 0) :
    if b then (prodSub x y).2 = 0 else (prodSub x y).1 = 0 := by
  cases b <;> (dsimp [prodSub] at hx hy ⊢; rw [hx, hy, sub_self_g])

private theorem rightOuter_parity {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    if (!q) ^^ listSPar xs then (rightOuter F xs).2 = 0 else (rightOuter F xs).1 = 0 := by
  induction xs generalizing q F with
  | nil => cases (!q) <;> rfl
  | cons u us ih =>
    cases us with
    | nil =>
      dsimp [rightOuter, listSPar]
      have hp0 := hpar []
      simp only [listSPar, Bool.xor_false] at hp0
      have h := mProd_parity_right A (F []) q u hp0
      have hb : (!(q ^^ sPar u)) = ((!q) ^^ (sPar u ^^ false)) := by cases q <;> cases sPar u <;> rfl
      simp only [hb] at h; exact h
    | cons v ws =>
      dsimp [rightOuter, listSPar]
      have h := ih (q ^^ sPar u) (fun l => F (u :: l)) (fun l => by
        have hp := hpar (u :: l); dsimp [listSPar] at hp; rw [Bool.xor_assoc]; exact hp)
      have hb : ((!(q ^^ sPar u)) ^^ listSPar (v :: ws)) = ((!q) ^^ (sPar u ^^ listSPar (v :: ws))) := by
        cases q <;> cases sPar u <;> cases listSPar (v :: ws) <;> rfl
      simp only [hb] at h; exact h

private theorem d2Rec_parity {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    if (!q) ^^ listSPar xs then (d2Rec F xs).2 = 0 else (d2Rec F xs).1 = 0 := by
  induction xs generalizing q F with
  | nil => cases (!q) <;> rfl
  | cons u us ih =>
    cases us with
    | nil => cases ((!q) ^^ listSPar [u]) <;> rfl
    | cons v ws =>
      dsimp [d2Rec]
      apply parity_prodAdd
      · have hp := hpar (mBar u v :: ws)
        have hb : (q ^^ listSPar (mBar u v :: ws)) = ((!q) ^^ listSPar (u :: v :: ws)) := by
          dsimp [listSPar]; rw [sPar_mBar]
          cases q <;> cases sPar u <;> cases sPar v <;> cases listSPar ws <;> rfl
        simp only [hb] at hp; exact hp
      · apply parity_prodSgn
        have h := ih (q ^^ sPar u) (fun l => F (u :: l)) (fun l => by
          have hp := hpar (u :: l); dsimp [listSPar] at hp; rw [Bool.xor_assoc]; exact hp)
        have hb : ((!(q ^^ sPar u)) ^^ listSPar (v :: ws)) = ((!q) ^^ listSPar (u :: v :: ws)) := by
          dsimp [listSPar]; cases q <;> cases sPar u <;> cases sPar v <;> cases listSPar ws <;> rfl
        simp only [hb] at h; exact h

private theorem bHoch_parity {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (q : Bool) (F : List (Abar A) → A0 × A1)
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0)
    (xs : List (Abar A)) :
    if (!q) ^^ listSPar xs then (bHochEval (q := q) F xs).2 = 0 else (bHochEval (q := q) F xs).1 = 0 := by
  cases xs with
  | nil => cases (!q) <;> rfl
  | cons u us =>
    dsimp [bHochEval]
    apply parity_prodSub
    · apply parity_prodAdd
      · apply parity_prodSgn
        have h := mProd_parity_left A u (F us) (q ^^ listSPar us) (hpar us)
        have hb : (!(sPar u ^^ (q ^^ listSPar us))) = ((!q) ^^ listSPar (u :: us)) := by
          dsimp [listSPar]; cases q <;> cases sPar u <;> cases listSPar us <;> rfl
        simp only [hb] at h; exact h
      · exact rightOuter_parity q F hpar (u :: us)
    · apply parity_prodSgn
      exact d2Rec_parity q F hpar (u :: us)

/-! Recursive HPL contracting homotopy for `deRhamA1 R` -/

private theorem d1Rec_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F G : List (Abar A) → A0 × A1} (n : Nat)
    (h : ∀ l, l.length = n → F l = G l) (xs : List (Abar A)) (hxs : xs.length = n) :
    d1Rec F xs = d1Rec G xs := by
  induction xs generalizing F G n with
  | nil => rfl
  | cons u us ih =>
    cases n with
    | zero => exact absurd hxs (Nat.succ_ne_zero _)
    | succ m =>
      have hm : us.length = m := Nat.succ.inj hxs
      dsimp [d1Rec]
      rw [h (dsBar u :: us) (by simp [hm])]
      congr 2
      exact ih m (fun l hl => h (u :: l) (by simp [hl])) hm

private theorem rightOuter_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F G : List (Abar A) → A0 × A1} (n : Nat)
    (h : ∀ l, l.length = n → F l = G l) (xs : List (Abar A)) (hxs : xs.length = n + 1) :
    rightOuter F xs = rightOuter G xs := by
  induction xs generalizing F G n with
  | nil => exact absurd hxs (Nat.zero_ne_add_one _)
  | cons u us ih =>
    cases us with
    | nil =>
      have hn : n = 0 := (Nat.succ.inj hxs).symm
      subst hn
      dsimp [rightOuter]
      rw [h [] rfl]
    | cons v ws =>
      cases n with
      | zero => exact absurd hxs (by simp)
      | succ m =>
        have hm : (v :: ws).length = m + 1 := Nat.succ.inj hxs
        exact ih m (fun l hl => h (u :: l) (by simp [hl])) hm

private theorem d2Rec_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F G : List (Abar A) → A0 × A1} (n : Nat)
    (h : ∀ l, l.length = n → F l = G l) (xs : List (Abar A)) (hxs : xs.length = n + 1) :
    d2Rec F xs = d2Rec G xs := by
  induction xs generalizing F G n with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v ws =>
      cases n with
      | zero => exact absurd hxs (by simp)
      | succ m =>
        have hm : (v :: ws).length = m + 1 := Nat.succ.inj hxs
        dsimp [d2Rec]
        rw [h (mBar u v :: ws) (by simp at hm ⊢; exact hm)]
        congr 2
        exact ih m (fun l hl => h (u :: l) (by simp [hl])) hm

private theorem bHoch_congr_len {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} {F G : List (Abar A) → A0 × A1} (n : Nat)
    (h : ∀ l, l.length = n → F l = G l) (xs : List (Abar A)) (hxs : xs.length = n + 1) :
    bHochEval (q := q) F xs = bHochEval (q := q) G xs := by
  cases xs with
  | nil => rfl
  | cons u us =>
    have hus : us.length = n := Nat.succ.inj hxs
    dsimp [bHochEval]
    rw [h us hus, rightOuter_congr_len n h (u :: us) hxs, d2Rec_congr_len n h (u :: us) hxs]

private theorem bHoch_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    bHochEval (q := q) (fun l => prodSub (F l) (G l)) xs =
      prodSub (bHochEval (q := q) F xs) (bHochEval (q := q) G xs) := by
  cases xs with
  | nil => dsimp [bHochEval, prodSub]; rw [sub_self_g, sub_self_g]
  | cons u us =>
    dsimp [bHochEval]
    rw [mProd_sub_right, prodSgn_sub, rightOuter_sub, d2Rec_sub, prodSgn_sub]
    simp only [prodSub_eq_add_neg, prodNeg_add, prodNeg_neg]
    exact prodAdd3_add3 _ _ _ _ _ _

private theorem dInt_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F G : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    dIntEval (q := q) (fun l => prodSub (F l) (G l)) xs =
      prodSub (dIntEval (q := q) F xs) (dIntEval (q := q) G xs) := by
  dsimp [dIntEval]
  rw [dsProd_sub, d1Rec_sub, prodSgn_sub]
  simp only [prodSub_eq_add_neg, prodNeg_add, prodNeg_neg]
  exact prodAdd_add_add_comm _ _ _ _

private def hplG {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R) :
    Nat → List (Abar (deRhamA1 R)) → Poly R × Poly R
  | 0 => hIntA1 invNat q F
  | n + 1 => fun xs =>
      hIntA1 invNat q (fun l => prodSub (F l) (bHochEval (q := !q) (hplG invNat q F n) l)) xs

private theorem multilin_sub {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {F G : List (Abar A) → A0 × A1}
    (hF : IsMultilin A F) (hG : IsMultilin A G) :
    IsMultilin A (fun l => prodSub (F l) (G l)) where
  add_slot pre suf u v h := by
    rw [hF.add_slot, hG.add_slot, prodSub_eq_add_neg, prodSub_eq_add_neg, prodSub_eq_add_neg,
        prodNeg_add, prodAdd_add_add_comm]
  smul_slot pre suf r u := by
    rw [hF.smul_slot, hG.smul_slot, prodSmul_sub]

private theorem hplG_multilin {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    {F : List (Abar (deRhamA1 R)) → Poly R × Poly R} (hF : IsMultilin (deRhamA1 R) F) :
    ∀ n : Nat, IsMultilin (deRhamA1 R) (hplG invNat q F n)
  | 0 => hIntA1_multilin invNat q hF
  | n + 1 => hIntA1_multilin invNat q (multilin_sub hF (bHoch_multilin (hplG_multilin invNat q hF n)))

private theorem hplG_parity {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    {F : List (Abar (deRhamA1 R)) → Poly R × Poly R}
    (hpar : ∀ xs, if q ^^ listSPar xs then (F xs).2 = 0 else (F xs).1 = 0) :
    ∀ (n : Nat) (xs : List (Abar (deRhamA1 R))),
      if (!q) ^^ listSPar xs then (hplG invNat q F n xs).2 = 0 else (hplG invNat q F n xs).1 = 0
  | 0 => hIntA1_parity invNat q hpar
  | n + 1 => hIntA1_parity invNat q (fun xs => by
      apply parity_prodSub
      · exact hpar xs
      · have h := bHoch_parity (!q) (hplG invNat q F n) (hplG_parity invNat q hpar n) xs
        rw [Bool.not_not] at h; exact h)

private theorem hplG_succ_eq {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R) :
    ∀ (n : Nat) (xs : List (Abar (deRhamA1 R))), xs.length ≤ n →
      hplG invNat q F (n + 1) xs = hplG invNat q F n xs
  | 0, xs, hxs => by
    cases xs with
    | nil =>
      dsimp [hplG, hIntA1, bHochEval]
      simp only [prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
    | cons _ _ => exact absurd hxs (Nat.not_succ_le_zero _)
  | n + 1, xs, hxs => by
    cases xs with
    | nil => rfl
    | cons u us =>
      change prodSgn q (prodSub (F (hBarA1 invNat u :: us))
        (bHochEval (q := !q) (hplG invNat q F (n + 1)) (hBarA1 invNat u :: us))) =
        prodSgn q (prodSub (F (hBarA1 invNat u :: us))
        (bHochEval (q := !q) (hplG invNat q F n) (hBarA1 invNat u :: us)))
      have hus : us.length ≤ n := Nat.le_of_succ_le_succ hxs
      have hb : bHochEval (q := !q) (hplG invNat q F (n + 1)) (hBarA1 invNat u :: us) =
                bHochEval (q := !q) (hplG invNat q F n) (hBarA1 invNat u :: us) := by
        apply bHoch_congr_len us.length
        · intro l hl
          exact hplG_succ_eq invNat q F n l (hl ▸ hus)
        · rfl
      rw [hb]

private theorem hplG_agree {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R) (n m : Nat) (hnm : n ≤ m)
    (xs : List (Abar (deRhamA1 R))) (hxs : xs.length ≤ n) :
    hplG invNat q F m xs = hplG invNat q F n xs := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    rw [hplG_succ_eq invNat q F k xs (Nat.le_trans hxs hnk), ih]

private def proj0A1 {R : Type} [CommRing R]
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R) :
    List (Abar (deRhamA1 R)) → Poly R × Poly R
  | [] => (polyConst ((F []).1.coeff 0), 0)
  | _ :: _ => (0, 0)

private theorem bHoch_proj0A1 {R : Type} [CommRing R] (q : Bool)
    (F : List (Abar (deRhamA1 R)) → Poly R × Poly R)
    (hpar0 : if q then (F []).2 = 0 else (F []).1 = 0)
    (xs : List (Abar (deRhamA1 R))) :
    bHochEval (q := q) (proj0A1 F) xs = (0, 0) := by
  cases q
  · dsimp at hpar0
    have hzero : proj0A1 F = (embed0Odd (A := deRhamA1 R) 0).eval := by
      funext l
      cases l with
      | nil =>
        dsimp [proj0A1, embed0Odd]
        rw [hpar0]; rfl
      | cons _ _ => rfl
    rw [hzero]
    exact (embed0Odd_chain (deRhamA1 R) 0 xs).1
  · have heq : proj0A1 F = (embed0Even (A := deRhamA1 R) (polyConst ((F []).1.coeff 0))).eval := by
      funext l
      cases l <;> rfl
    rw [heq]
    exact (embed0Even_chain (deRhamA1 R) _ xs).1

private theorem hplG_totalDiff {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (q : Bool)
    (F : HochCochain (deRhamA1 R) q) (hcoc : IsTotalCocycle F) :
    ∀ (n : Nat) (xs : List (Abar (deRhamA1 R))), xs.length ≤ n →
      totalDiffEval (q := !q) (hplG invNat q F.eval n) xs = prodSub (F.eval xs) (proj0A1 F.eval xs)
  | 0, xs, hxs => by
    cases xs with
    | nil =>
      dsimp [totalDiffEval, hplG, bHochEval, proj0A1]
      rw [prodAdd_zero]
      have hd0 : dIntEval (q := q) F.eval [] = (0, 0) := by
        have h0 := hcoc []
        dsimp [totalDiffEval, bHochEval] at h0
        rw [prodAdd_zero] at h0; exact h0
      have hhi := dInt_hIntA1_nil invNat hinv q F.eval
      have hz : hIntA1 invNat (!q) (dIntEval (q := q) F.eval) [] = (0, 0) := by
        dsimp [hIntA1]; rw [hd0]; dsimp [hProdA1]; rw [polyInt_zero, neg_zero_g]
      rw [hz, prodAdd_zero] at hhi
      exact hhi
    | cons _ _ => exact absurd hxs (Nat.not_succ_le_zero _)
  | n + 1, xs, hxs => by
    cases xs with
    | nil =>
      have h0 := hplG_totalDiff invNat hinv q F hcoc 0 [] (Nat.le_refl 0)
      dsimp [totalDiffEval, dIntEval, bHochEval, d1Rec] at h0 ⊢
      rw [hplG_agree invNat q F.eval 0 (n + 1) (Nat.zero_le _) [] (Nat.le_refl 0)]
      exact h0
    | cons u us =>
      have hus : us.length ≤ n := Nat.le_of_succ_le_succ hxs
      -- Let K l := prodSub (F.eval l) (bHochEval (q := !q) (hplG invNat q F.eval n) l)
      let Gn := hplG invNat q F.eval n
      let K : List (Abar (deRhamA1 R)) → Poly R × Poly R :=
        fun l => prodSub (F.eval l) (bHochEval (q := !q) Gn l)
      have hGn_ml : IsMultilin (deRhamA1 R) Gn := hplG_multilin invNat q (IsMultilin.of_cochain F) n
      have hGn_par := hplG_parity invNat q F.eval_parity n
      have hK_ml : IsMultilin (deRhamA1 R) K := multilin_sub (IsMultilin.of_cochain F) (bHoch_multilin hGn_ml)
      have hdK : dIntEval (q := q) K (hBarA1 invNat u :: us) = (0, 0) := by
        rw [dInt_sub]
        have hdb := dInt_bHoch_add (!q) Gn hGn_ml hGn_par (hBarA1 invNat u :: us)
        rw [Bool.not_not] at hdb
        have hdb_eq : dIntEval (q := q) (bHochEval (q := !q) Gn) (hBarA1 invNat u :: us) =
            prodNeg (bHochEval (q := q) (dIntEval (q := !q) Gn) (hBarA1 invNat u :: us)) :=
          prodEq_of_add_eq_zero hdb
        have hdF : dIntEval (q := q) F.eval (hBarA1 invNat u :: us) =
            prodNeg (bHochEval (q := q) F.eval (hBarA1 invNat u :: us)) :=
          prodEq_of_add_eq_zero (hcoc (hBarA1 invNat u :: us))
        rw [hdb_eq, hdF, prodSub_eq_add_neg, prodNeg_neg, prodAdd_comm, ← prodSub_eq_add_neg, ← bHoch_sub]
        -- On lists of length us.length ≤ n, dIntEval (!q) Gn l - F.eval l = - bHochEval (!q) Gn l - proj0A1 F.eval l
        have hcongr : bHochEval (q := q) (fun l => prodSub (dIntEval (q := !q) Gn l) (F.eval l))
            (hBarA1 invNat u :: us) =
            bHochEval (q := q) (fun l => prodNeg (prodAdd (bHochEval (q := !q) Gn l) (proj0A1 F.eval l)))
            (hBarA1 invNat u :: us) := by
          apply bHoch_congr_len us.length _ (hBarA1 invNat u :: us) rfl
          intro l hl
          have hih := hplG_totalDiff invNat hinv q F hcoc n l (hl ▸ hus)
          dsimp [totalDiffEval] at hih
          have h1 := congrArg (fun t => prodSub t (prodAdd (bHochEval (q := !q) Gn l) (F.eval l))) hih
          simp only [prodSub_eq_add_neg, prodNeg_add] at h1
          have hL : prodAdd (prodAdd (dIntEval (q := !q) Gn l) (bHochEval (q := !q) Gn l))
                            (prodAdd (prodNeg (bHochEval (q := !q) Gn l)) (prodNeg (F.eval l))) =
                    prodAdd (dIntEval (q := !q) Gn l) (prodNeg (F.eval l)) := by
            rw [prodAdd_comm (prodNeg (bHochEval (q := !q) Gn l)) (prodNeg (F.eval l)), prodAdd_add_add_comm, prodAdd_neg_cancel, prodAdd_zero]
          have hR : prodAdd (prodAdd (F.eval l) (prodNeg (proj0A1 F.eval l)))
                            (prodAdd (prodNeg (bHochEval (q := !q) Gn l)) (prodNeg (F.eval l))) =
                    prodAdd (prodNeg (bHochEval (q := !q) Gn l)) (prodNeg (proj0A1 F.eval l)) := by
            rw [prodAdd_comm (prodNeg (bHochEval (q := !q) Gn l)) (prodNeg (F.eval l)),
                prodAdd_add_add_comm, prodAdd_neg_cancel, prodZero_add, prodAdd_comm]
          rw [hL, hR] at h1
          rw [prodSub_eq_add_neg, prodNeg_add]
          exact h1
        rw [hcongr]
        have hneg_b : ∀ (H : List (Abar (deRhamA1 R)) → Poly R × Poly R) (l : List (Abar (deRhamA1 R))),
            bHochEval (q := q) (fun x => prodNeg (H x)) l = prodNeg (bHochEval (q := q) H l) := by
          intro H l
          cases l with
          | nil => exact prodNeg_zero.symm
          | cons a as =>
            dsimp [bHochEval]
            rw [mProd_neg_right, prodSgn_neg, rightOuter_neg, d2Rec_neg, prodSgn_neg,
                prodSub_eq_add_neg, prodSub_eq_add_neg, prodNeg_add, prodNeg_add]
        rw [hneg_b, bHochEval_add]
        have hbb := bHoch_bHoch (!q) Gn hGn_ml hGn_par (hBarA1 invNat u :: us)
        rw [Bool.not_not] at hbb
        have hp0 := F.eval_parity []
        simp only [listSPar, Bool.xor_false] at hp0
        have hbp := bHoch_proj0A1 q F.eval hp0 (hBarA1 invNat u :: us)
        rw [hbb, hbp, prodAdd_zero, prodNeg_zero]
      -- Now apply dInt_hIntA1_cons to K:
      have hhi := dInt_hIntA1_cons invNat hinv q hK_ml u us
      have hz : hIntA1 invNat (!q) (dIntEval (q := q) K) (u :: us) = (0, 0) := by
        dsimp [hIntA1]; rw [hdK, prodSgn_zero]
      rw [hz, prodAdd_zero] at hhi
      -- And bHochEval (!q) (hplG (n+1)) (u :: us) = bHochEval (!q) Gn (u :: us):
      have hb_eq : bHochEval (q := !q) (hplG invNat q F.eval (n + 1)) (u :: us) =
                   bHochEval (q := !q) Gn (u :: us) := by
        apply bHoch_congr_len us.length _ (u :: us) rfl
        intro l hl
        exact hplG_succ_eq invNat q F.eval n l (hl ▸ hus)
      dsimp [totalDiffEval, proj0A1]
      change prodAdd (dIntEval (q := !q) (hIntA1 invNat q K) (u :: us))
                     (bHochEval (q := !q) (hplG invNat q F.eval (n + 1)) (u :: us)) =
             prodSub (F.eval (u :: us)) (0, 0)
      rw [hhi, hb_eq]
      dsimp [K]
      rw [prodSub_eq_add_neg, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero,
          prodAdd_assoc, prodNeg_add_cancel, prodAdd_zero]

private def hplCochain {R : Type} [CommRing R] (invNat : Nat → R) (q : Bool)
    (F : HochCochain (deRhamA1 R) q) : HochCochain (deRhamA1 R) (!q) where
  eval xs := hplG invNat q F.eval xs.length xs
  eval_parity xs := hplG_parity invNat q F.eval_parity xs.length xs
  eval_add_slot pre suf u v h := by
    have h1 : (pre ++ abarAdd u v h :: suf).length = (pre ++ u :: suf).length := by simp
    have h2 : (pre ++ v :: suf).length = (pre ++ u :: suf).length := by simp
    rw [h1, h2]
    exact (hplG_multilin invNat q (IsMultilin.of_cochain F) (pre ++ u :: suf).length).add_slot pre suf u v h
  eval_smul_slot pre suf r u := by
    have h1 : (pre ++ abarSmul r u :: suf).length = (pre ++ u :: suf).length := by simp
    rw [h1]
    exact (hplG_multilin invNat q (IsMultilin.of_cochain F) (pre ++ u :: suf).length).smul_slot pre suf r u

private theorem hplCochain_totalDiff {R : Type} [CommRing R] (invNat : Nat → R)
    (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (q : Bool)
    (F : HochCochain (deRhamA1 R) q) (hcoc : IsTotalCocycle F)
    (xs : List (Abar (deRhamA1 R))) :
    totalDiffEval (q := !q) (hplCochain invNat q F).eval xs =
      prodSub (F.eval xs) (proj0A1 F.eval xs) := by
  have hd : dIntEval (q := !q) (hplCochain invNat q F).eval xs =
            dIntEval (q := !q) (hplG invNat q F.eval xs.length) xs := by
    dsimp [dIntEval, hplCochain]
    congr 2
    exact d1Rec_congr_len xs.length (fun l hl => by rw [hl]) xs rfl
  have hb : bHochEval (q := !q) (hplCochain invNat q F).eval xs =
            bHochEval (q := !q) (hplG invNat q F.eval xs.length) xs := by
    cases xs with
    | nil => rfl
    | cons u us =>
      apply bHoch_congr_len us.length _ (u :: us) rfl
      intro l hl
      dsimp [hplCochain]
      rw [hl]
      exact (hplG_succ_eq invNat q F.eval us.length l (Nat.le_of_eq hl)).symm
  dsimp [totalDiffEval]
  rw [hd, hb]
  exact hplG_totalDiff invNat hinv q F hcoc xs.length xs (Nat.le_refl _)

/-! ### Section 4: Minimal de Rham Model of $S^1$, $\Lambda(u)$ -/

private theorem s1_dInt_zero {R : Type} [CommRing R] (q : Bool)
    (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))) :
    dIntEval (q := q) F.eval xs = (0, 0) := by
  have hds : ∀ x : R × R, dsProd (deRhamS1 R) x = (0, 0) := by
    intro x; cases x; dsimp [dsProd, deRhamS1]; rw [neg_zero_g]
  have hd1 : ∀ (G : List (Abar (deRhamS1 R)) → R × R), IsMultilin (deRhamS1 R) G →
      ∀ l, d1Rec G l = (0, 0) := by
    intro G hG l
    induction l generalizing G with
    | nil => rfl
    | cons u us ih =>
      dsimp [d1Rec]
      have h0 : G (dsBar u :: us) = (0, 0) := by
        apply hG.zero_head
        rw [abarVal_dsBar, hds]
      rw [h0, ih (fun ws => G (u :: ws)) (hG.cons u), prodSgn_zero, prodAdd_zero]
  dsimp [dIntEval]
  rw [hds, hd1 F.eval (IsMultilin.of_cochain F) xs, prodSgn_zero, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]

private theorem s1_d2Rec_zero {R : Type} [CommRing R]
    (G : List (Abar (deRhamS1 R)) → R × R) (hG : IsMultilin (deRhamS1 R) G)
    (xs : List (Abar (deRhamS1 R))) :
    d2Rec G xs = (0, 0) := by
  induction xs generalizing G with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v ws =>
      dsimp [d2Rec]
      have h0 : G (mBar u v :: ws) = (0, 0) := by
        apply hG.zero_head
        cases u with
        | inl x =>
          cases v with
          | inl y => dsimp [mBar, abarVal, deRhamS1]; have hx : x.1 = 0 := x.2; rw [hx, zero_mul]
          | inr y => dsimp [mBar, abarVal, deRhamS1]; have hx : x.1 = 0 := x.2; rw [hx, zero_mul]
        | inr x =>
          cases v with
          | inl y => dsimp [mBar, abarVal, deRhamS1]; have hy : y.1 = 0 := y.2; rw [hy, zero_mul, neg_zero_g]
          | inr y => dsimp [mBar, abarVal, deRhamS1]; rw [neg_zero_g]
      rw [h0, ih (fun l => G (u :: l)) (hG.cons u), prodSgn_zero, prodAdd_zero]

private theorem s1_eval_all_odd {R : Type} [CommRing R]
    (G : List (Abar (deRhamS1 R)) → R × R) (hG : IsMultilin (deRhamS1 R) G)
    (xs : List (Abar (deRhamS1 R))) :
    G xs = prodSmul (deRhamS1 R) (s1ListProd xs) (G (List.replicate xs.length (Sum.inr (1 : R)))) := by
  induction xs generalizing G with
  | nil =>
    dsimp [s1ListProd, List.replicate, prodSmul, deRhamS1]
    cases G [] with | mk a b => simp [one_mul]
  | cons u us ih =>
    cases u with
    | inl x =>
      have hx0 : abarVal (A := deRhamS1 R) (Sum.inl x) = (0, 0) := by
        have hx : x.1 = 0 := x.2; dsimp [abarVal]; rw [hx]
      rw [hG.zero_head (Sum.inl x) hx0 us]
      dsimp [s1ListProd]
      exact (prodSmul_zero (deRhamS1 R) _).symm
    | inr y =>
      have hy : (Sum.inr y : Abar (deRhamS1 R)) = abarSmul y (Sum.inr (1 : R)) := by
        show (Sum.inr y : Abar (deRhamS1 R)) = Sum.inr (y * 1)
        rw [mul_one]
      have hsm := hG.smul_head y (Sum.inr (1 : R)) us
      rw [← hy] at hsm
      rw [hsm, ih (fun l => G (Sum.inr (1 : R) :: l)) (hG.cons (Sum.inr (1 : R)))]
      dsimp [s1ListProd, List.replicate]
      cases G (Sum.inr (1 : R) :: List.replicate us.length (Sum.inr (1 : R))) with | mk a b =>
      show (y * (s1ListProd us * a), y * (s1ListProd us * b)) = (y * s1ListProd us * a, y * s1ListProd us * b)
      rw [mul_assoc, mul_assoc]

private theorem s1_rightOuter_eq {R : Type} [CommRing R]
    (G : List (Abar (deRhamS1 R)) → R × R) (hG : IsMultilin (deRhamS1 R) G)
    (u : Abar (deRhamS1 R)) (us : List (Abar (deRhamS1 R))) :
    rightOuter G (u :: us) =
      (0, s1ListProd (u :: us) * (G (List.replicate us.length (Sum.inr (1 : R)))).1) := by
  induction us generalizing G u with
  | nil =>
    cases u with
    | inl x =>
      dsimp [rightOuter, mProd, abarVal, s1ListProd, deRhamS1]
      have hx : x.1 = 0 := x.2; rw [hx, mul_zero, zero_mul, sub_self_g, zero_mul]
    | inr y =>
      dsimp [rightOuter, mProd, abarVal, s1ListProd, List.replicate, deRhamS1]
      rw [mul_zero, zero_mul, sub_self_g, sub_zero_g, mul_one, mul_comm]
  | cons v ws ih =>
    cases u with
    | inl x =>
      dsimp [rightOuter, s1ListProd]
      rw [zero_mul]
      have hzero' : ∀ (H : List (Abar (deRhamS1 R)) → R × R), (∀ l, H l = (0, 0)) →
          ∀ l, rightOuter H l = (0, 0) := by
        intro H hH l
        induction l generalizing H with
        | nil => rfl
        | cons a as iha =>
          cases as with
          | nil => dsimp [rightOuter]; rw [hH [], mProd_zero_left]
          | cons b bs => exact iha (fun x' => H (a :: x')) (fun l => hH (a :: l))
      exact hzero' (fun l => G (Sum.inl x :: l)) (fun l => by
        apply hG.zero_head; have hx : x.1 = 0 := x.2; dsimp [abarVal]; rw [hx]) (v :: ws)
    | inr y =>
      dsimp [rightOuter]
      rw [ih (fun l => G (Sum.inr y :: l)) (hG.cons (Sum.inr y)) v]
      have hy : (Sum.inr y : Abar (deRhamS1 R)) = abarSmul y (Sum.inr (1 : R)) := by
        show (Sum.inr y : Abar (deRhamS1 R)) = Sum.inr (y * 1)
        rw [mul_one]
      have hsm := hG.smul_slot [] (List.replicate ws.length (Sum.inr (1 : R))) y (Sum.inr (1 : R))
      dsimp at hsm
      rw [← hy] at hsm
      rw [hsm]
      dsimp [prodSmul, deRhamS1, s1ListProd, List.replicate]
      congr 1
      rw [← mul_assoc]; congr 1; exact mul_comm _ _

private theorem s1_totalDiff_zero {R : Type} [CommRing R] (q : Bool)
    (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))) :
    totalDiffEval (q := q) F.eval xs = (0, 0) := by
  dsimp [totalDiffEval]
  rw [s1_dInt_zero q F xs, prodZero_add]
  cases xs with
  | nil => rfl
  | cons u us =>
    dsimp [bHochEval]
    rw [s1_d2Rec_zero F.eval (IsMultilin.of_cochain F) (u :: us), prodSgn_zero,
        prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero,
        s1_rightOuter_eq F.eval (IsMultilin.of_cochain F) u us]
    cases u with
    | inl x =>
      dsimp [abarVal, s1ListProd, mProd, deRhamS1]
      have hx : x.1 = 0 := x.2; rw [hx]; simp only [zero_mul, mul_zero, sub_self_g, prodSgn_zero, prodZero_add]
    | inr y =>
      have hs : sPar (A := deRhamS1 R) (Sum.inr y) = false := rfl
      rw [hs, Bool.and_false]
      dsimp [prodSgn, abarVal, s1ListProd]
      rw [s1_eval_all_odd F.eval (IsMultilin.of_cochain F) us]
      cases F.eval (List.replicate us.length (Sum.inr (1 : R))) with | mk a b =>
      dsimp [mProd, prodSmul, prodAdd, deRhamS1]
      rw [zero_mul, zero_mul, sub_self_g, zero_add, zero_sub_g,
          mul_comm (s1ListProd us * a) y, ← mul_assoc y (s1ListProd us) a, neg_add_cancel]

private theorem s1ListProd_replicate_one {R : Type} [CommRing R] (k : Nat) :
    s1ListProd (R := R) (List.replicate k (Sum.inr (1 : R))) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp [List.replicate, s1ListProd]; rw [ih, one_mul]

private theorem thetaLinComb_eval_rep {R : Type} [CommRing R] (n : Nat) (c : Nat → R) (k : Nat)
    (hk : k < n) :
    thetaLinComb n c (List.replicate k (Sum.inr (1 : R))) = (c k, 0) := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    dsimp [thetaLinComb, thetaPow]
    by_cases hkm : k = m
    · subst hkm
      have h0 : ∀ j, j ≤ k → thetaLinComb j c (List.replicate k (Sum.inr (1 : R))) = (0, 0) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ r ihr =>
          dsimp [thetaLinComb, thetaPow]
          have hne : (List.replicate k (Sum.inr (1 : R) : Abar (deRhamS1 R))).length ≠ r := by
            rw [List.length_replicate]; exact Nat.ne_of_gt hj
          rw [ihr (Nat.le_of_succ_le hj), if_neg hne, prodSmul_zero_right, prodAdd_zero]
      rw [h0 k (Nat.le_refl k), prodZero_add, if_pos (by simp),
          s1ListProd_replicate_one]
      dsimp [prodSmul, deRhamS1]; rw [mul_one, mul_zero]
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      rw [ih hlt, if_neg (by simp; exact hkm),
          prodSmul_zero_right, prodAdd_zero]

end OMA.S_mo_143511

/-! ### Section 5: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_143511.main := by
  open OMA.S_mo_143511 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A0 A1 _ _ _ A q F xs
    exact ⟨dInt_dInt q F.eval (IsMultilin.of_cochain F) xs,
           bHoch_bHoch q F.eval (IsMultilin.of_cochain F) F.eval_parity xs,
           dInt_bHoch_add q F.eval (IsMultilin.of_cochain F) F.eval_parity xs,
           totalDiff_totalDiff q F xs⟩
  · intro R A0 A1 _ _ _ A
    exact ⟨embed0Even_chain A, embed0Odd_chain A⟩
  · intro R _ invNat hinv
    refine ⟨deRhamA1 R, isDeRhamA1_deRhamA1 R, deRhamA1_poincare0 invNat hinv,
            fun ω => ⟨polyInt invNat ω, polyDeriv_polyInt invNat hinv ω⟩, ?_, ?_, ?_⟩
    · intro F hcoc
      refine ⟨hplCochain invNat true F, fun xs => ?_⟩
      rw [hplCochain_totalDiff invNat hinv true F hcoc xs]
      cases xs with
      | nil =>
        dsimp [proj0A1, embed0Even, prodSub]
        congr 1; congr 1
        apply poly_ext; intro n
        cases n with
        | zero => dsimp [deRhamA1, polySmul, polyConst]; exact (mul_one _).symm
        | succ _ => dsimp [deRhamA1, polySmul, polyConst]; exact (mul_zero _).symm
      | cons _ _ => rfl
    · intro r
      constructor
      · rintro ⟨G, hG⟩
        have h0 := hG []
        dsimp [totalDiffEval, dIntEval, bHochEval, dsProd, d1Rec, embed0Even, prodAdd, prodSub,
               prodSgn, deRhamA1, polySmul, polyConst] at h0
        have hf := congrArg (fun p => p.1.coeff 0) h0
        dsimp at hf
        rw [neg_zero_g, sub_zero_g, add_zero, mul_one] at hf
        exact hf.symm
      · intro hr; subst hr
        refine ⟨embed0Odd (A := deRhamA1 R) 0, fun xs => ?_⟩
        rw [(embed0Odd_chain (deRhamA1 R) 0 xs).2]
        cases xs with
        | nil =>
          dsimp [embed0Even, deRhamA1]
          congr 1
          rw [neg_zero_g]
          apply poly_ext; intro n
          cases n <;> (dsimp [polySmul, polyConst]; exact (zero_mul _).symm)
        | cons _ _ => rfl
    · intro F hcoc
      refine ⟨hplCochain invNat false F, fun xs => ?_⟩
      rw [hplCochain_totalDiff invNat hinv false F hcoc xs]
      cases xs with
      | nil =>
        have hp0 := F.eval_parity []
        dsimp [listSPar] at hp0
        dsimp [proj0A1]
        rw [hp0]
        change prodSub (F.eval []) (0, 0) = F.eval []
        rw [prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
      | cons _ _ =>
        dsimp [proj0A1]
        rw [prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero]
  · intro R _
    refine ⟨s1_totalDiff_zero, ?_, ?_, fun p xs => s1_totalDiff_zero true (thetaPow R p) xs, ?_, ?_⟩
    · intro a
      constructor
      · rintro ⟨G, hG⟩
        have h0 := hG []
        rw [s1_totalDiff_zero false G []] at h0
        exact (congrArg Prod.fst h0).symm
      · intro ha; subst ha
        exact ⟨embed0Odd (A := deRhamS1 R) 0, fun xs => by
          rw [s1_totalDiff_zero]; cases xs <;> rfl⟩
    · intro b
      constructor
      · rintro ⟨G, hG⟩
        have h0 := hG []
        rw [s1_totalDiff_zero true G []] at h0
        exact (congrArg Prod.snd h0).symm
      · intro hb; subst hb
        exact ⟨embed0Even (A := deRhamS1 R) 0, fun xs => by
          rw [s1_totalDiff_zero]; cases xs <;> rfl⟩
    · intro n c ⟨G, hG⟩ k hk
      have h0 := hG (List.replicate k (Sum.inr (1 : R)))
      rw [s1_totalDiff_zero false G, thetaLinComb_eval_rep n c k hk] at h0
      exact (congrArg Prod.fst h0).symm
    · intro h10 p hp a ⟨G, hG⟩
      have h0 := hG (List.replicate p (Sum.inr (1 : R)))
      rw [s1_totalDiff_zero false G] at h0
      have hemb : (embed0Even (A := deRhamS1 R) a).eval (List.replicate p (Sum.inr (1 : R))) = (0, 0) := by
        cases p with
        | zero => exact absurd hp (by decide)
        | succ _ => rfl
      dsimp only at h0
      rw [hemb, prodSub_eq_add_neg, prodNeg_zero, prodAdd_zero] at h0
      dsimp [thetaPow] at h0
      rw [if_pos (List.length_replicate ..), s1ListProd_replicate_one] at h0
      exact h10 (congrArg Prod.fst h0).symm
