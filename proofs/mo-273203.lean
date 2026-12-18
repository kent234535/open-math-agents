import OMAStatements.S_mo_273203

section

open OMA.S_mo_273203

/-! ### Part 1: Basic `CommRingData` algebra with AC normalization -/

private local instance (R : CommRingData) : Std.Associative R.add := ⟨R.add_assoc⟩
private local instance (R : CommRingData) : Std.Commutative R.add := ⟨R.add_comm⟩
private local instance (R : CommRingData) : Std.Associative R.mul := ⟨R.mul_assoc⟩
private local instance (R : CommRingData) : Std.Commutative R.mul := ⟨R.mul_comm⟩

private theorem r_add_zero (R : CommRingData) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (R : CommRingData) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_add_cancel_left (R : CommRingData) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_add_cancel_right (R : CommRingData) {a b c : R.carrier}
    (h : R.add a c = R.add b c) : a = b := by
  rw [R.add_comm a c, R.add_comm b c] at h
  exact r_add_cancel_left R h

private theorem r_neg_eq_of_add_eq_zero (R : CommRingData) {a b : R.carrier}
    (h : R.add a b = R.zero) : R.neg a = b := by
  have h1 : R.add a (R.neg a) = R.add a b := by rw [r_add_right_neg, h]
  exact r_add_cancel_left R h1

private theorem r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  r_neg_eq_of_add_eq_zero R (R.zero_add R.zero)

private theorem r_neg_neg (R : CommRingData) (a : R.carrier) : R.neg (R.neg a) = a :=
  r_neg_eq_of_add_eq_zero R (R.add_left_neg a)

private theorem r_neg_add (R : CommRingData) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply r_neg_eq_of_add_eq_zero R
  have h : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) =
      R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by ac_rfl
  rw [h, r_add_right_neg, r_add_right_neg, R.zero_add]

private theorem r_mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  exact r_add_cancel_left R h

private theorem r_zero_mul (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_one (R : CommRingData) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_neg (R : CommRingData) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  symm
  apply r_neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (R : CommRingData) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (R : CommRingData) (a b : R.carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_sub_self (R : CommRingData) (a : R.carrier) : ringSub R a a = R.zero :=
  r_add_right_neg R a

private theorem r_sub_zero (R : CommRingData) (a : R.carrier) : ringSub R a R.zero = a := by
  dsimp only [ringSub]; rw [r_neg_zero, r_add_zero]

private theorem r_zero_sub (R : CommRingData) (a : R.carrier) : ringSub R R.zero a = R.neg a :=
  R.zero_add (R.neg a)

private theorem r_sub_eq_zero_iff (R : CommRingData) (a b : R.carrier) :
    ringSub R a b = R.zero ↔ a = b := by
  constructor
  · intro h
    dsimp only [ringSub] at h
    have h1 : R.add a (R.neg b) = R.add b (R.neg b) := by rw [h, r_add_right_neg]
    exact r_add_cancel_right R h1
  · intro h; rw [h]; exact r_sub_self R b

private theorem r_sub_mul (R : CommRingData) (a b c : R.carrier) :
    R.mul (ringSub R a b) c = ringSub R (R.mul a c) (R.mul b c) := by
  dsimp only [ringSub]; rw [r_right_distrib, r_neg_mul]

private theorem r_neg_one_ne_zero (R : CommRingData) : R.neg R.one ≠ R.zero := by
  intro h
  have h1 := congrArg R.neg h
  rw [r_neg_neg, r_neg_zero] at h1
  exact R.one_ne_zero h1

/-! ### Part 2: `SL_2(R)` group identities and `dfSL2` invariance -/

private def matTrace (R : CommRingData) (m : Mat2 R) : R.carrier :=
  R.add m.a m.d

private theorem matMul_assoc (R : CommRingData) (x y z : Mat2 R) :
    matMul R (matMul R x y) z = matMul R x (matMul R y z) := by
  dsimp only [matMul]
  congr 1 <;>
    (simp only [R.left_distrib, r_right_distrib, R.mul_assoc]; ac_rfl)

private theorem matMul_one_right (R : CommRingData) (m : Mat2 R) :
    matMul R m (matOne R) = m := by
  cases m with | mk a b c d =>
  dsimp only [matMul, matOne]
  congr 1 <;> simp only [r_mul_one, r_mul_zero, r_add_zero, R.zero_add]

private theorem matMul_one_left (R : CommRingData) (m : Mat2 R) :
    matMul R (matOne R) m = m := by
  cases m with | mk a b c d =>
  dsimp only [matMul, matOne]
  congr 1 <;> simp only [R.one_mul, r_zero_mul, r_add_zero, R.zero_add]

private theorem matMul_adj_right (R : CommRingData) (m : Mat2 R) :
    matMul R m (matAdj R m) = ⟨matDet R m, R.zero, R.zero, matDet R m⟩ := by
  dsimp only [matMul, matAdj, matDet, ringSub]
  congr 1
  · rw [r_mul_neg]
  · rw [r_mul_neg, R.mul_comm m.b m.a, R.add_left_neg]
  · rw [r_mul_neg, R.mul_comm m.d m.c, r_add_right_neg]
  · rw [r_mul_neg, R.mul_comm m.c m.b, R.mul_comm m.d m.a, R.add_comm]

private theorem matMul_adj_left (R : CommRingData) (m : Mat2 R) :
    matMul R (matAdj R m) m = ⟨matDet R m, R.zero, R.zero, matDet R m⟩ := by
  dsimp only [matMul, matAdj, matDet, ringSub]
  congr 1
  · rw [r_neg_mul, R.mul_comm m.d m.a]
  · rw [r_neg_mul, R.mul_comm m.d m.b, r_add_right_neg]
  · rw [r_neg_mul, R.mul_comm m.c m.a, R.add_left_neg]
  · rw [r_neg_mul, R.mul_comm m.c m.b, R.add_comm]

private theorem matDet_mul (R : CommRingData) (g h : Mat2 R) :
    matDet R (matMul R g h) = R.mul (matDet R g) (matDet R h) := by
  dsimp only [matDet, matMul, ringSub]
  simp only [R.left_distrib, r_right_distrib, r_neg_add, r_mul_neg, r_neg_mul, r_neg_neg]
  have e1 : R.mul (R.mul g.a h.a) (R.mul g.c h.b) = R.mul (R.mul g.a h.b) (R.mul g.c h.a) := by ac_rfl
  have e2 : R.mul (R.mul g.b h.c) (R.mul g.d h.d) = R.mul (R.mul g.b h.d) (R.mul g.d h.c) := by ac_rfl
  have m1 : R.mul (R.mul g.a h.a) (R.mul g.d h.d) = R.mul (R.mul g.a g.d) (R.mul h.a h.d) := by ac_rfl
  have m2 : R.mul (R.mul g.b h.c) (R.mul g.c h.b) = R.mul (R.mul g.b g.c) (R.mul h.b h.c) := by ac_rfl
  have m3 : R.mul (R.mul g.a h.b) (R.mul g.d h.c) = R.mul (R.mul g.a g.d) (R.mul h.b h.c) := by ac_rfl
  have m4 : R.mul (R.mul g.b h.d) (R.mul g.c h.a) = R.mul (R.mul g.b g.c) (R.mul h.a h.d) := by ac_rfl
  rw [e1, e2, m1, m2, m3, m4]
  let A := R.mul (R.mul g.a g.d) (R.mul h.a h.d)
  let B := R.mul (R.mul g.b g.c) (R.mul h.b h.c)
  let C := R.mul (R.mul g.a g.d) (R.mul h.b h.c)
  let D := R.mul (R.mul g.b g.c) (R.mul h.a h.d)
  let X := R.mul (R.mul g.a h.b) (R.mul g.c h.a)
  let Y := R.mul (R.mul g.b h.d) (R.mul g.d h.c)
  have hl : R.add (R.add (R.add X B) (R.add A Y)) (R.add (R.add (R.neg X) (R.neg D)) (R.add (R.neg C) (R.neg Y))) =
      R.add (R.add (R.add X (R.neg X)) (R.add Y (R.neg Y))) (R.add (R.add A (R.neg D)) (R.add (R.neg C) B)) := by
    ac_rfl
  change R.add (R.add (R.add X B) (R.add A Y)) (R.add (R.add (R.neg X) (R.neg D)) (R.add (R.neg C) (R.neg Y))) =
      R.add (R.add A (R.neg D)) (R.add (R.neg C) B)
  rw [hl, r_add_right_neg, r_add_right_neg, R.zero_add, R.zero_add]

private theorem matDet_adj (R : CommRingData) (m : Mat2 R) :
    matDet R (matAdj R m) = matDet R m := by
  dsimp only [matDet, matAdj, ringSub]
  rw [R.mul_comm m.d m.a, r_neg_mul_neg]

private theorem matAdj_mul (R : CommRingData) (h g : Mat2 R) :
    matAdj R (matMul R h g) = matMul R (matAdj R g) (matAdj R h) := by
  dsimp only [matAdj, matMul]
  congr 1
  · rw [r_neg_mul_neg]; ac_rfl
  · rw [r_neg_add, r_mul_neg, r_neg_mul]; rw [R.mul_comm g.d h.b, R.mul_comm g.b h.a]; ac_rfl
  · rw [r_neg_add, r_neg_mul, r_mul_neg]; rw [R.mul_comm g.c h.d, R.mul_comm g.a h.c]; ac_rfl
  · rw [r_neg_mul_neg]; ac_rfl

private theorem matTrace_mul_comm (R : CommRingData) (x y : Mat2 R) :
    matTrace R (matMul R x y) = matTrace R (matMul R y x) := by
  dsimp only [matTrace, matMul]
  rw [R.mul_comm x.a y.a, R.mul_comm x.b y.c, R.mul_comm x.c y.b, R.mul_comm x.d y.d]
  ac_rfl

private theorem dfSL2_eq_trace_adj_mul (R : CommRingData) (g : SL2 R) (v : Mat2 R) :
    dfSL2 R g v = matTrace R (matMul R (matAdj R g.mat) v) := by
  dsimp only [dfSL2, matTrace, matMul, matAdj, ringSub]
  rw [r_neg_mul, r_neg_mul]
  ac_rfl

private theorem dfSL2_left_mul (R : CommRingData) (g h hg : SL2 R)
    (hhg : hg.mat = matMul R h.mat g.mat) (v : Mat2 R) :
    dfSL2 R hg (matMul R h.mat v) = dfSL2 R g v := by
  rw [dfSL2_eq_trace_adj_mul, dfSL2_eq_trace_adj_mul, hhg, matAdj_mul,
      matMul_assoc, ← matMul_assoc R (matAdj R h.mat) h.mat v, matMul_adj_left,
      h.det_eq_one]
  change matTrace R (matMul R (matAdj R g.mat) (matMul R (matOne R) v)) = _
  rw [matMul_one_left]

private theorem dfSL2_right_mul (R : CommRingData) (g h gh : SL2 R)
    (hgh : gh.mat = matMul R g.mat h.mat) (v : Mat2 R) :
    dfSL2 R gh (matMul R v h.mat) = dfSL2 R g v := by
  rw [dfSL2_eq_trace_adj_mul, dfSL2_eq_trace_adj_mul, hgh, matAdj_mul,
      ← matMul_assoc R (matMul R (matAdj R h.mat) (matAdj R g.mat)),
      matTrace_mul_comm, ← matMul_assoc, ← matMul_assoc,
      matMul_adj_right, h.det_eq_one]
  change matTrace R (matMul R (matMul R (matOne R) (matAdj R g.mat)) v) = _
  rw [matMul_one_left]

private theorem dfSL2_normalVec (R : CommRingData) (g : SL2 R) :
    dfSL2 R g (normalVecSL2 R g) = R.one := by
  dsimp only [dfSL2, normalVecSL2, ringSub]
  rw [r_mul_zero, r_mul_zero, r_neg_zero, r_add_zero, r_add_zero,
      R.mul_comm g.mat.d g.mat.a, R.mul_comm g.mat.c g.mat.b]
  exact g.det_eq_one

private theorem dfSL2_sub (R : CommRingData) (g : SL2 R) (u v : Mat2 R) :
    dfSL2 R g ⟨ringSub R u.a v.a, ringSub R u.b v.b, ringSub R u.c v.c, ringSub R u.d v.d⟩ =
      ringSub R (dfSL2 R g u) (dfSL2 R g v) := by
  dsimp only [dfSL2, ringSub]
  simp only [R.left_distrib, r_mul_neg, r_neg_add, r_neg_neg]
  ac_rfl

/-! ### Part 3: Column-oriented `det3` & `det4` multilinearity, alternating property, and `omegaSL2` -/

private structure Vec4 (R : CommRingData) where
  x0 : R.carrier
  x1 : R.carrier
  x2 : R.carrier
  x3 : R.carrier

private def vec4Add (R : CommRingData) (u v : Vec4 R) : Vec4 R :=
  ⟨R.add u.x0 v.x0, R.add u.x1 v.x1, R.add u.x2 v.x2, R.add u.x3 v.x3⟩

private def vec4Neg (R : CommRingData) (u : Vec4 R) : Vec4 R :=
  ⟨R.neg u.x0, R.neg u.x1, R.neg u.x2, R.neg u.x3⟩

private def vec4Smul (R : CommRingData) (s : R.carrier) (u : Vec4 R) : Vec4 R :=
  ⟨R.mul s u.x0, R.mul s u.x1, R.mul s u.x2, R.mul s u.x3⟩

private def vec4Lin (R : CommRingData) (p : R.carrier) (u : Vec4 R) (q : R.carrier) (v : Vec4 R) : Vec4 R :=
  vec4Add R (vec4Smul R p u) (vec4Smul R q v)

private def det4Cols (R : CommRingData) (c1 c2 c3 c4 : Vec4 R) : R.carrier :=
  det4 R ⟨c1.x0, c2.x0, c3.x0, c4.x0⟩ ⟨c1.x1, c2.x1, c3.x1, c4.x1⟩
         ⟨c1.x2, c2.x2, c3.x2, c4.x2⟩ ⟨c1.x3, c2.x3, c3.x3, c4.x3⟩

private theorem det3_col1_add (R : CommRingData)
    (a1 a2 a3 b1 b2 b3 y1 y2 y3 z1 z2 z3 : R.carrier) :
    det3 R (R.add a1 b1) y1 z1 (R.add a2 b2) y2 z2 (R.add a3 b3) y3 z3 =
      R.add (det3 R a1 y1 z1 a2 y2 z2 a3 y3 z3) (det3 R b1 y1 z1 b2 y2 z2 b3 y3 z3) := by
  dsimp only [det3, ringSub]
  simp only [R.left_distrib, r_right_distrib, r_neg_add, r_mul_neg]
  ac_rfl

private theorem det3_col1_smul (R : CommRingData) (s : R.carrier)
    (x1 x2 x3 y1 y2 y3 z1 z2 z3 : R.carrier) :
    det3 R (R.mul s x1) y1 z1 (R.mul s x2) y2 z2 (R.mul s x3) y3 z3 =
      R.mul s (det3 R x1 y1 z1 x2 y2 z2 x3 y3 z3) := by
  dsimp only [det3, ringSub]
  simp only [R.left_distrib, r_mul_neg]
  have t1 : R.mul (R.mul s x1) (R.mul y2 z3) = R.mul s (R.mul x1 (R.mul y2 z3)) := by ac_rfl
  have t2 : R.mul (R.mul s x1) (R.mul z2 y3) = R.mul s (R.mul x1 (R.mul z2 y3)) := by ac_rfl
  have t3 : R.mul z1 (R.mul (R.mul s x2) y3) = R.mul s (R.mul z1 (R.mul x2 y3)) := by ac_rfl
  have t4 : R.mul z1 (R.mul y2 (R.mul s x3)) = R.mul s (R.mul z1 (R.mul y2 x3)) := by ac_rfl
  have t5 : R.mul y1 (R.mul (R.mul s x2) z3) = R.mul s (R.mul y1 (R.mul x2 z3)) := by ac_rfl
  have t6 : R.mul y1 (R.mul z2 (R.mul s x3)) = R.mul s (R.mul y1 (R.mul z2 x3)) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]

private theorem det3_swap12 (R : CommRingData)
    (x1 x2 x3 y1 y2 y3 z1 z2 z3 : R.carrier) :
    det3 R y1 x1 z1 y2 x2 z2 y3 x3 z3 = R.neg (det3 R x1 y1 z1 x2 y2 z2 x3 y3 z3) := by
  dsimp only [det3, ringSub]
  simp only [R.left_distrib, r_mul_neg, r_neg_add, r_neg_neg]
  ac_rfl

private theorem det3_swap23 (R : CommRingData)
    (x1 x2 x3 y1 y2 y3 z1 z2 z3 : R.carrier) :
    det3 R x1 z1 y1 x2 z2 y2 x3 z3 y3 = R.neg (det3 R x1 y1 z1 x2 y2 z2 x3 y3 z3) := by
  dsimp only [det3, ringSub]
  simp only [R.left_distrib, r_mul_neg, r_neg_add, r_neg_neg]
  ac_rfl

private theorem det3_diag12 (R : CommRingData) (x1 x2 x3 z1 z2 z3 : R.carrier) :
    det3 R x1 x1 z1 x2 x2 z2 x3 x3 z3 = R.zero := by
  dsimp only [det3]
  rw [r_sub_self, r_mul_zero, r_add_zero, r_sub_self]

private theorem det3_diag23 (R : CommRingData) (x1 x2 x3 y1 y2 y3 : R.carrier) :
    det3 R x1 y1 y1 x2 y2 y2 x3 y3 y3 = R.zero := by
  dsimp only [det3]
  rw [r_sub_self, r_mul_zero, R.zero_add, r_sub_self]

private theorem det4Cols_col1_add (R : CommRingData) (u v c2 c3 c4 : Vec4 R) :
    det4Cols R (vec4Add R u v) c2 c3 c4 =
      R.add (det4Cols R u c2 c3 c4) (det4Cols R v c2 c3 c4) := by
  dsimp only [det4Cols, det4, vec4Add, ringSub]
  rw [det3_col1_add, det3_col1_add, det3_col1_add]
  simp only [R.left_distrib, r_right_distrib, r_neg_add]
  ac_rfl

private theorem det4Cols_col1_smul (R : CommRingData) (s : R.carrier) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R (vec4Smul R s c1) c2 c3 c4 = R.mul s (det4Cols R c1 c2 c3 c4) := by
  dsimp only [det4Cols, det4, vec4Smul, ringSub]
  rw [det3_col1_smul, det3_col1_smul, det3_col1_smul]
  simp only [R.left_distrib, r_mul_neg]
  have t1 : R.mul (R.mul s c1.x0) (det3 R c2.x1 c3.x1 c4.x1 c2.x2 c3.x2 c4.x2 c2.x3 c3.x3 c4.x3) =
      R.mul s (R.mul c1.x0 (det3 R c2.x1 c3.x1 c4.x1 c2.x2 c3.x2 c4.x2 c2.x3 c3.x3 c4.x3)) := by ac_rfl
  have t2 : R.mul c3.x0 (R.mul s (det3 R c1.x1 c2.x1 c4.x1 c1.x2 c2.x2 c4.x2 c1.x3 c2.x3 c4.x3)) =
      R.mul s (R.mul c3.x0 (det3 R c1.x1 c2.x1 c4.x1 c1.x2 c2.x2 c4.x2 c1.x3 c2.x3 c4.x3)) := by ac_rfl
  have t3 : R.mul c2.x0 (R.mul s (det3 R c1.x1 c3.x1 c4.x1 c1.x2 c3.x2 c4.x2 c1.x3 c3.x3 c4.x3)) =
      R.mul s (R.mul c2.x0 (det3 R c1.x1 c3.x1 c4.x1 c1.x2 c3.x2 c4.x2 c1.x3 c3.x3 c4.x3)) := by ac_rfl
  have t4 : R.mul c4.x0 (R.mul s (det3 R c1.x1 c2.x1 c3.x1 c1.x2 c2.x2 c3.x2 c1.x3 c2.x3 c3.x3)) =
      R.mul s (R.mul c4.x0 (det3 R c1.x1 c2.x1 c3.x1 c1.x2 c2.x2 c3.x2 c1.x3 c2.x3 c3.x3)) := by ac_rfl
  rw [t1, t2, t3, t4]

private theorem det4Cols_swap12 (R : CommRingData) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c2 c1 c3 c4 = R.neg (det4Cols R c1 c2 c3 c4) := by
  dsimp only [det4Cols, det4, ringSub]
  rw [det3_swap12 R c1.x1 c1.x2 c1.x3 c2.x1 c2.x2 c2.x3 c4.x1 c4.x2 c4.x3,
      det3_swap12 R c1.x1 c1.x2 c1.x3 c2.x1 c2.x2 c2.x3 c3.x1 c3.x2 c3.x3]
  simp only [r_mul_neg, r_neg_add, r_neg_neg]
  ac_rfl

private theorem det4Cols_swap23 (R : CommRingData) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 c3 c2 c4 = R.neg (det4Cols R c1 c2 c3 c4) := by
  dsimp only [det4Cols, det4, ringSub]
  rw [det3_swap12 R c2.x1 c2.x2 c2.x3 c3.x1 c3.x2 c3.x3 c4.x1 c4.x2 c4.x3,
      det3_swap23 R c1.x1 c1.x2 c1.x3 c2.x1 c2.x2 c2.x3 c3.x1 c3.x2 c3.x3]
  simp only [r_mul_neg, r_neg_add, r_neg_neg]
  ac_rfl

private theorem det4Cols_swap34 (R : CommRingData) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 c2 c4 c3 = R.neg (det4Cols R c1 c2 c3 c4) := by
  dsimp only [det4Cols, det4, ringSub]
  rw [det3_swap23 R c2.x1 c2.x2 c2.x3 c3.x1 c3.x2 c3.x3 c4.x1 c4.x2 c4.x3,
      det3_swap23 R c1.x1 c1.x2 c1.x3 c3.x1 c3.x2 c3.x3 c4.x1 c4.x2 c4.x3]
  simp only [r_mul_neg, r_neg_add, r_neg_neg]
  ac_rfl

private theorem det4Cols_diag12 (R : CommRingData) (c c3 c4 : Vec4 R) :
    det4Cols R c c c3 c4 = R.zero := by
  dsimp only [det4Cols, det4]
  rw [det3_diag12, det3_diag12, r_mul_zero, r_mul_zero, r_add_zero, r_sub_self]

private theorem det4Cols_diag34 (R : CommRingData) (c1 c2 c : Vec4 R) :
    det4Cols R c1 c2 c c = R.zero := by
  dsimp only [det4Cols, det4]
  rw [det3_diag23, det3_diag23, r_mul_zero, r_mul_zero, R.zero_add, r_sub_self]

private theorem det4Cols_col2_add (R : CommRingData) (c1 u v c3 c4 : Vec4 R) :
    det4Cols R c1 (vec4Add R u v) c3 c4 =
      R.add (det4Cols R c1 u c3 c4) (det4Cols R c1 v c3 c4) := by
  rw [← r_neg_neg R (det4Cols R c1 (vec4Add R u v) c3 c4),
      ← det4Cols_swap12, det4Cols_col1_add, r_neg_add,
      ← det4Cols_swap12 R u c1, ← det4Cols_swap12 R v c1]

private theorem det4Cols_col2_smul (R : CommRingData) (s : R.carrier) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 (vec4Smul R s c2) c3 c4 = R.mul s (det4Cols R c1 c2 c3 c4) := by
  rw [← r_neg_neg R (det4Cols R c1 (vec4Smul R s c2) c3 c4),
      ← det4Cols_swap12, det4Cols_col1_smul, det4Cols_swap12, r_mul_neg, r_neg_neg]

private theorem det4Cols_col3_add (R : CommRingData) (c1 c2 u v c4 : Vec4 R) :
    det4Cols R c1 c2 (vec4Add R u v) c4 =
      R.add (det4Cols R c1 c2 u c4) (det4Cols R c1 c2 v c4) := by
  rw [← r_neg_neg R (det4Cols R c1 c2 (vec4Add R u v) c4),
      ← det4Cols_swap23, det4Cols_col2_add, r_neg_add,
      ← det4Cols_swap23 R c1 u c2, ← det4Cols_swap23 R c1 v c2]

private theorem det4Cols_col3_smul (R : CommRingData) (s : R.carrier) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 c2 (vec4Smul R s c3) c4 = R.mul s (det4Cols R c1 c2 c3 c4) := by
  rw [← r_neg_neg R (det4Cols R c1 c2 (vec4Smul R s c3) c4),
      ← det4Cols_swap23, det4Cols_col2_smul, det4Cols_swap23, r_mul_neg, r_neg_neg]

private theorem det4Cols_col4_add (R : CommRingData) (c1 c2 c3 u v : Vec4 R) :
    det4Cols R c1 c2 c3 (vec4Add R u v) =
      R.add (det4Cols R c1 c2 c3 u) (det4Cols R c1 c2 c3 v) := by
  rw [← r_neg_neg R (det4Cols R c1 c2 c3 (vec4Add R u v)),
      ← det4Cols_swap34, det4Cols_col3_add, r_neg_add,
      ← det4Cols_swap34 R c1 c2 u c3, ← det4Cols_swap34 R c1 c2 v c3]

private theorem det4Cols_col4_smul (R : CommRingData) (s : R.carrier) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 c2 c3 (vec4Smul R s c4) = R.mul s (det4Cols R c1 c2 c3 c4) := by
  rw [← r_neg_neg R (det4Cols R c1 c2 c3 (vec4Smul R s c4)),
      ← det4Cols_swap34, det4Cols_col3_smul, det4Cols_swap34, r_mul_neg, r_neg_neg]

private theorem det4Cols_col1_neg (R : CommRingData) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R (vec4Neg R c1) c2 c3 c4 = R.neg (det4Cols R c1 c2 c3 c4) := by
  have h : vec4Neg R c1 = vec4Smul R (R.neg R.one) c1 := by
    cases c1; dsimp only [vec4Neg, vec4Smul]; congr 1 <;> rw [r_neg_mul, R.one_mul]
  rw [h, det4Cols_col1_smul, r_neg_mul, R.one_mul]

private theorem det4Cols_col4_neg (R : CommRingData) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 c2 c3 (vec4Neg R c4) = R.neg (det4Cols R c1 c2 c3 c4) := by
  have h : vec4Neg R c4 = vec4Smul R (R.neg R.one) c4 := by
    cases c4; dsimp only [vec4Neg, vec4Smul]; congr 1 <;> rw [r_neg_mul, R.one_mul]
  rw [h, det4Cols_col4_smul, r_neg_mul, R.one_mul]

private theorem det4Cols_diag23 (R : CommRingData) (c1 c c4 : Vec4 R) :
    det4Cols R c1 c c c4 = R.zero := by
  rw [← r_neg_neg R (det4Cols R c1 c c c4), ← det4Cols_swap12,
      ← r_neg_neg R (det4Cols R c c1 c c4), ← det4Cols_swap23,
      det4Cols_diag12, r_neg_zero, r_neg_zero]

private theorem det4Cols_diag13 (R : CommRingData) (c c2 c4 : Vec4 R) :
    det4Cols R c c2 c c4 = R.zero := by
  rw [← r_neg_neg R (det4Cols R c c2 c c4), ← det4Cols_swap12, det4Cols_diag23, r_neg_zero]

private theorem det4Cols_diag14 (R : CommRingData) (c c2 c3 : Vec4 R) :
    det4Cols R c c2 c3 c = R.zero := by
  rw [← r_neg_neg R (det4Cols R c c2 c3 c), ← det4Cols_swap34, det4Cols_diag13, r_neg_zero]

private theorem det4Cols_diag24 (R : CommRingData) (c1 c c3 : Vec4 R) :
    det4Cols R c1 c c3 c = R.zero := by
  rw [← r_neg_neg R (det4Cols R c1 c c3 c), ← det4Cols_swap34, det4Cols_diag23, r_neg_zero]

private theorem det4Cols_lin_pair12 (R : CommRingData) (p q r s : R.carrier) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R (vec4Lin R p c1 q c2) (vec4Lin R r c1 s c2) c3 c4 =
      R.mul (ringSub R (R.mul p s) (R.mul q r)) (det4Cols R c1 c2 c3 c4) := by
  dsimp only [vec4Lin]
  rw [det4Cols_col1_add, det4Cols_col2_add, det4Cols_col2_add,
      det4Cols_col1_smul, det4Cols_col1_smul, det4Cols_col1_smul, det4Cols_col1_smul,
      det4Cols_col2_smul, det4Cols_col2_smul, det4Cols_col2_smul, det4Cols_col2_smul,
      det4Cols_diag12, det4Cols_diag12, det4Cols_swap12 R c1 c2 c3 c4,
      r_mul_zero, r_mul_zero, r_mul_zero, r_mul_zero, R.zero_add, r_add_zero,
      r_mul_neg, r_mul_neg, ← R.mul_assoc, ← R.mul_assoc, ← r_neg_mul, ← r_right_distrib]
  rfl

private theorem det4Cols_lin_pair34 (R : CommRingData) (p q r s : R.carrier) (c1 c2 c3 c4 : Vec4 R) :
    det4Cols R c1 c2 (vec4Lin R p c3 q c4) (vec4Lin R r c3 s c4) =
      R.mul (ringSub R (R.mul p s) (R.mul q r)) (det4Cols R c1 c2 c3 c4) := by
  dsimp only [vec4Lin]
  rw [det4Cols_col3_add, det4Cols_col4_add, det4Cols_col4_add,
      det4Cols_col3_smul, det4Cols_col3_smul, det4Cols_col3_smul, det4Cols_col3_smul,
      det4Cols_col4_smul, det4Cols_col4_smul, det4Cols_col4_smul, det4Cols_col4_smul,
      det4Cols_diag34, det4Cols_diag34, det4Cols_swap34 R c1 c2 c3 c4,
      r_mul_zero, r_mul_zero, r_mul_zero, r_mul_zero, R.zero_add, r_add_zero,
      r_mul_neg, r_mul_neg, ← R.mul_assoc, ← R.mul_assoc, ← r_neg_mul, ← r_right_distrib]
  rfl

private theorem det4_right_mul (R : CommRingData) (h v0 v1 v2 v3 : Mat2 R) :
    det4 R (matMul R v0 h) (matMul R v1 h) (matMul R v2 h) (matMul R v3 h) =
      R.mul (matDet R h) (R.mul (matDet R h) (det4 R v0 v1 v2 v3)) := by
  let c1 : Vec4 R := ⟨v0.a, v1.a, v2.a, v3.a⟩
  let c2 : Vec4 R := ⟨v0.b, v1.b, v2.b, v3.b⟩
  let c3 : Vec4 R := ⟨v0.c, v1.c, v2.c, v3.c⟩
  let c4 : Vec4 R := ⟨v0.d, v1.d, v2.d, v3.d⟩
  have hlhs : det4 R (matMul R v0 h) (matMul R v1 h) (matMul R v2 h) (matMul R v3 h) =
      det4Cols R (vec4Lin R h.a c1 h.c c2) (vec4Lin R h.b c1 h.d c2)
                 (vec4Lin R h.a c3 h.c c4) (vec4Lin R h.b c3 h.d c4) := by
    dsimp only [det4Cols, vec4Lin, vec4Add, vec4Smul, matMul, c1, c2, c3, c4]
    congr 1 <;> (congr 1 <;> simp only [R.mul_comm])
  rw [hlhs, det4Cols_lin_pair12, det4Cols_lin_pair34]
  have hd : ringSub R (R.mul h.a h.d) (R.mul h.c h.b) = matDet R h := by
    dsimp only [matDet]; rw [R.mul_comm h.c h.b]
  rw [hd]
  rfl

private theorem det4_left_mul (R : CommRingData) (h v0 v1 v2 v3 : Mat2 R) :
    det4 R (matMul R h v0) (matMul R h v1) (matMul R h v2) (matMul R h v3) =
      R.mul (matDet R h) (R.mul (matDet R h) (det4 R v0 v1 v2 v3)) := by
  let c1 : Vec4 R := ⟨v0.a, v1.a, v2.a, v3.a⟩
  let c2 : Vec4 R := ⟨v0.b, v1.b, v2.b, v3.b⟩
  let c3 : Vec4 R := ⟨v0.c, v1.c, v2.c, v3.c⟩
  let c4 : Vec4 R := ⟨v0.d, v1.d, v2.d, v3.d⟩
  have hlhs : det4 R (matMul R h v0) (matMul R h v1) (matMul R h v2) (matMul R h v3) =
      det4Cols R (vec4Lin R h.a c1 h.b c3) (vec4Lin R h.a c2 h.b c4)
                 (vec4Lin R h.c c1 h.d c3) (vec4Lin R h.c c2 h.d c4) := by
    rfl
  rw [hlhs, ← r_neg_neg R (det4Cols R _ _ _ _), ← det4Cols_swap23,
      det4Cols_lin_pair12, det4Cols_lin_pair34,
      det4Cols_swap23, r_mul_neg, r_mul_neg, r_neg_neg]
  rfl

private theorem det4_row0_sub (R : CommRingData) (u v v1 v2 v3 : Mat2 R) :
    det4 R ⟨ringSub R u.a v.a, ringSub R u.b v.b, ringSub R u.c v.c, ringSub R u.d v.d⟩ v1 v2 v3 =
      ringSub R (det4 R u v1 v2 v3) (det4 R v v1 v2 v3) := by
  dsimp only [det4, ringSub]
  simp only [r_right_distrib, r_neg_mul, r_neg_add, r_neg_neg]
  ac_rfl

private theorem det4_four_tangent (R : CommRingData) (g : SL2 R) (v0 v1 v2 v3 : Mat2 R)
    (h0 : IsTangentSL2 R g v0) (h1 : IsTangentSL2 R g v1)
    (h2 : IsTangentSL2 R g v2) (h3 : IsTangentSL2 R g v3) :
    det4 R v0 v1 v2 v3 = R.zero := by
  let c1 : Vec4 R := ⟨v0.a, v1.a, v2.a, v3.a⟩
  let c2 : Vec4 R := ⟨v0.b, v1.b, v2.b, v3.b⟩
  let c3 : Vec4 R := ⟨v0.c, v1.c, v2.c, v3.c⟩
  let c4 : Vec4 R := ⟨v0.d, v1.d, v2.d, v3.d⟩
  have hrel : ∀ (v : Mat2 R), IsTangentSL2 R g v →
      R.mul g.mat.a v.d = R.add (R.add (R.neg (R.mul g.mat.d v.a)) (R.mul g.mat.c v.b)) (R.mul g.mat.b v.c) := by
    intro v hv
    dsimp only [IsTangentSL2, dfSL2, ringSub] at hv
    have hsum : R.add (R.mul g.mat.a v.d)
        (R.add (R.add (R.mul g.mat.d v.a) (R.neg (R.mul g.mat.c v.b))) (R.neg (R.mul g.mat.b v.c))) = R.zero := by
      have ha : R.add (R.mul g.mat.a v.d)
          (R.add (R.add (R.mul g.mat.d v.a) (R.neg (R.mul g.mat.c v.b))) (R.neg (R.mul g.mat.b v.c))) =
          R.add (R.add (R.mul g.mat.d v.a) (R.neg (R.mul g.mat.c v.b)))
            (R.add (R.mul g.mat.a v.d) (R.neg (R.mul g.mat.b v.c))) := by ac_rfl
      rw [ha]; exact hv
    have hneg := r_neg_eq_of_add_eq_zero R hsum
    have hneg2 := congrArg R.neg hneg
    rw [r_neg_neg, r_neg_add, r_neg_add, r_neg_neg, r_neg_neg] at hneg2
    exact hneg2
  have hrelb : ∀ (v : Mat2 R), IsTangentSL2 R g v →
      R.mul g.mat.b v.c = R.add (R.add (R.mul g.mat.d v.a) (R.neg (R.mul g.mat.c v.b))) (R.mul g.mat.a v.d) := by
    intro v hv
    dsimp only [IsTangentSL2, dfSL2, ringSub] at hv
    have hsum : ringSub R (R.add (R.add (R.mul g.mat.d v.a) (R.neg (R.mul g.mat.c v.b))) (R.mul g.mat.a v.d))
        (R.mul g.mat.b v.c) = R.zero := by
      dsimp only [ringSub]
      rw [R.add_assoc]; exact hv
    exact ((r_sub_eq_zero_iff R _ _).mp hsum).symm
  have hcol4 : vec4Smul R g.mat.a c4 =
      vec4Add R (vec4Add R (vec4Neg R (vec4Smul R g.mat.d c1)) (vec4Smul R g.mat.c c2))
                (vec4Smul R g.mat.b c3) := by
    dsimp only [vec4Smul, vec4Add, vec4Neg, c1, c2, c3, c4]
    rw [hrel v0 h0, hrel v1 h1, hrel v2 h2, hrel v3 h3]
  have hcol3 : vec4Smul R g.mat.b c3 =
      vec4Add R (vec4Add R (vec4Smul R g.mat.d c1) (vec4Neg R (vec4Smul R g.mat.c c2)))
                (vec4Smul R g.mat.a c4) := by
    dsimp only [vec4Smul, vec4Add, vec4Neg, c1, c2, c3, c4]
    rw [hrelb v0 h0, hrelb v1 h1, hrelb v2 h2, hrelb v3 h3]
  have ha0 : R.mul g.mat.a (det4Cols R c1 c2 c3 c4) = R.zero := by
    rw [← det4Cols_col4_smul, hcol4, det4Cols_col4_add, det4Cols_col4_add,
        det4Cols_col4_neg, det4Cols_col4_smul, det4Cols_col4_smul, det4Cols_col4_smul,
        det4Cols_diag14, det4Cols_diag24, det4Cols_diag34,
        r_mul_zero, r_mul_zero, r_mul_zero, r_neg_zero, r_add_zero, r_add_zero]
  have hb0 : R.mul g.mat.b (det4Cols R c1 c2 c3 c4) = R.zero := by
    rw [← det4Cols_col3_smul, hcol3, det4Cols_col3_add, det4Cols_col3_add,
        det4Cols_col3_smul, det4Cols_col3_smul, det4Cols_diag13, det4Cols_diag34]
    have hneg2 : det4Cols R c1 c2 (vec4Neg R (vec4Smul R g.mat.c c2)) c4 = R.zero := by
      have hnegv : vec4Neg R (vec4Smul R g.mat.c c2) = vec4Smul R (R.neg g.mat.c) c2 := by
        cases c2; dsimp only [vec4Neg, vec4Smul]; congr 1 <;> rw [r_neg_mul]
      rw [hnegv, det4Cols_col3_smul, det4Cols_diag23, r_mul_zero]
    rw [hneg2, r_mul_zero, r_mul_zero, r_add_zero, r_add_zero]
  have h1mul : det4Cols R c1 c2 c3 c4 = R.mul (matDet R g.mat) (det4Cols R c1 c2 c3 c4) := by
    rw [g.det_eq_one, R.one_mul]
  change det4Cols R c1 c2 c3 c4 = R.zero
  rw [h1mul]
  dsimp only [matDet]
  rw [r_sub_mul, R.mul_comm g.mat.a g.mat.d, R.mul_assoc, ha0, r_mul_zero,
      R.mul_comm g.mat.b g.mat.c, R.mul_assoc, hb0, r_mul_zero, r_sub_zero]

private theorem omegaSL2_indep_normal (R : CommRingData) (g : SL2 R) (N v1 v2 v3 : Mat2 R)
    (hN : dfSL2 R g N = R.one)
    (hv1 : IsTangentSL2 R g v1) (hv2 : IsTangentSL2 R g v2) (hv3 : IsTangentSL2 R g v3) :
    det4 R N v1 v2 v3 = omegaSL2 R g v1 v2 v3 := by
  dsimp only [omegaSL2]
  have hdiff : IsTangentSL2 R g
      ⟨ringSub R N.a (normalVecSL2 R g).a, ringSub R N.b (normalVecSL2 R g).b,
       ringSub R N.c (normalVecSL2 R g).c, ringSub R N.d (normalVecSL2 R g).d⟩ := by
    dsimp only [IsTangentSL2]
    rw [dfSL2_sub, hN, dfSL2_normalVec, r_sub_self]
  have h0 := det4_four_tangent R g _ v1 v2 v3 hdiff hv1 hv2 hv3
  rw [det4_row0_sub] at h0
  exact (r_sub_eq_zero_iff R _ _).mp h0

private theorem omegaSL2_left_inv (R : CommRingData) (g h hg : SL2 R) (v1 v2 v3 : Mat2 R)
    (hv1 : IsTangentSL2 R g v1) (hv2 : IsTangentSL2 R g v2) (hv3 : IsTangentSL2 R g v3)
    (hhg : hg.mat = matMul R h.mat g.mat) :
    omegaSL2 R hg (matMul R h.mat v1) (matMul R h.mat v2) (matMul R h.mat v3) =
      omegaSL2 R g v1 v2 v3 := by
  have hN : dfSL2 R hg (matMul R h.mat (normalVecSL2 R g)) = R.one := by
    rw [dfSL2_left_mul R g h hg hhg, dfSL2_normalVec]
  have hv1' : IsTangentSL2 R hg (matMul R h.mat v1) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_left_mul R g h hg hhg]; exact hv1
  have hv2' : IsTangentSL2 R hg (matMul R h.mat v2) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_left_mul R g h hg hhg]; exact hv2
  have hv3' : IsTangentSL2 R hg (matMul R h.mat v3) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_left_mul R g h hg hhg]; exact hv3
  rw [← omegaSL2_indep_normal R hg (matMul R h.mat (normalVecSL2 R g)) _ _ _ hN hv1' hv2' hv3',
      det4_left_mul, h.det_eq_one, R.one_mul, R.one_mul]
  rfl

private theorem omegaSL2_right_inv (R : CommRingData) (g h gh : SL2 R) (v1 v2 v3 : Mat2 R)
    (hv1 : IsTangentSL2 R g v1) (hv2 : IsTangentSL2 R g v2) (hv3 : IsTangentSL2 R g v3)
    (hgh : gh.mat = matMul R g.mat h.mat) :
    omegaSL2 R gh (matMul R v1 h.mat) (matMul R v2 h.mat) (matMul R v3 h.mat) =
      omegaSL2 R g v1 v2 v3 := by
  have hN : dfSL2 R gh (matMul R (normalVecSL2 R g) h.mat) = R.one := by
    rw [dfSL2_right_mul R g h gh hgh, dfSL2_normalVec]
  have hv1' : IsTangentSL2 R gh (matMul R v1 h.mat) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_right_mul R g h gh hgh]; exact hv1
  have hv2' : IsTangentSL2 R gh (matMul R v2 h.mat) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_right_mul R g h gh hgh]; exact hv2
  have hv3' : IsTangentSL2 R gh (matMul R v3 h.mat) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_right_mul R g h gh hgh]; exact hv3
  rw [← omegaSL2_indep_normal R gh (matMul R (normalVecSL2 R g) h.mat) _ _ _ hN hv1' hv2' hv3',
      det4_right_mul, h.det_eq_one, R.one_mul, R.one_mul]
  rfl

private def sl2One (R : CommRingData) : SL2 R where
  mat := matOne R
  det_eq_one := by
    dsimp only [matDet, matOne]
    rw [R.one_mul, r_mul_zero, r_sub_zero]

private theorem omegaSL2_basis_eval (R : CommRingData) (g : SL2 R) :
    IsTangentSL2 R g (matMul R g.mat (sl2E R)) ∧
    IsTangentSL2 R g (matMul R g.mat (sl2F R)) ∧
    IsTangentSL2 R g (matMul R g.mat (sl2H R)) ∧
    omegaSL2 R g (matMul R g.mat (sl2E R)) (matMul R g.mat (sl2F R)) (matMul R g.mat (sl2H R)) =
      R.neg R.one ∧
    R.neg R.one ≠ R.zero := by
  have hE0 : IsTangentSL2 R (sl2One R) (sl2E R) := by
    dsimp only [IsTangentSL2, dfSL2, sl2One, matOne, sl2E, ringSub]
    simp only [R.one_mul, r_zero_mul, r_neg_zero, r_add_zero]
  have hF0 : IsTangentSL2 R (sl2One R) (sl2F R) := by
    dsimp only [IsTangentSL2, dfSL2, sl2One, matOne, sl2F, ringSub]
    simp only [R.one_mul, r_zero_mul, r_neg_zero, r_add_zero]
  have hH0 : IsTangentSL2 R (sl2One R) (sl2H R) := by
    dsimp only [IsTangentSL2, dfSL2, sl2One, matOne, sl2H, ringSub]
    simp only [R.one_mul, r_zero_mul, r_neg_zero, r_add_zero, r_add_right_neg]
  have hgm : g.mat = matMul R g.mat (sl2One R).mat := (matMul_one_right R g.mat).symm
  have hEg : IsTangentSL2 R g (matMul R g.mat (sl2E R)) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_left_mul R (sl2One R) g g hgm]; exact hE0
  have hFg : IsTangentSL2 R g (matMul R g.mat (sl2F R)) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_left_mul R (sl2One R) g g hgm]; exact hF0
  have hHg : IsTangentSL2 R g (matMul R g.mat (sl2H R)) := by
    dsimp only [IsTangentSL2]; rw [dfSL2_left_mul R (sl2One R) g g hgm]; exact hH0
  have hval : omegaSL2 R g (matMul R g.mat (sl2E R)) (matMul R g.mat (sl2F R)) (matMul R g.mat (sl2H R)) =
      R.neg R.one := by
    rw [omegaSL2_left_inv R (sl2One R) g g (sl2E R) (sl2F R) (sl2H R) hE0 hF0 hH0 hgm]
    dsimp only [omegaSL2, normalVecSL2, det4, det3, sl2One, matOne, sl2E, sl2F, sl2H, ringSub]
    simp only [R.one_mul, r_mul_one, r_mul_zero, r_zero_mul, r_neg_zero, r_add_zero, R.zero_add]
  exact ⟨hEg, hFg, hHg, hval, r_neg_one_ne_zero R⟩

private theorem omegaSL2_chart_formulas (R : CommRingData) (g : SL2 R) (v1 v2 v3 : Mat2 R)
    (hv1 : IsTangentSL2 R g v1) (hv2 : IsTangentSL2 R g v2) (hv3 : IsTangentSL2 R g v3) :
    R.mul g.mat.a (omegaSL2 R g v1 v2 v3) =
      R.neg (det3 R v1.a v1.b v1.c v2.a v2.b v2.c v3.a v3.b v3.c) ∧
    R.mul g.mat.d (omegaSL2 R g v1 v2 v3) =
      det3 R v1.b v1.c v1.d v2.b v2.c v2.d v3.b v3.c v3.d := by
  let N := normalVecSL2 R g
  let c1 : Vec4 R := ⟨N.a, v1.a, v2.a, v3.a⟩
  let c2 : Vec4 R := ⟨N.b, v1.b, v2.b, v3.b⟩
  let c3 : Vec4 R := ⟨N.c, v1.c, v2.c, v3.c⟩
  let c4 : Vec4 R := ⟨N.d, v1.d, v2.d, v3.d⟩
  let e0 : Vec4 R := ⟨R.one, R.zero, R.zero, R.zero⟩
  have hcol_combo : vec4Add R
      (vec4Add R (vec4Smul R g.mat.d c1) (vec4Neg R (vec4Smul R g.mat.c c2)))
      (vec4Add R (vec4Smul R g.mat.a c4) (vec4Neg R (vec4Smul R g.mat.b c3))) = e0 := by
    exact congr (congr (congr (congrArg Vec4.mk (dfSL2_normalVec R g)) hv1) hv2) hv3
  constructor
  · have ha : R.mul g.mat.a (det4Cols R c1 c2 c3 c4) = det4Cols R c1 c2 c3 e0 := by
      rw [← hcol_combo, det4Cols_col4_add, det4Cols_col4_add, det4Cols_col4_add,
          det4Cols_col4_neg, det4Cols_col4_neg,
          det4Cols_col4_smul, det4Cols_col4_smul, det4Cols_col4_smul, det4Cols_col4_smul,
          det4Cols_diag14, det4Cols_diag24, det4Cols_diag34,
          r_mul_zero, r_mul_zero, r_mul_zero, r_neg_zero,
          r_add_zero, R.zero_add, r_add_zero]
    change R.mul g.mat.a (det4Cols R c1 c2 c3 c4) = _
    rw [ha]
    dsimp only [det4Cols, det4, e0, c1, c2, c3]
    have h1 : det3 R v1.b v1.c R.zero v2.b v2.c R.zero v3.b v3.c R.zero = R.zero := by
      dsimp only [det3]; simp only [r_mul_zero, r_zero_mul, r_sub_zero, r_add_zero]
    have h2 : det3 R v1.a v1.b R.zero v2.a v2.b R.zero v3.a v3.b R.zero = R.zero := by
      dsimp only [det3]; simp only [r_mul_zero, r_zero_mul, r_sub_zero, r_add_zero]
    have h3 : det3 R v1.a v1.c R.zero v2.a v2.c R.zero v3.a v3.c R.zero = R.zero := by
      dsimp only [det3]; simp only [r_mul_zero, r_zero_mul, r_sub_zero, r_add_zero]
    rw [h1, h2, h3, r_mul_zero, r_mul_zero, r_mul_zero, R.one_mul,
        r_add_zero, R.zero_add, r_zero_sub]
  · have hd : R.mul g.mat.d (det4Cols R c1 c2 c3 c4) = det4Cols R e0 c2 c3 c4 := by
      rw [← hcol_combo, det4Cols_col1_add, det4Cols_col1_add, det4Cols_col1_add,
          det4Cols_col1_neg, det4Cols_col1_neg,
          det4Cols_col1_smul, det4Cols_col1_smul, det4Cols_col1_smul, det4Cols_col1_smul,
          det4Cols_diag12, det4Cols_diag13, det4Cols_diag14,
          r_mul_zero, r_mul_zero, r_mul_zero, r_neg_zero,
          r_add_zero, r_add_zero, r_add_zero]
    change R.mul g.mat.d (det4Cols R c1 c2 c3 c4) = _
    rw [hd]
    dsimp only [det4Cols, det4, e0, c2, c3, c4]
    have h1 : det3 R R.zero v1.b v1.d R.zero v2.b v2.d R.zero v3.b v3.d = R.zero := by
      dsimp only [det3]; simp only [r_zero_mul, r_mul_zero, r_sub_zero, R.zero_add]
    have h2 : det3 R R.zero v1.c v1.d R.zero v2.c v2.d R.zero v3.c v3.d = R.zero := by
      dsimp only [det3]; simp only [r_zero_mul, r_mul_zero, r_sub_zero, R.zero_add]
    have h3 : det3 R R.zero v1.b v1.c R.zero v2.b v2.c R.zero v3.b v3.c = R.zero := by
      dsimp only [det3]; simp only [r_zero_mul, r_mul_zero, r_sub_zero, R.zero_add]
    rw [h1, h2, h3, r_mul_zero, r_mul_zero, r_mul_zero, R.one_mul,
        r_add_zero, r_add_zero, r_sub_zero]

/-! ### Part 4: Local cohomology LES and Stein reduction -/

private theorem ab_add_zero (A : AbGroup) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (x : A.carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_cancel_left (A : AbGroup) {x y z : A.carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun x) (f.toFun (A.neg x)) = B.add (f.toFun x) (B.neg (f.toFun x)) := by
    rw [← f.map_add, ab_add_right_neg, f.map_zero, ab_add_right_neg]
  exact ab_add_cancel_left B h

private theorem abHom_inj_of_ker_zero {A B : AbGroup} (f : AbHom A B)
    (hker : ∀ x, f.toFun x = B.zero → x = A.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  have h0 : f.toFun (A.add x (A.neg y)) = B.zero := by
    rw [f.map_add, abHom_map_neg, hxy, ab_add_right_neg]
  have hsub := hker (A.add x (A.neg y)) h0
  have h1 : A.add (A.add x (A.neg y)) y = A.add A.zero y := congrArg (fun t => A.add t y) hsub
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem stein_local_cohomology_reduction (L : LocalCohomologyLES)
    (hStein : IsSteinCohomology L) :
    IsZeroAb (L.HG 3) ∧
    ((∀ x y, (L.restr 0).toFun x = (L.restr 0).toFun y → x = y) → IsZeroAb (L.HF 0)) ∧
    (∀ y, ∃ x, (L.delta 0).toFun x = y) ∧
    (∀ q : Nat, 2 ≤ q → IsBijectiveHom (L.delta (q - 1))) ∧
    ((∀ q : Nat, 1 ≤ q → IsZeroAb (L.HU q)) → ∀ q : Nat, 2 ≤ q → IsZeroAb (L.HF q)) := by
  refine ⟨hStein 3 (by omega), ?_, ?_, ?_, ?_⟩
  · intro hr0 x
    have him : (L.restr 0).toFun ((L.iota 0).toFun x) = (L.HU 0).zero :=
      (L.exact_HG 0 ((L.iota 0).toFun x)).mpr ⟨x, rfl⟩
    have hi0 : (L.iota 0).toFun x = (L.HG 0).zero :=
      hr0 _ _ (by rw [him, (L.restr 0).map_zero])
    exact L.iota0_inj x (L.HF 0).zero (by rw [hi0, (L.iota 0).map_zero])
  · intro y
    have h1 : (L.iota 1).toFun y = (L.HG 1).zero := hStein 1 (by omega) _
    exact (L.exact_HF 0 y).mp h1
  · intro q hq
    cases q with
    | zero => omega
    | succ m =>
      have hm : 1 ≤ m := by omega
      constructor
      · apply abHom_inj_of_ker_zero (L.delta m)
        intro x hx
        rcases (L.exact_HU m x).mp hx with ⟨a, ha⟩
        rw [← ha, hStein m hm a, (L.restr m).map_zero]
      · intro b
        have h0 : (L.iota (m + 1)).toFun b = (L.HG (m + 1)).zero :=
          hStein (m + 1) (by omega) _
        exact (L.exact_HF m b).mp h0
  · intro hU q hq x
    cases q with
    | zero => omega
    | succ m =>
      have hm : 1 ≤ m := by omega
      have h0 : (L.iota (m + 1)).toFun x = (L.HG (m + 1)).zero := hStein (m + 1) (by omega) _
      rcases (L.exact_HF m x).mp h0 with ⟨a, ha⟩
      have ha0 : a = (L.HU m).zero := hU m hm a
      rw [ha0, (L.delta m).map_zero] at ha
      exact ha.symm

/-! ### Part 5: Exact multi-graded Čech cohomology of `𝔸^3 \ {0}` -/

private theorem cech1_ext (R : CommRingData) (i j k : Int) (a b : Cech1 R i j k)
    (h12 : a.g12 = b.g12) (h13 : a.g13 = b.g13) (h23 : a.g23 = b.g23) : a = b := by
  cases a; cases b; dsimp only at h12 h13 h23; subst h12; subst h13; subst h23; rfl

private theorem cech_d1_d0 (R : CommRingData) (i j k : Int) (c : Cech0 R i j k) :
    cechD1 R i j k (cechD0 R i j k c) = R.zero := by
  dsimp only [cechD1, cechD0, ringSub]
  rw [r_neg_add, r_neg_neg]
  have h : R.add (R.add (R.add c.f3 (R.neg c.f2)) (R.add (R.neg c.f3) c.f1)) (R.add c.f2 (R.neg c.f1)) =
      R.add (R.add (R.add c.f3 (R.neg c.f3)) (R.add c.f2 (R.neg c.f2))) (R.add c.f1 (R.neg c.f1)) := by
    ac_rfl
  rw [h, r_add_right_neg, r_add_right_neg, r_add_right_neg, R.zero_add, R.zero_add]

private theorem cech_h0_hartogs (R : CommRingData) (i j k : Int) (c : Cech0 R i j k)
    (h : cechD0 R i j k c = cech1Zero R i j k) :
    c.f1 = c.f2 ∧ c.f2 = c.f3 ∧ (¬ (0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k) → c.f1 = R.zero) := by
  have h12 : ringSub R c.f2 c.f1 = R.zero := congrArg Cech1.g12 h
  have h23 : ringSub R c.f3 c.f2 = R.zero := congrArg Cech1.g23 h
  have e12 : c.f1 = c.f2 := ((r_sub_eq_zero_iff R c.f2 c.f1).mp h12).symm
  have e23 : c.f2 = c.f3 := ((r_sub_eq_zero_iff R c.f3 c.f2).mp h23).symm
  refine ⟨e12, e23, ?_⟩
  intro hnot
  if hi : 0 ≤ i then
    if hj : 0 ≤ j then
      if hk : 0 ≤ k then
        exact False.elim (hnot ⟨hi, hj, hk⟩)
      else
        exact c.h1 (fun hjk => hk hjk.2)
    else
      exact c.h1 (fun hjk => hj hjk.1)
  else
    rw [e12]
    exact c.h2 (fun hik => hi hik.1)

private theorem cech_h1_vanishing (R : CommRingData) (i j k : Int) (c : Cech1 R i j k) :
    cechD1 R i j k c = R.zero ↔ ∃ b : Cech0 R i j k, cechD0 R i j k b = c := by
  constructor
  · intro hc
    dsimp only [cechD1, ringSub] at hc
    if hi : 0 ≤ i then
      if hj : 0 ≤ j then
        if hk : 0 ≤ k then
          refine ⟨⟨R.zero, c.g12, c.g13, fun h => False.elim (h ⟨hj, hk⟩),
                   fun h => False.elim (h ⟨hi, hk⟩), fun h => False.elim (h ⟨hi, hj⟩)⟩, ?_⟩
          apply cech1_ext
          · dsimp only [cechD0]; exact r_sub_zero R c.g12
          · dsimp only [cechD0]; exact r_sub_zero R c.g13
          · dsimp only [cechD0, ringSub]
            have h1 : R.add c.g23 (R.add (R.neg c.g13) c.g12) = R.zero := by
              rw [← R.add_assoc]; exact hc
            have h2 := r_neg_eq_of_add_eq_zero R h1
            have h3 := congrArg R.neg h2
            rw [r_neg_neg, r_neg_add, r_neg_neg] at h3
            exact h3.symm
        else
          have hg12 : c.g12 = R.zero := c.h12 hk
          rw [hg12, r_add_zero] at hc
          have heq : c.g23 = c.g13 := (r_sub_eq_zero_iff R c.g23 c.g13).mp hc
          refine ⟨⟨R.zero, R.zero, c.g13, fun _ => rfl, fun _ => rfl,
                   fun h => False.elim (h ⟨hi, hj⟩)⟩, ?_⟩
          apply cech1_ext
          · dsimp only [cechD0]; rw [r_sub_zero, hg12]
          · dsimp only [cechD0]; exact r_sub_zero R c.g13
          · dsimp only [cechD0]; rw [r_sub_zero, heq]
      else
        have hg13 : c.g13 = R.zero := c.h13 hj
        rw [hg13, r_neg_zero, r_add_zero] at hc
        have hneg : R.neg c.g23 = c.g12 := r_neg_eq_of_add_eq_zero R hc
        refine ⟨⟨R.zero, c.g12, R.zero, fun _ => rfl,
                 fun hik => by
                   have hk : ¬ (0 ≤ k) := fun hk => hik ⟨hi, hk⟩
                   exact c.h12 hk,
                 fun _ => rfl⟩, ?_⟩
        apply cech1_ext
        · dsimp only [cechD0]; exact r_sub_zero R c.g12
        · dsimp only [cechD0]; rw [r_sub_zero, hg13]
        · dsimp only [cechD0]; rw [r_zero_sub, ← hneg, r_neg_neg]
    else
      have hg23 : c.g23 = R.zero := c.h23 hi
      rw [hg23, R.zero_add, R.add_comm] at hc
      have heq : c.g12 = c.g13 := (r_sub_eq_zero_iff R c.g12 c.g13).mp hc
      refine ⟨⟨R.neg c.g12, R.zero, R.zero,
               fun hjk => by
                 if hj : 0 ≤ j then
                   have hk : ¬ (0 ≤ k) := fun hk => hjk ⟨hj, hk⟩
                   rw [c.h12 hk, r_neg_zero]
                 else
                   rw [heq, c.h13 hj, r_neg_zero],
               fun _ => rfl, fun _ => rfl⟩, ?_⟩
      apply cech1_ext
      · dsimp only [cechD0]; rw [r_zero_sub, r_neg_neg]
      · dsimp only [cechD0]; rw [r_zero_sub, r_neg_neg, heq]
      · dsimp only [cechD0]; rw [r_sub_zero, hg23]
  · rintro ⟨b, rfl⟩
    exact cech_d1_d0 R i j k b

private theorem cech_h2_characterization (R : CommRingData) (i j k : Int) :
    ((∀ r : R.carrier, ∃ c : Cech1 R i j k, cechD1 R i j k c = r) ↔ (0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k)) ∧
    ((i < 0 ∧ j < 0 ∧ k < 0) →
      (∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero) ∧
      ¬ ∃ c : Cech1 R i j k, cechD1 R i j k c = R.one) := by
  have hall0 : ¬ (0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k) → ∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero := by
    intro hnot c
    have hi : ¬ (0 ≤ i) := fun h => hnot (Or.inl h)
    have hj : ¬ (0 ≤ j) := fun h => hnot (Or.inr (Or.inl h))
    have hk : ¬ (0 ≤ k) := fun h => hnot (Or.inr (Or.inr h))
    dsimp only [cechD1]
    rw [c.h12 hk, c.h13 hj, c.h23 hi, r_sub_zero, r_add_zero]
  constructor
  · constructor
    · intro hsurj
      if hi : 0 ≤ i then exact Or.inl hi
      else if hj : 0 ≤ j then exact Or.inr (Or.inl hj)
      else if hk : 0 ≤ k then exact Or.inr (Or.inr hk)
      else
        have hnot : ¬ (0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k) := by
          rintro (h | h | h)
          · exact hi h
          · exact hj h
          · exact hk h
        rcases hsurj R.one with ⟨c, hc⟩
        rw [hall0 hnot c] at hc
        exact False.elim (R.one_ne_zero hc.symm)
    · rintro (hi | hj | hk) r
      · refine ⟨⟨R.zero, R.zero, r, fun _ => rfl, fun _ => rfl, fun h => False.elim (h hi)⟩, ?_⟩
        dsimp only [cechD1]; rw [r_sub_zero, r_add_zero]
      · refine ⟨⟨R.zero, R.neg r, R.zero, fun _ => rfl, fun h => False.elim (h hj), fun _ => rfl⟩, ?_⟩
        dsimp only [cechD1]; rw [r_zero_sub, r_neg_neg, r_add_zero]
      · refine ⟨⟨r, R.zero, R.zero, fun h => False.elim (h hk), fun _ => rfl, fun _ => rfl⟩, ?_⟩
        dsimp only [cechD1]; rw [r_sub_zero, R.zero_add]
  · intro hneg
    have hnot : ¬ (0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k) := by omega
    refine ⟨hall0 hnot, ?_⟩
    rintro ⟨c, hc⟩
    rw [hall0 hnot c] at hc
    exact R.one_ne_zero hc.symm

/-! ### Part 6: Concrete `ℤ` ring witness and main theorem -/

private def intCommRingData : CommRingData where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  one_ne_zero := by decide

theorem OMA.solution : type_of% @OMA.S_mo_273203.main := by
  refine ⟨?_, stein_local_cohomology_reduction, ?_, ⟨intCommRingData, sl2One intCommRingData, rfl⟩⟩
  · intro R
    refine ⟨?_, omegaSL2_indep_normal R, ?_, ?_, omegaSL2_basis_eval R, omegaSL2_chart_formulas R⟩
    · intro g h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [matDet_mul, g.det_eq_one, h.det_eq_one, R.one_mul]
      · rw [matDet_adj, g.det_eq_one]
      · rw [matMul_adj_right, g.det_eq_one]; rfl
      · rw [matMul_adj_left, g.det_eq_one]; rfl
    · intro g h v1 v2 v3 hv1 hv2 hv3 hg hhg
      exact omegaSL2_left_inv R g h hg v1 v2 v3 hv1 hv2 hv3 hhg
    · intro g h v1 v2 v3 hv1 hv2 hv3 gh hgh
      exact omegaSL2_right_inv R g h gh v1 v2 v3 hv1 hv2 hv3 hgh
  · intro R i j k
    have hh2 := cech_h2_characterization R i j k
    exact ⟨cech_d1_d0 R i j k, cech_h0_hartogs R i j k, cech_h1_vanishing R i j k, hh2.1, hh2.2⟩

end
