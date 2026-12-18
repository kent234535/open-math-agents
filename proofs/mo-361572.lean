import OMAStatements.S_mo_361572

open OMA.S_mo_361572

namespace OMA.P_mo_361572

/-!
# Proof of MO 361572

We construct the explicit smooth compact oriented 4-manifold `W0` as the `T^2`-bundle over
the punctured torus `Σ_{1,1}` with monodromy `(I_2, -I_2) ∈ SL_2(Z)^2`, prove that its
fundamental group `π_1(W0) = Z^2 ⋊ F_2` admits a non-abelian extension of every diagonal
`SL_2(R)` representation (given a square root `u^2 = x`), show that no abelian representation
of `π_1(W0)` can be nontrivial on `e_1`, establish the universal bar-complex obstruction for
any 4-manifold bounding `T^3`, and exhibit the `3 × 3` determinant as a nonzero alternating
trilinear form on `Z^3`.
-/

-- ============================================================
-- Section 1: Basic Ring and Group Identities
-- ============================================================

private theorem ring_zero_mul (R : CommRingData) (x : R.R) : R.mul R.zero x = R.zero := by
  have h1 := R.left_distrib x R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  rw [R.mul_comm, ← h2]

private theorem ring_mul_zero (R : CommRingData) (x : R.R) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm, ring_zero_mul]

private theorem ring_add_zero (R : CommRingData) (x : R.R) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem ring_mul_one (R : CommRingData) (x : R.R) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_add_right_neg (R : CommRingData) (x : R.R) : R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [ring_add_zero] at h
  exact h

private theorem ring_neg_neg (R : CommRingData) (x : R.R) : R.neg (R.neg x) = x := by
  have h1 := congrArg (fun t => R.add t (R.neg (R.neg x))) (ring_add_right_neg R x)
  rw [R.zero_add, R.add_assoc, ring_add_right_neg, ring_add_zero] at h1
  exact h1.symm

private theorem ring_neg_mul (R : CommRingData) (a b : R.R) :
    R.neg (R.mul a b) = R.mul (R.neg a) b := by
  have h1 : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [R.mul_comm (R.neg a) b, R.mul_comm a b, ← R.left_distrib, R.add_left_neg, ring_mul_zero]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a b))) h1
  rw [R.zero_add, R.add_assoc, ring_add_right_neg, ring_add_zero] at h2
  exact h2.symm

private theorem ring_mul_neg (R : CommRingData) (a b : R.R) :
    R.neg (R.mul a b) = R.mul a (R.neg b) := by
  rw [R.mul_comm a b, ring_neg_mul, R.mul_comm]

private theorem grp_mul_right_inv (G : Grp) (g : G.G) : G.mul g (G.inv g) = G.one := by
  let e := G.mul g (G.inv g)
  have hee : G.mul e e = e := by
    show G.mul (G.mul g (G.inv g)) (G.mul g (G.inv g)) = G.mul g (G.inv g)
    rw [G.mul_assoc g (G.inv g) (G.mul g (G.inv g)), ← G.mul_assoc (G.inv g) g (G.inv g),
        G.mul_left_inv, G.one_mul]
  have h1 := congrArg (G.mul (G.inv e)) hee
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h1
  exact h1

private theorem grp_mul_one (G : Grp) (g : G.G) : G.mul g G.one = g := by
  rw [← G.mul_left_inv g, ← G.mul_assoc, grp_mul_right_inv, G.one_mul]

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [grp_mul_one] at h
  exact h

private theorem grp_inv_inv (G : Grp) (g : G.G) : G.inv (G.inv g) = g := by
  have h := congrArg (fun t => G.mul t g) (G.mul_left_inv (G.inv g))
  rw [G.one_mul, G.mul_assoc, G.mul_left_inv, grp_mul_one] at h
  exact h

private theorem grp_inv_mul (G : Grp) (a b : G.G) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 := congrArg (fun t => G.mul t (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, grp_mul_right_inv, grp_mul_one, G.one_mul] at h2
  exact h2.symm

private theorem grp_hom_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h1 : H.mul (f.toFun G.one) (f.toFun G.one) = f.toFun G.one := by
    rw [← f.map_mul, G.one_mul]
  have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h1
  rw [← H.mul_assoc, H.mul_left_inv, H.one_mul] at h2
  exact h2

private theorem grp_hom_inv {G H : Grp} (f : GrpHom G H) (g : G.G) :
    f.toFun (G.inv g) = H.inv (f.toFun g) := by
  have h1 : H.mul (f.toFun (G.inv g)) (f.toFun g) = H.one := by
    rw [← f.map_mul, G.mul_left_inv, grp_hom_one]
  have h2 := congrArg (fun t => H.mul t (H.inv (f.toFun g))) h1
  rw [H.mul_assoc, grp_mul_right_inv, grp_mul_one, H.one_mul] at h2
  exact h2

private theorem grp_hom_npow {G H : Grp} (f : GrpHom G H) (g : G.G) (n : Nat) :
    f.toFun (G.npow g n) = H.npow (f.toFun g) n := by
  induction n with
  | zero => exact grp_hom_one f
  | succ k ih => simp only [Grp.npow]; rw [f.map_mul, ih]

private theorem grp_hom_zpow {G H : Grp} (f : GrpHom G H) (g : G.G) (k : Int) :
    f.toFun (G.zpow g k) = H.zpow (f.toFun g) k := by
  cases k with
  | ofNat n => exact grp_hom_npow f g n
  | negSucc n => simp only [Grp.zpow]; rw [grp_hom_inv, grp_hom_npow]

private theorem grp_npow_add (G : Grp) (g : G.G) (m n : Nat) :
    G.npow g (m + n) = G.mul (G.npow g m) (G.npow g n) := by
  induction m with
  | zero => simp only [Nat.zero_add, Grp.npow, G.one_mul]
  | succ k ih => rw [Nat.succ_add]; simp only [Grp.npow]; rw [ih, G.mul_assoc]

private theorem grp_npow_succ_r (G : Grp) (g : G.G) (n : Nat) :
    G.npow g (n + 1) = G.mul (G.npow g n) g := by
  rw [grp_npow_add]; simp only [Grp.npow, grp_mul_one]

private theorem grp_comm_inv (G : Grp) (a b : G.G) (h : G.mul a b = G.mul b a) :
    G.mul (G.inv a) b = G.mul b (G.inv a) := by
  have h1 := congrArg (fun t => G.mul (G.inv a) (G.mul t (G.inv a))) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul,
      G.mul_assoc b a (G.inv a), grp_mul_right_inv, grp_mul_one] at h1
  exact h1.symm

private theorem grp_zpow_add (G : Grp) (g : G.G) (m n : Int) :
    G.zpow g (m + n) = G.mul (G.zpow g m) (G.zpow g n) := by
  have hsub : ∀ a b : Nat, G.zpow g (Int.ofNat a - Int.ofNat b) =
      G.mul (G.npow g a) (G.inv (G.npow g b)) := by
    intro a b
    induction b generalizing a with
    | zero =>
      have h1 : Int.ofNat a - Int.ofNat 0 = Int.ofNat a := Int.sub_zero _
      rw [h1]; simp only [Grp.zpow, Grp.npow, grp_inv_one, grp_mul_one]
    | succ k ih =>
      cases a with
      | zero =>
        have h1 : Int.ofNat 0 - Int.ofNat (k + 1) = Int.negSucc k := rfl
        rw [h1]; simp only [Grp.zpow, Grp.npow, G.one_mul]
      | succ j =>
        have h1 : Int.ofNat (j + 1) - Int.ofNat (k + 1) = Int.ofNat j - Int.ofNat k := by
          change (j + 1 : Int) - (k + 1 : Int) = (j : Int) - (k : Int); omega
        rw [h1, ih j, grp_npow_succ_r G g j, grp_npow_succ_r G g k, grp_inv_mul,
            G.mul_assoc (G.npow g j), ← G.mul_assoc g (G.inv g), grp_mul_right_inv, G.one_mul]
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact grp_npow_add G g a b
    | negSucc b =>
      have h1 : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := by
        change (a : Int) + (-(b + 1 : Int)) = (a : Int) - (b + 1 : Int); omega
      rw [h1]; exact hsub a (b + 1)
  | negSucc a =>
    cases n with
    | ofNat b =>
      have h1 : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
        change (-(a + 1 : Int)) + (b : Int) = (b : Int) - (a + 1 : Int); omega
      rw [h1, hsub b (a + 1)]
      have hcomm : G.mul (G.npow g (a + 1)) (G.npow g b) = G.mul (G.npow g b) (G.npow g (a + 1)) := by
        rw [← grp_npow_add, ← grp_npow_add, Nat.add_comm]
      exact (grp_comm_inv G _ _ hcomm).symm
    | negSucc b =>
      have h1 : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        change (-(a + 1 : Int)) + (-(b + 1 : Int)) = -((a + b + 1) + 1 : Int); omega
      rw [h1]; simp only [Grp.zpow]
      have h2 : a + b + 1 + 1 = (b + 1) + (a + 1) := by omega
      rw [h2, grp_npow_add, grp_inv_mul]

private theorem grp_zpow_neg (G : Grp) (g : G.G) (k : Int) :
    G.zpow g (-k) = G.inv (G.zpow g k) := by
  have h1 : G.mul (G.zpow g (-k)) (G.zpow g k) = G.one := by
    rw [← grp_zpow_add, Int.add_left_neg]; rfl
  have h2 := congrArg (fun t => G.mul t (G.inv (G.zpow g k))) h1
  rw [G.mul_assoc, grp_mul_right_inv, grp_mul_one, G.one_mul] at h2
  exact h2

-- ============================================================
-- Section 2: Explicit 4-Manifold W0 = T^2-bundle over Σ_{1,1}
-- ============================================================

/-- `-I_2 ∈ SL_2(Z)`. -/
private def sl2IntNegOne : SL2IntMat := ⟨-1, 0, 0, -1, by decide⟩

/-- The single fixed smooth compact oriented 4-manifold `W0` with monodromy `(I_2, -I_2)`. -/
private def W0 : TorusBundleOverPuncturedTorus := ⟨sl2IntOne, sl2IntNegOne, rfl⟩

/-- Parity of the number of `b`-generators in a raw word of `F_2`. -/
private def bParity : List SignedGen2 → Bool
  | [] => false
  | (Gen2.a, _) :: rest => bParity rest
  | (Gen2.b, _) :: rest => !bParity rest

private theorem monodromyWord_W0 (w : List SignedGen2) :
    monodromyWord W0 w = if bParity w then sl2IntNegOne else sl2IntOne := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨gx, sx⟩
    cases gx <;> cases sx <;>
      (simp only [monodromyWord, bParity, ih];
       rcases Bool.eq_false_or_eq_true (bParity xs) with hb | hb <;> simp only [hb] <;> rfl)

private theorem sl2IntAct_W0 (w : List SignedGen2) (v : Int × Int) :
    sl2IntAct (monodromyWord W0 w) v = if bParity w then (-v.1, -v.2) else v := by
  rw [monodromyWord_W0]
  cases bParity w
  · simp only [Bool.false_eq_true, ↓reduceIte, sl2IntAct, sl2IntOne]
    exact Prod.ext (by omega) (by omega)
  · simp only [↓reduceIte, sl2IntAct, sl2IntNegOne]
    exact Prod.ext (by omega) (by omega)

-- ============================================================
-- Section 3: SL_2(R) Representation Extending diagT3Rep
-- ============================================================

/-- Weyl element `w = [[0, -1], [1, 0]] ∈ SL_2(R)`. -/
private def wMat (R : CommRingData) : SL2Mat R where
  a := R.zero
  b := R.neg R.one
  c := R.one
  d := R.zero
  det_eq_one := by
    rw [ring_zero_mul, R.zero_add, ← ring_neg_mul, ring_neg_neg, R.one_mul]


private theorem sl2Mul_assoc (R : CommRingData) (X Y Z : SL2Mat R) :
    sl2Mul R (sl2Mul R X Y) Z = sl2Mul R X (sl2Mul R Y Z) :=
  (SL2Grp R).mul_assoc X Y Z

private theorem sl2One_mul (R : CommRingData) (X : SL2Mat R) :
    sl2Mul R (sl2One R) X = X :=
  (SL2Grp R).one_mul X

private theorem sl2Mul_one (R : CommRingData) (X : SL2Mat R) :
    sl2Mul R X (sl2One R) = X :=
  grp_mul_one (SL2Grp R) X

private theorem sl2Mul_left_inv (R : CommRingData) (X : SL2Mat R) :
    sl2Mul R (sl2Inv R X) X = sl2One R :=
  (SL2Grp R).mul_left_inv X

private theorem sl2Mul_right_inv (R : CommRingData) (X : SL2Mat R) :
    sl2Mul R X (sl2Inv R X) = sl2One R :=
  grp_mul_right_inv (SL2Grp R) X

private theorem sl2Inv_inv (R : CommRingData) (X : SL2Mat R) :
    sl2Inv R (sl2Inv R X) = X :=
  grp_inv_inv (SL2Grp R) X

/-- Predicate for diagonal matrices in `SL_2(R)`. -/
private def isDiag (R : CommRingData) (M : SL2Mat R) : Prop :=
  M.b = R.zero ∧ M.c = R.zero

private theorem isDiag_one (R : CommRingData) : isDiag R (sl2One R) := ⟨rfl, rfl⟩

private theorem isDiag_diagMat (R : CommRingData) (t : UnitElem R) : isDiag R (diagMat R t) :=
  ⟨rfl, rfl⟩

private theorem isDiag_mul (R : CommRingData) {M N : SL2Mat R}
    (hM : isDiag R M) (hN : isDiag R N) : isDiag R (sl2Mul R M N) := by
  refine ⟨?_, ?_⟩
  · show R.add (R.mul M.a N.b) (R.mul M.b N.d) = R.zero
    rw [hM.1, hN.1, ring_mul_zero, ring_zero_mul, R.zero_add]
  · show R.add (R.mul M.c N.a) (R.mul M.d N.c) = R.zero
    rw [hM.2, hN.2, ring_zero_mul, ring_mul_zero, R.zero_add]

private theorem isDiag_inv (R : CommRingData) {M : SL2Mat R}
    (hM : isDiag R M) : isDiag R (sl2Inv R M) := by
  refine ⟨?_, ?_⟩
  · show R.neg M.b = R.zero; rw [hM.1, ring_neg_zero]
  · show R.neg M.c = R.zero; rw [hM.2, ring_neg_zero]

private theorem isDiag_npow (R : CommRingData) {M : SL2Mat R} (hM : isDiag R M) (n : Nat) :
    isDiag R ((SL2Grp R).npow M n) := by
  induction n with
  | zero => exact isDiag_one R
  | succ k ih => exact isDiag_mul R hM ih

private theorem isDiag_zpow (R : CommRingData) {M : SL2Mat R} (hM : isDiag R M) (k : Int) :
    isDiag R ((SL2Grp R).zpow M k) := by
  cases k with
  | ofNat n => exact isDiag_npow R hM n
  | negSucc n => exact isDiag_inv R (isDiag_npow R hM (n + 1))

private theorem isDiag_comm (R : CommRingData) {M N : SL2Mat R}
    (hM : isDiag R M) (hN : isDiag R N) : sl2Mul R M N = sl2Mul R N M := by
  cases M with | mk a1 b1 c1 d1 _ =>
  cases N with | mk a2 b2 c2 d2 _ =>
  simp only [isDiag] at hM hN
  simp only [sl2Mul, SL2Mat.mk.injEq, hM.1, hM.2, hN.1, hN.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [R.mul_comm a1 a2]
  · rw [ring_mul_zero, ring_zero_mul, ring_mul_zero, ring_zero_mul]
  · rw [ring_zero_mul, ring_mul_zero, ring_zero_mul, ring_mul_zero]
  · rw [R.mul_comm d1 d2]

private theorem wMat_conj_diag (R : CommRingData) {D : SL2Mat R} (hD : isDiag R D) :
    sl2Mul R (wMat R) D = sl2Mul R (sl2Inv R D) (wMat R) := by
  cases D
  simp only [isDiag] at hD
  simp only [wMat, sl2Inv, sl2Mul, SL2Mat.mk.injEq, hD.1, hD.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ring_zero_mul, ring_mul_zero, ring_mul_zero, ring_neg_zero, ring_zero_mul]
  · rw [ring_zero_mul, R.zero_add, ← ring_neg_mul, R.one_mul, ← ring_mul_neg, ring_mul_one,
        ring_neg_zero, ring_zero_mul, ring_add_zero]
  · rw [R.one_mul, ring_zero_mul, ring_add_zero, ring_neg_zero, ring_zero_mul, R.zero_add,
        ring_mul_one]
  · rw [ring_mul_zero, ring_zero_mul, ring_neg_zero, ring_zero_mul, ring_mul_zero]

private theorem wMatInv_conj_diag (R : CommRingData) {D : SL2Mat R} (hD : isDiag R D) :
    sl2Mul R (sl2Inv R (wMat R)) D = sl2Mul R (sl2Inv R D) (sl2Inv R (wMat R)) := by
  have h1 := wMat_conj_diag R (isDiag_inv R hD)
  rw [sl2Inv_inv] at h1
  have h2 := congrArg (fun t => sl2Mul R (sl2Inv R (wMat R)) (sl2Mul R t (sl2Inv R (wMat R)))) h1
  rw [← sl2Mul_assoc (R := R) (sl2Inv R (wMat R)) (sl2Mul R (wMat R) (sl2Inv R D)),
      ← sl2Mul_assoc (R := R) (sl2Inv R (wMat R)) (wMat R) (sl2Inv R D),
      sl2Mul_left_inv, sl2One_mul,
      sl2Mul_assoc (R := R) D (wMat R) (sl2Inv R (wMat R)),
      sl2Mul_right_inv, sl2Mul_one] at h2
  exact h2.symm

/-- Evaluation of a raw word in `F_2` into `SL_2(R)` sending `a ↦ diag(u, u^{-1})`, `b ↦ wMat R`. -/
private def evalF2Word (R : CommRingData) (u : UnitElem R) : List SignedGen2 → SL2Mat R
  | [] => sl2One R
  | (Gen2.a, true) :: rest => sl2Mul R (diagMat R u) (evalF2Word R u rest)
  | (Gen2.a, false) :: rest => sl2Mul R (sl2Inv R (diagMat R u)) (evalF2Word R u rest)
  | (Gen2.b, true) :: rest => sl2Mul R (wMat R) (evalF2Word R u rest)
  | (Gen2.b, false) :: rest => sl2Mul R (sl2Inv R (wMat R)) (evalF2Word R u rest)

private theorem evalF2Word_reduceCons (R : CommRingData) (u : UnitElem R)
    (x : SignedGen2) (w : List SignedGen2) :
    evalF2Word R u (reduceCons x w) = evalF2Word R u (x :: w) := by
  cases w with
  | nil => rfl
  | cons y rest =>
    simp only [reduceCons]
    split
    · rename_i h
      rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
      cases gx <;> cases gy <;> cases sx <;> cases sy
      all_goals first
        | (simp [invertGen] at h; done)
        | (simp only [evalF2Word, ← sl2Mul_assoc, sl2Mul_right_inv, sl2One_mul]; done)
        | (simp only [evalF2Word, ← sl2Mul_assoc, sl2Mul_left_inv, sl2One_mul])
    · rfl

private theorem evalF2Word_mul (R : CommRingData) (u : UnitElem R) (w1 w2 : FreeGroup2.G) :
    evalF2Word R u (FreeGroup2.mul w1 w2).word =
    sl2Mul R (evalF2Word R u w1.word) (evalF2Word R u w2.word) := by
  rcases w1 with ⟨uw, uh⟩
  induction uw with
  | nil => exact ((SL2Grp R).one_mul _).symm
  | cons x xs ih =>
    have hxs : isReduced xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys => simp only [isReduced, Bool.and_eq_true] at uh; exact uh.2
    have hih := ih hxs
    dsimp only [FreeGroup2] at hih
    show evalF2Word R u (reduceCons x (actRawWord xs w2).word) = _
    rw [evalF2Word_reduceCons]
    rcases x with ⟨gx, sx⟩
    cases gx <;> cases sx <;>
      (simp only [evalF2Word]; rw [hih]; exact ((SL2Grp R).mul_assoc _ _ _).symm)

/-- Homomorphism `F_2 → SL_2(R)` sending `a ↦ diag(u, u^{-1})`, `b ↦ wMat R`. -/
private def evalF2Hom (R : CommRingData) (u : UnitElem R) : GrpHom FreeGroup2 (SL2Grp R) where
  toFun := fun w => evalF2Word R u w.word
  map_mul := evalF2Word_mul R u

private theorem evalF2Word_conj_diag (R : CommRingData) (u : UnitElem R)
    (w : List SignedGen2) {D : SL2Mat R} (hD : isDiag R D) :
    sl2Mul R (evalF2Word R u w) D =
    sl2Mul R (if bParity w then sl2Inv R D else D) (evalF2Word R u w) := by
  induction w with
  | nil =>
    simp only [evalF2Word, bParity, Bool.false_eq_true, ↓reduceIte, sl2One_mul, sl2Mul_one]
  | cons x xs ih =>
    rcases x with ⟨gx, sx⟩
    have hDx : isDiag R (if bParity xs then sl2Inv R D else D) := by
      cases bParity xs
      · exact hD
      · exact isDiag_inv R hD
    cases gx <;> cases sx
    · simp only [evalF2Word, bParity]
      rw [sl2Mul_assoc, ih, ← sl2Mul_assoc,
          isDiag_comm R (isDiag_inv R (isDiag_diagMat R u)) hDx, sl2Mul_assoc]
      rfl
    · simp only [evalF2Word, bParity]
      rw [sl2Mul_assoc, ih, ← sl2Mul_assoc,
          isDiag_comm R (isDiag_diagMat R u) hDx, sl2Mul_assoc]
      rfl
    · simp only [evalF2Word, bParity]
      rw [sl2Mul_assoc, ih, ← sl2Mul_assoc, wMatInv_conj_diag R hDx, sl2Mul_assoc]
      rcases Bool.eq_false_or_eq_true (bParity xs) with hb | hb
      · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sl2Inv_inv]
      · simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [evalF2Word, bParity]
      rw [sl2Mul_assoc, ih, ← sl2Mul_assoc, wMat_conj_diag R hDx, sl2Mul_assoc]
      rcases Bool.eq_false_or_eq_true (bParity xs) with hb | hb
      · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sl2Inv_inv]
      · simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- Fiber representation `Z^2 → SL_2(R)` sending `(k2, k3) ↦ diag(y)^{k2} diag(z)^{k3}`. -/
private def fiberRep (R : CommRingData) (y z : UnitElem R) (v : Int × Int) : SL2Mat R :=
  sl2Mul R ((SL2Grp R).zpow (diagMat R y) v.1) ((SL2Grp R).zpow (diagMat R z) v.2)

private theorem isDiag_fiberRep (R : CommRingData) (y z : UnitElem R) (v : Int × Int) :
    isDiag R (fiberRep R y z v) :=
  isDiag_mul R (isDiag_zpow R (isDiag_diagMat R y) v.1) (isDiag_zpow R (isDiag_diagMat R z) v.2)

private theorem fiberRep_add (R : CommRingData) (y z : UnitElem R) (v1 v2 : Int × Int) :
    fiberRep R y z (v1.1 + v2.1, v1.2 + v2.2) =
    sl2Mul R (fiberRep R y z v1) (fiberRep R y z v2) := by
  simp only [fiberRep]
  rw [grp_zpow_add (SL2Grp R) (diagMat R y) v1.1 v2.1,
      grp_zpow_add (SL2Grp R) (diagMat R z) v1.2 v2.2]
  let G := SL2Grp R
  let y1 := G.zpow (diagMat R y) v1.1
  let y2 := G.zpow (diagMat R y) v2.1
  let z1 := G.zpow (diagMat R z) v1.2
  let z2 := G.zpow (diagMat R z) v2.2
  have hyz : G.mul y2 z1 = G.mul z1 y2 :=
    isDiag_comm R (isDiag_zpow R (isDiag_diagMat R y) v2.1) (isDiag_zpow R (isDiag_diagMat R z) v1.2)
  change G.mul (G.mul y1 y2) (G.mul z1 z2) = G.mul (G.mul y1 z1) (G.mul y2 z2)
  rw [G.mul_assoc y1 y2 (G.mul z1 z2), ← G.mul_assoc y2 z1 z2, hyz,
      G.mul_assoc z1 y2 z2, ← G.mul_assoc y1 z1 (G.mul y2 z2)]

private theorem fiberRep_neg (R : CommRingData) (y z : UnitElem R) (v : Int × Int) :
    fiberRep R y z (-v.1, -v.2) = sl2Inv R (fiberRep R y z v) := by
  simp only [fiberRep]
  rw [grp_zpow_neg (SL2Grp R) (diagMat R y) v.1,
      grp_zpow_neg (SL2Grp R) (diagMat R z) v.2]
  have h1 : sl2Inv R (sl2Mul R ((SL2Grp R).zpow (diagMat R y) v.1) ((SL2Grp R).zpow (diagMat R z) v.2)) =
      sl2Mul R (sl2Inv R ((SL2Grp R).zpow (diagMat R z) v.2))
               (sl2Inv R ((SL2Grp R).zpow (diagMat R y) v.1)) :=
    grp_inv_mul (SL2Grp R) _ _
  rw [h1]
  exact isDiag_comm R
    (isDiag_inv R (isDiag_zpow R (isDiag_diagMat R y) v.1))
    (isDiag_inv R (isDiag_zpow R (isDiag_diagMat R z) v.2))

/-- Explicit extended representation `ρ̃ : π_1(W0) → SL_2(R)`. -/
private def extRep (R : CommRingData) (y z u : UnitElem R) : GrpHom (pi1W W0) (SL2Grp R) where
  toFun := fun (v, w) => sl2Mul R (fiberRep R y z v) (evalF2Word R u w.word)
  map_mul := by
    rintro ⟨v1, w1⟩ ⟨v2, w2⟩
    show sl2Mul R (fiberRep R y z (v1.1 + (sl2IntAct (monodromyWord W0 w1.word) v2).1,
                                   v1.2 + (sl2IntAct (monodromyWord W0 w1.word) v2).2))
                  (evalF2Word R u (FreeGroup2.mul w1 w2).word) =
      sl2Mul R (sl2Mul R (fiberRep R y z v1) (evalF2Word R u w1.word))
               (sl2Mul R (fiberRep R y z v2) (evalF2Word R u w2.word))
    rw [fiberRep_add, evalF2Word_mul, sl2IntAct_W0]
    have hact : fiberRep R y z (if bParity w1.word then (-v2.1, -v2.2) else v2) =
        if bParity w1.word then sl2Inv R (fiberRep R y z v2) else fiberRep R y z v2 := by
      cases bParity w1.word
      · rfl
      · exact fiberRep_neg R y z v2
    rw [hact]
    have hconj := evalF2Word_conj_diag R u w1.word (isDiag_fiberRep R y z v2)
    rw [sl2Mul_assoc (R := R) (fiberRep R y z v1),
        ← sl2Mul_assoc (R := R) (if bParity w1.word then sl2Inv R (fiberRep R y z v2) else fiberRep R y z v2),
        ← hconj, sl2Mul_assoc (R := R) (evalF2Word R u w1.word), ← sl2Mul_assoc (R := R) (fiberRep R y z v1)]

private theorem diagMat_sq_eq (R : CommRingData) (x u : UnitElem R)
    (hu : R.mul u.val u.val = x.val) :
    sl2Mul R (diagMat R u) (diagMat R u) = diagMat R x := by
  have hinv : R.mul u.inv u.inv = x.inv := by
    have h1 : R.mul x.val (R.mul u.inv u.inv) = R.one := by
      rw [← hu, R.mul_assoc, ← R.mul_assoc u.val u.inv u.inv, u.mul_inv, R.one_mul, u.mul_inv]
    have h2 := congrArg (R.mul x.inv) h1
    rw [← R.mul_assoc, R.mul_comm x.inv x.val, x.mul_inv, R.one_mul, ring_mul_one] at h2
    exact h2
  simp only [sl2Mul, diagMat, SL2Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ring_zero_mul, ring_add_zero, hu]
  · rw [ring_mul_zero, ring_zero_mul, R.zero_add]
  · rw [ring_zero_mul, ring_mul_zero, R.zero_add]
  · rw [ring_zero_mul, R.zero_add, hinv]

private theorem evalF2Hom_boundaryLoop (R : CommRingData) (x u : UnitElem R)
    (hu : R.mul u.val u.val = x.val) :
    (evalF2Hom R u).toFun boundaryLoopF2 = diagMat R x := by
  have hword : boundaryLoopF2.word =
      [(Gen2.a, true), (Gen2.b, true), (Gen2.a, false), (Gen2.b, false)] := rfl
  show evalF2Word R u boundaryLoopF2.word = diagMat R x
  rw [hword]
  simp only [evalF2Word]
  rw [sl2Mul_one]
  have hconj := wMat_conj_diag R (isDiag_inv R (isDiag_diagMat R u))
  rw [sl2Inv_inv] at hconj
  rw [← sl2Mul_assoc (R := R) (wMat R), hconj, sl2Mul_assoc (R := R) (diagMat R u) (wMat R),
      sl2Mul_right_inv, sl2Mul_one]
  exact diagMat_sq_eq R x u hu

private theorem extRep_extends (R : CommRingData) (x y z u : UnitElem R)
    (hu : R.mul u.val u.val = x.val) (v : Z3Grp.G) :
    (extRep R y z u).toFun ((boundaryIncl W0).toFun v) = (diagT3Rep R x y z).toFun v := by
  rcases v with ⟨k1, k2, k3⟩
  show sl2Mul R (fiberRep R y z (k2, k3))
                ((evalF2Hom R u).toFun (FreeGroup2.zpow boundaryLoopF2 k1)) =
    (SL2Grp R).mul
      ((SL2Grp R).mul ((SL2Grp R).zpow (diagMat R x) k1) ((SL2Grp R).zpow (diagMat R y) k2))
      ((SL2Grp R).zpow (diagMat R z) k3)
  rw [grp_hom_zpow (evalF2Hom R u), evalF2Hom_boundaryLoop R x u hu]
  rw [isDiag_comm R (isDiag_fiberRep R y z (k2, k3)) (isDiag_zpow R (isDiag_diagMat R x) k1)]
  exact ((SL2Grp R).mul_assoc _ _ _).symm

private theorem extRep_nonabelian (R : CommRingData) (y z u : UnitElem R) (hne : u.val ≠ u.inv) :
    (SL2Grp R).mul ((extRep R y z u).toFun ((0, 0), genA)) ((extRep R y z u).toFun ((0, 0), genB)) ≠
    (SL2Grp R).mul ((extRep R y z u).toFun ((0, 0), genB)) ((extRep R y z u).toFun ((0, 0), genA)) := by
  have hfib0 : fiberRep R y z (0, 0) = sl2One R := by
    simp only [fiberRep, Grp.zpow, Grp.npow]
    exact (SL2Grp R).one_mul _
  have hA : (extRep R y z u).toFun ((0, 0), genA) = diagMat R u := by
    show sl2Mul R (fiberRep R y z (0, 0)) (sl2Mul R (diagMat R u) (sl2One R)) = diagMat R u
    rw [hfib0, sl2One_mul, sl2Mul_one]
  have hB : (extRep R y z u).toFun ((0, 0), genB) = wMat R := by
    show sl2Mul R (fiberRep R y z (0, 0)) (sl2Mul R (wMat R) (sl2One R)) = wMat R
    rw [hfib0, sl2One_mul, sl2Mul_one]
  rw [hA, hB]
  intro heq
  have hb : (sl2Mul R (diagMat R u) (wMat R)).b = (sl2Mul R (wMat R) (diagMat R u)).b :=
    congrArg SL2Mat.b heq
  simp only [sl2Mul, diagMat, wMat] at hb
  rw [ring_zero_mul, ring_add_zero, R.zero_add,
      ← ring_mul_neg, ring_mul_one, ← ring_neg_mul, R.one_mul] at hb
  have hval : u.val = u.inv := by
    have h1 := congrArg R.neg hb
    rw [ring_neg_neg, ring_neg_neg] at h1
    exact h1
  exact hne hval

-- ============================================================
-- Section 4: Abelian Obstruction on W0
-- ============================================================

private theorem pi1W_W0_abelian_e1_trivial (A : Grp) (hAb : isAbelian A)
    (ρAb : GrpHom (pi1W W0) A) :
    ρAb.toFun ((boundaryIncl W0).toFun z3e1) = A.one := by
  let inclF2 : GrpHom FreeGroup2 (pi1W W0) :=
    { toFun := fun w => ((0, 0), w)
      map_mul := by
        intro w1 w2
        apply Prod.ext
        · simp only [pi1W, sl2IntAct_W0]
          cases bParity w1.word <;> rfl
        · rfl }
  have he1 : (boundaryIncl W0).toFun z3e1 =
      (pi1W W0).comm (inclF2.toFun genA) (inclF2.toFun genB) := by
    have h1 : (boundaryIncl W0).toFun z3e1 = inclF2.toFun boundaryLoopF2 := by
      show ((0, 0), FreeGroup2.mul boundaryLoopF2 FreeGroup2.one) = ((0, 0), boundaryLoopF2)
      rw [grp_mul_one FreeGroup2]
    rw [h1]
    simp only [boundaryLoopF2, Grp.comm, inclF2.map_mul, grp_hom_inv inclF2]
  rw [he1]
  simp only [Grp.comm, ρAb.map_mul, grp_hom_inv ρAb]
  rw [hAb (ρAb.toFun (inclF2.toFun genA)) (ρAb.toFun (inclF2.toFun genB)),
      A.mul_assoc, ← A.mul_assoc (ρAb.toFun (inclF2.toFun genA)),
      grp_mul_right_inv A, A.one_mul, grp_mul_right_inv A]

-- ============================================================
-- Section 5: Universal Bar-Complex Obstruction
-- ============================================================

private theorem evalChain3Fn_append {G : Grp} (φ : G.G × G.G × G.G → Int)
    (c1 c2 : BarChain3 G) :
    evalChain3Fn φ (c1 ++ c2) = evalChain3Fn φ c1 + evalChain3Fn φ c2 := by
  induction c1 with
  | nil => simp only [List.nil_append, evalChain3Fn, Int.zero_add]
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    simp only [List.cons_append, evalChain3Fn, ih, Int.add_assoc]

private theorem evalChain3Fn_barBoundary4Gen_zero {G A : Grp} (ρAb : GrpHom G A)
    (ω : AltTrilinearForm A) (n : Int) (t : G.G × G.G × G.G × G.G) :
    evalChain3Fn (fun (x, y, z) => ω.eval (ρAb.toFun x) (ρAb.toFun y) (ρAb.toFun z))
      (barBoundary4Gen G n t) = 0 := by
  rcases t with ⟨a, b, c, d⟩
  simp only [barBoundary4Gen, evalChain3Fn, ρAb.map_mul, ω.add_left, ω.add_mid, ω.add_right]
  rw [Int.neg_mul, Int.neg_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  omega

private theorem evalChain3Fn_barBoundary4_zero {G A : Grp} (ρAb : GrpHom G A)
    (ω : AltTrilinearForm A) (d : BarChain4 G) :
    evalChain3Fn (fun (x, y, z) => ω.eval (ρAb.toFun x) (ρAb.toFun y) (ρAb.toFun z))
      (barBoundary4 G d) = 0 := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    simp only [barBoundary4, evalChain3Fn_append,
               evalChain3Fn_barBoundary4Gen_zero ρAb ω n t, ih, Int.zero_add]

private theorem alt_swap12 {A : Grp} (ω : AltTrilinearForm A) (x y z : A.G) :
    ω.eval y x z = -ω.eval x y z := by
  have h := ω.alt_12 (A.mul x y) z
  rw [ω.add_left, ω.add_mid, ω.add_mid, ω.alt_12 x z, ω.alt_12 y z] at h
  omega

private theorem alt_swap23 {A : Grp} (ω : AltTrilinearForm A) (x y z : A.G) :
    ω.eval x z y = -ω.eval x y z := by
  have h := ω.alt_23 x (A.mul y z)
  rw [ω.add_mid, ω.add_right, ω.add_right, ω.alt_23 x y, ω.alt_23 x z] at h
  omega

private theorem evalChain3Fn_t3Cycle {G A : Grp} (ρAb : GrpHom G A)
    (ω : AltTrilinearForm A) (g1 g2 g3 : G.G) :
    evalChain3Fn (fun (x, y, z) => ω.eval (ρAb.toFun x) (ρAb.toFun y) (ρAb.toFun z))
      (t3Cycle G g1 g2 g3) =
    6 * ω.eval (ρAb.toFun g1) (ρAb.toFun g2) (ρAb.toFun g3) := by
  let a := ρAb.toFun g1
  let b := ρAb.toFun g2
  let c := ρAb.toFun g3
  have h1 : ω.eval a c b = -ω.eval a b c := alt_swap23 ω a b c
  have h2 : ω.eval b a c = -ω.eval a b c := alt_swap12 ω a b c
  have h3 : ω.eval b c a = ω.eval a b c := by
    rw [alt_swap23 ω b a c, h2]; omega
  have h4 : ω.eval c a b = ω.eval a b c := by
    rw [alt_swap12 ω a c b, h1]; omega
  have h5 : ω.eval c b a = -ω.eval a b c := by
    rw [alt_swap23 ω c a b, h4]
  simp only [t3Cycle, evalChain3Fn]
  change 1 * ω.eval a b c + (-1 * ω.eval a c b + (-1 * ω.eval b a c +
    (1 * ω.eval b c a + (1 * ω.eval c a b + (-1 * ω.eval c b a + 0))))) = 6 * ω.eval a b c
  rw [h1, h2, h3, h4, h5]
  omega

private theorem universal_bar_obstruction (G : Grp) (ι : GrpHom Z3Grp G)
    (hbd : isBarBoundary3 G (t3Cycle G (ι.toFun z3e1) (ι.toFun z3e2) (ι.toFun z3e3)))
    (A : Grp) (_hAb : isAbelian A) (ρAb : GrpHom G A) (ω : AltTrilinearForm A) :
    ω.eval (ρAb.toFun (ι.toFun z3e1))
           (ρAb.toFun (ι.toFun z3e2))
           (ρAb.toFun (ι.toFun z3e3)) = 0 := by
  rcases hbd with ⟨d, hd⟩
  have hφ := hd (fun (x, y, z) => ω.eval (ρAb.toFun x) (ρAb.toFun y) (ρAb.toFun z))
  rw [evalChain3Fn_t3Cycle, evalChain3Fn_barBoundary4_zero] at hφ
  omega

-- ============================================================
-- Section 6: Concrete Witness on Z^3 (3 × 3 Determinant)
-- ============================================================

private theorem z3_isAbelian : isAbelian Z3Grp := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  exact Prod.ext (Int.add_comm a1 b1) (Prod.ext (Int.add_comm a2 b2) (Int.add_comm a3 b3))

private def det3Form : AltTrilinearForm Z3Grp where
  eval := fun (a1, a2, a3) (b1, b2, b3) (c1, c2, c3) =>
    a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
  add_left := by
    rintro ⟨a1, a2, a3⟩ ⟨a1', a2', a3'⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
    dsimp only [Z3Grp]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    omega
  add_mid := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨b1', b2', b3'⟩ ⟨c1, c2, c3⟩
    dsimp only [Z3Grp]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    omega
  add_right := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨c1', c2', c3'⟩
    dsimp only [Z3Grp]
    simp only [Int.mul_add, Int.mul_sub]
    omega
  alt_12 := by
    rintro ⟨a1, a2, a3⟩ ⟨c1, c2, c3⟩
    have h1 : a1 * (a2 * c3) = a2 * (a1 * c3) := by
      rw [← Int.mul_assoc, Int.mul_comm a1 a2, Int.mul_assoc]
    have h2 : a1 * (a3 * c2) = a3 * (a1 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm a1 a3, Int.mul_assoc]
    have h3 : a2 * (a3 * c1) = a3 * (a2 * c1) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 a3, Int.mul_assoc]
    simp only [Int.mul_sub, h1, h2, h3]
    omega
  alt_23 := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    dsimp only
    rw [Int.mul_comm b3 b2, Int.mul_comm b3 b1, Int.mul_comm b2 b1]
    simp only [Int.sub_self, Int.mul_zero]
    omega
  alt_13 := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have h1 : a1 * (b2 * a3) = a3 * (b2 * a1) := by
      rw [Int.mul_comm b2 a3, ← Int.mul_assoc, Int.mul_comm a1 a3, Int.mul_assoc, Int.mul_comm a1 b2]
    have h2 : a1 * (b3 * a2) = a2 * (b3 * a1) := by
      rw [Int.mul_comm b3 a2, ← Int.mul_assoc, Int.mul_comm a1 a2, Int.mul_assoc, Int.mul_comm a1 b3]
    have h3 : a2 * (b1 * a3) = a3 * (b1 * a2) := by
      rw [Int.mul_comm b1 a3, ← Int.mul_assoc, Int.mul_comm a2 a3, Int.mul_assoc, Int.mul_comm a2 b1]
    simp only [Int.mul_sub, h1, h2, h3]
    omega

end OMA.P_mo_361572

theorem OMA.solution : type_of% @OMA.S_mo_361572.main := by
  refine ⟨⟨OMA.P_mo_361572.W0, ?_, OMA.P_mo_361572.pi1W_W0_abelian_e1_trivial⟩,
          OMA.P_mo_361572.universal_bar_obstruction,
          ⟨OMA.P_mo_361572.z3_isAbelian, ⟨OMA.P_mo_361572.det3Form, rfl⟩⟩⟩
  intro R x y z u hu
  exact ⟨OMA.P_mo_361572.extRep R y z u,
         OMA.P_mo_361572.extRep_extends R x y z u hu,
         OMA.P_mo_361572.extRep_nonabelian R y z u⟩
