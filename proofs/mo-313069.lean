import OMAStatements.S_mo_313069

open OMA.S_mo_313069

namespace OMA.P_mo_313069

/-! ### Part 0: Basic `RModule`, `RLinearMap`, and `A3Alg` arithmetic lemmas -/

private theorem mod_add_zero {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {R : Type} {cR : CommRingData R} (M : RModule cR)
    {x y z : M.Carrier} (h : M.add x y = M.add x z) : y = z := by
  have h1 : M.add (M.neg x) (M.add x y) = M.add (M.neg x) (M.add x z) :=
    congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_neg_unique {R : Type} {cR : CommRingData R} (M : RModule cR)
    {x y : M.Carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel M (x := x)
  rw [h, mod_add_right_neg]

private theorem mod_neg_zero {R : Type} {cR : CommRingData R} (M : RModule cR) :
    M.neg M.zero = M.zero := by
  symm
  exact mod_neg_unique M (M.zero_add M.zero)

private theorem mod_neg_neg {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x : M.Carrier) : M.neg (M.neg x) = x := by
  symm
  exact mod_neg_unique M (M.add_left_neg x)

private theorem mod_neg_add {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x y : M.Carrier) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_unique M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
      M.add_assoc (M.neg x) y (M.neg y), mod_add_right_neg, mod_add_zero, mod_add_right_neg]

private theorem mod_sub_self {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x : M.Carrier) : M.sub x x = M.zero :=
  mod_add_right_neg M x

private theorem mod_neg_sub {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x y : M.Carrier) : M.neg (M.sub x y) = M.sub y x := by
  unfold RModule.sub
  rw [mod_neg_add, mod_neg_neg, M.add_comm]

private theorem mod_add_4 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem mod_add_6 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a1 b1 a2 b2 a3 b3 : M.Carrier) :
    M.add (M.add (M.add a1 b1) (M.add a2 b2)) (M.add a3 b3) =
      M.add (M.add (M.add a1 a2) a3) (M.add (M.add b1 b2) b3) := by
  rw [mod_add_4 M a1 b1 a2 b2, mod_add_4 M (M.add a1 a2) (M.add b1 b2) a3 b3]

private theorem mod_sub_add_sub {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a b c d : M.Carrier) :
    M.sub (M.add a b) (M.add c d) = M.add (M.sub a c) (M.sub b d) := by
  unfold RModule.sub
  rw [mod_neg_add, mod_add_4]

private theorem mod_sub_sub_sub {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a b c d : M.Carrier) :
    M.sub (M.sub a b) (M.sub c d) = M.sub (M.sub a c) (M.sub b d) := by
  unfold RModule.sub
  rw [mod_neg_add, mod_neg_add, mod_add_4]

private theorem mod_zero_eq_of_add_eq_self {R : Type} {cR : CommRingData R} (M : RModule cR)
    {x : M.Carrier} (h : M.add x x = x) : x = M.zero := by
  apply mod_add_left_cancel M (x := x)
  rw [h, mod_add_zero]

private theorem mod_smul_zero {R : Type} {cR : CommRingData R} (M : RModule cR)
    (r : R) : M.smul r M.zero = M.zero := by
  apply mod_zero_eq_of_add_eq_self M
  rw [← M.smul_add, M.zero_add]

private theorem mod_smul_neg {R : Type} {cR : CommRingData R} (M : RModule cR)
    (r : R) (x : M.Carrier) : M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.smul_add, mod_add_right_neg, mod_smul_zero]

private theorem mod_smul_sub {R : Type} {cR : CommRingData R} (M : RModule cR)
    (r : R) (x y : M.Carrier) : M.smul r (M.sub x y) = M.sub (M.smul r x) (M.smul r y) := by
  unfold RModule.sub
  rw [M.smul_add, mod_smul_neg]

private theorem lin_map_zero {R : Type} {cR : CommRingData R} {M N : RModule cR}
    (f : RLinearMap M N) : f.toFun M.zero = N.zero := by
  apply mod_zero_eq_of_add_eq_self N
  rw [← f.map_add, M.zero_add]

private theorem lin_map_neg {R : Type} {cR : CommRingData R} {M N : RModule cR}
    (f : RLinearMap M N) (x : M.Carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_unique N
  rw [← f.map_add, mod_add_right_neg, lin_map_zero]

private theorem lin_map_sub {R : Type} {cR : CommRingData R} {M N : RModule cR}
    (f : RLinearMap M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  unfold RModule.sub
  rw [f.map_add, lin_map_neg]

private theorem mu2_zero_left {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (y : A.mod.Carrier) : A.mu2 A.mod.zero y = A.mod.zero := by
  apply mod_zero_eq_of_add_eq_self A.mod
  rw [← A.mu2_add_left, A.mod.zero_add]

private theorem mu2_zero_right {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x : A.mod.Carrier) : A.mu2 x A.mod.zero = A.mod.zero := by
  apply mod_zero_eq_of_add_eq_self A.mod
  rw [← A.mu2_add_right, A.mod.zero_add]

private theorem mu2_neg_left {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : A.mu2 (A.mod.neg x) y = A.mod.neg (A.mu2 x y) := by
  apply mod_neg_unique A.mod
  rw [← A.mu2_add_left, mod_add_right_neg, mu2_zero_left]

private theorem mu2_neg_right {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : A.mu2 x (A.mod.neg y) = A.mod.neg (A.mu2 x y) := by
  apply mod_neg_unique A.mod
  rw [← A.mu2_add_right, mod_add_right_neg, mu2_zero_right]

private theorem mu2_sub_left {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : A.mu2 (A.mod.sub x y) z = A.mod.sub (A.mu2 x z) (A.mu2 y z) := by
  unfold RModule.sub
  rw [A.mu2_add_left, mu2_neg_left]

private theorem mu2_sub_right {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : A.mu2 x (A.mod.sub y z) = A.mod.sub (A.mu2 x y) (A.mu2 x z) := by
  unfold RModule.sub
  rw [A.mu2_add_right, mu2_neg_right]

private theorem mu3_zero_1 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (y z : A.mod.Carrier) : A.mu3 A.mod.zero y z = A.mod.zero := by
  apply mod_zero_eq_of_add_eq_self A.mod
  rw [← A.mu3_add_1, A.mod.zero_add]

private theorem mu3_zero_2 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x z : A.mod.Carrier) : A.mu3 x A.mod.zero z = A.mod.zero := by
  apply mod_zero_eq_of_add_eq_self A.mod
  rw [← A.mu3_add_2, A.mod.zero_add]

private theorem mu3_zero_3 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : A.mu3 x y A.mod.zero = A.mod.zero := by
  apply mod_zero_eq_of_add_eq_self A.mod
  rw [← A.mu3_add_3, A.mod.zero_add]

private theorem mu3_neg_1 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : A.mu3 (A.mod.neg x) y z = A.mod.neg (A.mu3 x y z) := by
  apply mod_neg_unique A.mod
  rw [← A.mu3_add_1, mod_add_right_neg, mu3_zero_1]

private theorem mu3_neg_2 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : A.mu3 x (A.mod.neg y) z = A.mod.neg (A.mu3 x y z) := by
  apply mod_neg_unique A.mod
  rw [← A.mu3_add_2, mod_add_right_neg, mu3_zero_2]

private theorem mu3_neg_3 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : A.mu3 x y (A.mod.neg z) = A.mod.neg (A.mu3 x y z) := by
  apply mod_neg_unique A.mod
  rw [← A.mu3_add_3, mod_add_right_neg, mu3_zero_3]

private theorem mu3_sub_1 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    A.mu3 (A.mod.sub x y) z w = A.mod.sub (A.mu3 x z w) (A.mu3 y z w) := by
  unfold RModule.sub
  rw [A.mu3_add_1, mu3_neg_1]

private theorem mu3_sub_2 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    A.mu3 x (A.mod.sub y z) w = A.mod.sub (A.mu3 x y w) (A.mu3 x z w) := by
  unfold RModule.sub
  rw [A.mu3_add_2, mu3_neg_2]

private theorem mu3_sub_3 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    A.mu3 x y (A.mod.sub z w) = A.mod.sub (A.mu3 x y z) (A.mu3 x y w) := by
  unfold RModule.sub
  rw [A.mu3_add_3, mu3_neg_3]

/-! ### Part 1: Lada–Markl Symmetrization Functor $(-)_L : \mathcal{A}(3) \to \mathcal{L}(3)$ -/

private theorem symL2_add_left {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) :
    symL2 A (A.mod.add x y) z = A.mod.add (symL2 A x z) (symL2 A y z) := by
  unfold symL2
  rw [A.mu2_add_left, A.mu2_add_right, mod_sub_add_sub]

private theorem symL2_add_right {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) :
    symL2 A x (A.mod.add y z) = A.mod.add (symL2 A x y) (symL2 A x z) := by
  unfold symL2
  rw [A.mu2_add_right, A.mu2_add_left, mod_sub_add_sub]

private theorem symL2_smul_left {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (r : R) (x y : A.mod.Carrier) :
    symL2 A (A.mod.smul r x) y = A.mod.smul r (symL2 A x y) := by
  unfold symL2
  rw [A.mu2_smul_left, A.mu2_smul_right, mod_smul_sub]

private theorem symL2_smul_right {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (r : R) (x y : A.mod.Carrier) :
    symL2 A x (A.mod.smul r y) = A.mod.smul r (symL2 A x y) := by
  unfold symL2
  rw [A.mu2_smul_right, A.mu2_smul_left, mod_smul_sub]

private theorem symL2_self {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x : A.mod.Carrier) : symL2 A x x = A.mod.zero :=
  mod_sub_self A.mod (A.mu2 x x)

private theorem symL2_skew {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : symL2 A y x = A.mod.neg (symL2 A x y) := by
  unfold symL2
  rw [mod_neg_sub]

private theorem mod_pair_cancel {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a b c d e f : M.Carrier) :
    M.add
      (M.add
        (M.add (M.sub a b) (M.sub c d))
        (M.add (M.sub e c) (M.sub f a)))
      (M.add (M.sub d f) (M.sub b e)) = M.zero := by
  have h1 : M.add (M.sub a b) (M.sub f a) = M.sub f b := by
    unfold RModule.sub
    rw [M.add_comm a (M.neg b), M.add_comm f (M.neg a), ← M.add_assoc,
        M.add_assoc (M.neg b) a (M.neg a), mod_add_right_neg, mod_add_zero, M.add_comm]
  have h2 : M.add (M.sub c d) (M.sub e c) = M.sub e d := by
    unfold RModule.sub
    rw [M.add_comm c (M.neg d), M.add_comm e (M.neg c), ← M.add_assoc,
        M.add_assoc (M.neg d) c (M.neg c), mod_add_right_neg, mod_add_zero, M.add_comm]
  have h3 : M.add (M.add (M.sub a b) (M.sub c d)) (M.add (M.sub e c) (M.sub f a)) =
      M.add (M.sub f b) (M.sub e d) := by
    rw [M.add_comm (M.sub e c) (M.sub f a), mod_add_4, h1, h2]
  rw [h3, mod_add_4]
  have h4 : M.add (M.sub f b) (M.sub d f) = M.sub d b := by
    unfold RModule.sub
    rw [M.add_comm f (M.neg b), M.add_comm d (M.neg f), ← M.add_assoc,
        M.add_assoc (M.neg b) f (M.neg f), mod_add_right_neg, mod_add_zero, M.add_comm]
  have h5 : M.add (M.sub e d) (M.sub b e) = M.sub b d := by
    unfold RModule.sub
    rw [M.add_comm e (M.neg d), M.add_comm b (M.neg e), ← M.add_assoc,
        M.add_assoc (M.neg d) e (M.neg e), mod_add_right_neg, mod_add_zero, M.add_comm]
  rw [h4, h5]
  unfold RModule.sub
  rw [mod_add_4, M.add_comm (M.neg b) (M.neg d), ← mod_neg_add, mod_add_right_neg]

private theorem symL2_jacobi {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) :
    A.mod.add (A.mod.add (symL2 A (symL2 A x y) z) (symL2 A (symL2 A y z) x))
      (symL2 A (symL2 A z x) y) = A.mod.zero := by
  have expand : ∀ u v w,
      symL2 A (symL2 A u v) w =
        A.mod.add
          (A.mod.sub (A.mu2 u (A.mu2 v w)) (A.mu2 v (A.mu2 u w)))
          (A.mod.sub (A.mu2 w (A.mu2 v u)) (A.mu2 w (A.mu2 u v))) := by
    intro u v w
    unfold symL2
    rw [mu2_sub_left, mu2_sub_right, A.mu2_assoc, A.mu2_assoc]
    unfold RModule.sub
    rw [mod_neg_add, mod_neg_neg,
        A.mod.add_comm (A.mod.neg (A.mu2 w (A.mu2 u v))) (A.mu2 w (A.mu2 v u))]
  rw [expand x y z, expand y z x, expand z x y]
  exact mod_pair_cancel A.mod
    (A.mu2 x (A.mu2 y z)) (A.mu2 y (A.mu2 x z))
    (A.mu2 z (A.mu2 y x)) (A.mu2 z (A.mu2 x y))
    (A.mu2 y (A.mu2 z x)) (A.mu2 x (A.mu2 z y))

private theorem symL3_add_1 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    symL3 A (A.mod.add x y) z w = A.mod.add (symL3 A x z w) (symL3 A y z w) := by
  unfold symL3
  rw [A.mu3_add_1, A.mu3_add_1, A.mu3_add_3, A.mu3_add_2, A.mu3_add_2, A.mu3_add_3,
      mod_sub_add_sub, mod_sub_add_sub, mod_sub_add_sub, mod_add_6]

private theorem symL3_add_2 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    symL3 A x (A.mod.add y z) w = A.mod.add (symL3 A x y w) (symL3 A x z w) := by
  unfold symL3
  rw [A.mu3_add_2, A.mu3_add_3, A.mu3_add_1, A.mu3_add_1, A.mu3_add_3, A.mu3_add_2,
      mod_sub_add_sub, mod_sub_add_sub, mod_sub_add_sub, mod_add_6]

private theorem symL3_add_3 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    symL3 A x y (A.mod.add z w) = A.mod.add (symL3 A x y z) (symL3 A x y w) := by
  unfold symL3
  rw [A.mu3_add_3, A.mu3_add_2, A.mu3_add_2, A.mu3_add_3, A.mu3_add_1, A.mu3_add_1,
      mod_sub_add_sub, mod_sub_add_sub, mod_sub_add_sub, mod_add_6]

private theorem symL3_smul_1 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (r : R) (x y z : A.mod.Carrier) :
    symL3 A (A.mod.smul r x) y z = A.mod.smul r (symL3 A x y z) := by
  unfold symL3
  rw [A.mu3_smul_1, A.mu3_smul_1, A.mu3_smul_3, A.mu3_smul_2, A.mu3_smul_2, A.mu3_smul_3,
      ← mod_smul_sub, ← mod_smul_sub, ← mod_smul_sub, ← A.mod.smul_add, ← A.mod.smul_add]

private theorem symL3_smul_2 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (r : R) (x y z : A.mod.Carrier) :
    symL3 A x (A.mod.smul r y) z = A.mod.smul r (symL3 A x y z) := by
  unfold symL3
  rw [A.mu3_smul_2, A.mu3_smul_3, A.mu3_smul_1, A.mu3_smul_1, A.mu3_smul_3, A.mu3_smul_2,
      ← mod_smul_sub, ← mod_smul_sub, ← mod_smul_sub, ← A.mod.smul_add, ← A.mod.smul_add]

private theorem symL3_smul_3 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (r : R) (x y z : A.mod.Carrier) :
    symL3 A x y (A.mod.smul r z) = A.mod.smul r (symL3 A x y z) := by
  unfold symL3
  rw [A.mu3_smul_3, A.mu3_smul_2, A.mu3_smul_2, A.mu3_smul_3, A.mu3_smul_1, A.mu3_smul_1,
      ← mod_smul_sub, ← mod_smul_sub, ← mod_smul_sub, ← A.mod.smul_add, ← A.mod.smul_add]

private theorem symL3_alt_12 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : symL3 A x x y = A.mod.zero := by
  unfold symL3
  rw [mod_sub_self A.mod (A.mu3 y x x), mod_add_zero]
  rw [← mod_neg_sub A.mod (A.mu3 x x y) (A.mu3 x y x), mod_add_right_neg]

private theorem symL3_alt_23 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : symL3 A x y y = A.mod.zero := by
  unfold symL3
  rw [mod_sub_self A.mod (A.mu3 x y y), A.mod.zero_add]
  rw [← mod_neg_sub A.mod (A.mu3 y y x) (A.mu3 y x y), mod_add_right_neg]

private theorem symL3_swap12 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : symL3 A y x z = A.mod.neg (symL3 A x y z) := by
  unfold symL3
  rw [mod_neg_add, mod_neg_add, mod_neg_sub, mod_neg_sub, mod_neg_sub,
      A.mod.add_comm (A.mod.sub (A.mu3 x z y) (A.mu3 x y z)) (A.mod.sub (A.mu3 y x z) (A.mu3 y z x))]

private theorem symL3_swap23 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : symL3 A x z y = A.mod.neg (symL3 A x y z) := by
  unfold symL3
  rw [mod_neg_add, mod_neg_add, mod_neg_sub, mod_neg_sub, mod_neg_sub,
      A.mod.add_assoc, A.mod.add_comm (A.mod.sub (A.mu3 z y x) (A.mu3 z x y)), ← A.mod.add_assoc]

/-! #### Signed $S_4$ sum machinery for arity-4 homotopy-Jacobi -/

private def sum6 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) : M.Carrier :=
  M.add
    (M.add (M.sub (f a b c d) (f a c b d)) (M.sub (f b c a d) (f b a c d)))
    (M.sub (f c a b d) (f c b a d))

private def sum24 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) : M.Carrier :=
  M.add
    (M.sub (sum6 M f a b c d) (sum6 M f a b d c))
    (M.sub (sum6 M f a c d b) (sum6 M f b c d a))

private def pair4 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (x y z w : M.Carrier) : M.Carrier :=
  M.sub (M.sub (f x y z w) (f y x z w)) (M.sub (f x y w z) (f y x w z))

private def sum22 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) : M.Carrier :=
  M.add
    (M.add
      (M.add
        (M.add
          (M.sub (pair4 M f a b c d) (pair4 M f a c b d))
          (pair4 M f a d b c))
        (pair4 M f b c a d))
      (M.neg (pair4 M f b d a c)))
    (pair4 M f c d a b)

private theorem sum6_add {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f g : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum6 M (fun x y z w => M.add (f x y z w) (g x y z w)) a b c d =
      M.add (sum6 M f a b c d) (sum6 M g a b c d) := by
  unfold sum6
  rw [mod_sub_add_sub, mod_sub_add_sub, mod_sub_add_sub, mod_add_6]

private theorem sum6_neg {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum6 M (fun x y z w => M.neg (f x y z w)) a b c d = M.neg (sum6 M f a b c d) := by
  unfold sum6 RModule.sub
  rw [mod_neg_add, mod_neg_add, mod_neg_add, mod_neg_add, mod_neg_add]

private theorem sum6_zero {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a b c d : M.Carrier) :
    sum6 M (fun _ _ _ _ => M.zero) a b c d = M.zero := by
  unfold sum6
  rw [mod_sub_self, M.zero_add, M.zero_add]

private theorem sum24_add {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f g : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => M.add (f x y z w) (g x y z w)) a b c d =
      M.add (sum24 M f a b c d) (sum24 M g a b c d) := by
  unfold sum24
  rw [sum6_add, sum6_add, sum6_add, sum6_add, mod_sub_add_sub, mod_sub_add_sub, mod_add_4]

private theorem sum24_neg {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => M.neg (f x y z w)) a b c d = M.neg (sum24 M f a b c d) := by
  unfold sum24 RModule.sub
  rw [sum6_neg, sum6_neg, sum6_neg, sum6_neg, mod_neg_add, mod_neg_add, mod_neg_add]

private theorem sum24_sub {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f g : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => M.sub (f x y z w) (g x y z w)) a b c d =
      M.sub (sum24 M f a b c d) (sum24 M g a b c d) := by
  unfold RModule.sub
  rw [sum24_add, sum24_neg]

private theorem sum24_zero {R : Type} {cR : CommRingData R} (M : RModule cR)
    (a b c d : M.Carrier) :
    sum24 M (fun _ _ _ _ => M.zero) a b c d = M.zero := by
  unfold sum24
  rw [sum6_zero, sum6_zero, sum6_zero, sum6_zero, mod_sub_self, M.zero_add]

private theorem sum24_congr {R : Type} {cR : CommRingData R} (M : RModule cR)
    {f g : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier}
    (h : ∀ x y z w, f x y z w = g x y z w) (a b c d : M.Carrier) :
    sum24 M f a b c d = sum24 M g a b c d := by
  unfold sum24 sum6
  simp only [h]

private theorem sum6_regroup {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum6 M f a b c d =
      M.add
        (M.add (M.sub (f a b c d) (f b a c d)) (M.sub (f b c a d) (f c b a d)))
        (M.sub (f c a b d) (f a c b d)) := by
  unfold sum6 RModule.sub
  rw [mod_add_4 M (f a b c d) (M.neg (f a c b d)) (f b c a d) (M.neg (f b a c d))]
  rw [M.add_comm (M.neg (f a c b d)) (M.neg (f b a c d))]
  rw [← mod_add_4 M (f a b c d) (M.neg (f b a c d)) (f b c a d) (M.neg (f a c b d))]
  rw [M.add_assoc, mod_add_4 M (f b c a d) (M.neg (f a c b d)) (f c a b d) (M.neg (f c b a d))]
  rw [M.add_comm (M.neg (f a c b d)) (M.neg (f c b a d))]
  rw [← mod_add_4 M (f b c a d) (M.neg (f c b a d)) (f c a b d) (M.neg (f a c b d))]
  rw [← M.add_assoc]

private theorem sum6_cyc3 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum6 M (fun x y z w => f y z x w) a b c d = sum6 M f a b c d := by
  rw [sum6_regroup M f a b c d]
  unfold sum6
  dsimp only
  rw [M.add_comm (M.add (M.sub (f b c a d) (f c b a d)) (M.sub (f c a b d) (f a c b d))),
      ← M.add_assoc]

private theorem sum24_cyc3 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => f y z x w) a b c d = sum24 M f a b c d := by
  unfold sum24
  rw [sum6_cyc3 M f a b c d, sum6_cyc3 M f a b d c, sum6_cyc3 M f a c d b, sum6_cyc3 M f b c d a]

private theorem sum24_eq_sum22 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M f a b c d = sum22 M f a b c d := by
  let P (x y z w : M.Carrier) := M.sub (f x y z w) (f y x z w)
  have h1 : sum6 M f a b c d = M.add (M.add (P a b c d) (P b c a d)) (M.neg (P a c b d)) := by
    rw [sum6_regroup, ← mod_neg_sub M (f a c b d) (f c a b d)]
  have h2 : sum6 M f a b d c = M.add (M.add (P a b d c) (P b d a c)) (M.neg (P a d b c)) := by
    rw [sum6_regroup, ← mod_neg_sub M (f a d b c) (f d a b c)]
  have h3 : sum6 M f a c d b = M.add (M.add (P a c d b) (P c d a b)) (M.neg (P a d c b)) := by
    rw [sum6_regroup, ← mod_neg_sub M (f a d c b) (f d a c b)]
  have h4 : sum6 M f b c d a = M.add (M.add (P b c d a) (P c d b a)) (M.neg (P b d c a)) := by
    rw [sum6_regroup, ← mod_neg_sub M (f b d c a) (f d b c a)]
  have hs1 : M.sub (sum6 M f a b c d) (sum6 M f a b d c) =
      M.add (M.add (M.sub (P a b c d) (P a b d c)) (M.sub (P b c a d) (P b d a c)))
        (M.sub (P a d b c) (P a c b d)) := by
    rw [h1, h2, mod_sub_add_sub, mod_sub_add_sub]
    unfold RModule.sub
    rw [mod_neg_neg, M.add_comm (M.neg (P a c b d)) (P a d b c)]
  have hs2 : M.sub (sum6 M f a c d b) (sum6 M f b c d a) =
      M.add (M.add (M.sub (P a c d b) (P b c d a)) (M.sub (P c d a b) (P c d b a)))
        (M.sub (P b d c a) (P a d c b)) := by
    rw [h3, h4, mod_sub_add_sub, mod_sub_add_sub]
    unfold RModule.sub
    rw [mod_neg_neg, M.add_comm (M.neg (P a d c b)) (P b d c a)]
  have hp1 : M.add (M.sub (P b c a d) (P b d a c)) (M.sub (P a c d b) (P b c d a)) =
      M.add (M.sub (P b c a d) (P b c d a)) (M.sub (P a c d b) (P b d a c)) := by
    unfold RModule.sub
    rw [mod_add_4, M.add_comm (M.neg (P b d a c)) (M.neg (P b c d a)), ← mod_add_4]
  have hp2 : M.add (M.sub (P a d b c) (P a c b d)) (M.sub (P b d c a) (P a d c b)) =
      M.add (M.sub (P a d b c) (P a d c b)) (M.sub (P b d c a) (P a c b d)) := by
    unfold RModule.sub
    rw [mod_add_4, M.add_comm (M.neg (P a c b d)) (M.neg (P a d c b)), ← mod_add_4]
  have hp3 : M.add (M.sub (P a c d b) (P b d a c)) (M.sub (P b d c a) (P a c b d)) =
      M.add (M.neg (M.sub (P a c b d) (P a c d b))) (M.neg (M.sub (P b d a c) (P b d c a))) := by
    rw [mod_neg_sub, mod_neg_sub]
    unfold RModule.sub
    rw [mod_add_4, M.add_comm (M.neg (P b d a c)) (M.neg (P a c b d)), ← mod_add_4]
  have hcomb :
      ∀ t1 t2 t3 t4 t5 t6 : M.Carrier,
        M.add (M.add (M.add t1 t6) (M.add t4 t3)) (M.add t2 t5) =
        M.add (M.add (M.add (M.add (M.add t1 t2) t3) t4) t5) t6 := by
    intro t1 t2 t3 t4 t5 t6
    rw [mod_add_4 M (M.add t1 t6) (M.add t4 t3) t2 t5]
    rw [M.add_assoc t1 t6 t2, M.add_comm t6 t2, ← M.add_assoc t1 t2 t6]
    rw [M.add_comm t4 t3, M.add_assoc t3 t4 t5]
    rw [M.add_assoc (M.add t1 t2) t6 (M.add t3 (M.add t4 t5))]
    rw [M.add_comm t6 (M.add t3 (M.add t4 t5))]
    rw [← M.add_assoc (M.add t1 t2) (M.add t3 (M.add t4 t5)) t6]
    rw [← M.add_assoc (M.add t1 t2) t3 (M.add t4 t5), ← M.add_assoc]
  unfold sum24 sum22 pair4
  rw [hs1, hs2]
  rw [M.add_comm (M.sub (P a c d b) (P b c d a)) (M.sub (P c d a b) (P c d b a))]
  rw [mod_add_4 M
        (M.add (M.sub (P a b c d) (P a b d c)) (M.sub (P b c a d) (P b d a c)))
        (M.sub (P a d b c) (P a c b d))
        (M.add (M.sub (P c d a b) (P c d b a)) (M.sub (P a c d b) (P b c d a)))
        (M.sub (P b d c a) (P a d c b))]
  rw [mod_add_4 M
        (M.sub (P a b c d) (P a b d c)) (M.sub (P b c a d) (P b d a c))
        (M.sub (P c d a b) (P c d b a)) (M.sub (P a c d b) (P b c d a))]
  rw [hp1, hp2]
  rw [M.add_assoc (M.add (M.sub (P a b c d) (P a b d c)) (M.sub (P c d a b) (P c d b a)))]
  rw [mod_add_4 M (M.sub (P b c a d) (P b c d a)) (M.sub (P a c d b) (P b d a c))
        (M.sub (P a d b c) (P a d c b)) (M.sub (P b d c a) (P a c b d))]
  rw [hp3, ← M.add_assoc]
  exact hcomb
    (M.sub (P a b c d) (P a b d c))
    (M.neg (M.sub (P a c b d) (P a c d b)))
    (M.sub (P a d b c) (P a d c b))
    (M.sub (P b c a d) (P b c d a))
    (M.neg (M.sub (P b d a c) (P b d c a)))
    (M.sub (P c d a b) (P c d b a))

private theorem sum24_swap12 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => f y x z w) a b c d = M.neg (sum24 M f a b c d) := by
  rw [sum24_eq_sum22, sum24_eq_sum22]
  have hp : ∀ x y z w, pair4 M (fun u v s t => f v u s t) x y z w = M.neg (pair4 M f x y z w) := by
    intro x y z w
    unfold pair4
    dsimp only
    rw [← mod_neg_sub M (f x y z w) (f y x z w), ← mod_neg_sub M (f x y w z) (f y x w z)]
    change M.add (M.neg (M.sub (f x y z w) (f y x z w)))
        (M.neg (M.neg (M.sub (f x y w z) (f y x w z)))) =
      M.neg (M.add (M.sub (f x y z w) (f y x z w)) (M.neg (M.sub (f x y w z) (f y x w z))))
    rw [← mod_neg_add]
  unfold sum22
  simp only [hp]
  unfold RModule.sub
  rw [mod_neg_add, mod_neg_add, mod_neg_add, mod_neg_add, mod_neg_add]

private theorem sum24_swapPairs {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => f z w x y) a b c d = sum24 M f a b c d := by
  rw [sum24_eq_sum22, sum24_eq_sum22]
  have hp : ∀ x y z w, pair4 M (fun u v s t => f s t u v) x y z w = pair4 M f z w x y := by
    intro x y z w
    unfold pair4
    exact mod_sub_sub_sub M (f z w x y) (f z w y x) (f w z x y) (f w z y x)
  unfold sum22
  simp only [hp]
  unfold RModule.sub
  have h1 : ∀ t1 t2 t3 t4 t5 t6 : M.Carrier,
      M.add (M.add (M.add (M.add (M.add t6 t5) t4) t3) t2) t1 =
      M.add (M.add (M.add (M.add (M.add t1 t2) t3) t4) t5) t6 := by
    intro t1 t2 t3 t4 t5 t6
    rw [M.add_comm _ t1, M.add_comm _ t2, M.add_comm _ t3, M.add_comm _ t4, M.add_comm t6 t5]
    rw [← M.add_assoc, ← M.add_assoc, ← M.add_assoc, ← M.add_assoc]
  exact h1
    (pair4 M f a b c d) (M.neg (pair4 M f a c b d)) (pair4 M f a d b c)
    (pair4 M f b c a d) (M.neg (pair4 M f b d a c)) (pair4 M f c d a b)

private theorem sum24_cyc4 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    sum24 M (fun x y z w => f w x y z) a b c d = M.neg (sum24 M f a b c d) := by
  have h1 := sum24_swapPairs M (fun x y z w => f w x y z) a b c d
  have h2 := sum24_cyc3 M (fun x y z w => f y z w x) a b c d
  have h3 := sum24_swapPairs M (fun x y z w => f z x w y) a b c d
  have h4 := sum24_cyc3 M (fun x y z w => f x z y w) a b c d
  have h5 := sum24_swap12 M f a b c d
  rw [← h1, ← h2, ← h3, ← h4]
  exact h5

private theorem sum6_mu2_left {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    sum6 A.mod (fun p q r s => A.mu2 (A.mu3 p q r) s) x y z w =
      A.mu2 (symL3 A x y z) w := by
  unfold sum6 symL3
  rw [A.mu2_add_left, A.mu2_add_left, mu2_sub_left, mu2_sub_left, mu2_sub_left]

private theorem sum6_mu2_right {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    sum6 A.mod (fun p q r s => A.mu2 s (A.mu3 p q r)) x y z w =
      A.mu2 w (symL3 A x y z) := by
  unfold sum6 symL3
  rw [A.mu2_add_right, A.mu2_add_right, mu2_sub_right, mu2_sub_right, mu2_sub_right]

private theorem pair4_mu3_combine {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z w : A.mod.Carrier) :
    A.mod.add
      (A.mod.sub
        (pair4 A.mod (fun p q r s => A.mu3 (A.mu2 p q) r s) x y z w)
        (pair4 A.mod (fun p q r s => A.mu3 r (A.mu2 p q) s) x y z w))
      (pair4 A.mod (fun p q r s => A.mu3 r s (A.mu2 p q)) x y z w) =
    symL3 A (symL2 A x y) z w := by
  have p1 : pair4 A.mod (fun p q r s => A.mu3 (A.mu2 p q) r s) x y z w =
      A.mod.sub (A.mu3 (symL2 A x y) z w) (A.mu3 (symL2 A x y) w z) := by
    unfold pair4 symL2
    rw [mu3_sub_1, mu3_sub_1]
  have p2 : pair4 A.mod (fun p q r s => A.mu3 r (A.mu2 p q) s) x y z w =
      A.mod.sub (A.mu3 z (symL2 A x y) w) (A.mu3 w (symL2 A x y) z) := by
    unfold pair4 symL2
    rw [mu3_sub_2, mu3_sub_2]
  have p3 : pair4 A.mod (fun p q r s => A.mu3 r s (A.mu2 p q)) x y z w =
      A.mod.sub (A.mu3 z w (symL2 A x y)) (A.mu3 w z (symL2 A x y)) := by
    unfold pair4 symL2
    rw [mu3_sub_3, mu3_sub_3]
  rw [p1, p2, p3]
  unfold symL3 RModule.sub
  rw [mod_neg_add A.mod (A.mu3 z (symL2 A x y) w) (A.mod.neg (A.mu3 w (symL2 A x y) z)),
      mod_neg_neg,
      A.mod.add_comm (A.mod.neg (A.mu3 z (symL2 A x y) w)) (A.mu3 w (symL2 A x y) z)]
  rw [A.mod.add_assoc (A.mod.add (A.mu3 (symL2 A x y) z w) (A.mod.neg (A.mu3 (symL2 A x y) w z)))]
  rw [A.mod.add_comm
        (A.mod.add (A.mu3 w (symL2 A x y) z) (A.mod.neg (A.mu3 z (symL2 A x y) w)))
        (A.mod.add (A.mu3 z w (symL2 A x y)) (A.mod.neg (A.mu3 w z (symL2 A x y))))]
  rw [mod_add_4 A.mod (A.mu3 z w (symL2 A x y)) (A.mod.neg (A.mu3 w z (symL2 A x y)))
        (A.mu3 w (symL2 A x y) z) (A.mod.neg (A.mu3 z (symL2 A x y) w))]
  rw [A.mod.add_comm (A.mod.neg (A.mu3 w z (symL2 A x y))) (A.mod.neg (A.mu3 z (symL2 A x y) w))]
  rw [← mod_add_4 A.mod (A.mu3 z w (symL2 A x y)) (A.mod.neg (A.mu3 z (symL2 A x y) w))
        (A.mu3 w (symL2 A x y) z) (A.mod.neg (A.mu3 w z (symL2 A x y)))]
  rw [← A.mod.add_assoc]

private theorem sum22_combine3 {R : Type} {cR : CommRingData R} (M : RModule cR)
    (f g h : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier)
    (a b c d : M.Carrier) :
    M.add (M.sub (sum22 M f a b c d) (sum22 M g a b c d)) (sum22 M h a b c d) =
      M.add
        (M.add
          (M.add
            (M.add
              (M.sub
                (M.add (M.sub (pair4 M f a b c d) (pair4 M g a b c d)) (pair4 M h a b c d))
                (M.add (M.sub (pair4 M f a c b d) (pair4 M g a c b d)) (pair4 M h a c b d)))
              (M.add (M.sub (pair4 M f a d b c) (pair4 M g a d b c)) (pair4 M h a d b c)))
            (M.add (M.sub (pair4 M f b c a d) (pair4 M g b c a d)) (pair4 M h b c a d)))
          (M.neg (M.add (M.sub (pair4 M f b d a c) (pair4 M g b d a c)) (pair4 M h b d a c))))
        (M.add (M.sub (pair4 M f c d a b) (pair4 M g c d a b)) (pair4 M h c d a b)) := by
  unfold sum22
  have hsub : ∀ x1 y1 x2 y2 : M.Carrier,
      M.sub (M.add x1 y1) (M.add x2 y2) = M.add (M.sub x1 x2) (M.sub y1 y2) :=
    mod_sub_add_sub M
  have hneg : ∀ x y : M.Carrier, M.sub (M.neg x) (M.neg y) = M.neg (M.sub x y) := by
    intro x y
    unfold RModule.sub
    rw [mod_neg_add]
  have hneg2 : ∀ x y : M.Carrier, M.add (M.neg x) (M.neg y) = M.neg (M.add x y) :=
    fun x y => (mod_neg_add M x y).symm
  have hadd5 : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : M.Carrier,
      M.add (M.add (M.add (M.add (M.add a1 a2) a3) a4) a5)
            (M.add (M.add (M.add (M.add b1 b2) b3) b4) b5) =
      M.add (M.add (M.add (M.add (M.add a1 b1) (M.add a2 b2)) (M.add a3 b3)) (M.add a4 b4)) (M.add a5 b5) := by
    intro a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    rw [mod_add_4 M (M.add (M.add (M.add a1 a2) a3) a4) a5 (M.add (M.add (M.add b1 b2) b3) b4) b5]
    rw [mod_add_4 M (M.add (M.add a1 a2) a3) a4 (M.add (M.add b1 b2) b3) b4]
    rw [mod_add_4 M (M.add a1 a2) a3 (M.add b1 b2) b3]
    rw [mod_add_4 M a1 a2 b1 b2]
  rw [hsub, hsub, hsub, hsub, mod_sub_sub_sub, hneg]
  rw [hadd5, ← mod_sub_add_sub, hneg2]

private theorem symL3_homotopy_jacobi4 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (a b c d : A.mod.Carrier) :
    A.mod.sub
      (A.mod.add
        (A.mod.add
          (A.mod.sub (symL2 A (symL3 A a b c) d) (symL2 A (symL3 A a b d) c))
          (symL2 A (symL3 A a c d) b))
        (A.mod.neg (symL2 A (symL3 A b c d) a)))
      (A.mod.add
        (A.mod.add
          (A.mod.add
            (A.mod.add
              (A.mod.sub (symL3 A (symL2 A a b) c d) (symL3 A (symL2 A a c) b d))
              (symL3 A (symL2 A a d) b c))
            (symL3 A (symL2 A b c) a d))
          (A.mod.neg (symL3 A (symL2 A b d) a c)))
        (symL3 A (symL2 A c d) a b)) = A.mod.zero := by
  let f1 (p q r s : A.mod.Carrier) := A.mu2 (A.mu3 p q r) s
  let f2 (p q r s : A.mod.Carrier) := A.mu3 (A.mu2 p q) r s
  let f3 (p q r s : A.mod.Carrier) := A.mu3 p (A.mu2 q r) s
  let f4 (p q r s : A.mod.Carrier) := A.mu3 p q (A.mu2 r s)
  let f5 (p q r s : A.mod.Carrier) := A.mu2 p (A.mu3 q r s)
  have hst : sum24 A.mod (fun p q r s =>
      A.mod.add
        (A.mod.add
          (A.mod.add (A.mod.sub (f1 p q r s) (f2 p q r s)) (f3 p q r s))
          (A.mod.neg (f4 p q r s)))
        (f5 p q r s)) a b c d = A.mod.zero := by
    rw [sum24_congr A.mod (fun p q r s => A.stasheff4 p q r s), sum24_zero]
  rw [sum24_add, sum24_add, sum24_add, sum24_sub, sum24_neg] at hst
  have h5_eq : sum24 A.mod f5 a b c d =
      A.mod.neg (sum24 A.mod (fun p q r s => A.mu2 s (A.mu3 p q r)) a b c d) := by
    have h := sum24_cyc4 A.mod f5 a b c d
    have h' := congrArg A.mod.neg h
    rw [mod_neg_neg] at h'
    exact h'.symm
  have h15 : A.mod.add (sum24 A.mod f1 a b c d) (sum24 A.mod f5 a b c d) =
      A.mod.add
        (A.mod.add
          (A.mod.sub (symL2 A (symL3 A a b c) d) (symL2 A (symL3 A a b d) c))
          (symL2 A (symL3 A a c d) b))
        (A.mod.neg (symL2 A (symL3 A b c d) a)) := by
    rw [h5_eq]
    change A.mod.sub (sum24 A.mod f1 a b c d)
        (sum24 A.mod (fun p q r s => A.mu2 s (A.mu3 p q r)) a b c d) = _
    unfold sum24
    rw [sum6_mu2_left, sum6_mu2_left, sum6_mu2_left, sum6_mu2_left,
        sum6_mu2_right, sum6_mu2_right, sum6_mu2_right, sum6_mu2_right]
    rw [mod_sub_add_sub,
        mod_sub_sub_sub A.mod (A.mu2 (symL3 A a b c) d),
        mod_sub_sub_sub A.mod (A.mu2 (symL3 A a c d) b)]
    unfold symL2 RModule.sub
    rw [← A.mod.add_assoc]
  have h3_eq : sum24 A.mod f3 a b c d =
      sum24 A.mod (fun p q r s => A.mu3 r (A.mu2 p q) s) a b c d :=
    sum24_cyc3 A.mod (fun p q r s => A.mu3 r (A.mu2 p q) s) a b c d
  have h4_eq : sum24 A.mod f4 a b c d =
      sum24 A.mod (fun p q r s => A.mu3 r s (A.mu2 p q)) a b c d :=
    sum24_swapPairs A.mod (fun p q r s => A.mu3 r s (A.mu2 p q)) a b c d
  have h234 :
      A.mod.add
        (A.mod.sub (sum24 A.mod f2 a b c d) (sum24 A.mod f3 a b c d))
        (sum24 A.mod f4 a b c d) =
      A.mod.add
        (A.mod.add
          (A.mod.add
            (A.mod.add
              (A.mod.sub (symL3 A (symL2 A a b) c d) (symL3 A (symL2 A a c) b d))
              (symL3 A (symL2 A a d) b c))
            (symL3 A (symL2 A b c) a d))
          (A.mod.neg (symL3 A (symL2 A b d) a c)))
        (symL3 A (symL2 A c d) a b) := by
    rw [h3_eq, h4_eq, sum24_eq_sum22, sum24_eq_sum22, sum24_eq_sum22, sum22_combine3]
    dsimp only [f2]
    simp only [pair4_mu3_combine]
  have hclean :
      ∀ s1 s2 s3 s4 s5 : A.mod.Carrier,
        A.mod.sub (A.mod.add s1 s5) (A.mod.add (A.mod.sub s2 s3) s4) =
        A.mod.add (A.mod.add (A.mod.add (A.mod.sub s1 s2) s3) (A.mod.neg s4)) s5 := by
    intro s1 s2 s3 s4 s5
    unfold RModule.sub
    rw [mod_neg_add, mod_neg_add, mod_neg_neg]
    rw [mod_add_4 A.mod s1 s5 (A.mod.add (A.mod.neg s2) s3) (A.mod.neg s4)]
    rw [← A.mod.add_assoc s1 (A.mod.neg s2) s3]
    rw [A.mod.add_comm s5 (A.mod.neg s4), ← A.mod.add_assoc]
  rw [← h15, ← h234, hclean]
  exact hst

private theorem sym_functor_part1 {R : Type} (cR : CommRingData R) (A : A3Alg cR) :
    IsL3Structure A.mod (symL2 A) (symL3 A) ∧
    (∀ (B : A3Alg cR) (f : A3Hom A B),
      (∀ x y, f.toLinear.toFun (symL2 A x y) = symL2 B (f.toLinear.toFun x) (f.toLinear.toFun y)) ∧
      (∀ x y z,
        f.toLinear.toFun (symL3 A x y z) =
          symL3 B (f.toLinear.toFun x) (f.toLinear.toFun y) (f.toLinear.toFun z))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨symL2_add_left A, symL2_add_right A, symL2_smul_left A, symL2_smul_right A,
      symL2_self A, symL2_jacobi A, symL3_add_1 A, symL3_add_2 A, symL3_add_3 A,
      symL3_smul_1 A, symL3_smul_2 A, symL3_smul_3 A, symL3_alt_12 A, symL3_alt_23 A,
      symL3_homotopy_jacobi4 A⟩
  · intro B f
    refine ⟨?_, ?_⟩
    · intro x y
      unfold symL2
      rw [lin_map_sub, f.map_mu2, f.map_mu2]
    · intro x y z
      unfold symL3
      rw [f.toLinear.map_add, f.toLinear.map_add,
          lin_map_sub, lin_map_sub, lin_map_sub,
          f.map_mu3, f.map_mu3, f.map_mu3, f.map_mu3, f.map_mu3, f.map_mu3]

/-! ### Part 2 & Part 3: Diagonal Comultiplication, Cocommutativity, Counitality, Coassociativity -/

private theorem mixed_symL2_rev {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    {f : A3Hom A C} {g : A3Hom B C} (hM : SatisfiesMixedRelations f g)
    (a : A.mod.Carrier) (b : B.mod.Carrier) :
    symL2 C (g.toLinear.toFun b) (f.toLinear.toFun a) = C.mod.zero := by
  rw [symL2_skew, hM.1 a b, mod_neg_zero]

private theorem mixed_symL3_121 {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    {f : A3Hom A C} {g : A3Hom B C} (hM : SatisfiesMixedRelations f g)
    (a1 a2 : A.mod.Carrier) (b : B.mod.Carrier) :
    symL3 C (f.toLinear.toFun a1) (g.toLinear.toFun b) (f.toLinear.toFun a2) = C.mod.zero := by
  rw [symL3_swap23, hM.2.1 a1 a2 b, mod_neg_zero]

private theorem mixed_symL3_211 {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    {f : A3Hom A C} {g : A3Hom B C} (hM : SatisfiesMixedRelations f g)
    (a1 a2 : A.mod.Carrier) (b : B.mod.Carrier) :
    symL3 C (g.toLinear.toFun b) (f.toLinear.toFun a1) (f.toLinear.toFun a2) = C.mod.zero := by
  rw [symL3_swap12, mixed_symL3_121 hM a1 a2 b, mod_neg_zero]

private theorem mixed_symL3_212 {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    {f : A3Hom A C} {g : A3Hom B C} (hM : SatisfiesMixedRelations f g)
    (a : A.mod.Carrier) (b1 b2 : B.mod.Carrier) :
    symL3 C (g.toLinear.toFun b1) (f.toLinear.toFun a) (g.toLinear.toFun b2) = C.mod.zero := by
  rw [symL3_swap12, hM.2.2 a b1 b2, mod_neg_zero]

private theorem mixed_symL3_221 {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    {f : A3Hom A C} {g : A3Hom B C} (hM : SatisfiesMixedRelations f g)
    (a : A.mod.Carrier) (b1 b2 : B.mod.Carrier) :
    symL3 C (g.toLinear.toFun b1) (g.toLinear.toFun b2) (f.toLinear.toFun a) = C.mod.zero := by
  rw [symL3_swap23, mixed_symL3_212 hM a b1 b2, mod_neg_zero]

private theorem coalg_part2 {R : Type} (cR : CommRingData R)
    (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod)
    (P : A3Alg cR) (i1 i2 : A3Hom U P)
    (hU : IsUniversalEnvelopingA3 L U eta)
    (hP : IsBoxProduct U U P i1 i2) :
    ∃ Delta : A3Hom U P,
      (∀ x,
        Delta.toLinear.toFun (eta.toFun x) =
          P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) ∧
      (∀ Delta' : A3Hom U P,
        (∀ x,
          Delta'.toLinear.toFun (eta.toFun x) =
            P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) →
        ∀ u, Delta'.toLinear.toFun u = Delta.toLinear.toFun u) ∧
      (∀ (tau : A3Hom P P),
        (∀ u, tau.toLinear.toFun (i1.toLinear.toFun u) = i2.toLinear.toFun u) →
        (∀ u, tau.toLinear.toFun (i2.toLinear.toFun u) = i1.toLinear.toFun u) →
        ∀ u, (A3Hom.comp tau Delta).toLinear.toFun u = Delta.toLinear.toFun u) ∧
      (∀ (pi1 pi2 : A3Hom P U),
        (∀ u, pi1.toLinear.toFun (i1.toLinear.toFun u) = u) →
        (∀ u, pi1.toLinear.toFun (i2.toLinear.toFun u) = U.mod.zero) →
        (∀ u, pi2.toLinear.toFun (i1.toLinear.toFun u) = U.mod.zero) →
        (∀ u, pi2.toLinear.toFun (i2.toLinear.toFun u) = u) →
        (∀ u, (A3Hom.comp pi1 Delta).toLinear.toFun u = (A3Hom.id U).toLinear.toFun u) ∧
        (∀ u, (A3Hom.comp pi2 Delta).toLinear.toFun u = (A3Hom.id U).toLinear.toFun u)) := by
  let diagLin : RLinearMap L.mod P.mod :=
    { toFun := fun x => P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))
      map_add := fun x y => by
        rw [eta.map_add, i1.toLinear.map_add, i2.toLinear.map_add, mod_add_4]
      map_smul := fun r x => by
        rw [eta.map_smul, i1.toLinear.map_smul, i2.toLinear.map_smul, P.mod.smul_add] }
  have hdiag : IsL3HomToSym L P diagLin := by
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp only [diagLin]
      rw [hU.1.1 x y, (sym_functor_part1 cR U).2 P i1 |>.1, (sym_functor_part1 cR U).2 P i2 |>.1]
      rw [symL2_add_left, symL2_add_right, symL2_add_right,
          hP.1.1, mixed_symL2_rev hP.1, mod_add_zero, P.mod.zero_add]
    · intro x y z
      dsimp only [diagLin]
      rw [hU.1.2 x y z, (sym_functor_part1 cR U).2 P i1 |>.2, (sym_functor_part1 cR U).2 P i2 |>.2]
      rw [symL3_add_1, symL3_add_2, symL3_add_2, symL3_add_3, symL3_add_3, symL3_add_3, symL3_add_3]
      rw [hP.1.2.1, mixed_symL3_121 hP.1, hP.1.2.2,
          mixed_symL3_211 hP.1, mixed_symL3_212 hP.1, mixed_symL3_221 hP.1]
      rw [mod_add_zero, P.mod.zero_add, mod_add_zero, P.mod.zero_add, P.mod.zero_add]
  rcases hU.2 P diagLin hdiag with ⟨Delta, hDelta_eq, hDelta_uniq⟩
  refine ⟨Delta, hDelta_eq, hDelta_uniq, ?_, ?_⟩
  · intro tau htau1 htau2 u
    apply hDelta_uniq (A3Hom.comp tau Delta)
    intro x
    dsimp only [A3Hom.comp]
    rw [hDelta_eq x, tau.toLinear.map_add, htau1, htau2, P.mod.add_comm]
  · intro pi1 pi2 hpi11 hpi12 hpi21 hpi22
    rcases hU.2 U eta hU.1 with ⟨gId, _, hgId_uniq⟩
    have hid_eq : ∀ u, (A3Hom.id U).toLinear.toFun u = gId.toLinear.toFun u :=
      hgId_uniq (A3Hom.id U) (fun _ => rfl)
    refine ⟨?_, ?_⟩
    · intro u
      rw [hid_eq u]
      apply hgId_uniq (A3Hom.comp pi1 Delta)
      intro x
      dsimp only [A3Hom.comp]
      rw [hDelta_eq x, pi1.toLinear.map_add, hpi11, hpi12, mod_add_zero]
    · intro u
      rw [hid_eq u]
      apply hgId_uniq (A3Hom.comp pi2 Delta)
      intro x
      dsimp only [A3Hom.comp]
      rw [hDelta_eq x, pi2.toLinear.map_add, hpi21, hpi22, U.mod.zero_add]

private theorem coassoc_part3 {R : Type} (cR : CommRingData R)
    (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod)
    (P : A3Alg cR) (i1 i2 : A3Hom U P)
    (P3 : A3Alg cR) (j1 j2 j3 : A3Hom U P3)
    (Delta : A3Hom U P) (j12 j23 dLeft dRight : A3Hom P P3)
    (hU : IsUniversalEnvelopingA3 L U eta)
    (_hP : IsBoxProduct U U P i1 i2)
    (_hP3 : IsTripleBoxProduct U U U P3 j1 j2 j3)
    (hDelta : ∀ x,
      Delta.toLinear.toFun (eta.toFun x) =
        P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x)))
    (hj12_1 : ∀ u, j12.toLinear.toFun (i1.toLinear.toFun u) = j1.toLinear.toFun u)
    (hj12_2 : ∀ u, j12.toLinear.toFun (i2.toLinear.toFun u) = j2.toLinear.toFun u)
    (hj23_1 : ∀ u, j23.toLinear.toFun (i1.toLinear.toFun u) = j2.toLinear.toFun u)
    (hj23_2 : ∀ u, j23.toLinear.toFun (i2.toLinear.toFun u) = j3.toLinear.toFun u)
    (hdL1 : ∀ u, dLeft.toLinear.toFun (i1.toLinear.toFun u) =
      (A3Hom.comp j12 Delta).toLinear.toFun u)
    (hdL2 : ∀ u, dLeft.toLinear.toFun (i2.toLinear.toFun u) = j3.toLinear.toFun u)
    (hdR1 : ∀ u, dRight.toLinear.toFun (i1.toLinear.toFun u) = j1.toLinear.toFun u)
    (hdR2 : ∀ u, dRight.toLinear.toFun (i2.toLinear.toFun u) =
      (A3Hom.comp j23 Delta).toLinear.toFun u) :
    ∀ u, (A3Hom.comp dLeft Delta).toLinear.toFun u =
         (A3Hom.comp dRight Delta).toLinear.toFun u := by
  let fL : A3Hom U P3 := A3Hom.comp dLeft Delta
  let fR : A3Hom U P3 := A3Hom.comp dRight Delta
  let fLin : RLinearMap L.mod P3.mod :=
    { toFun := fun x => fL.toLinear.toFun (eta.toFun x)
      map_add := fun x y => by rw [eta.map_add, fL.toLinear.map_add]
      map_smul := fun r x => by rw [eta.map_smul, fL.toLinear.map_smul] }
  have hfLin : IsL3HomToSym L P3 fLin := by
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp only [fLin]
      rw [hU.1.1 x y, (sym_functor_part1 cR U).2 P3 fL |>.1]
    · intro x y z
      dsimp only [fLin]
      rw [hU.1.2 x y z, (sym_functor_part1 cR U).2 P3 fL |>.2]
  rcases hU.2 P3 fLin hfLin with ⟨g, _, hg_uniq⟩
  have h1 : ∀ u, fL.toLinear.toFun u = g.toLinear.toFun u :=
    hg_uniq fL (fun _ => rfl)
  have h2 : ∀ u, fR.toLinear.toFun u = g.toLinear.toFun u := by
    apply hg_uniq fR
    intro x
    dsimp only [fLin, fL, fR, A3Hom.comp]
    rw [hDelta x, dLeft.toLinear.map_add, dRight.toLinear.map_add,
        hdL1, hdL2, hdR1, hdR2]
    dsimp only [A3Hom.comp]
    rw [hDelta x, j12.toLinear.map_add, j23.toLinear.map_add,
        hj12_1, hj12_2, hj23_1, hj23_2, P3.mod.add_assoc]
  intro u
  rw [h1 u, h2 u]

/-! ### Part 4: Obstruction at $m \ge 3$ ($A \Box B \not\cong A \otimes B$) -/

private abbrev z5Mod : RModule ringInt where
  Carrier := Int × Int × Int × Int × Int
  zero := (0, 0, 0, 0, 0)
  add := fun u v =>
    (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2 + v.2.2.2.2)
  neg := fun u => (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2.1, -u.2.2.2.2)
  smul := fun r u =>
    (r * u.1, r * u.2.1, r * u.2.2.1, r * u.2.2.2.1, r * u.2.2.2.2)
  add_assoc := fun u v w => by simp only [Int.add_assoc]
  zero_add := fun u => by simp only [Int.zero_add]
  add_comm := fun u v => by simp only [Int.add_comm]
  add_left_neg := fun u => by simp only [Int.add_left_neg]
  smul_add := fun r u v => by simp only [Int.mul_add]
  add_smul := fun r s u => by simp only [Int.add_mul]
  mul_smul := fun r s u => by simp only [Int.mul_assoc]
  one_smul := fun u => by simp only [Int.one_mul]

private abbrev witnessC : A3Alg ringInt where
  mod := z5Mod
  mu2 := fun _ _ => (0, 0, 0, 0, 0)
  mu3 := fun x y z =>
    (0, 0, x.1 * y.1 * z.2.1, x.1 * y.2.1 * z.1, x.2.1 * y.1 * z.1)
  mu2_add_left := fun _ _ _ => rfl
  mu2_add_right := fun _ _ _ => rfl
  mu2_smul_left := fun r _ _ => by simp only [Int.mul_zero]
  mu2_smul_right := fun r _ _ => by simp only [Int.mul_zero]
  mu3_add_1 := fun x y z w => by
    simp only [Int.add_zero, Int.add_mul]
  mu3_add_2 := fun x y z w => by
    simp only [Int.add_zero, Int.mul_add, Int.add_mul]
  mu3_add_3 := fun x y z w => by
    simp only [Int.add_zero, Int.mul_add]
  mu3_smul_1 := fun r x y z => by
    simp only [Int.mul_zero, Int.mul_assoc]
  mu3_smul_2 := fun r x y z => by
    have h1 : ∀ a b c : Int, a * (r * b) * c = r * (a * b * c) := fun a b c => by
      rw [← Int.mul_assoc, Int.mul_comm a r, Int.mul_assoc r a b, Int.mul_assoc]
    simp only [Int.mul_zero, h1]
  mu3_smul_3 := fun r x y z => by
    have h1 : ∀ a b c : Int, a * b * (r * c) = r * (a * b * c) := fun a b c => by
      rw [Int.mul_comm r c, ← Int.mul_assoc, Int.mul_comm (a * b * c) r]
    simp only [Int.mul_zero, h1]
  mu2_assoc := fun _ _ _ => rfl
  stasheff4 := fun _ _ _ _ => by
    unfold RModule.sub
    simp only [Int.mul_zero, Int.zero_mul, Int.neg_zero, Int.add_zero]

private theorem witnessC_symL2_zero (x y : witnessC.mod.Carrier) :
    symL2 witnessC x y = witnessC.mod.zero := rfl

private theorem witnessC_symL3_zero (x y z : witnessC.mod.Carrier) :
    symL3 witnessC x y z = witnessC.mod.zero := by
  unfold symL3 RModule.sub
  have hc : ∀ a1 a2 b1 b2 c1 c2 : Int,
      ((a1 * b1 * c2 + -(a1 * c1 * b2)) + (b1 * c1 * a2 + -(b1 * a1 * c2))) +
        (c1 * a1 * b2 + -(c1 * b1 * a2)) = 0 := by
    intro a1 a2 b1 b2 c1 c2
    have e1 : b1 * a1 * c2 = a1 * b1 * c2 := by rw [Int.mul_comm b1 a1]
    have e2 : c1 * a1 * b2 = a1 * c1 * b2 := by rw [Int.mul_comm c1 a1]
    have e3 : c1 * b1 * a2 = b1 * c1 * a2 := by rw [Int.mul_comm c1 b1]
    rw [e1, e2, e3]
    omega
  have hd : ∀ a1 a2 b1 b2 c1 c2 : Int,
      ((a1 * b2 * c1 + -(a1 * c2 * b1)) + (b1 * c2 * a1 + -(b1 * a2 * c1))) +
        (c1 * a2 * b1 + -(c1 * b2 * a1)) = 0 := by
    intro a1 a2 b1 b2 c1 c2
    have e1 : c1 * b2 * a1 = a1 * b2 * c1 := by
      rw [Int.mul_assoc, Int.mul_comm b2 a1, ← Int.mul_assoc, Int.mul_comm c1 a1,
          Int.mul_assoc, Int.mul_comm c1 b2, ← Int.mul_assoc]
    have e2 : b1 * c2 * a1 = a1 * c2 * b1 := by
      rw [Int.mul_assoc, Int.mul_comm c2 a1, ← Int.mul_assoc, Int.mul_comm b1 a1,
          Int.mul_assoc, Int.mul_comm b1 c2, ← Int.mul_assoc]
    have e3 : c1 * a2 * b1 = b1 * a2 * c1 := by
      rw [Int.mul_assoc, Int.mul_comm a2 b1, ← Int.mul_assoc, Int.mul_comm c1 b1,
          Int.mul_assoc, Int.mul_comm c1 a2, ← Int.mul_assoc]
    rw [e1, e2, e3]
    omega
  have he : ∀ a1 a2 b1 b2 c1 c2 : Int,
      ((a2 * b1 * c1 + -(a2 * c1 * b1)) + (b2 * c1 * a1 + -(b2 * a1 * c1))) +
        (c2 * a1 * b1 + -(c2 * b1 * a1)) = 0 := by
    intro a1 a2 b1 b2 c1 c2
    have e1 : a2 * c1 * b1 = a2 * b1 * c1 := by rw [Int.mul_assoc, Int.mul_comm c1 b1, ← Int.mul_assoc]
    have e2 : b2 * a1 * c1 = b2 * c1 * a1 := by rw [Int.mul_assoc, Int.mul_comm a1 c1, ← Int.mul_assoc]
    have e3 : c2 * b1 * a1 = c2 * a1 * b1 := by rw [Int.mul_assoc, Int.mul_comm b1 a1, ← Int.mul_assoc]
    rw [e1, e2, e3]
    omega
  change ((((0 + -0) + (0 + -0)) + (0 + -0)), (((0 + -0) + (0 + -0)) + (0 + -0)),
    ((x.1 * y.1 * z.2.1 + -(x.1 * z.1 * y.2.1)) + (y.1 * z.1 * x.2.1 + -(y.1 * x.1 * z.2.1))) +
      (z.1 * x.1 * y.2.1 + -(z.1 * y.1 * x.2.1)),
    ((x.1 * y.2.1 * z.1 + -(x.1 * z.2.1 * y.1)) + (y.1 * z.2.1 * x.1 + -(y.1 * x.2.1 * z.1))) +
      (z.1 * x.2.1 * y.1 + -(z.1 * y.2.1 * x.1)),
    ((x.2.1 * y.1 * z.1 + -(x.2.1 * z.1 * y.1)) + (y.2.1 * z.1 * x.1 + -(y.2.1 * x.1 * z.1))) +
      (z.2.1 * x.1 * y.1 + -(z.2.1 * y.1 * x.1))) = (0, 0, 0, 0, 0)
  rw [hc x.1 x.2.1 y.1 y.2.1 z.1 z.2.1,
      hd x.1 x.2.1 y.1 y.2.1 z.1 z.2.1,
      he x.1 x.2.1 y.1 y.2.1 z.1 z.2.1]
  rfl

private def witnessIn1 : A3Hom trivA3Z witnessC where
  toLinear :=
    { toFun := fun a => (a, 0, 0, 0, 0)
      map_add := fun a b => by simp only [Int.add_zero]
      map_smul := fun r a => by simp only [Int.mul_zero] }
  map_mu2 := fun _ _ => rfl
  map_mu3 := fun _ _ _ => by simp only [Int.mul_zero, Int.zero_mul]

private def witnessIn2 : A3Hom trivA3Z witnessC where
  toLinear :=
    { toFun := fun b => (0, b, 0, 0, 0)
      map_add := fun a b => by simp only [Int.add_zero]
      map_smul := fun r a => by simp only [Int.mul_zero] }
  map_mu2 := fun _ _ => rfl
  map_mu3 := fun _ _ _ => by simp only [Int.mul_zero, Int.zero_mul]

/-! #### Elementary linear dependence: $n + 1$ vectors in $\mathbb{Z}^n$ are linearly dependent -/

private theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih, Int.mul_add]

private theorem sumFin_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih, Int.add_mul]

private theorem sumFin_congr (n : Nat) {f g : Nat → Int} (h : ∀ i, i ≤ n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl (n + 1))]

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih]
    rfl

private theorem find_nonzero_or_all_zero (m : Nat) (f : Nat → Int) :
    (∀ i, i ≤ m → f i = 0) ∨ (∃ k, k ≤ m ∧ f k ≠ 0) := by
  induction m with
  | zero =>
    by_cases h0 : f 0 = 0
    · left
      intro i hi
      have : i = 0 := Nat.le_zero.mp hi
      rw [this]
      exact h0
    · exact Or.inr ⟨0, Nat.le_refl 0, h0⟩
  | succ m ih =>
    cases ih with
    | inr hex =>
      rcases hex with ⟨k, hk, hfk⟩
      exact Or.inr ⟨k, Nat.le_succ_of_le hk, hfk⟩
    | inl hall =>
      by_cases hm : f (m + 1) = 0
      · left
        intro i hi
        by_cases heq : i = m + 1
        · rw [heq]; exact hm
        · exact hall i (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hi heq))
      · exact Or.inr ⟨m + 1, Nat.le_refl (m + 1), hm⟩

private def swapIdx (a b i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

private theorem swapIdx_invol (a b i : Nat) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : b = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem swapIdx_le {n a b i : Nat} (ha : a ≤ n) (hb : b ≤ n) (hi : i ≤ n) :
    swapIdx a b i ≤ n := by
  unfold swapIdx
  by_cases h1 : i = a
  · simp [h1, hb]
  · by_cases h2 : i = b
    · rw [if_neg h1, if_pos h2]; exact ha
    · rw [if_neg h1, if_neg h2]; exact hi

private theorem sumFin_swap_last (n k : Nat) (hk : k ≤ n) (f : Nat → Int) :
    sumFin n (fun i => f (swapIdx k n i)) = sumFin n f := by
  by_cases hkn : k = n
  · subst hkn
    apply sumFin_congr
    intro i _
    unfold swapIdx
    by_cases h : i = k <;> simp [h]
  · have hlt : k < n := Nat.lt_of_le_of_ne hk hkn
    have hsplit : ∀ m, m < n →
        sumFin m (fun i => f (swapIdx k n i)) =
          sumFin m f + if k ≤ m then f n - f k else 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        unfold sumFin swapIdx
        by_cases hk0 : k = 0
        · subst hk0; simp; omega
        · have h0k : (0 : Nat) ≠ k := fun h => hk0 h.symm
          have h0n : (0 : Nat) ≠ n := fun h => by omega
          have hnot : ¬ (k ≤ 0) := by omega
          simp [h0k, h0n, hnot]
      | succ m ih =>
        intro hm
        unfold sumFin
        rw [ih (Nat.lt_of_succ_lt hm)]
        unfold swapIdx
        by_cases hmk : m + 1 = k
        · subst hmk
          have h1 : ¬ (m + 1 ≤ m) := by omega
          simp [h1]; omega
        · have hmn : m + 1 ≠ n := by omega
          simp only [hmk, hmn, ite_false]
          by_cases hkm : k ≤ m
          · have hkm1 : k ≤ m + 1 := Nat.le_succ_of_le hkm
            simp [hkm, hkm1]; omega
          · have hkm1 : ¬ (k ≤ m + 1) := by omega
            simp [hkm, hkm1]
    cases n with
    | zero => omega
    | succ m =>
      unfold sumFin
      rw [hsplit m (Nat.lt_succ_self m)]
      have hkm : k ≤ m := by omega
      have hmn : m + 1 ≠ k := by omega
      unfold swapIdx
      simp [hkm, hmn]
      omega

private theorem lin_dep_int :
    ∀ (n : Nat) (v : Nat → Nat → Int),
      ∃ c : Nat → Int,
        (∃ i, i ≤ n ∧ c i ≠ 0) ∧
        (∀ j, j < n → sumFin n (fun i => c i * v i j) = 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ => 1, ⟨0, Nat.le_refl 0, by decide⟩, fun j hj => by omega⟩
  | succ n ih =>
    intro v
    cases find_nonzero_or_all_zero (n + 1) (fun i => v i n) with
    | inl hall =>
      rcases ih v with ⟨c, ⟨i0, hi0, hc0⟩, hsum⟩
      let c' : Nat → Int := fun i => if i = n + 1 then 0 else c i
      refine ⟨c', ⟨i0, Nat.le_succ_of_le hi0, ?_⟩, ?_⟩
      · have : i0 ≠ n + 1 := by omega
        simp [c', this, hc0]
      · intro j hj
        unfold sumFin
        dsimp only
        have hlast : c' (n + 1) * v (n + 1) j = 0 := by simp [c']
        rw [hlast, Int.add_zero]
        have hcongr : sumFin n (fun i => c' i * v i j) = sumFin n (fun i => c i * v i j) := by
          apply sumFin_congr
          intro i hi
          have : i ≠ n + 1 := by omega
          simp [c', this]
        rw [hcongr]
        by_cases hjn : j = n
        · rw [hjn]
          rw [sumFin_congr n (fun i hi => by rw [hall i (Nat.le_succ_of_le hi), Int.mul_zero])]
          exact sumFin_zero n
        · exact hsum j (by omega)
    | inr hex =>
      rcases hex with ⟨k, hk, hvk⟩
      let v' : Nat → Nat → Int := fun i j => v (swapIdx k (n + 1) i) j
      have hv'_last : v' (n + 1) n ≠ 0 := by
        dsimp only [v', swapIdx]
        by_cases hkn : n + 1 = k
        · rw [if_pos hkn]; rw [← hkn] at hvk; exact hvk
        · rw [if_neg hkn, if_pos rfl]; exact hvk
      let w : Nat → Nat → Int := fun i j => v' (n + 1) n * v' i j - v' i n * v' (n + 1) j
      rcases ih w with ⟨d, ⟨i0, hi0, hd0⟩, hwsum⟩
      let pivot : Int := v' (n + 1) n
      let c' : Nat → Int := fun i =>
        if i = n + 1 then - sumFin n (fun m => d m * v' m n) else d i * pivot
      let c : Nat → Int := fun i => c' (swapIdx k (n + 1) i)
      refine ⟨c, ?_, ?_⟩
      · refine ⟨swapIdx k (n + 1) i0, swapIdx_le hk (Nat.le_refl (n + 1)) (Nat.le_succ_of_le hi0), ?_⟩
        dsimp only [c]
        rw [swapIdx_invol]
        have hne : i0 ≠ n + 1 := by omega
        simp only [c', hne, ite_false]
        exact Int.mul_ne_zero hd0 hv'_last
      · intro j hj
        have hreidx : sumFin (n + 1) (fun i => c i * v i j) =
            sumFin (n + 1) (fun i => c' i * v' i j) := by
          have := sumFin_swap_last (n + 1) k hk (fun i => c i * v i j)
          rw [← this]
          apply sumFin_congr
          intro i _
          dsimp only [c, v']
          rw [swapIdx_invol]
        rw [hreidx]
        unfold sumFin
        dsimp only
        have hcongr : sumFin n (fun i => c' i * v' i j) =
            sumFin n (fun i => d i * (pivot * v' i j)) := by
          apply sumFin_congr
          intro i hi
          have : i ≠ n + 1 := by omega
          simp only [c', this, ite_false]
          rw [Int.mul_assoc]
        rw [hcongr]
        have hlast : c' (n + 1) * v' (n + 1) j =
            - (sumFin n (fun m => d m * (v' m n * v' (n + 1) j))) := by
          simp only [c', ite_true, Int.neg_mul]
          congr 1
          rw [← sumFin_mul_right]
          apply sumFin_congr
          intro m _
          rw [Int.mul_assoc]
        rw [hlast]
        by_cases hjn : j = n
        · rw [hjn]
          have heq : sumFin n (fun i => d i * (pivot * v' i n)) =
              sumFin n (fun m => d m * (v' m n * v' (n + 1) n)) := by
            apply sumFin_congr
            intro m _
            dsimp only [pivot]
            rw [Int.mul_comm (v' (n + 1) n) (v' m n)]
          rw [heq, Int.add_right_neg]
        · have hjlt : j < n := by omega
          have hw0 : sumFin n (fun i => d i * w i j) = 0 := hwsum j hjlt
          have hexp : sumFin n (fun i => d i * w i j) =
              sumFin n (fun i => d i * (pivot * v' i j)) +
                - sumFin n (fun m => d m * (v' m n * v' (n + 1) j)) := by
            have hneg : - sumFin n (fun m => d m * (v' m n * v' (n + 1) j)) =
                sumFin n (fun m => - (d m * (v' m n * v' (n + 1) j))) := by
              have h1 := sumFin_mul_left n (-1) (fun m => d m * (v' m n * v' (n + 1) j))
              rw [Int.neg_one_mul] at h1
              rw [← h1]
              apply sumFin_congr
              intro m _
              rw [Int.neg_one_mul]
            rw [hneg, ← sumFin_add]
            apply sumFin_congr
            intro m _
            dsimp only [w, pivot]
            rw [Int.mul_sub]
            omega
          rw [← hexp]
          exact hw0

private theorem dep5_in_z4 (w1 w2 w3 w4 w5 : z4Mod.Carrier) :
    ∃ c1 c2 c3 c4 c5 : Int,
      ¬ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0) ∧
      z4Mod.add
        (z4Mod.add
          (z4Mod.add
            (z4Mod.add (z4Mod.smul c1 w1) (z4Mod.smul c2 w2))
            (z4Mod.smul c3 w3))
          (z4Mod.smul c4 w4))
        (z4Mod.smul c5 w5) = z4Mod.zero := by
  let vec : Nat → z4Mod.Carrier
    | 0 => w1
    | 1 => w2
    | 2 => w3
    | 3 => w4
    | _ => w5
  let coord (u : z4Mod.Carrier) : Nat → Int
    | 0 => u.1
    | 1 => u.2.1
    | 2 => u.2.2.1
    | _ => u.2.2.2
  rcases lin_dep_int 4 (fun i j => coord (vec i) j) with ⟨c, ⟨i0, hi0, hc0⟩, hsum⟩
  refine ⟨c 0, c 1, c 2, c 3, c 4, ?_, ?_⟩
  · intro ⟨h0, h1, h2, h3, h4⟩
    have : c i0 = 0 := by
      match i0, hi0 with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
      | 4, _ => exact h4
      | n + 5, h => omega
    exact hc0 this
  · have h0 := hsum 0 (by decide)
    have h1 := hsum 1 (by decide)
    have h2 := hsum 2 (by decide)
    have h3 := hsum 3 (by decide)
    simp only [sumFin, coord, vec] at h0 h1 h2 h3
    change ((((c 0 * w1.1 + c 1 * w2.1) + c 2 * w3.1) + c 3 * w4.1) + c 4 * w5.1,
            (((c 0 * w1.2.1 + c 1 * w2.2.1) + c 2 * w3.2.1) + c 3 * w4.2.1) + c 4 * w5.2.1,
            (((c 0 * w1.2.2.1 + c 1 * w2.2.2.1) + c 2 * w3.2.2.1) + c 3 * w4.2.2.1) + c 4 * w5.2.2.1,
            (((c 0 * w1.2.2.2 + c 1 * w2.2.2.2) + c 2 * w3.2.2.2) + c 3 * w4.2.2.2) + c 4 * w5.2.2.2) =
           (0, 0, 0, 0)
    rw [h0, h1, h2, h3]

private theorem obstruction_part4 (P : A3Alg ringInt) (i1 i2 : A3Hom trivA3Z P)
    (hP : IsBoxProduct trivA3Z trivA3Z P i1 i2) :
    (∀ c1 c2 c3 c4 c5 : Int,
      P.mod.add
        (P.mod.add
          (P.mod.add
            (P.mod.add
              (P.mod.smul c1 (i1.toLinear.toFun 1))
              (P.mod.smul c2 (i2.toLinear.toFun 1)))
            (P.mod.smul c3 (P.mu3 (i1.toLinear.toFun 1) (i1.toLinear.toFun 1) (i2.toLinear.toFun 1))))
          (P.mod.smul c4 (P.mu3 (i1.toLinear.toFun 1) (i2.toLinear.toFun 1) (i1.toLinear.toFun 1))))
        (P.mod.smul c5 (P.mu3 (i2.toLinear.toFun 1) (i1.toLinear.toFun 1) (i1.toLinear.toFun 1)))
        = P.mod.zero →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0) ∧
    (¬ ∃ (emb : RLinearMap P.mod z4Mod),
      ∀ x y, emb.toFun x = emb.toFun y → x = y) := by
  have hmix : SatisfiesMixedRelations witnessIn1 witnessIn2 :=
    ⟨fun _ _ => witnessC_symL2_zero _ _,
     fun _ _ _ => witnessC_symL3_zero _ _ _,
     fun _ _ _ => witnessC_symL3_zero _ _ _⟩
  rcases hP.2 witnessC witnessIn1 witnessIn2 hmix with ⟨h, ⟨hh1, hh2⟩, _⟩
  have hlinindep : ∀ c1 c2 c3 c4 c5 : Int,
      P.mod.add
        (P.mod.add
          (P.mod.add
            (P.mod.add
              (P.mod.smul c1 (i1.toLinear.toFun 1))
              (P.mod.smul c2 (i2.toLinear.toFun 1)))
            (P.mod.smul c3 (P.mu3 (i1.toLinear.toFun 1) (i1.toLinear.toFun 1) (i2.toLinear.toFun 1))))
          (P.mod.smul c4 (P.mu3 (i1.toLinear.toFun 1) (i2.toLinear.toFun 1) (i1.toLinear.toFun 1))))
        (P.mod.smul c5 (P.mu3 (i2.toLinear.toFun 1) (i1.toLinear.toFun 1) (i1.toLinear.toFun 1)))
        = P.mod.zero →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 := by
    intro c1 c2 c3 c4 c5 hzero
    have hmap := congrArg h.toLinear.toFun hzero
    rw [lin_map_zero, h.toLinear.map_add, h.toLinear.map_add, h.toLinear.map_add, h.toLinear.map_add,
        h.toLinear.map_smul, h.toLinear.map_smul, h.toLinear.map_smul, h.toLinear.map_smul,
        h.toLinear.map_smul, h.map_mu3, h.map_mu3, h.map_mu3, hh1 1, hh2 1] at hmap
    change ((((c1 * 1 + c2 * 0) + c3 * 0) + c4 * 0) + c5 * 0,
            (((c1 * 0 + c2 * 1) + c3 * 0) + c4 * 0) + c5 * 0,
            (((c1 * 0 + c2 * 0) + c3 * (1 * 1 * 1)) + c4 * (1 * 0 * 1)) + c5 * (0 * 1 * 1),
            (((c1 * 0 + c2 * 0) + c3 * (1 * 0 * 1)) + c4 * (1 * 1 * 1)) + c5 * (0 * 1 * 1),
            (((c1 * 0 + c2 * 0) + c3 * (0 * 1 * 1)) + c4 * (0 * 0 * 1)) + c5 * (1 * 1 * 1)) =
           (0, 0, 0, 0, 0) at hmap
    simp only [Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at hmap
    have e1 : c1 = 0 := congrArg Prod.fst hmap
    have e2 : c2 = 0 := congrArg (fun p => p.2.1) hmap
    have e3 : c3 = 0 := congrArg (fun p => p.2.2.1) hmap
    have e4 : c4 = 0 := congrArg (fun p => p.2.2.2.1) hmap
    have e5 : c5 = 0 := congrArg (fun p => p.2.2.2.2) hmap
    exact ⟨e1, e2, e3, e4, e5⟩
  refine ⟨hlinindep, ?_⟩
  rintro ⟨emb, hinj⟩
  let v1 := i1.toLinear.toFun 1
  let v2 := i2.toLinear.toFun 1
  let v3 := P.mu3 v1 v1 v2
  let v4 := P.mu3 v1 v2 v1
  let v5 := P.mu3 v2 v1 v1
  rcases dep5_in_z4 (emb.toFun v1) (emb.toFun v2) (emb.toFun v3) (emb.toFun v4) (emb.toFun v5) with
    ⟨c1, c2, c3, c4, c5, hnotall, hw0⟩
  let comb :=
    P.mod.add
      (P.mod.add
        (P.mod.add
          (P.mod.add (P.mod.smul c1 v1) (P.mod.smul c2 v2))
          (P.mod.smul c3 v3))
        (P.mod.smul c4 v4))
      (P.mod.smul c5 v5)
  have hemb : emb.toFun comb = emb.toFun P.mod.zero := by
    rw [lin_map_zero]
    dsimp only [comb]
    rw [emb.map_add, emb.map_add, emb.map_add, emb.map_add,
        emb.map_smul, emb.map_smul, emb.map_smul, emb.map_smul, emb.map_smul]
    exact hw0
  have hcomb0 : comb = P.mod.zero := hinj comb P.mod.zero hemb
  exact hnotall (hlinindep c1 c2 c3 c4 c5 hcomb0)

/-! ### Part 5: Positive Contrast at $m = 2$ ($\mathbb{Z}[t]$ Strict Bialgebra) -/

private def factInt : Nat → Int
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Int) * factInt n

private theorem factInt_pos (n : Nat) : 0 < factInt n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold factInt
    exact Int.mul_pos (by omega) ih

private theorem factInt_ne_zero (n : Nat) : factInt n ≠ 0 := by
  have := factInt_pos n
  omega

private theorem binom_gt_zero : ∀ n k, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    unfold binom
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
    rw [binom_gt_zero n k h1, binom_gt_zero n (k + 1) h2]
    rfl

private theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold binom
    rw [binom_self n, binom_gt_zero n (n + 1) (Nat.lt_succ_self n)]
    rfl

private theorem binom_fact : ∀ n k, k ≤ n →
    factInt k * factInt (n - k) * binom n k = factInt n
  | n, 0, _ => by
    unfold binom factInt
    rw [Nat.sub_zero, Int.one_mul, Int.mul_one]
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    have hk : k ≤ n := Nat.le_of_succ_le_succ h
    unfold binom
    rw [Int.mul_add]
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [hsub]
    have t1 : factInt (k + 1) * factInt (n - k) * binom n k =
        ((k + 1 : Nat) : Int) * factInt n := by
      have ih1 := binom_fact n k hk
      have hfk : factInt (k + 1) = ((k + 1 : Nat) : Int) * factInt k := rfl
      rw [hfk, Int.mul_assoc ((k + 1 : Nat) : Int) (factInt k),
          Int.mul_assoc ((k + 1 : Nat) : Int), ih1]
    have t2 : factInt (k + 1) * factInt (n - k) * binom n (k + 1) =
        ((n - k : Nat) : Int) * factInt n := by
      by_cases hkn : k = n
      · subst hkn
        rw [Nat.sub_self, binom_gt_zero k (k + 1) (Nat.lt_succ_self k), Int.mul_zero]
        simp
      · have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk hkn)
        have ih2 := binom_fact n (k + 1) hk1
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        rw [hnk]
        have hf : factInt (n - (k + 1) + 1) =
            ((n - (k + 1) + 1 : Nat) : Int) * factInt (n - (k + 1)) := rfl
        rw [hf]
        have hre : factInt (k + 1) * (((n - (k + 1) + 1 : Nat) : Int) * factInt (n - (k + 1))) *
            binom n (k + 1) =
            ((n - (k + 1) + 1 : Nat) : Int) *
              (factInt (k + 1) * factInt (n - (k + 1)) * binom n (k + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm (factInt (k + 1)) ((n - (k + 1) + 1 : Nat) : Int),
              Int.mul_assoc ((n - (k + 1) + 1 : Nat) : Int),
              Int.mul_assoc ((n - (k + 1) + 1 : Nat) : Int)]
        rw [hre, ih2]
    rw [t1, t2, ← Int.add_mul]
    have hsum : ((k + 1 : Nat) : Int) + ((n - k : Nat) : Int) = ((n + 1 : Nat) : Int) := by omega
    rw [hsum]
    rfl

private theorem binom_symm (i j : Nat) : binom (i + j) i = binom (i + j) j := by
  have h1 := binom_fact (i + j) i (Nat.le_add_right i j)
  have h2 := binom_fact (i + j) j (Nat.le_add_left j i)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [Int.mul_comm (factInt j) (factInt i)] at h2
  have hne : factInt i * factInt j ≠ 0 := Int.mul_ne_zero (factInt_ne_zero i) (factInt_ne_zero j)
  have heq : factInt i * factInt j * binom (i + j) i = factInt i * factInt j * binom (i + j) j := by
    rw [h1, h2]
  exact Int.eq_of_mul_eq_mul_left hne heq

private theorem binom_coassoc (i j k : Nat) :
    binom (i + j) i * binom (i + j + k) (i + j) =
    binom (j + k) j * binom (i + (j + k)) i := by
  have hne : factInt i * factInt j * factInt k ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (factInt_ne_zero i) (factInt_ne_zero j)) (factInt_ne_zero k)
  apply Int.eq_of_mul_eq_mul_left hne
  have hlhs : factInt i * factInt j * factInt k * (binom (i + j) i * binom (i + j + k) (i + j)) =
      factInt (i + j + k) := by
    have h1 := binom_fact (i + j) i (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 := binom_fact (i + j + k) (i + j) (Nat.le_add_right (i + j) k)
    rw [Nat.add_sub_cancel_left] at h2
    have hre : factInt i * factInt j * factInt k * (binom (i + j) i * binom (i + j + k) (i + j)) =
        (factInt i * factInt j * binom (i + j) i) * factInt k * binom (i + j + k) (i + j) := by
      rw [← Int.mul_assoc, Int.mul_assoc (factInt i * factInt j) (factInt k) (binom (i + j) i),
          Int.mul_comm (factInt k) (binom (i + j) i),
          ← Int.mul_assoc (factInt i * factInt j) (binom (i + j) i) (factInt k)]
    rw [hre, h1, h2]
  have hrhs : factInt i * factInt j * factInt k * (binom (j + k) j * binom (i + (j + k)) i) =
      factInt (i + j + k) := by
    have h1 := binom_fact (j + k) j (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 := binom_fact (i + (j + k)) i (Nat.le_add_right i (j + k))
    rw [Nat.add_sub_cancel_left] at h2
    have hre : factInt i * factInt j * factInt k * (binom (j + k) j * binom (i + (j + k)) i) =
        factInt i * (factInt j * factInt k * binom (j + k) j) * binom (i + (j + k)) i := by
      rw [Int.mul_assoc (factInt i) (factInt j) (factInt k),
          ← Int.mul_assoc,
          Int.mul_assoc (factInt i) (factInt j * factInt k) (binom (j + k) j)]
    rw [hre, h1, h2, Nat.add_assoc]
  rw [hlhs, hrhs]

private theorem sumFin_succ_shift (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih, Int.add_assoc]

private theorem sumFin_succ_eq (n : Nat) (f : Nat → Int) : sumFin (n + 1) f = sumFin n f + f (n + 1) := rfl

private theorem sumFin_delta (m target : Nat) (ht : target ≤ m) (f : Nat → Int) :
    sumFin m (fun k => if k = target then f k else 0) = f target := by
  induction m with
  | zero =>
    have : target = 0 := Nat.le_zero.mp ht
    subst this
    unfold sumFin
    simp
  | succ m ih =>
    rw [sumFin_succ_eq]
    by_cases heq : m + 1 = target
    · subst heq
      have hz : sumFin m (fun k => if k = m + 1 then f k else 0) = 0 := by
        rw [sumFin_congr m (fun k hk => if_neg (by omega))]
        exact sumFin_zero m
      rw [hz, if_pos rfl, Int.zero_add]
    · rw [if_neg heq, Int.add_zero]
      exact ih (by omega)

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
private theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
private theorem sumFin_zero_eq (f : Nat → Int) : sumFin 0 f = f 0 := rfl

private theorem vandermonde :
    ∀ k i j, k ≤ i + j →
      sumFin i (fun a => binom k a * binom (i + j - k) (i - a)) = binom (i + j) i := by
  intro k
  induction k with
  | zero =>
    intro i j _
    rw [Nat.sub_zero]
    cases i with
    | zero =>
      rw [sumFin_zero_eq, Nat.sub_zero, binom_zero_right, binom_zero_right, Int.one_mul]
    | succ i =>
      rw [sumFin_succ_shift]
      have htail : sumFin i (fun a => binom 0 (a + 1) * binom (i + 1 + j) (i + 1 - (a + 1))) = 0 := by
        rw [sumFin_congr i (fun a _ => by rw [binom_gt_zero 0 (a + 1) (Nat.zero_lt_succ a), Int.zero_mul])]
        exact sumFin_zero i
      rw [htail, Int.add_zero, Nat.sub_zero, binom_zero_right, Int.one_mul]
  | succ k ih =>
    intro i j hle
    cases i with
    | zero =>
      rw [sumFin_zero_eq, Nat.sub_zero, binom_zero_right, binom_zero_right, binom_zero_right, Int.one_mul]
    | succ i =>
      cases j with
      | zero =>
        rw [Nat.add_zero] at hle ⊢
        rw [binom_self (i + 1)]
        have hterm : ∀ a, a ≤ i + 1 →
            binom (k + 1) a * binom (i + 1 - (k + 1)) (i + 1 - a) =
              if a = k + 1 then (fun _ => (1 : Int)) a else 0 := by
          intro a ha
          by_cases heq : a = k + 1
          · subst heq
            rw [if_pos rfl, binom_self, binom_self, Int.one_mul]
          · rw [if_neg heq]
            by_cases hgt : k + 1 < a
            · rw [binom_gt_zero (k + 1) a hgt, Int.zero_mul]
            · have hlt : i + 1 - (k + 1) < i + 1 - a := by omega
              rw [binom_gt_zero (i + 1 - (k + 1)) (i + 1 - a) hlt, Int.mul_zero]
        rw [sumFin_congr (i + 1) hterm, sumFin_delta (i + 1) (k + 1) hle (fun _ => 1)]
      | succ j =>
        rw [sumFin_succ_shift]
        have hsplit : sumFin i (fun a =>
            binom (k + 1) (a + 1) * binom (i + 1 + (j + 1) - (k + 1)) (i + 1 - (a + 1))) =
            sumFin i (fun a => binom k a * binom (i + (j + 1) - k) (i - a)) +
            sumFin i (fun a => binom k (a + 1) * binom (i + 1 + j - k) (i + 1 - (a + 1))) := by
          rw [← sumFin_add]
          apply sumFin_congr
          intro a _
          rw [binom_succ_succ, Int.add_mul]
          have h1 : i + 1 + (j + 1) - (k + 1) = i + (j + 1) - k := by omega
          have h2 : i + 1 + (j + 1) - (k + 1) = i + 1 + j - k := by omega
          have h3 : i + 1 - (a + 1) = i - a := Nat.succ_sub_succ i a
          rw [h3]
          congr 1
          · rw [h1]
          · rw [h2]
        rw [hsplit]
        have hhead : binom (k + 1) 0 * binom (i + 1 + (j + 1) - (k + 1)) (i + 1 - 0) =
            binom k 0 * binom (i + 1 + j - k) (i + 1 - 0) := by
          rw [binom_zero_right, binom_zero_right]
          have : i + 1 + (j + 1) - (k + 1) = i + 1 + j - k := by omega
          rw [this]
        rw [hhead, Int.add_comm (sumFin i (fun a => binom k a * binom (i + (j + 1) - k) (i - a))),
            ← Int.add_assoc]
        have hcomb : binom k 0 * binom (i + 1 + j - k) (i + 1 - 0) +
            sumFin i (fun a => binom k (a + 1) * binom (i + 1 + j - k) (i + 1 - (a + 1))) =
            sumFin (i + 1) (fun a => binom k a * binom (i + 1 + j - k) (i + 1 - a)) := by
          rw [sumFin_succ_shift]
        rw [hcomb, ih (i + 1) j (by omega), ih i (j + 1) (by omega)]
        have hadd : i + 1 + (j + 1) = (i + (j + 1)) + 1 := by omega
        have hadd2 : i + 1 + j = i + (j + 1) := by omega
        rw [hadd, hadd2, binom_succ_succ, Int.add_comm]

private theorem sumFin_swap_double (i j : Nat) (f : Nat → Nat → Int) :
    sumFin i (fun a => sumFin j (fun b => f a b)) =
    sumFin j (fun b => sumFin i (fun a => f a b)) := by
  induction i with
  | zero =>
    rw [sumFin_zero_eq]
    apply sumFin_congr
    intro b _
    rw [sumFin_zero_eq]
  | succ i ih =>
    rw [sumFin_succ_eq, ih, ← sumFin_add]
    apply sumFin_congr
    intro b _
    rw [sumFin_succ_eq]

private theorem sumFin_shift_range (a j m : Nat) (hm : a + j ≤ m) (f : Nat → Int) :
    sumFin j (fun b => f (a + b)) =
    sumFin m (fun k => if a ≤ k ∧ k - a ≤ j then f k else 0) := by
  induction j with
  | zero =>
    rw [sumFin_zero_eq, Nat.add_zero]
    rw [← sumFin_delta m a (by omega) f]
    apply sumFin_congr
    intro k _
    have hiff : (k = a) ↔ (a ≤ k ∧ k - a ≤ 0) := by omega
    by_cases h : k = a
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  | succ j ih =>
    rw [sumFin_succ_eq, ih (by omega), ← sumFin_delta m (a + (j + 1)) (by omega) f, ← sumFin_add]
    apply sumFin_congr
    intro k _
    by_cases h1 : a ≤ k ∧ k - a ≤ j
    · have h2 : k ≠ a + (j + 1) := by omega
      have h3 : a ≤ k ∧ k - a ≤ j + 1 := by omega
      rw [if_pos h1, if_neg h2, if_pos h3, Int.add_zero]
    · by_cases h2 : k = a + (j + 1)
      · have h3 : a ≤ k ∧ k - a ≤ j + 1 := by omega
        rw [if_neg h1, if_pos h2, if_pos h3, Int.zero_add]
      · have h3 : ¬ (a ≤ k ∧ k - a ≤ j + 1) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3, Int.add_zero]

private theorem polyDelta_mul (p q : Nat → Int) (i j : Nat) :
    polyDelta (polyMul p q) i j = polyTensorMul (polyDelta p) (polyDelta q) i j := by
  unfold polyDelta polyMul polyTensorMul
  have hrhs :
      sumFin i (fun a => sumFin j (fun b =>
        binom (a + b) a * p (a + b) * (binom (i - a + (j - b)) (i - a) * q (i - a + (j - b))))) =
      sumFin (i + j) (fun k =>
        sumFin i (fun a =>
          binom k a * binom (i + j - k) (i - a) * (p k * q (i + j - k)))) := by
    have h1 :
        sumFin i (fun a => sumFin j (fun b =>
          binom (a + b) a * p (a + b) * (binom (i - a + (j - b)) (i - a) * q (i - a + (j - b))))) =
        sumFin i (fun a => sumFin (i + j) (fun k =>
          if a ≤ k ∧ k - a ≤ j then
            binom k a * binom (i + j - k) (i - a) * (p k * q (i + j - k))
          else 0)) := by
      apply sumFin_congr
      intro a ha
      rw [← sumFin_shift_range a j (i + j) (by omega)
            (fun k => binom k a * binom (i + j - k) (i - a) * (p k * q (i + j - k)))]
      apply sumFin_congr
      intro b hb
      have hsub : i - a + (j - b) = i + j - (a + b) := by omega
      rw [hsub]
      rw [Int.mul_assoc (binom (a + b) a) (p (a + b)),
          ← Int.mul_assoc (p (a + b)) (binom (i + j - (a + b)) (i - a)),
          Int.mul_comm (p (a + b)) (binom (i + j - (a + b)) (i - a)),
          Int.mul_assoc (binom (i + j - (a + b)) (i - a)) (p (a + b)),
          ← Int.mul_assoc (binom (a + b) a)]
    rw [h1, sumFin_swap_double i (i + j)]
    apply sumFin_congr
    intro k hk
    apply sumFin_congr
    intro a ha
    by_cases hcond : a ≤ k ∧ k - a ≤ j
    · rw [if_pos hcond]
    · rw [if_neg hcond]
      by_cases hak : k < a
      · rw [binom_gt_zero k a hak, Int.zero_mul, Int.zero_mul]
      · have hgt : i + j - k < i - a := by omega
        rw [binom_gt_zero (i + j - k) (i - a) hgt, Int.mul_zero, Int.zero_mul]
  rw [hrhs, ← sumFin_mul_left]
  apply sumFin_congr
  intro k hk
  rw [sumFin_mul_right, vandermonde k i j hk]

private theorem poly_bialg_part5 (p q : Nat → Int) :
    (∀ i j k,
      binom (i + j) i * polyDelta p (i + j) k =
      binom (j + k) j * polyDelta p i (j + k)) ∧
    (∀ i j, polyDelta p i j = polyDelta p j i) ∧
    (∀ i, polyDelta p i 0 = p i ∧ polyDelta p 0 i = p i ∧ polyCounit p = p 0) ∧
    (∀ i j, polyDelta (polyMul p q) i j = polyTensorMul (polyDelta p) (polyDelta q) i j) := by
  refine ⟨?_, ?_, ?_, polyDelta_mul p q⟩
  · intro i j k
    unfold polyDelta
    rw [← Int.mul_assoc, ← Int.mul_assoc, binom_coassoc i j k, Nat.add_assoc]
  · intro i j
    unfold polyDelta
    rw [binom_symm i j, Nat.add_comm i j]
  · intro i
    unfold polyDelta polyCounit
    refine ⟨?_, ?_, rfl⟩
    · rw [Nat.add_zero, binom_self, Int.one_mul]
    · rw [Nat.zero_add]
      unfold binom
      rw [Int.one_mul]

end OMA.P_mo_313069

theorem OMA.solution : type_of% @OMA.S_mo_313069.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R cR A
    exact OMA.P_mo_313069.sym_functor_part1 cR A
  · intro R cR L U eta P i1 i2 hU hP
    exact OMA.P_mo_313069.coalg_part2 cR L U eta P i1 i2 hU hP
  · intro R cR L U eta P i1 i2 P3 j1 j2 j3 Delta j12 j23 dLeft dRight
      hU hP hP3 hDelta hj12_1 hj12_2 hj23_1 hj23_2 hdL1 hdL2 hdR1 hdR2
    exact OMA.P_mo_313069.coassoc_part3 cR L U eta P i1 i2 P3 j1 j2 j3 Delta j12 j23 dLeft dRight
      hU hP hP3 hDelta hj12_1 hj12_2 hj23_1 hj23_2 hdL1 hdL2 hdR1 hdR2
  · intro P i1 i2 hP
    exact OMA.P_mo_313069.obstruction_part4 P i1 i2 hP
  · intro p q
    exact OMA.P_mo_313069.poly_bialg_part5 p q
