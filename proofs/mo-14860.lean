import OMAStatements.S_mo_14860

namespace OMA.S_mo_14860

private theorem mat2_eq {α : Type} {X Y : Mat2 α}
    (h1 : X.m11 = Y.m11) (h2 : X.m12 = Y.m12) (h3 : X.m21 = Y.m21) (h4 : X.m22 = Y.m22) :
    X = Y := by
  cases X; cases Y
  simp only [Mat2.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

private theorem alg_neg_add_cancel (A : AssocAlg) (x : A.car) :
    A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

private theorem alg_add_left_cancel (A : AssocAlg) (a x y : A.car)
    (h : A.add a x = A.add a y) : x = y := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, alg_neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

private theorem alg_neg_unique (A : AssocAlg) (x y : A.car)
    (h : A.add x y = A.zero) : y = A.neg x :=
  alg_add_left_cancel A x y (A.neg x) (Eq.trans h (A.add_neg_cancel x).symm)

private theorem alg_neg_zero (A : AssocAlg) : A.neg A.zero = A.zero :=
  (alg_neg_unique A A.zero A.zero (A.add_zero A.zero)).symm

private theorem alg_neg_neg (A : AssocAlg) (x : A.car) : A.neg (A.neg x) = x :=
  (alg_neg_unique A (A.neg x) x (alg_neg_add_cancel A x)).symm

private theorem alg_neg_add (A : AssocAlg) (x y : A.car) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply alg_neg_unique
  rw [A.add_assoc, ← A.add_assoc y (A.neg x) (A.neg y), A.add_comm y (A.neg x),
      A.add_assoc (A.neg x) y (A.neg y), A.add_neg_cancel, A.add_zero, A.add_neg_cancel]

private theorem alg_add_left_comm (A : AssocAlg) (x y z : A.car) :
    A.add x (A.add y z) = A.add y (A.add x z) := by
  rw [← A.add_assoc, A.add_comm x y, A.add_assoc]

private theorem alg_cancel_pair (A : AssocAlg) (x y : A.car) :
    A.add x (A.add (A.neg x) y) = y := by
  rw [← A.add_assoc, A.add_neg_cancel, A.zero_add]

private theorem alg_cancel_pair' (A : AssocAlg) (x y : A.car) :
    A.add (A.neg x) (A.add x y) = y := by
  rw [← A.add_assoc, alg_neg_add_cancel, A.zero_add]

private theorem alg_sub_self (A : AssocAlg) (x : A.car) : A.sub x x = A.zero :=
  A.add_neg_cancel x

private theorem alg_neg_sub (A : AssocAlg) (x y : A.car) :
    A.neg (A.sub x y) = A.sub y x := by
  dsimp [AssocAlg.sub]
  rw [alg_neg_add, alg_neg_neg, A.add_comm]

private theorem alg_eq_zero_of_add_self (A : AssocAlg) (x : A.car)
    (h : A.add x x = x) : x = A.zero :=
  alg_add_left_cancel A x x A.zero (Eq.trans h (A.add_zero x).symm)

private theorem alg_zero_mul (A : AssocAlg) (x : A.car) : A.mul A.zero x = A.zero := by
  apply alg_eq_zero_of_add_self
  rw [← A.right_distrib, A.zero_add]

private theorem alg_mul_zero (A : AssocAlg) (x : A.car) : A.mul x A.zero = A.zero := by
  apply alg_eq_zero_of_add_self
  rw [← A.left_distrib, A.zero_add]

private theorem alg_mul_neg (A : AssocAlg) (x y : A.car) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply alg_neg_unique
  rw [← A.left_distrib, A.add_neg_cancel, alg_mul_zero]

private theorem alg_neg_mul (A : AssocAlg) (x y : A.car) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply alg_neg_unique
  rw [← A.right_distrib, A.add_neg_cancel, alg_zero_mul]

private theorem alg_mul_sub (A : AssocAlg) (x y z : A.car) :
    A.mul x (A.sub y z) = A.sub (A.mul x y) (A.mul x z) := by
  dsimp [AssocAlg.sub]
  rw [A.left_distrib, alg_mul_neg]

private theorem alg_sub_mul (A : AssocAlg) (x y z : A.car) :
    A.mul (A.sub x y) z = A.sub (A.mul x z) (A.mul y z) := by
  dsimp [AssocAlg.sub]
  rw [A.right_distrib, alg_neg_mul]

private theorem alg_sub_add_sub (A : AssocAlg) (x y z : A.car) :
    A.add (A.sub x y) (A.sub y z) = A.sub x z := by
  dsimp [AssocAlg.sub]
  rw [A.add_assoc, alg_cancel_pair' A y]

private theorem alg_add_sub_comm (A : AssocAlg) (a b c d : A.car) :
    A.add (A.sub a b) (A.sub c d) = A.sub (A.add a c) (A.add b d) := by
  dsimp [AssocAlg.sub]
  rw [alg_neg_add, A.add_assoc, A.add_assoc]
  congr 1
  rw [← A.add_assoc, A.add_comm (A.neg b) c, A.add_assoc]

private theorem der_zero {A : AssocAlg} {f : A.car → A.car} (hf : IsDer A f) :
    f A.zero = A.zero := by
  apply alg_eq_zero_of_add_self
  rw [← hf.1, A.zero_add]

private theorem der_neg {A : AssocAlg} {f : A.car → A.car} (hf : IsDer A f) (x : A.car) :
    f (A.neg x) = A.neg (f x) := by
  apply alg_neg_unique
  rw [← hf.1, A.add_neg_cancel, der_zero hf]

private theorem der_sub {A : AssocAlg} {f : A.car → A.car} (hf : IsDer A f) (x y : A.car) :
    f (A.sub x y) = A.sub (f x) (f y) := by
  dsimp [AssocAlg.sub]
  rw [hf.1, der_neg hf]

private theorem der_one {A : AssocAlg} {f : A.car → A.car} (hf : IsDer A f) :
    f A.one = A.zero := by
  apply alg_eq_zero_of_add_self
  have h := hf.2 A.one A.one
  rw [A.one_mul, A.one_mul, A.mul_one] at h
  exact h.symm

private theorem der_sub_der {A : AssocAlg} {f g : A.car → A.car}
    (hf : IsDer A f) (hg : IsDer A g) :
    IsDer A (fun x => A.sub (f x) (g x)) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · dsimp only
    rw [hf.1, hg.1, alg_add_sub_comm]
  · dsimp only
    rw [hf.2, hg.2, alg_mul_sub, alg_sub_mul, alg_add_sub_comm]

private theorem delta0_isDer (A : AssocAlg) (a : A.car) : IsDer A (delta0 A a) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · dsimp [delta0]
    rw [A.left_distrib, A.right_distrib, alg_add_sub_comm]
  · dsimp [delta0]
    rw [alg_mul_sub, alg_sub_mul, A.mul_assoc, A.mul_assoc, A.mul_assoc]
    rw [A.add_comm, alg_sub_add_sub]

private theorem delta1_delta0_zero (A : AssocAlg) (a x y : A.car) :
    delta1 A (delta0 A a) x y = A.zero := by
  dsimp [delta1]
  have h := (delta0_isDer A a).2 x y
  rw [h]
  dsimp [AssocAlg.sub]
  rw [alg_neg_add, alg_cancel_pair A (A.mul x (delta0 A a y)), alg_neg_add_cancel]

private theorem gBracket11_isDer (A : AssocAlg) (f g : A.car → A.car)
    (hf : IsDer A f) (hg : IsDer A g) : IsDer A (gBracket11 A f g) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · dsimp [gBracket11]
    rw [hg.1, hf.1, hf.1, hg.1, alg_add_sub_comm]
  · dsimp [gBracket11]
    rw [hg.2, hf.1, hf.2, hf.2, hf.2, hg.1, hg.2, hg.2]
    rw [alg_mul_sub, alg_sub_mul, alg_add_sub_comm]
    dsimp [AssocAlg.sub]
    rw [alg_neg_add, alg_neg_add, alg_neg_add, alg_neg_add]
    let p1 := A.mul x (f (g y))
    let p2 := A.mul (f x) (g y)
    let p3 := A.mul (g x) (f y)
    let p4 := A.mul (f (g x)) y
    let q1 := A.mul x (g (f y))
    let q4 := A.mul (g (f x)) y
    change A.add (A.add (A.add p1 p2) (A.add p3 p4))
        (A.add (A.add (A.neg q1) (A.neg p3)) (A.add (A.neg p2) (A.neg q4))) =
      A.add (A.add p1 p4) (A.add (A.neg q1) (A.neg q4))
    simp only [A.add_assoc]
    rw [alg_add_left_comm A p3 p4, alg_add_left_comm A p3 (A.neg q1), alg_cancel_pair A p3]
    rw [alg_add_left_comm A p2 p4, alg_add_left_comm A p2 (A.neg q1), alg_cancel_pair A p2]

private theorem gBracket11_jacobi (A : AssocAlg) (f g h : A.car → A.car) (x : A.car)
    (hf : IsDer A f) (hg : IsDer A g) (hh : IsDer A h) :
    A.add (gBracket11 A f (gBracket11 A g h) x)
      (A.add (gBracket11 A g (gBracket11 A h f) x)
             (gBracket11 A h (gBracket11 A f g) x)) = A.zero := by
  dsimp [gBracket11]
  rw [der_sub hf, der_sub hg, der_sub hh]
  dsimp [AssocAlg.sub]
  rw [alg_neg_add, alg_neg_add, alg_neg_add, alg_neg_neg, alg_neg_neg, alg_neg_neg]
  let a1 := f (g (h x))
  let a2 := f (h (g x))
  let a3 := g (h (f x))
  let a4 := h (g (f x))
  let a5 := g (f (h x))
  let a6 := h (f (g x))
  change A.add (A.add (A.add a1 (A.neg a2)) (A.add (A.neg a3) a4))
    (A.add (A.add (A.add a3 (A.neg a5)) (A.add (A.neg a6) a2))
           (A.add (A.add a6 (A.neg a4)) (A.add (A.neg a1) a5))) = A.zero
  simp only [A.add_assoc]
  rw [alg_add_left_comm A (A.neg a6) a2, alg_cancel_pair' A a6]
  rw [alg_add_left_comm A (A.neg a5) a2, alg_add_left_comm A (A.neg a5) (A.neg a4),
      alg_add_left_comm A (A.neg a5) (A.neg a1), alg_neg_add_cancel, A.add_zero]
  rw [alg_add_left_comm A a4 a3, alg_add_left_comm A a4 a2, alg_cancel_pair A a4]
  rw [alg_cancel_pair' A a3, alg_cancel_pair' A a2, A.add_neg_cancel]

private theorem gBracket11_delta0 (A : AssocAlg) (f : A.car → A.car) (a : A.car)
    (hf : IsDer A f) (x : A.car) :
    gBracket11 A f (delta0 A a) x = delta0 A (gBracket10 f a) x := by
  dsimp [gBracket11, delta0, gBracket10]
  rw [der_sub hf, hf.2, hf.2]
  dsimp [AssocAlg.sub]
  rw [alg_neg_add, alg_neg_add, alg_neg_neg]
  simp only [A.add_assoc]
  rw [alg_add_left_comm A (A.neg (A.mul (f x) a)) (A.neg (A.mul a (f x))),
      alg_neg_add_cancel, A.add_zero]
  rw [alg_add_left_comm A (A.mul a (f x)) (A.mul (f a) x),
      alg_add_left_comm A (A.mul a (f x)) (A.neg (A.mul x (f a))),
      A.add_neg_cancel, A.add_zero]

private theorem der_preserves_center (A : AssocAlg) (f : A.car → A.car) (a : A.car)
    (hf : IsDer A f) (ha : IsCenter A a) : IsCenter A (gBracket10 f a) := by
  intro x
  have h1 : f (A.mul a x) = f (A.mul x a) := congrArg f (ha x)
  rw [hf.2, hf.2, ha (f x)] at h1
  rw [A.add_comm (A.mul x (f a)) (A.mul (f x) a)] at h1
  exact alg_add_left_cancel A (A.mul (f x) a) (A.mul (f a) x) (A.mul x (f a)) h1

private theorem gCup01_isDer (A : AssocAlg) (a : A.car) (f : A.car → A.car)
    (ha : IsCenter A a) (hf : IsDer A f) : IsDer A (gCup01 A a f) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · dsimp [gCup01]
    rw [hf.1, A.left_distrib]
  · dsimp [gCup01]
    rw [hf.2, A.left_distrib, ← A.mul_assoc a x (f y), ha x, A.mul_assoc x a (f y),
        ← A.mul_assoc a (f x) y]

private theorem gCup01_delta0 (A : AssocAlg) (a b : A.car) (ha : IsCenter A a) (x : A.car) :
    gCup01 A a (delta0 A b) x = delta0 A (A.mul a b) x := by
  dsimp [gCup01, delta0]
  rw [alg_mul_sub, ← A.mul_assoc a b x, ← A.mul_assoc a x b, ha x, A.mul_assoc x a b]

private theorem gBracket11_gCup01 (A : AssocAlg) (f g : A.car → A.car) (a : A.car)
    (hf : IsDer A f) (_ : IsDer A g) (_ : IsCenter A a) (x : A.car) :
    gBracket11 A f (gCup01 A a g) x =
      addC1 A (gCup01 A (gBracket10 f a) g) (gCup01 A a (gBracket11 A f g)) x := by
  dsimp [gBracket11, gCup01, addC1, gBracket10]
  rw [hf.2, alg_mul_sub]
  dsimp [AssocAlg.sub]
  rw [A.add_comm (A.mul a (f (g x))) (A.mul (f a) (g x)), A.add_assoc]

theorem proof_part1 : part1_gerstenhaber := by
  intro A
  refine ⟨delta1_delta0_zero A, delta0_isDer A, gBracket11_isDer A,
    fun f x => alg_sub_self A (f (f x)),
    fun f g x => (alg_neg_sub A (g (f x)) (f (g x))).symm,
    gBracket11_jacobi A, gBracket11_delta0 A, der_preserves_center A,
    gCup01_isDer A, gCup01_delta0 A, gBracket11_gCup01 A⟩

private def matE11 (A : AssocAlg) : (mat2Of A).car := ⟨A.one, A.zero, A.zero, A.zero⟩
private def matE12 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.one, A.zero, A.zero⟩
private def matE21 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.one, A.zero⟩
private def matE22 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.zero, A.one⟩
private def corner11 (A : AssocAlg) (a : A.car) : (mat2Of A).car := ⟨a, A.zero, A.zero, A.zero⟩

private theorem phi0_isCenter (A : AssocAlg) (a : A.car) (ha : IsCenter A a) :
    IsCenter (mat2Of A) (phi0 A a) := by
  intro X
  cases X
  apply mat2_eq <;>
    simp only [mat2Of, phi0, alg_zero_mul, alg_mul_zero, A.zero_add, A.add_zero] <;>
    exact ha _

private theorem psi0_isCenter (A : AssocAlg) (X : (mat2Of A).car)
    (hX : IsCenter (mat2Of A) X) : IsCenter A (psi0 A X) := by
  intro a
  have h := congrArg Mat2.m11 (hX (phi0 A a))
  simp only [mat2Of, phi0, alg_zero_mul, alg_mul_zero, A.add_zero] at h
  exact h

private theorem phi0_psi0_eq (A : AssocAlg) (X : (mat2Of A).car)
    (hX : IsCenter (mat2Of A) X) : phi0 A (psi0 A X) = X := by
  have h1 := hX (matE11 A)
  have h12 : X.m12 = A.zero := by
    have h := congrArg Mat2.m12 h1
    simp only [mat2Of, matE11, alg_zero_mul, alg_mul_zero, A.one_mul, A.zero_add, A.add_zero] at h
    exact h.symm
  have h21 : X.m21 = A.zero := by
    have h := congrArg Mat2.m21 h1
    simp only [mat2Of, matE11, alg_zero_mul, alg_mul_zero, A.mul_one, A.zero_add, A.add_zero] at h
    exact h
  have h2 := congrArg Mat2.m12 (hX (matE12 A))
  simp only [mat2Of, matE12, alg_zero_mul, alg_mul_zero, A.one_mul, A.mul_one, A.zero_add, A.add_zero] at h2
  exact mat2_eq rfl h12.symm h21.symm h2

private theorem phi0_mul (A : AssocAlg) (a b : A.car) :
    phi0 A (A.mul a b) = (mat2Of A).mul (phi0 A a) (phi0 A b) := by
  apply mat2_eq <;> simp only [phi0, mat2Of, alg_zero_mul, alg_mul_zero, A.zero_add, A.add_zero]

private theorem phi1_isDer (A : AssocAlg) (f : A.car → A.car) (hf : IsDer A f) :
    IsDer (mat2Of A) (phi1 A f) := by
  refine ⟨fun X Y => ?_, fun X Y => ?_⟩
  · cases X; cases Y
    exact mat2_eq (hf.1 _ _) (hf.1 _ _) (hf.1 _ _) (hf.1 _ _)
  · cases X; cases Y
    apply mat2_eq <;>
    · simp only [mat2Of, phi1, hf.1, hf.2]
      rw [A.add_assoc, A.add_assoc]
      congr 1
      rw [← A.add_assoc, ← A.add_assoc]
      congr 1
      exact A.add_comm _ _

private theorem phi1_delta0 (A : AssocAlg) (a : A.car) (X : (mat2Of A).car) :
    phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X := by
  cases X
  apply mat2_eq <;>
    simp only [phi1, phi0, delta0, mat2Of, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
               A.zero_add, A.add_zero]

private theorem phi1_gBracket11 (A : AssocAlg) (f g : A.car → A.car) (X : (mat2Of A).car) :
    phi1 A (gBracket11 A f g) X = gBracket11 (mat2Of A) (phi1 A f) (phi1 A g) X := rfl

private theorem phi0_gBracket10 (A : AssocAlg) (f : A.car → A.car) (a : A.car) (hf : IsDer A f) :
    phi0 A (gBracket10 f a) = gBracket10 (phi1 A f) (phi0 A a) :=
  mat2_eq rfl (der_zero hf).symm (der_zero hf).symm rfl

private theorem phi1_gCup01 (A : AssocAlg) (a : A.car) (f : A.car → A.car) (X : (mat2Of A).car) :
    phi1 A (gCup01 A a f) X = gCup01 (mat2Of A) (phi0 A a) (phi1 A f) X := by
  cases X
  apply mat2_eq <;>
    simp only [phi1, phi0, gCup01, mat2Of, alg_zero_mul, A.zero_add, A.add_zero]

private theorem phi1_isInner_iff (A : AssocAlg) (f : A.car → A.car) (_ : IsDer A f) :
    IsInnerDer (mat2Of A) (phi1 A f) ↔ IsInnerDer A f := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X.m11, fun a => ?_⟩
    have h := congrArg Mat2.m11 (hX (corner11 A a))
    simp only [phi1, delta0, mat2Of, corner11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
               A.add_zero] at h
    exact h
  · rintro ⟨a, ha⟩
    refine ⟨phi0 A a, fun X => ?_⟩
    rw [← phi1_delta0 A a X]
    exact mat2_eq (ha X.m11) (ha X.m12) (ha X.m21) (ha X.m22)

private theorem morita_der_surj (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car)
    (hE : IsDer (mat2Of A) E) :
    ∃ D : A.car → A.car, ∃ W : (mat2Of A).car,
      IsDer A D ∧
      ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X := by
  let U := E (matE11 A)
  have hprod11 : (mat2Of A).mul (matE11 A) (matE11 A) = matE11 A :=
    mat2_eq (by simp only [mat2Of, matE11, alg_zero_mul, A.one_mul, A.add_zero])
            (by simp only [mat2Of, matE11, alg_zero_mul, alg_mul_zero, A.add_zero])
            (by simp only [mat2Of, matE11, alg_zero_mul, A.add_zero])
            (by simp only [mat2Of, matE11, alg_zero_mul, A.add_zero])
  have hU11 : U.m11 = A.zero := by
    have he := hE.2 (matE11 A) (matE11 A)
    rw [hprod11] at he
    have h11 := congrArg Mat2.m11 he
    simp only [mat2Of, matE11, alg_zero_mul, alg_mul_zero, A.one_mul, A.mul_one, A.add_zero] at h11
    exact alg_eq_zero_of_add_self A U.m11 h11.symm
  have hU22 : U.m22 = A.zero := by
    have he := hE.2 (matE11 A) (matE11 A)
    rw [hprod11] at he
    have h22 := congrArg Mat2.m22 he
    simp only [mat2Of, matE11, alg_zero_mul, alg_mul_zero, A.add_zero] at h22
    exact h22
  let Y : (mat2Of A).car := ⟨A.zero, A.neg U.m12, U.m21, A.zero⟩
  let E1 : (mat2Of A).car → (mat2Of A).car := fun X => (mat2Of A).sub (E X) (delta0 (mat2Of A) Y X)
  have hE1 : IsDer (mat2Of A) E1 := der_sub_der hE (delta0_isDer (mat2Of A) Y)
  have hE1_11 : E1 (matE11 A) = (mat2Of A).zero := by
    have hYE11 : delta0 (mat2Of A) Y (matE11 A) = U :=
      mat2_eq
        (by simp only [delta0, mat2Of, Y, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero]; exact hU11.symm)
        (by simp only [delta0, mat2Of, Y, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.one_mul, A.zero_add, A.add_zero, alg_neg_neg])
        (by simp only [delta0, mat2Of, Y, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.mul_one, A.add_zero, alg_neg_zero])
        (by simp only [delta0, mat2Of, Y, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero]; exact hU22.symm)
    dsimp [E1]
    rw [hYE11]
    exact alg_sub_self (mat2Of A) U
  have hE1_22 : E1 (matE22 A) = (mat2Of A).zero := by
    have hsum : (mat2Of A).add (matE11 A) (matE22 A) = (mat2Of A).one :=
      mat2_eq (A.add_zero A.one) (A.add_zero A.zero) (A.add_zero A.zero) (A.zero_add A.one)
    have h1 := congrArg E1 hsum
    rw [hE1.1, hE1_11, (mat2Of A).zero_add, der_one hE1] at h1
    exact h1
  let V := E1 (matE12 A)
  have hprod1112 : (mat2Of A).mul (matE11 A) (matE12 A) = matE12 A :=
    mat2_eq (by simp only [mat2Of, matE11, matE12, alg_zero_mul, alg_mul_zero, A.add_zero])
            (by simp only [mat2Of, matE11, matE12, alg_zero_mul, A.one_mul, A.add_zero])
            (by simp only [mat2Of, matE11, matE12, alg_zero_mul, A.add_zero])
            (by simp only [mat2Of, matE11, matE12, alg_zero_mul, A.add_zero])
  have hE1_12L : V = (mat2Of A).mul (matE11 A) V := by
    have h0 := hE1.2 (matE11 A) (matE12 A)
    rw [hprod1112, hE1_11, alg_zero_mul, (mat2Of A).add_zero] at h0
    exact h0
  have hV21 : V.m21 = A.zero := by
    have h := congrArg Mat2.m21 hE1_12L
    simp only [mat2Of, matE11, alg_zero_mul, A.add_zero] at h
    exact h
  have hV22 : V.m22 = A.zero := by
    have h := congrArg Mat2.m22 hE1_12L
    simp only [mat2Of, matE11, alg_zero_mul, A.add_zero] at h
    exact h
  have hV11 : V.m11 = A.zero := by
    have hprod1222 : (mat2Of A).mul (matE12 A) (matE22 A) = matE12 A :=
      mat2_eq (by simp only [mat2Of, matE12, matE22, alg_zero_mul, alg_mul_zero, A.add_zero])
              (by simp only [mat2Of, matE12, matE22, alg_zero_mul, A.one_mul, A.zero_add])
              (by simp only [mat2Of, matE12, matE22, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE12, matE22, alg_zero_mul, A.add_zero])
    have h0 := hE1.2 (matE12 A) (matE22 A)
    rw [hprod1222, hE1_22, alg_mul_zero, (mat2Of A).zero_add] at h0
    have h := congrArg Mat2.m11 h0
    simp only [mat2Of, matE22, alg_mul_zero, A.add_zero] at h
    exact h
  let Z : (mat2Of A).car := ⟨V.m12, A.zero, A.zero, A.zero⟩
  let E2 : (mat2Of A).car → (mat2Of A).car := fun X => (mat2Of A).sub (E1 X) (delta0 (mat2Of A) Z X)
  have hE2 : IsDer (mat2Of A) E2 := der_sub_der hE1 (delta0_isDer (mat2Of A) Z)
  have hE2_11 : E2 (matE11 A) = (mat2Of A).zero := by
    have hZE11 : delta0 (mat2Of A) Z (matE11 A) = (mat2Of A).zero :=
      mat2_eq
        (by simp only [delta0, mat2Of, Z, matE11, AssocAlg.sub, alg_zero_mul, A.one_mul,
                       A.mul_one, A.add_zero, A.add_neg_cancel])
        (by simp only [delta0, mat2Of, Z, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero])
        (by simp only [delta0, mat2Of, Z, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero])
        (by simp only [delta0, mat2Of, Z, matE11, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero])
    dsimp [E2]
    rw [hE1_11, hZE11, alg_sub_self]
  have hE2_22 : E2 (matE22 A) = (mat2Of A).zero := by
    have hsum : (mat2Of A).add (matE11 A) (matE22 A) = (mat2Of A).one :=
      mat2_eq (A.add_zero A.one) (A.add_zero A.zero) (A.add_zero A.zero) (A.zero_add A.one)
    have h1 := congrArg E2 hsum
    rw [hE2.1, hE2_11, (mat2Of A).zero_add, der_one hE2] at h1
    exact h1
  have hE2_12 : E2 (matE12 A) = (mat2Of A).zero := by
    have hZE12 : delta0 (mat2Of A) Z (matE12 A) = V :=
      mat2_eq
        (by simp only [delta0, mat2Of, Z, matE12, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero]; exact hV11.symm)
        (by simp only [delta0, mat2Of, Z, matE12, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.mul_one, A.add_zero, alg_neg_zero])
        (by simp only [delta0, mat2Of, Z, matE12, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero]; exact hV21.symm)
        (by simp only [delta0, mat2Of, Z, matE12, AssocAlg.sub, alg_zero_mul, alg_mul_zero,
                       A.add_zero, alg_neg_zero]; exact hV22.symm)
    dsimp [E2]
    rw [hZE12]
    exact alg_sub_self (mat2Of A) V
  have hE2_21 : E2 (matE21 A) = (mat2Of A).zero := by
    have hp1 : (mat2Of A).mul (matE22 A) (matE21 A) = matE21 A :=
      mat2_eq (by simp only [mat2Of, matE22, matE21, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE22, matE21, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE22, matE21, alg_zero_mul, A.one_mul, A.zero_add])
              (by simp only [mat2Of, matE22, matE21, alg_zero_mul, alg_mul_zero, A.add_zero])
    have hp2 : (mat2Of A).mul (matE21 A) (matE11 A) = matE21 A :=
      mat2_eq (by simp only [mat2Of, matE21, matE11, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE21, matE11, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE21, matE11, alg_zero_mul, A.one_mul, A.add_zero])
              (by simp only [mat2Of, matE21, matE11, alg_zero_mul, alg_mul_zero, A.add_zero])
    have hp3 : (mat2Of A).mul (matE12 A) (matE21 A) = matE11 A :=
      mat2_eq (by simp only [mat2Of, matE12, matE21, matE11, alg_zero_mul, A.one_mul, A.zero_add])
              (by simp only [mat2Of, matE12, matE21, matE11, alg_zero_mul, alg_mul_zero, A.add_zero])
              (by simp only [mat2Of, matE12, matE21, matE11, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE12, matE21, matE11, alg_zero_mul, A.add_zero])
    have h1 := hE2.2 (matE22 A) (matE21 A)
    rw [hp1, hE2_22, alg_zero_mul, (mat2Of A).add_zero] at h1
    have h2 := hE2.2 (matE21 A) (matE11 A)
    rw [hp2, hE2_11, alg_mul_zero, (mat2Of A).zero_add] at h2
    have h3 := hE2.2 (matE12 A) (matE21 A)
    rw [hp3, hE2_11, hE2_12, alg_zero_mul, (mat2Of A).add_zero] at h3
    have hm11 : (E2 (matE21 A)).m11 = A.zero := by
      have h := congrArg Mat2.m11 h1
      simp only [mat2Of, matE22, alg_zero_mul, A.add_zero] at h
      exact h
    have hm12 : (E2 (matE21 A)).m12 = A.zero := by
      have h := congrArg Mat2.m12 h1
      simp only [mat2Of, matE22, alg_zero_mul, A.add_zero] at h
      exact h
    have hm22 : (E2 (matE21 A)).m22 = A.zero := by
      have h := congrArg Mat2.m22 h2
      simp only [mat2Of, matE11, alg_mul_zero, A.add_zero] at h
      exact h
    have hm21 : (E2 (matE21 A)).m21 = A.zero := by
      have h := congrArg Mat2.m11 h3
      simp only [mat2Of, matE12, alg_zero_mul, A.one_mul, A.zero_add] at h
      exact h.symm
    exact mat2_eq hm11 hm12 hm21 hm22
  let D : A.car → A.car := fun a => (E2 (corner11 A a)).m11
  have hE2_corner : ∀ a : A.car, E2 (corner11 A a) = corner11 A (D a) := by
    intro a
    have hL : (mat2Of A).mul (matE11 A) (corner11 A a) = corner11 A a :=
      mat2_eq (by simp only [mat2Of, matE11, corner11, alg_zero_mul, A.one_mul, A.add_zero])
              (by simp only [mat2Of, matE11, corner11, alg_zero_mul, alg_mul_zero, A.add_zero])
              (by simp only [mat2Of, matE11, corner11, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE11, corner11, alg_zero_mul, A.add_zero])
    have hR : (mat2Of A).mul (corner11 A a) (matE11 A) = corner11 A a :=
      mat2_eq (by simp only [mat2Of, matE11, corner11, alg_zero_mul, A.mul_one, A.add_zero])
              (by simp only [mat2Of, matE11, corner11, alg_zero_mul, alg_mul_zero, A.add_zero])
              (by simp only [mat2Of, matE11, corner11, alg_zero_mul, A.add_zero])
              (by simp only [mat2Of, matE11, corner11, alg_zero_mul, A.add_zero])
    have h1 := hE2.2 (matE11 A) (corner11 A a)
    rw [hL, hE2_11, alg_zero_mul, (mat2Of A).add_zero] at h1
    have h2 := hE2.2 (corner11 A a) (matE11 A)
    rw [hR, hE2_11, alg_mul_zero, (mat2Of A).zero_add] at h2
    have hm12 : (E2 (corner11 A a)).m12 = A.zero := by
      have h := congrArg Mat2.m12 h2
      simp only [mat2Of, matE11, alg_mul_zero, A.add_zero] at h
      exact h
    have hm21 : (E2 (corner11 A a)).m21 = A.zero := by
      have h := congrArg Mat2.m21 h1
      simp only [mat2Of, matE11, alg_zero_mul, A.add_zero] at h
      exact h
    have hm22 : (E2 (corner11 A a)).m22 = A.zero := by
      have h := congrArg Mat2.m22 h1
      simp only [mat2Of, matE11, alg_zero_mul, A.add_zero] at h
      exact h
    exact mat2_eq rfl hm12 hm21 hm22
  have hD : IsDer A D := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · have hadd : corner11 A (A.add a b) = (mat2Of A).add (corner11 A a) (corner11 A b) :=
        mat2_eq rfl (A.add_zero A.zero).symm (A.add_zero A.zero).symm (A.add_zero A.zero).symm
      have h0 : E2 (corner11 A (A.add a b)) = (mat2Of A).add (E2 (corner11 A a)) (E2 (corner11 A b)) := by
        rw [hadd, hE2.1]
      exact congrArg Mat2.m11 h0
    · have hmul : corner11 A (A.mul a b) = (mat2Of A).mul (corner11 A a) (corner11 A b) :=
        mat2_eq (by simp only [mat2Of, corner11, alg_zero_mul, A.add_zero])
                (by simp only [mat2Of, corner11, alg_zero_mul, alg_mul_zero, A.add_zero])
                (by simp only [mat2Of, corner11, alg_zero_mul, A.add_zero])
                (by simp only [mat2Of, corner11, alg_zero_mul, A.add_zero])
      have h0 := hE2.2 (corner11 A a) (corner11 A b)
      rw [← hmul, hE2_corner a, hE2_corner b] at h0
      have h := congrArg Mat2.m11 h0
      simp only [mat2Of, corner11, alg_zero_mul, A.add_zero] at h
      exact h
  have hE2_eq : ∀ X : (mat2Of A).car, E2 X = phi1 A D X := by
    intro X
    cases X with
    | mk a b c d =>
      have hdecomp :
          (⟨a, b, c, d⟩ : (mat2Of A).car) =
          (mat2Of A).add
            ((mat2Of A).add (corner11 A a) ((mat2Of A).mul (corner11 A b) (matE12 A)))
            ((mat2Of A).add ((mat2Of A).mul (matE21 A) (corner11 A c))
              ((mat2Of A).mul ((mat2Of A).mul (matE21 A) (corner11 A d)) (matE12 A))) :=
        mat2_eq
          (by simp only [mat2Of, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.add_zero])
          (by simp only [mat2Of, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.mul_one, A.zero_add, A.add_zero])
          (by simp only [mat2Of, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.one_mul, A.zero_add, A.add_zero])
          (by simp only [mat2Of, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.one_mul, A.mul_one, A.zero_add, A.add_zero])
      rw [hdecomp, hE2.1, hE2.1, hE2.1, hE2.2, hE2.2, hE2.2, hE2.2,
          hE2_12, hE2_21, hE2_corner, hE2_corner, hE2_corner, hE2_corner]
      exact mat2_eq
        (by simp only [mat2Of, phi1, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.add_zero])
        (by simp only [mat2Of, phi1, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.mul_one, A.zero_add, A.add_zero])
        (by simp only [mat2Of, phi1, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.one_mul, A.zero_add, A.add_zero])
        (by simp only [mat2Of, phi1, corner11, matE12, matE21, alg_zero_mul, alg_mul_zero, A.one_mul, A.mul_one, A.zero_add, A.add_zero])
  refine ⟨D, (mat2Of A).add Y Z, hD, fun X => ?_⟩
  have hdadd : delta0 (mat2Of A) ((mat2Of A).add Y Z) X =
      (mat2Of A).add (delta0 (mat2Of A) Y X) (delta0 (mat2Of A) Z X) := by
    dsimp [delta0]
    rw [(mat2Of A).right_distrib, (mat2Of A).left_distrib, alg_add_sub_comm]
  dsimp [addC1]
  rw [← hE2_eq X, hdadd]
  dsimp [E2, E1, AssocAlg.sub]
  rw [(mat2Of A).add_assoc (E X), (mat2Of A).add_assoc (E X),
      (mat2Of A).add_assoc ((mat2Of A).neg (delta0 (mat2Of A) Y X))]
  rw [alg_add_left_comm (mat2Of A) ((mat2Of A).neg (delta0 (mat2Of A) Z X)) (delta0 (mat2Of A) Y X),
      alg_neg_add_cancel, (mat2Of A).add_zero, alg_neg_add_cancel, (mat2Of A).add_zero]

theorem proof_part2 : part2_morita_invariance := by
  intro A
  exact ⟨phi0_isCenter A, psi0_isCenter A, fun _ => rfl, phi0_psi0_eq A, phi0_mul A,
    phi1_isDer A, phi1_delta0 A, phi1_gBracket11 A, phi0_gBracket10 A, phi1_gCup01 A,
    phi1_isInner_iff A, morita_der_surj A⟩

private theorem dualNum_comm (p q : DualNum) : dualNumAlg.mul p q = dualNumAlg.mul q p := by
  cases p with
  | mk pa pb =>
    cases q with
    | mk qa qb =>
      simp only [dualNumAlg, DualNum.mk.injEq]
      exact ⟨Int.mul_comm pa qa, by rw [Int.mul_comm pa qb, Int.mul_comm pb qa, Int.add_comm]⟩

private theorem eulerDer_isDer : IsDer dualNumAlg eulerDer := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · cases p; cases q
    simp [dualNumAlg, eulerDer]
  · cases p; cases q
    simp [dualNumAlg, eulerDer]

private theorem dualNum_delta0_zero (a x : DualNum) :
    delta0 dualNumAlg a x = dualNumAlg.zero := by
  dsimp [delta0]
  rw [dualNum_comm a x]
  exact alg_sub_self dualNumAlg _

private theorem eulerDer_not_inner : ¬ IsInnerDer dualNumAlg eulerDer := by
  rintro ⟨a, ha⟩
  have h := ha dualX
  rw [dualNum_delta0_zero a dualX] at h
  have h1 : eulerDer dualX = ⟨0, 1⟩ := rfl
  rw [h1] at h
  exact absurd (congrArg DualNum.b h) (by decide)

theorem proof_part3 : part3_witnesses := by
  refine ⟨fun x => dualNum_comm dualX x, eulerDer_isDer, eulerDer_not_inner,
    phi1_isDer dualNumAlg eulerDer eulerDer_isDer, ?_, rfl, ?_, dualNum_delta0_zero,
    ⟨⟨dualE12, fun _ => rfl⟩, ?_⟩⟩
  · intro hin
    exact eulerDer_not_inner ((phi1_isInner_iff dualNumAlg eulerDer eulerDer_isDer).mp hin)
  · intro h
    have h1 := congrArg (fun M => M.m11.b) h
    exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg (fun M => M.m11.a) h
    exact absurd h1 (by decide)

end OMA.S_mo_14860

theorem OMA.solution : type_of% @OMA.S_mo_14860.main :=
  ⟨OMA.S_mo_14860.proof_part1, OMA.S_mo_14860.proof_part2, OMA.S_mo_14860.proof_part3⟩
