import OMAStatements.S_mo_417873

open OMA.S_mo_417873

/-! ### Part 1: Graded-Commutative Ring Algebra, Characteristic-2 Collapse, and 1-Periodicity -/

private theorem castG_trans (R : GradedCommRing) {a b c : Int} (h1 : a = b) (h2 : b = c)
    (x : R.G a) : (h2 ▸ (h1 ▸ x) : R.G c) = (h1.trans h2) ▸ x := by
  cases h1; cases h2; rfl

private theorem castG_trans2 (R : GradedCommRing) {a b b' c : Int}
    (h1 : a = b) (h2 : b = c) (h3 : a = b') (h4 : b' = c) (x : R.G a) :
    (h2 ▸ (h1 ▸ x) : R.G c) = h4 ▸ (h3 ▸ x) := by
  cases h1; cases h2; cases h3; rfl

private theorem castG_zero (R : GradedCommRing) {a b : Int} (h : a = b) :
    (h ▸ R.zero a : R.G b) = R.zero b := by
  cases h; rfl

private theorem castG_add (R : GradedCommRing) {a b : Int} (h : a = b) (x y : R.G a) :
    (h ▸ R.add x y : R.G b) = R.add (h ▸ x) (h ▸ y) := by
  cases h; rfl

private theorem castG_mul_left (R : GradedCommRing) {a b c : Int} (h : a = b)
    (x : R.G a) (y : R.G c) :
    R.mul (h ▸ x) y = (congrArg (· + c) h) ▸ R.mul x y := by
  cases h; rfl

private theorem castG_mul_right (R : GradedCommRing) {a b c : Int} (h : b = c)
    (x : R.G a) (y : R.G b) :
    R.mul x (h ▸ y) = (congrArg (a + ·) h) ▸ R.mul x y := by
  cases h; rfl

private theorem add_left_cancel (R : GradedCommRing) {n : Int} {a b c : R.G n}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem add_right_cancel (R : GradedCommRing) {n : Int} {a b c : R.G n}
    (h : R.add a c = R.add b c) : a = b := by
  rw [R.add_comm a c, R.add_comm b c] at h
  exact add_left_cancel R h

private theorem zero_mul (R : GradedCommRing) {m n : Int} (y : R.G n) :
    R.mul (R.zero m) y = R.zero (m + n) := by
  have h : R.add (R.mul (R.zero m) y) (R.mul (R.zero m) y) =
      R.add (R.zero (m + n)) (R.mul (R.zero m) y) := by
    rw [← R.right_distrib, R.zero_add, R.zero_add]
  exact add_right_cancel R h

private theorem mul_eq_zero_of_mul_unit_right (R : GradedCommRing) {m d : Int}
    (u : GradedUnit R d) (x : R.G m) (h : R.mul x u.val = R.zero (m + d)) :
    x = R.zero m := by
  have h1 : R.mul (R.mul x u.val) u.inv = R.zero ((m + d) + (-d)) := by
    rw [h, zero_mul]
  have h2 : (Int.add_assoc m d (-d)) ▸ R.mul (R.mul x u.val) u.inv =
      R.mul x (R.mul u.val u.inv) := R.mul_assoc x u.val u.inv
  have h3 : R.mul x (R.mul u.val u.inv) = R.zero (m + (d + -d)) := by
    rw [← h2, h1, castG_zero]
  have h4 : R.mul x R.one = R.zero (m + 0) := by
    rw [← u.mul_inv, castG_mul_right, h3, castG_zero]
  have h5 : (Int.add_zero m) ▸ R.mul x R.one = R.zero m := by
    rw [h4, castG_zero]
  rw [R.mul_one] at h5
  exact h5

private theorem mul_eq_zero_of_mul_unit_left_inv (R : GradedCommRing) {m d : Int}
    (u : GradedUnit R d) (x : R.G m) (h : R.mul x u.inv = R.zero (m + -d)) :
    x = R.zero m := by
  have h1 : R.mul (R.mul x u.inv) u.val = R.zero ((m + -d) + d) := by
    rw [h, zero_mul]
  have h2 : (Int.add_assoc m (-d) d) ▸ R.mul (R.mul x u.inv) u.val =
      R.mul x (R.mul u.inv u.val) := R.mul_assoc x u.inv u.val
  have h3 : R.mul x (R.mul u.inv u.val) = R.zero (m + (-d + d)) := by
    rw [← h2, h1, castG_zero]
  have h4 : R.mul x R.one = R.zero (m + 0) := by
    rw [← u.inv_mul, castG_mul_right, h3, castG_zero]
  have h5 : (Int.add_zero m) ▸ R.mul x R.one = R.zero m := by
    rw [h4, castG_zero]
  rw [R.mul_one] at h5
  exact h5

private theorem odd_sq_mod2 (d : Int) (hd : IsOdd d) : ((d * d) % 2 == 0) = false := by
  unfold IsOdd at hd
  have h1 : d % 2 = 1 := by omega
  have h2 : (d * d) % 2 = 1 := by
    rw [Int.mul_emod, h1]
    rfl
  rw [h2]
  rfl

private theorem odd_unit_implies_char_two (R : GradedCommRing) (d : Int)
    (hodd : IsOdd d) (u : GradedUnit R d) : IsCharTwo R := by
  have hcomm := R.mul_comm_graded u.val u.val
  rw [odd_sq_mod2 d hodd] at hcomm
  simp only [Bool.false_eq_true, ite_false] at hcomm
  have h2u2 : R.add (R.mul u.val u.val) (R.mul u.val u.val) = R.zero (d + d) := by
    have hneg := congrArg (R.add · (R.mul u.val u.val)) hcomm
    rw [R.add_left_neg] at hneg
    exact hneg
  have hmul1 : R.mul (R.add (R.mul u.val u.val) (R.mul u.val u.val)) u.inv =
      R.zero ((d + d) + (-d)) := by
    rw [h2u2, zero_mul]
  have hu2v : ((by omega : (d + d) + (-d) = d)) ▸ R.mul (R.mul u.val u.val) u.inv = u.val := by
    have h1 := R.mul_assoc u.val u.val u.inv
    have h2 : (congrArg (d + ·) (Int.add_right_neg d)) ▸ R.mul u.val (R.mul u.val u.inv) =
        R.mul u.val R.one := by
      rw [← u.mul_inv, castG_mul_right]
    have h3 : (Int.add_zero d) ▸ R.mul u.val R.one = u.val := R.mul_one u.val
    calc
      ((by omega : (d + d) + (-d) = d)) ▸ R.mul (R.mul u.val u.val) u.inv
          = (Int.add_zero d) ▸
              ((congrArg (d + ·) (Int.add_right_neg d)) ▸
                ((Int.add_assoc d d (-d)) ▸ R.mul (R.mul u.val u.val) u.inv)) := by
            rw [castG_trans, castG_trans]
      _ = (Int.add_zero d) ▸ ((congrArg (d + ·) (Int.add_right_neg d)) ▸
              R.mul u.val (R.mul u.val u.inv)) := by rw [h1]
      _ = (Int.add_zero d) ▸ R.mul u.val R.one := by rw [h2]
      _ = u.val := h3
  have h2u : R.add u.val u.val = R.zero d := by
    have h1 : ((by omega : (d + d) + (-d) = d)) ▸
        R.mul (R.add (R.mul u.val u.val) (R.mul u.val u.val)) u.inv = R.zero d := by
      rw [hmul1, castG_zero]
    rw [R.right_distrib, castG_add, hu2v] at h1
    exact h1
  have h2one : R.add R.one R.one = R.zero 0 := by
    have h1 : (Int.add_right_neg d) ▸ R.mul (R.add u.val u.val) u.inv = R.zero 0 := by
      rw [h2u, zero_mul, castG_zero]
    rw [R.right_distrib, castG_add, u.mul_inv] at h1
    exact h1
  intro n x
  have h1 : (Int.zero_add n) ▸ R.mul (R.add R.one R.one) x = R.zero n := by
    rw [h2one, zero_mul, castG_zero]
  rw [R.right_distrib, castG_add, R.one_mul] at h1
  exact h1

private theorem char_two_neg_eq_self (R : GradedCommRing) (h2 : IsCharTwo R)
    {n : Int} (x : R.G n) : R.neg x = x := by
  have h : R.add (R.neg x) x = R.add x x := by
    rw [R.add_left_neg, h2 n x]
  exact add_right_cancel R h

private theorem char_two_strictly_comm (R : GradedCommRing) (h2 : IsCharTwo R) :
    IsStrictlyComm R := by
  intro m n x y
  have hc := R.mul_comm_graded x y
  cases hp : ((m * n) % 2 == 0)
  · rw [hp] at hc
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [char_two_neg_eq_self R h2] at hc
    exact hc
  · rw [hp] at hc
    simp only [ite_true] at hc
    exact hc

private theorem ofNat_add_negSucc (k : Nat) : Int.ofNat (k + 1) + Int.negSucc k = 0 :=
  Int.add_right_neg (Int.ofNat (k + 1))

private theorem negSucc_add_ofNat (k : Nat) : Int.negSucc k + Int.ofNat (k + 1) = 0 :=
  Int.add_left_neg (Int.ofNat (k + 1))

private theorem natPowUnit_comm_val (R : GradedCommRing) (u : GradedUnit R 1) :
    ∀ k : Nat, (by omega : 1 + Int.ofNat k = Int.ofNat k + 1) ▸ R.mul u.val (natPowUnit R u k) =
      R.mul (natPowUnit R u k) u.val
  | 0 => (R.mul_one u.val).trans (R.one_mul u.val).symm
  | k + 1 => by
    have ih := natPowUnit_comm_val R u k
    change (by omega : 1 + (Int.ofNat k + 1) = (Int.ofNat k + 1) + 1) ▸
        R.mul u.val (R.mul (natPowUnit R u k) u.val) =
      R.mul (R.mul (natPowUnit R u k) u.val) u.val
    have h1 := (R.mul_assoc u.val (natPowUnit R u k) u.val).symm
    have hk : 1 + Int.ofNat k = Int.ofNat k + 1 := by omega
    have hstep1 : (by omega : 1 + (Int.ofNat k + 1) = (Int.ofNat k + 1) + 1) ▸
          R.mul u.val (R.mul (natPowUnit R u k) u.val) =
        (congrArg (· + 1) hk) ▸
          R.mul (R.mul u.val (natPowUnit R u k)) u.val := by
      rw [h1]
    rw [hstep1, ← castG_mul_left R hk, ih]

private theorem negSuccPowUnit_comm_inv (R : GradedCommRing) (u : GradedUnit R 1) :
    ∀ k : Nat, (by omega : (-1 : Int) + Int.negSucc k = Int.negSucc k + (-1)) ▸
      R.mul u.inv (negSuccPowUnit R u k) = R.mul (negSuccPowUnit R u k) u.inv
  | 0 => rfl
  | k + 1 => by
    have ih := negSuccPowUnit_comm_inv R u k
    change (by omega : (-1 : Int) + (Int.negSucc k + (-1)) = (Int.negSucc k + (-1)) + (-1)) ▸
        R.mul u.inv (R.mul (negSuccPowUnit R u k) u.inv) =
      R.mul (R.mul (negSuccPowUnit R u k) u.inv) u.inv
    have h1 := (R.mul_assoc u.inv (negSuccPowUnit R u k) u.inv).symm
    have hk : (-1 : Int) + Int.negSucc k = Int.negSucc k + (-1) := by omega
    have hstep1 : (by omega : (-1 : Int) + (Int.negSucc k + (-1)) = (Int.negSucc k + (-1)) + (-1)) ▸
          R.mul u.inv (R.mul (negSuccPowUnit R u k) u.inv) =
        (congrArg (· + (-1 : Int)) hk) ▸
          R.mul (R.mul u.inv (negSuccPowUnit R u k)) u.inv := by
      rw [h1]
    rw [hstep1, ← castG_mul_left R hk, ih]

private theorem natPow_mul_negSuccPow (R : GradedCommRing) (u : GradedUnit R 1) :
    ∀ k : Nat, (ofNat_add_negSucc k) ▸
      R.mul (natPowUnit R u (k + 1)) (negSuccPowUnit R u k) = R.one
  | 0 => by
    have h1 : (Int.zero_add 1) ▸ R.mul R.one u.val = u.val := R.one_mul u.val
    have hstep : (ofNat_add_negSucc 0) ▸ R.mul (R.mul R.one u.val) u.inv =
        (Int.add_right_neg 1) ▸ R.mul ((Int.zero_add 1) ▸ R.mul R.one u.val) u.inv := by
      rw [castG_mul_left R (Int.zero_add 1) (R.mul R.one u.val) u.inv]
    change (ofNat_add_negSucc 0) ▸ R.mul (R.mul R.one u.val) u.inv = R.one
    rw [hstep, h1]
    exact u.mul_inv
  | k + 1 => by
    have ih := natPow_mul_negSuccPow R u k
    have hcomm := negSuccPowUnit_comm_inv R u k
    have h1 : (by omega : 1 + (-1 + Int.negSucc k) = Int.negSucc k) ▸
        R.mul u.val (R.mul u.inv (negSuccPowUnit R u k)) = negSuccPowUnit R u k := by
      have ha2 := R.mul_assoc u.val u.inv (negSuccPowUnit R u k)
      have hs : (by omega : 1 + (-1 + Int.negSucc k) = Int.negSucc k) ▸
            R.mul u.val (R.mul u.inv (negSuccPowUnit R u k)) =
          (Int.zero_add (Int.negSucc k)) ▸
            R.mul ((Int.add_right_neg 1) ▸ R.mul u.val u.inv) (negSuccPowUnit R u k) := by
        rw [← ha2, castG_mul_left R (Int.add_right_neg 1) (R.mul u.val u.inv) (negSuccPowUnit R u k)]
        exact castG_trans2 R (Int.add_assoc 1 (-1) (Int.negSucc k))
          (by omega : 1 + (-1 + Int.negSucc k) = Int.negSucc k)
          (congrArg (· + Int.negSucc k) (Int.add_right_neg 1))
          (Int.zero_add (Int.negSucc k)) _
      rw [hs, u.mul_inv]
      exact R.one_mul (negSuccPowUnit R u k)
    have hA : Int.ofNat (k + 1) + 1 + (Int.negSucc k + -1) = 0 := by
      have := ofNat_add_negSucc k; omega
    have hB : Int.ofNat (k + 1) + 1 + (-1 + Int.negSucc k) = 0 := by
      have := ofNat_add_negSucc k; omega
    have hC : Int.ofNat (k + 1) + (1 + (-1 + Int.negSucc k)) = 0 := by
      have := ofNat_add_negSucc k; omega
    change hA ▸ R.mul (R.mul (natPowUnit R u (k + 1)) u.val) (R.mul (negSuccPowUnit R u k) u.inv) = R.one
    have ha1 := R.mul_assoc (natPowUnit R u (k + 1)) u.val (R.mul u.inv (negSuccPowUnit R u k))
    have hs1 : hA ▸ R.mul (R.mul (natPowUnit R u (k + 1)) u.val) (R.mul (negSuccPowUnit R u k) u.inv) =
        hB ▸ R.mul (R.mul (natPowUnit R u (k + 1)) u.val) (R.mul u.inv (negSuccPowUnit R u k)) := by
      rw [← hcomm, castG_mul_right, castG_trans]
    have hs2 : hB ▸ R.mul (R.mul (natPowUnit R u (k + 1)) u.val) (R.mul u.inv (negSuccPowUnit R u k)) =
        hC ▸ R.mul (natPowUnit R u (k + 1)) (R.mul u.val (R.mul u.inv (negSuccPowUnit R u k))) := by
      rw [← ha1, castG_trans]
    have hs3 : hC ▸ R.mul (natPowUnit R u (k + 1)) (R.mul u.val (R.mul u.inv (negSuccPowUnit R u k))) =
        (ofNat_add_negSucc k) ▸ R.mul (natPowUnit R u (k + 1))
          ((by omega : 1 + (-1 + Int.negSucc k) = Int.negSucc k) ▸
            R.mul u.val (R.mul u.inv (negSuccPowUnit R u k))) := by
      rw [castG_mul_right, castG_trans]
    rw [hs1, hs2, hs3, h1]
    exact ih

private theorem negSuccPow_mul_natPow (R : GradedCommRing) (u : GradedUnit R 1) :
    ∀ k : Nat, (negSucc_add_ofNat k) ▸
      R.mul (negSuccPowUnit R u k) (natPowUnit R u (k + 1)) = R.one
  | 0 => by
    have h1 : (Int.zero_add 1) ▸ R.mul R.one u.val = u.val := R.one_mul u.val
    have hstep : (negSucc_add_ofNat 0) ▸ R.mul u.inv (R.mul R.one u.val) =
        (Int.add_left_neg 1) ▸ R.mul u.inv ((Int.zero_add 1) ▸ R.mul R.one u.val) := by
      rw [castG_mul_right R (Int.zero_add 1) u.inv (R.mul R.one u.val)]
    change (negSucc_add_ofNat 0) ▸ R.mul u.inv (R.mul R.one u.val) = R.one
    rw [hstep, h1]
    exact u.inv_mul
  | k + 1 => by
    have ih := negSuccPow_mul_natPow R u k
    have hcomm := natPowUnit_comm_val R u (k + 1)
    have h1 : (by omega : (-1 : Int) + (1 + Int.ofNat (k + 1)) = Int.ofNat (k + 1)) ▸
        R.mul u.inv (R.mul u.val (natPowUnit R u (k + 1))) = natPowUnit R u (k + 1) := by
      have ha2 := R.mul_assoc u.inv u.val (natPowUnit R u (k + 1))
      have hs : (by omega : (-1 : Int) + (1 + Int.ofNat (k + 1)) = Int.ofNat (k + 1)) ▸
            R.mul u.inv (R.mul u.val (natPowUnit R u (k + 1))) =
          (Int.zero_add (Int.ofNat (k + 1))) ▸
            R.mul ((Int.add_left_neg 1) ▸ R.mul u.inv u.val) (natPowUnit R u (k + 1)) := by
        rw [← ha2, castG_mul_left R (Int.add_left_neg 1) (R.mul u.inv u.val) (natPowUnit R u (k + 1))]
        exact castG_trans2 R (Int.add_assoc (-1) 1 (Int.ofNat (k + 1)))
          (by omega : (-1 : Int) + (1 + Int.ofNat (k + 1)) = Int.ofNat (k + 1))
          (congrArg (· + Int.ofNat (k + 1)) (Int.add_left_neg 1))
          (Int.zero_add (Int.ofNat (k + 1))) _
      rw [hs, u.inv_mul]
      exact R.one_mul (natPowUnit R u (k + 1))
    have hA : (Int.negSucc k + -1) + (Int.ofNat (k + 1) + 1) = 0 := by
      have := negSucc_add_ofNat k; omega
    have hB : (Int.negSucc k + -1) + (1 + Int.ofNat (k + 1)) = 0 := by
      have := negSucc_add_ofNat k; omega
    have hC : Int.negSucc k + (-1 + (1 + Int.ofNat (k + 1))) = 0 := by
      have := negSucc_add_ofNat k; omega
    change hA ▸ R.mul (R.mul (negSuccPowUnit R u k) u.inv) (R.mul (natPowUnit R u (k + 1)) u.val) = R.one
    have ha1 := R.mul_assoc (negSuccPowUnit R u k) u.inv (R.mul u.val (natPowUnit R u (k + 1)))
    have hs1 : hA ▸ R.mul (R.mul (negSuccPowUnit R u k) u.inv) (R.mul (natPowUnit R u (k + 1)) u.val) =
        hB ▸ R.mul (R.mul (negSuccPowUnit R u k) u.inv) (R.mul u.val (natPowUnit R u (k + 1))) := by
      rw [← hcomm, castG_mul_right, castG_trans]
    have hs2 : hB ▸ R.mul (R.mul (negSuccPowUnit R u k) u.inv) (R.mul u.val (natPowUnit R u (k + 1))) =
        hC ▸ R.mul (negSuccPowUnit R u k) (R.mul u.inv (R.mul u.val (natPowUnit R u (k + 1)))) := by
      rw [← ha1, castG_trans]
    have hs3 : hC ▸ R.mul (negSuccPowUnit R u k) (R.mul u.inv (R.mul u.val (natPowUnit R u (k + 1)))) =
        (negSucc_add_ofNat k) ▸ R.mul (negSuccPowUnit R u k)
          ((by omega : (-1 : Int) + (1 + Int.ofNat (k + 1)) = Int.ofNat (k + 1)) ▸
            R.mul u.inv (R.mul u.val (natPowUnit R u (k + 1)))) := by
      rw [castG_mul_right, castG_trans]
    rw [hs1, hs2, hs3, h1]
    exact ih

private theorem intPowUnit_mul_neg (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) :
    (Int.add_right_neg n) ▸ R.mul (intPowUnit R u n) (intPowUnit R u (-n)) = R.one := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact R.mul_one R.one
    | succ m => exact natPow_mul_negSuccPow R u m
  | negSucc k =>
    exact negSuccPow_mul_natPow R u k

private theorem intPowUnit_neg_mul (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) :
    (Int.add_left_neg n) ▸ R.mul (intPowUnit R u (-n)) (intPowUnit R u n) = R.one := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact R.mul_one R.one
    | succ m => exact negSuccPow_mul_natPow R u m
  | negSucc k =>
    exact natPow_mul_negSuccPow R u k

private theorem shift_left_inv (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) (x : R.G 0) :
    shiftToZero R u n (shiftFromZero R u n x) = x := by
  unfold shiftToZero shiftFromZero
  have ha := R.mul_assoc x (intPowUnit R u n) (intPowUnit R u (-n))
  have hs1 : (Int.add_right_neg n) ▸
        R.mul ((Int.zero_add n) ▸ R.mul x (intPowUnit R u n)) (intPowUnit R u (-n)) =
      (Int.add_zero 0) ▸ R.mul x ((Int.add_right_neg n) ▸
        R.mul (intPowUnit R u n) (intPowUnit R u (-n))) := by
    rw [castG_mul_left, castG_mul_right, ← ha, castG_trans, castG_trans]
  rw [hs1, intPowUnit_mul_neg]
  exact R.mul_one x

private theorem shift_right_inv (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) (y : R.G n) :
    shiftFromZero R u n (shiftToZero R u n y) = y := by
  unfold shiftFromZero shiftToZero
  have ha := R.mul_assoc y (intPowUnit R u (-n)) (intPowUnit R u n)
  have hs1 : (Int.zero_add n) ▸
        R.mul ((Int.add_right_neg n) ▸ R.mul y (intPowUnit R u (-n))) (intPowUnit R u n) =
      (Int.add_zero n) ▸ R.mul y ((Int.add_left_neg n) ▸
        R.mul (intPowUnit R u (-n)) (intPowUnit R u n)) := by
    rw [castG_mul_left, castG_mul_right, ← ha, castG_trans, castG_trans, castG_trans]
  rw [hs1, intPowUnit_neg_mul]
  exact R.mul_one y

private theorem shift_add (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) (x y : R.G 0) :
    shiftFromZero R u n (R.add x y) = R.add (shiftFromZero R u n x) (shiftFromZero R u n y) := by
  unfold shiftFromZero
  rw [R.right_distrib, castG_add]

/-! ### Part 2: Binomial Arithmetic Mod 2 & Integer Vandermonde for Tate Steenrod Squares -/

private theorem binomNatMod2_zero_right (n : Nat) : binomNatMod2 n 0 = true := by
  cases n <;> rfl

private theorem binomNatMod2_gt : ∀ (n k : Nat), n < k → binomNatMod2 n k = false
  | 0, k + 1, _ => rfl
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    simp only [binomNatMod2]
    rw [binomNatMod2_gt n k (by omega), binomNatMod2_gt n (k + 1) (by omega)]
    rfl

private theorem binomNatMod2_self : ∀ n : Nat, binomNatMod2 n n = true
  | 0 => rfl
  | n + 1 => by
    simp only [binomNatMod2]
    rw [binomNatMod2_self n, binomNatMod2_gt n (n + 1) (by omega)]
    rfl

private theorem binomIntMod2_zero_right (n : Int) : binomIntMod2 n 0 = true := by
  cases n with
  | ofNat m => exact binomNatMod2_zero_right m
  | negSucc m => exact binomNatMod2_zero_right (m + 0)

private theorem binomIntMod2_pascal (n : Int) (k : Nat) :
    binomIntMod2 (n + 1) (k + 1) = xor (binomIntMod2 n k) (binomIntMod2 n (k + 1)) := by
  cases n with
  | ofNat m => rfl
  | negSucc m =>
    cases m with
    | zero =>
      change binomNatMod2 0 (k + 1) = xor (binomNatMod2 (0 + k) k) (binomNatMod2 (0 + (k + 1)) (k + 1))
      rw [Nat.zero_add, Nat.zero_add, binomNatMod2_self k, binomNatMod2_self (k + 1)]
      rfl
    | succ r =>
      change binomNatMod2 (r + (k + 1)) (k + 1) =
        xor (binomNatMod2 ((r + 1) + k) k) (binomNatMod2 ((r + 1) + (k + 1)) (k + 1))
      have h1 : (r + 1) + (k + 1) = (r + (k + 1)) + 1 := by omega
      have h2 : (r + 1) + k = r + (k + 1) := by omega
      rw [h1, h2]
      have hrec : binomNatMod2 (r + (k + 1) + 1) (k + 1) =
          xor (binomNatMod2 (r + (k + 1)) k) (binomNatMod2 (r + (k + 1)) (k + 1)) := rfl
      rw [hrec]
      cases binomNatMod2 (r + (k + 1)) k <;> cases binomNatMod2 (r + (k + 1)) (k + 1) <;> rfl

private theorem foldXor_congr (n : Nat) {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : foldXor n f = foldXor n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem foldXor_xor (n : Nat) (f g : Nat → Bool) :
    foldXor n (fun i => xor (f i) (g i)) = xor (foldXor n f) (foldXor n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor, ih]
    cases foldXor m f <;> cases foldXor m g <;> cases f m <;> cases g m <;> rfl

private theorem foldXor_shift (n : Nat) (f : Nat → Bool) :
    foldXor (n + 1) f = xor (f 0) (foldXor n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    simp only [foldXor]
    cases f 0 <;> rfl
  | succ m ih =>
    have h1 : foldXor (m + 2) f = xor (foldXor (m + 1) f) (f (m + 1)) := rfl
    have h2 : foldXor (m + 1) (fun i => f (i + 1)) =
        xor (foldXor m (fun i => f (i + 1))) (f (m + 1)) := rfl
    rw [h1, ih, h2]
    cases f 0 <;> cases foldXor m (fun i => f (i + 1)) <;> cases f (m + 1) <;> rfl

private theorem foldXor_and_const_left (n : Nat) (c : Bool) (f : Nat → Bool) :
    foldXor n (fun i => c && f i) = (c && foldXor n f) := by
  induction n with
  | zero => cases c <;> rfl
  | succ m ih =>
    simp only [foldXor, ih]
    cases c <;> cases foldXor m f <;> cases f m <;> rfl

private theorem vandermonde_zero (b : Int) (k : Nat) :
    binomIntMod2 (0 + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 0 i && binomIntMod2 b (k - i)) := by
  rw [Int.zero_add, foldXor_shift]
  have h0 : (binomIntMod2 0 0 && binomIntMod2 b (k - 0)) = binomIntMod2 b k := by
    simp [binomIntMod2, binomNatMod2]
  have hrest : foldXor k (fun i => binomIntMod2 0 (i + 1) && binomIntMod2 b (k - (i + 1))) = false := by
    have : ∀ m, foldXor m (fun _ => false) = false := by
      intro m; induction m with
      | zero => rfl
      | succ r ih => simp [foldXor, ih]
    rw [foldXor_congr k (g := fun _ => false) (fun i _ => by simp [binomIntMod2, binomNatMod2])]
    exact this k
  rw [h0, hrest]
  cases binomIntMod2 b k <;> rfl

private theorem vandermonde_step_succ (a b : Int)
    (ih : ∀ k : Nat, binomIntMod2 (a + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i))) :
    ∀ k : Nat, binomIntMod2 ((a + 1) + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 (a + 1) i && binomIntMod2 b (k - i))
  | 0 => by
    simp only [foldXor, Nat.sub_zero, binomIntMod2_zero_right]
    rfl
  | k + 1 => by
    have hdeg : (a + 1) + b = (a + b) + 1 := by omega
    rw [hdeg, binomIntMod2_pascal, ih k, ih (k + 1)]
    rw [foldXor_shift (k + 1) (fun i => binomIntMod2 (a + 1) i && binomIntMod2 b (k + 1 - i))]
    have hterm0 : (binomIntMod2 (a + 1) 0 && binomIntMod2 b (k + 1 - 0)) =
        (binomIntMod2 a 0 && binomIntMod2 b (k + 1 - 0)) := by
      rw [binomIntMod2_zero_right, binomIntMod2_zero_right]
    rw [hterm0]
    have hsplit : foldXor (k + 1) (fun i => binomIntMod2 (a + 1) (i + 1) && binomIntMod2 b (k + 1 - (i + 1))) =
        xor (foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i)))
            (foldXor (k + 1) (fun i => binomIntMod2 a (i + 1) && binomIntMod2 b (k - i))) := by
      rw [← foldXor_xor]
      apply foldXor_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub, binomIntMod2_pascal]
      cases binomIntMod2 a i <;> cases binomIntMod2 a (i + 1) <;> cases binomIntMod2 b (k - i) <;> rfl
    rw [hsplit]
    have hright : foldXor (k + 2) (fun i => binomIntMod2 a i && binomIntMod2 b (k + 1 - i)) =
        xor (binomIntMod2 a 0 && binomIntMod2 b (k + 1 - 0))
            (foldXor (k + 1) (fun i => binomIntMod2 a (i + 1) && binomIntMod2 b (k - i))) := by
      rw [foldXor_shift]
      congr 1
      apply foldXor_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]
    rw [hright]
    cases foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i)) <;>
    cases (binomIntMod2 a 0 && binomIntMod2 b (k + 1 - 0)) <;>
    cases foldXor (k + 1) (fun i => binomIntMod2 a (i + 1) && binomIntMod2 b (k - i)) <;> rfl

private theorem vandermonde_step_pred (a b : Int)
    (ih : ∀ k : Nat, binomIntMod2 ((a + 1) + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 (a + 1) i && binomIntMod2 b (k - i))) :
    ∀ k : Nat, binomIntMod2 (a + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i))
  | 0 => by
    simp only [foldXor, Nat.sub_zero, binomIntMod2_zero_right]
    rfl
  | k + 1 => by
    have ihk := vandermonde_step_pred a b ih k
    have hsucc := ih (k + 1)
    have hdeg : (a + 1) + b = (a + b) + 1 := by omega
    rw [hdeg, binomIntMod2_pascal, ihk] at hsucc
    rw [foldXor_shift (k + 1) (fun i => binomIntMod2 (a + 1) i && binomIntMod2 b (k + 1 - i))] at hsucc
    have hterm0 : (binomIntMod2 (a + 1) 0 && binomIntMod2 b (k + 1 - 0)) =
        (binomIntMod2 a 0 && binomIntMod2 b (k + 1 - 0)) := by
      rw [binomIntMod2_zero_right, binomIntMod2_zero_right]
    rw [hterm0] at hsucc
    have hsplit : foldXor (k + 1) (fun i => binomIntMod2 (a + 1) (i + 1) && binomIntMod2 b (k + 1 - (i + 1))) =
        xor (foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i)))
            (foldXor (k + 1) (fun i => binomIntMod2 a (i + 1) && binomIntMod2 b (k - i))) := by
      rw [← foldXor_xor]
      apply foldXor_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub, binomIntMod2_pascal]
      cases binomIntMod2 a i <;> cases binomIntMod2 a (i + 1) <;> cases binomIntMod2 b (k - i) <;> rfl
    rw [hsplit] at hsucc
    have hgoal : foldXor (k + 2) (fun i => binomIntMod2 a i && binomIntMod2 b (k + 1 - i)) =
        xor (binomIntMod2 a 0 && binomIntMod2 b (k + 1 - 0))
            (foldXor (k + 1) (fun i => binomIntMod2 a (i + 1) && binomIntMod2 b (k - i))) := by
      rw [foldXor_shift]
      congr 1
      apply foldXor_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]
    rw [hgoal]
    generalize foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i)) = A at hsucc
    generalize binomIntMod2 (a + b) (k + 1) = B at hsucc ⊢
    generalize (binomIntMod2 a 0 && binomIntMod2 b (k + 1 - 0)) = C at hsucc ⊢
    generalize foldXor (k + 1) (fun i => binomIntMod2 a (i + 1) && binomIntMod2 b (k - i)) = D at hsucc ⊢
    cases A <;> cases B <;> cases C <;> cases D <;> simp_all

private theorem vandermonde_int_mod2 (a b : Int) :
    ∀ k : Nat, binomIntMod2 (a + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i)) := by
  cases a with
  | ofNat m =>
    induction m with
    | zero => exact vandermonde_zero b
    | succ r ih => exact vandermonde_step_succ (Int.ofNat r) b ih
  | negSucc m =>
    induction m with
    | zero =>
      apply vandermonde_step_pred (Int.negSucc 0) b
      exact vandermonde_zero b
    | succ r ih =>
      apply vandermonde_step_pred (Int.negSucc (r + 1)) b
      have h : Int.negSucc (r + 1) + 1 = Int.negSucc r := rfl
      rw [h]
      exact ih

private theorem tateSq_cartan (a b : Int) (k : Nat) (x : laurentF2.G a) (y : laurentF2.G b) :
    tateSq k (laurentF2.mul x y) =
      foldXor (k + 1) (fun i => tateSq i x && tateSq (k - i) y) := by
  unfold tateSq laurentF2
  dsimp only
  rw [vandermonde_int_mod2 a b k]
  rw [← foldXor_and_const_left]
  apply foldXor_congr
  intro i _
  cases x <;> cases y <;> cases binomIntMod2 a i <;> cases binomIntMod2 b (k - i) <;> rfl

/-! ### Part 3: Dual Steenrod Algebra $\mathcal{A}_*$, Comodule Primitives, and Cobar Acyclicity -/

private def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

private def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

private theorem factNat_pos : ∀ n : Nat, 0 < factNat n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

private theorem chooseNat_gt : ∀ (x y : Nat), x < y → chooseNat x y = 0
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | p + 1, q + 1, h => by
    simp only [chooseNat]
    rw [chooseNat_gt p q (by omega), chooseNat_gt p (q + 1) (by omega)]

private theorem chooseNat_self : ∀ n : Nat, chooseNat n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [chooseNat]
    rw [chooseNat_self n, chooseNat_gt n (n + 1) (by omega)]

private theorem binomNatMod2_eq_choose (n k : Nat) :
    binomNatMod2 n k = (chooseNat n k % 2 == 1) := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ r =>
      simp only [binomNatMod2, chooseNat, ih r, ih (r + 1)]
      have h1 : chooseNat m r % 2 = 0 ∨ chooseNat m r % 2 = 1 := by omega
      have h2 : chooseNat m (r + 1) % 2 = 0 ∨ chooseNat m (r + 1) % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have h3 : (chooseNat m r + chooseNat m (r + 1)) % 2 = 0 := by omega
        simp [h1, h2, h3]
      · have h3 : (chooseNat m r + chooseNat m (r + 1)) % 2 = 1 := by omega
        simp [h1, h2, h3]
      · have h3 : (chooseNat m r + chooseNat m (r + 1)) % 2 = 1 := by omega
        simp [h1, h2, h3]
      · have h3 : (chooseNat m r + chooseNat m (r + 1)) % 2 = 0 := by omega
        simp [h1, h2, h3]

private theorem chooseNat_mul_fact : ∀ (s a b : Nat), a + b = s →
    chooseNat (a + b) a * factNat a * factNat b = factNat (a + b)
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | _ + 1, 0, b, _ => by
    simp [chooseNat, factNat]
  | _ + 1, a + 1, 0, _ => by
    rw [Nat.add_zero, chooseNat_self (a + 1)]
    simp [factNat]
  | s + 1, a + 1, b + 1, h => by
    have hdeg : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
    rw [hdeg]
    have hrec : chooseNat ((a + b + 1) + 1) (a + 1) =
        chooseNat (a + b + 1) a + chooseNat (a + b + 1) (a + 1) := rfl
    rw [hrec, Nat.add_mul, Nat.add_mul]
    have ih1 := chooseNat_mul_fact s a (b + 1) (by omega)
    have ih2 := chooseNat_mul_fact s (a + 1) b (by omega)
    have he1 : a + (b + 1) = a + b + 1 := by omega
    have he2 : (a + 1) + b = a + b + 1 := by omega
    rw [he1] at ih1
    rw [he2] at ih2
    have t1 : chooseNat (a + b + 1) a * factNat (a + 1) * factNat (b + 1) =
        (a + 1) * factNat (a + b + 1) := by
      calc
        chooseNat (a + b + 1) a * factNat (a + 1) * factNat (b + 1)
            = (a + 1) * (chooseNat (a + b + 1) a * factNat a * factNat (b + 1)) := by
              simp only [factNat]; ac_rfl
        _ = (a + 1) * factNat (a + b + 1) := by rw [ih1]
    have t2 : chooseNat (a + b + 1) (a + 1) * factNat (a + 1) * factNat (b + 1) =
        (b + 1) * factNat (a + b + 1) := by
      calc
        chooseNat (a + b + 1) (a + 1) * factNat (a + 1) * factNat (b + 1)
            = (b + 1) * (chooseNat (a + b + 1) (a + 1) * factNat (a + 1) * factNat b) := by
              simp only [factNat]; ac_rfl
        _ = (b + 1) * factNat (a + b + 1) := by rw [ih2]
    rw [t1, t2, ← Nat.add_mul]
    have hsum : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
    rw [hsum]
    rfl

private theorem chooseNat_trinomial_assoc (a b c : Nat) :
    chooseNat (a + b) a * chooseNat (a + b + c) (a + b) =
    chooseNat (b + c) b * chooseNat (a + b + c) a := by
  have hpos : 0 < factNat a * factNat b * factNat c :=
    Nat.mul_pos (Nat.mul_pos (factNat_pos a) (factNat_pos b)) (factNat_pos c)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have lhs_eq : (chooseNat (a + b) a * chooseNat (a + b + c) (a + b)) *
      (factNat a * factNat b * factNat c) = factNat (a + b + c) := by
    calc
      (chooseNat (a + b) a * chooseNat (a + b + c) (a + b)) *
          (factNat a * factNat b * factNat c)
          = chooseNat (a + b + c) (a + b) * (chooseNat (a + b) a * factNat a * factNat b) * factNat c := by ac_rfl
      _ = chooseNat (a + b + c) (a + b) * factNat (a + b) * factNat c := by
            rw [chooseNat_mul_fact (a + b) a b rfl]
      _ = factNat (a + b + c) := chooseNat_mul_fact (a + b + c) (a + b) c rfl
  have rhs_eq : (chooseNat (b + c) b * chooseNat (a + b + c) a) *
      (factNat a * factNat b * factNat c) = factNat (a + b + c) := by
    have hdeg : a + (b + c) = a + b + c := by omega
    calc
      (chooseNat (b + c) b * chooseNat (a + b + c) a) *
          (factNat a * factNat b * factNat c)
          = chooseNat (a + (b + c)) a * factNat a * (chooseNat (b + c) b * factNat b * factNat c) := by
            rw [hdeg]; ac_rfl
      _ = chooseNat (a + (b + c)) a * factNat a * factNat (b + c) := by
            rw [chooseNat_mul_fact (b + c) b c rfl]
      _ = factNat (a + (b + c)) := chooseNat_mul_fact (a + (b + c)) a (b + c) rfl
      _ = factNat (a + b + c) := by rw [hdeg]
  rw [lhs_eq, rhs_eq]

private theorem binomNatMod2_coassoc (a b c : Nat) :
    (binomNatMod2 (a + b) a && binomNatMod2 (a + b + c) (a + b)) =
    (binomNatMod2 (b + c) b && binomNatMod2 (a + b + c) a) := by
  rw [binomNatMod2_eq_choose, binomNatMod2_eq_choose, binomNatMod2_eq_choose, binomNatMod2_eq_choose]
  have hmul : ∀ x y : Nat, ((x % 2 == 1) && (y % 2 == 1)) = ((x * y) % 2 == 1) := by
    intro x y
    rw [Nat.mul_mod]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
  rw [hmul, hmul, chooseNat_trinomial_assoc]

private theorem coact1_coassoc (M : F2Vec) (f : A1Coalg M) (a b c : Nat) :
    (if binomNatMod2 (a + b) a then coact1 M f (a + b) c else M.zero) =
    (if binomNatMod2 (b + c) b then coact1 M f a (b + c) else M.zero) := by
  unfold coact1
  have hdeg : a + (b + c) = a + b + c := by omega
  rw [hdeg]
  have hc := binomNatMod2_coassoc a b c
  cases h1 : binomNatMod2 (a + b) a <;>
  cases h2 : binomNatMod2 (a + b + c) (a + b) <;>
  cases h3 : binomNatMod2 (b + c) b <;>
  cases h4 : binomNatMod2 (a + b + c) a <;>
  simp_all

private theorem coact1_counits (M : F2Vec) (f : A1Coalg M) (a : Nat) :
    coact1 M f 0 a = f a ∧ coact1 M f a 0 = f a := by
  constructor
  · unfold coact1
    rw [Nat.zero_add, binomNatMod2_zero_right]
    rfl
  · unfold coact1
    rw [Nat.add_zero, binomNatMod2_self]
    rfl

private theorem prim1_incl (M : F2Vec) (m : M.V) :
    IsPrimitive1 M (incl1 M m) ∧ counit1 M (incl1 M m) = m := by
  refine ⟨?_, rfl⟩
  intro a b
  unfold coact1 incl1
  cases a with
  | zero =>
    rw [Nat.zero_add, binomNatMod2_zero_right]
    rfl
  | succ r =>
    simp

private theorem prim1_unique (M : F2Vec) (f : A1Coalg M) (hf : IsPrimitive1 M f) :
    incl1 M (counit1 M f) = f := by
  funext a
  unfold incl1 counit1
  cases a with
  | zero => rfl
  | succ r =>
    have h := hf (r + 1) 0
    rw [(coact1_counits M f (r + 1)).2] at h
    simp only [beq_iff_eq, Nat.succ_ne_zero, ite_false] at h ⊢
    exact h.symm

/-! #### Cobar Contracting Homotopy -/

private theorem foldAddF2_succ (M : F2Vec) (n : Nat) (f : Nat → M.V) :
    foldAddF2 M (n + 1) f = M.add (foldAddF2 M n f) (f n) := rfl

private theorem foldAddF2_congr (M : F2Vec) (n : Nat) {f g : Nat → M.V}
    (h : ∀ i, i < n → f i = g i) : foldAddF2 M n f = foldAddF2 M n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldAddF2]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem foldAddF2_zero (M : F2Vec) (n : Nat) {f : Nat → M.V}
    (h : ∀ i, i < n → f i = M.zero) : foldAddF2 M n f = M.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldAddF2]
    rw [ih (fun i hi => h i (by omega)), h m (by omega), M.zero_add]

private theorem f2vec_cancel_pair (M : F2Vec) (a b c : M.V) :
    M.add (M.add a b) (M.add a (M.add b c)) = c := by
  calc
    M.add (M.add a b) (M.add a (M.add b c))
        = M.add (M.add (M.add a b) a) (M.add b c) := by rw [← M.add_assoc]
    _ = M.add (M.add (M.add a a) b) (M.add b c) := by
          rw [M.add_assoc a b a, M.add_comm b a, ← M.add_assoc a a b]
    _ = M.add b (M.add b c) := by rw [M.add_self, M.zero_add]
    _ = M.add (M.add b b) c := by rw [← M.add_assoc]
    _ = c := by rw [M.add_self, M.zero_add]

private theorem snocZero_tail {s : Nat} (x : Fin (s + 2) → Nat) :
    (fun j : Fin (s + 2) => snocZero x ⟨j.val + 1, by omega⟩) =
    snocZero (fun j : Fin (s + 1) => x ⟨j.val + 1, by omega⟩) := by
  funext j
  unfold snocZero
  rcases Decidable.em (j.val < s + 1) with hj | hj
  · have hj1 : j.val + 1 < s + 2 := by omega
    simp [hj, hj1]
  · have hj1 : ¬ (j.val + 1 < s + 2) := by omega
    simp [hj, hj1]

private theorem mergeIdx_snocZero_lt {s : Nat} (i : Nat) (hi : i < s + 1)
    (x : Fin (s + 2) → Nat) :
    mergeIdx (s := s + 1) ⟨i, by omega⟩ (snocZero x) =
    snocZero (mergeIdx (s := s) ⟨i, hi⟩ x) := by
  funext j
  unfold mergeIdx snocZero
  rcases Decidable.em (j.val < s + 1) with hjs | hjs
  · simp only [hjs, dite_true]
    rcases Decidable.em (j.val < i) with hlt | hlt
    · have hj2 : j.val < s + 2 := by omega
      simp [hlt, hj2]
    · rcases Decidable.em (j.val = i) with heq | heq
      · have hi1 : i < s + 2 := by omega
        have hi2 : i + 1 < s + 2 := by omega
        simp [heq, hi1, hi2]
      · have hj1 : j.val + 1 < s + 2 := by omega
        simp [hlt, heq, hj1]
  · have hjval : j.val = s + 1 := by omega
    have hlt : ¬ (j.val < i) := by omega
    have heq : ¬ (j.val = i) := by omega
    have hj1 : ¬ (j.val + 1 < s + 2) := by omega
    simp [hjs, hlt, heq, hj1]

private theorem mergeIdx_snocZero_last {s : Nat} (x : Fin (s + 2) → Nat) :
    mergeIdx (s := s + 1) ⟨s + 1, by omega⟩ (snocZero x) = x := by
  funext j
  unfold mergeIdx snocZero
  rcases Decidable.em (j.val < s + 1) with hlt | hlt
  · have hj2 : j.val < s + 2 := by omega
    simp [hlt, hj2]
  · have hjval : j.val = s + 1 := by omega
    have h1 : s + 1 < s + 2 := by omega
    have h2 : ¬ (s + 1 + 1 < s + 2) := by omega
    simp only [dite_false, hjval, ite_true, h1, dite_true, h2, Nat.add_zero]
    have hfin : (⟨s + 1, h1⟩ : Fin (s + 2)) = j := Fin.ext hjval.symm
    rw [hfin]
    split <;> rfl

private theorem cobar_homotopy_id (M : F2Vec) (s : Nat) (c : Cobar M (s + 1))
    (x : Fin (s + 2) → Nat) :
    M.add (cobarDiff M s (cobarHomotopy M s c) x)
          (cobarHomotopy M (s + 1) (cobarDiff M (s + 1) c) x) = c x := by
  unfold cobarDiff cobarHomotopy
  dsimp only
  have ht0 : snocZero x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
    unfold snocZero; simp
  rw [ht0, snocZero_tail]
  rw [foldAddF2_succ M (s + 1)]
  have hlast : (if h : s + 1 < s + 2 then
      if binomNatMod2 (snocZero x ⟨s + 1, by omega⟩ + snocZero x ⟨s + 1 + 1, by omega⟩)
          (snocZero x ⟨s + 1, by omega⟩) then
        c (mergeIdx (s := s + 1) ⟨s + 1, h⟩ (snocZero x))
      else M.zero
    else M.zero) = c x := by
    have hlt : s + 1 < s + 2 := by omega
    simp only [hlt, dite_true]
    have ha : snocZero x ⟨s + 1, by omega⟩ = x ⟨s + 1, by omega⟩ := by
      unfold snocZero; simp
    have hb : snocZero x ⟨s + 1 + 1, by omega⟩ = 0 := by
      unfold snocZero; simp
    rw [ha, hb, Nat.add_zero, binomNatMod2_self, mergeIdx_snocZero_last]
    rfl
  rw [hlast]
  have hmerges : foldAddF2 M (s + 1) (fun i =>
      if h : i < s + 2 then
        if binomNatMod2 (snocZero x ⟨i, by omega⟩ + snocZero x ⟨i + 1, by omega⟩)
            (snocZero x ⟨i, by omega⟩) then
          c (mergeIdx (s := s + 1) ⟨i, h⟩ (snocZero x))
        else M.zero
      else M.zero) =
    foldAddF2 M (s + 1) (fun i =>
      if h : i < s + 1 then
        if binomNatMod2 (x ⟨i, by omega⟩ + x ⟨i + 1, by omega⟩) (x ⟨i, by omega⟩) then
          c (snocZero (mergeIdx (s := s) ⟨i, h⟩ x))
        else M.zero
      else M.zero) := by
    apply foldAddF2_congr
    intro i hi
    have hi2 : i < s + 2 := by omega
    simp only [hi, hi2, dite_true]
    have ha : snocZero x ⟨i, by omega⟩ = x ⟨i, by omega⟩ := by
      unfold snocZero; simp [hi2]
    have hb : snocZero x ⟨i + 1, by omega⟩ = x ⟨i + 1, by omega⟩ := by
      unfold snocZero
      have hi3 : i + 1 < s + 2 := by omega
      simp [hi3]
    rw [ha, hb, mergeIdx_snocZero_lt i hi x]
  rw [hmerges]
  exact f2vec_cancel_pair M _ _ (c x)

/-! #### Non-Cocommutative Milnor Coalgebra $\mathcal{A}_*^{(2)} = \mathbb{F}_2[\xi_1, \xi_2]$ -/

private theorem trinomMod2_zero_mid (r t : Nat) :
    trinomMod2 r 0 t = binomNatMod2 (r + t) r := by
  unfold trinomMod2
  rw [Nat.add_zero, Nat.zero_add, binomNatMod2_zero_right]
  cases binomNatMod2 (r + t) r <;> rfl

private theorem coact2_counits (M : F2Vec) (f : A2Coalg M) (a b : Nat) :
    coact2 M f 0 0 a b = f a b ∧ coact2 M f a b 0 0 = f a b := by
  constructor
  · unfold coact2
    have hmin : min (0 / 2) a = 0 := by omega
    rw [hmin]
    simp only [foldAddF2, M.zero_add, Nat.mul_zero, Nat.sub_zero, Nat.zero_add,
      binomNatMod2_zero_right, trinomMod2_zero_mid]
    rfl
  · unfold coact2
    have hmin : min (a / 2) 0 = 0 := by omega
    rw [hmin]
    simp only [foldAddF2, M.zero_add, Nat.mul_zero, Nat.sub_zero, Nat.add_zero,
      binomNatMod2_self, trinomMod2_zero_mid]
    rfl

private theorem coact2_xi2 (M : F2Vec) (m : M.V) (a1 b1 a2 b2 : Nat) :
    coact2 M (xi2Basis M m) a1 b1 a2 b2 =
      if (a1 == 0 && b1 == 1 && a2 == 0 && b2 == 0) ||
         (a1 == 2 && b1 == 0 && a2 == 1 && b2 == 0) ||
         (a1 == 0 && b1 == 0 && a2 == 0 && b2 == 1)
      then m else M.zero := by
  unfold coact2 xi2Basis
  rcases Decidable.em (a1 = 0 ∧ b1 = 1 ∧ a2 = 0 ∧ b2 = 0) with h1 | h1
  · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    simp [foldAddF2, binomNatMod2, trinomMod2, M.zero_add]
  · rcases Decidable.em (a1 = 2 ∧ b1 = 0 ∧ a2 = 1 ∧ b2 = 0) with h2 | h2
    · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
      simp [foldAddF2, binomNatMod2, trinomMod2, M.zero_add]
    · rcases Decidable.em (a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 1) with h3 | h3
      · rcases h3 with ⟨rfl, rfl, rfl, rfl⟩
        simp [foldAddF2, binomNatMod2, trinomMod2, M.zero_add]
      · have hrhs : ((a1 == 0 && b1 == 1 && a2 == 0 && b2 == 0) ||
            (a1 == 2 && b1 == 0 && a2 == 1 && b2 == 0) ||
            (a1 == 0 && b1 == 0 && a2 == 0 && b2 == 1)) = false := by
          cases hcond : ((a1 == 0 && b1 == 1 && a2 == 0 && b2 == 0) ||
            (a1 == 2 && b1 == 0 && a2 == 1 && b2 == 0) ||
            (a1 == 0 && b1 == 0 && a2 == 0 && b2 == 1))
          · rfl
          · exfalso
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            · exact h1 ⟨rfl, rfl, rfl, rfl⟩
            · exact h2 ⟨rfl, rfl, rfl, rfl⟩
            · exact h3 ⟨rfl, rfl, rfl, rfl⟩
        rw [hrhs]
        simp only [Bool.false_eq_true, ite_false]
        apply foldAddF2_zero
        intro s hs
        split
        · have hzero : (a1 + a2 - 3 * s == 0 && b1 + b2 + s == 1) = false := by
            cases hc : (a1 + a2 - 3 * s == 0 && b1 + b2 + s == 1)
            · rfl
            · exfalso
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              rcases hc with ⟨ha, hb⟩
              have hs1 : s ≤ a1 / 2 := by omega
              have hs2 : s ≤ a2 := by omega
              cases s with
              | zero =>
                have ha1 : a1 = 0 := by omega
                have ha2 : a2 = 0 := by omega
                have hb12 : (b1 = 1 ∧ b2 = 0) ∨ (b1 = 0 ∧ b2 = 1) := by omega
                rcases hb12 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
                · exact h1 ⟨ha1, hb1, ha2, hb2⟩
                · exact h3 ⟨ha1, hb1, ha2, hb2⟩
              | succ r =>
                have hr0 : r = 0 := by omega
                subst hr0
                have hb1 : b1 = 0 := by omega
                have hb2 : b2 = 0 := by omega
                have ha1 : a1 = 2 := by omega
                have ha2 : a2 = 1 := by omega
                exact h2 ⟨ha1, hb1, ha2, hb2⟩
          rw [hzero]
          rfl
        · rfl

private theorem prim2_iff (M : F2Vec) (f : A2Coalg M) :
    IsPrimitive2 M f ↔ f = incl2 M (f 0 0) := by
  constructor
  · intro hf
    funext a b
    have h := hf a b 0 0
    rw [(coact2_counits M f a b).2] at h
    exact h
  · intro hf
    rw [hf]
    intro a1 b1 a2 b2
    unfold coact2 incl2
    rcases Decidable.em (a1 = 0 ∧ b1 = 0) with h0 | h0
    · rcases h0 with ⟨rfl, rfl⟩
      have hmin : min (0 / 2) a2 = 0 := by omega
      rw [hmin]
      simp [foldAddF2, M.zero_add, binomNatMod2_zero_right, trinomMod2_zero_mid]
    · have hcond : (a1 == 0 && b1 == 0) = false := by
        cases hc : (a1 == 0 && b1 == 0)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact absurd hc h0
      rw [hcond]
      simp only [Bool.false_eq_true, ite_false]
      apply foldAddF2_zero
      intro s hs
      split
      · have hz : (a1 + a2 - 3 * s == 0 && b1 + b2 + s == 0) = false := by
          cases hc : (a1 + a2 - 3 * s == 0 && b1 + b2 + s == 0)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            have hs1 : s = 0 := by omega
            have ha1 : a1 = 0 := by omega
            have hb1 : b1 = 0 := by omega
            exact h0 ⟨ha1, hb1⟩
        rw [hz]
        rfl
      · rfl

/-! ### Part 4: Extra Niceness Conditions Forcing Triviality -/

private theorem odd_unit_two_unit_trivial (R : GradedCommRing) (d : Int)
    (hodd : IsOdd d) (u : GradedUnit R d) (h2u : TwoIsUnit R) : IsTrivial R := by
  have h2 := odd_unit_implies_char_two R d hodd u
  rcases h2u with ⟨w, hw⟩
  have h10 : R.one = R.zero 0 := by
    rw [h2 0 R.one, zero_mul] at hw
    exact hw.symm
  intro n x
  have hx := (R.one_mul x).symm
  rw [h10, zero_mul, castG_zero] at hx
  exact hx

private theorem eq_zero_of_cast_eq_zero (R : GradedCommRing) {a b : Int} (h : a = b)
    (x : R.G a) (hz : h ▸ x = R.zero b) : x = R.zero a := by
  cases h
  exact hz

private theorem shift_zero_pos (R : GradedCommRing) {d : Int} (u : GradedUnit R d) :
    ∀ (k : Nat) (n : Int) (x : R.G n),
      (∀ y : R.G (n + (k : Int) * d), y = R.zero _) → x = R.zero n
  | 0, n, x, h => by
    have heq : n = n + ((0 : Nat) : Int) * d := by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_mul, Int.add_zero]
    exact eq_zero_of_cast_eq_zero R heq x (h (heq ▸ x))
  | k + 1, n, x, h => by
    apply mul_eq_zero_of_mul_unit_right R u x
    apply shift_zero_pos R u k (n + d) (R.mul x u.val)
    intro y
    have heq : (n + d) + (k : Int) * d = n + ((k + 1 : Nat) : Int) * d := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 from rfl, Int.add_mul, Int.one_mul]
      omega
    exact eq_zero_of_cast_eq_zero R heq y (h (heq ▸ y))

private theorem shift_zero_neg (R : GradedCommRing) {d : Int} (u : GradedUnit R d) :
    ∀ (k : Nat) (n : Int) (x : R.G n),
      (∀ y : R.G (n + (k : Int) * (-d)), y = R.zero _) → x = R.zero n
  | 0, n, x, h => by
    have heq : n = n + ((0 : Nat) : Int) * (-d) := by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_mul, Int.add_zero]
    exact eq_zero_of_cast_eq_zero R heq x (h (heq ▸ x))
  | k + 1, n, x, h => by
    apply mul_eq_zero_of_mul_unit_left_inv R u x
    apply shift_zero_neg R u k (n + (-d)) (R.mul x u.inv)
    intro y
    have heq : (n + (-d)) + (k : Int) * (-d) = n + ((k + 1 : Nat) : Int) * (-d) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 from rfl, Int.add_mul, Int.one_mul]
      omega
    exact eq_zero_of_cast_eq_zero R heq y (h (heq ▸ y))

private theorem nonzero_deg_unit_bounded_below_trivial (R : GradedCommRing) (d : Int)
    (hd : d ≠ 0) (u : GradedUnit R d) (hbb : IsBoundedBelow R) : IsTrivial R := by
  rcases hbb with ⟨N, hN⟩
  intro n x
  rcases Decidable.em (0 < d) with hpos | hpos
  · let k : Nat := (n - N + 1).toNat
    apply shift_zero_neg R u k n x
    intro y
    apply hN
    have hk : n - N + 1 ≤ (k : Int) := by dsimp [k]; omega
    have hmul : (k : Int) * (-d) ≤ -(k : Int) := by
      have hnn : (k : Int) * (d - 1) ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
      have hsub : (k : Int) * d - (k : Int) = (k : Int) * (d - 1) := by
        rw [Int.mul_sub, Int.mul_one]
      have hneg : (k : Int) * (-d) = -((k : Int) * d) := Int.mul_neg _ _
      omega
    omega
  · have hnegd : d < 0 := by omega
    let k : Nat := (n - N + 1).toNat
    apply shift_zero_pos R u k n x
    intro y
    apply hN
    have hk : n - N + 1 ≤ (k : Int) := by dsimp [k]; omega
    have hmul : (k : Int) * d ≤ -(k : Int) := by
      have hnn : (k : Int) * (-d - 1) ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
      have hsub : (k : Int) * (-d) - (k : Int) = (k : Int) * (-d - 1) := by
        rw [Int.mul_sub, Int.mul_one]
      have hneg : (k : Int) * (-d) = -((k : Int) * d) := Int.mul_neg _ _
      omega
    omega

private theorem nonzero_deg_unit_bounded_above_trivial (R : GradedCommRing) (d : Int)
    (hd : d ≠ 0) (u : GradedUnit R d) (hba : IsBoundedAbove R) : IsTrivial R := by
  rcases hba with ⟨M, hM⟩
  intro n x
  rcases Decidable.em (0 < d) with hpos | hpos
  · let k : Nat := (M - n + 1).toNat
    apply shift_zero_pos R u k n x
    intro y
    apply hM
    have hk : M - n + 1 ≤ (k : Int) := by dsimp [k]; omega
    have hmul : (k : Int) ≤ (k : Int) * d := by
      have hnn : (k : Int) * (d - 1) ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
      have hsub : (k : Int) * d - (k : Int) = (k : Int) * (d - 1) := by
        rw [Int.mul_sub, Int.mul_one]
      omega
    omega
  · have hnegd : d < 0 := by omega
    let k : Nat := (M - n + 1).toNat
    apply shift_zero_neg R u k n x
    intro y
    apply hM
    have hk : M - n + 1 ≤ (k : Int) := by dsimp [k]; omega
    have hmul : (k : Int) ≤ (k : Int) * (-d) := by
      have hnn : (k : Int) * (-d - 1) ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
      have hsub : (k : Int) * (-d) - (k : Int) = (k : Int) * (-d - 1) := by
        rw [Int.mul_sub, Int.mul_one]
      omega
    omega

/-! ### Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_417873.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Characteristic-2 collapse and strict commutativity
    intro R d hodd u
    have h2 := odd_unit_implies_char_two R d hodd u
    exact ⟨h2, char_two_strictly_comm R h2⟩
  · -- (1b) 1-periodicity isomorphisms
    intro R u n
    exact ⟨shift_left_inv R u n, shift_right_inv R u n, shift_add R u n⟩
  · -- (2a) Laurent model with binomial operations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro htriv
      have h := htriv 0 laurentF2.one
      exact Bool.noConfusion h
    · intro h; omega
    · intro n x
      dsimp [laurentF2, tateSq] at x ⊢
      have hcast : ∀ {a b : Int} (e : a = b) (v : Bool),
          (e ▸ v : (fun _ : Int => Bool) b) = v := fun e v => by cases e; rfl
      rw [hcast (Int.add_zero n), binomIntMod2_zero_right]
      cases x <;> rfl
    · intro k hk
      cases k with
      | zero => omega
      | succ r => rfl
    · exact tateSq_cartan
    · refine ⟨rfl, ?_, ?_⟩
      · intro k
        change (true && binomNatMod2 1 (k + 2)) = false
        rw [binomNatMod2_gt 1 (k + 2) (by omega)]
        rfl
      · intro k
        change (true && binomNatMod2 (0 + k) k) = true
        rw [Nat.zero_add, binomNatMod2_self]
        rfl
  · -- (2b) 5-periodic cobordism counterexample F2[x_5, x_5^{-1}]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro htriv
      have h := congrArg Subtype.val (htriv 0 cobordism5Loc.one)
      exact Bool.noConfusion h
    · intro h; omega
    · intro h
      have hv := congrArg Subtype.val h
      exact Bool.noConfusion hv
    · intro x
      apply Subtype.ext
      cases hx : x.val
      · rfl
      · have hmod := x.property hx
        omega
  · -- (3) Coalgebra identities in the explicit models
    intro R h2 deg
    let M := degreeF2Vec R h2 deg
    refine ⟨coact1_coassoc M, coact1_counits M, prim1_incl M, prim1_unique M,
      cobar_homotopy_id M, ?_, coact2_counits M, coact2_xi2 M, prim2_iff M⟩
    intro s c hc x
    have h := cobar_homotopy_id M s c x
    unfold cobarHomotopy at h
    rw [hc (snocZero x), M.add_zero] at h
    exact h
  · -- (4a) 2 invertible forces triviality
    exact odd_unit_two_unit_trivial
  · -- (4b) Bounded below forces triviality
    exact nonzero_deg_unit_bounded_below_trivial
  · -- (4c) Bounded above forces triviality
    exact nonzero_deg_unit_bounded_above_trivial
