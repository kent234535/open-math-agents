import OMAStatements.S_mo_275739
import Mathlib.Init

/-!
# Proof of `mo-275739`: Local Family Index Theorem for Chern Classes & Other Dirac Operators

Constructive, zero-`Classical.choice` proof of all four parts of `OMA.S_mo_275739.main`
in pure `Mathlib.Init`.
-/

namespace OMA.S_mo_275739

/-! ## Section 1: Basic `QCRing` Algebra Helpers -/

private lemma qr_add_right_cancel (R : QCRing) {a b c : R.R} (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun t => R.add t (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_comm a R.zero, R.add_comm b R.zero,
      R.zero_add, R.zero_add] at h1
  exact h1

private lemma qr_add_zero (R : QCRing) (a : R.R) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma qr_neg_add_cancel (R : QCRing) (a : R.R) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma qr_neg_zero (R : QCRing) : R.neg R.zero = R.zero := by
  apply qr_add_right_cancel R (c := R.zero)
  rw [qr_neg_add_cancel, R.zero_add]

private lemma qr_neg_neg (R : QCRing) (a : R.R) : R.neg (R.neg a) = a := by
  apply qr_add_right_cancel R (c := R.neg a)
  rw [qr_neg_add_cancel, R.add_neg]

private lemma qr_neg_add (R : QCRing) (a b : R.R) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  apply qr_add_right_cancel R (c := R.add a b)
  rw [qr_neg_add_cancel]
  have h : R.add (R.add (R.neg a) (R.neg b)) (R.add a b) =
      R.add (R.add (R.neg a) a) (R.add (R.neg b) b) := by ac_rfl
  rw [h, qr_neg_add_cancel, qr_neg_add_cancel, R.zero_add]

private lemma qr_mul_zero (R : QCRing) (a : R.R) : R.mul a R.zero = R.zero := by
  apply qr_add_right_cancel R (c := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.zero_add]

private lemma qr_zero_mul (R : QCRing) (a : R.R) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, qr_mul_zero]

private lemma qr_mul_one (R : QCRing) (a : R.R) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma qr_right_distrib (R : QCRing) (a b c : R.R) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma qr_mul_neg (R : QCRing) (a b : R.R) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply qr_add_right_cancel R (c := R.mul a b)
  rw [← R.left_distrib, qr_neg_add_cancel, qr_mul_zero, qr_neg_add_cancel]

private lemma qr_neg_mul (R : QCRing) (a b : R.R) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, qr_mul_neg, R.mul_comm]

private lemma qr_sub_self (R : QCRing) (a : R.R) : qSub R a a = R.zero :=
  R.add_neg a

private lemma natSmul_eq_mul_qNat (R : QCRing) (n : Nat) (x : R.R) :
    natSmul R.zero R.add n x = R.mul (qNat R n) x := by
  induction n with
  | zero =>
    dsimp [natSmul, qNat]
    exact (qr_zero_mul R x).symm
  | succ k ih =>
    change R.add (natSmul R.zero R.add k x) x = R.mul (R.add (qNat R k) R.one) x
    rw [ih, qr_right_distrib, R.one_mul]

private lemma qNat_add (R : QCRing) (a b : Nat) :
    qNat R (a + b) = R.add (qNat R a) (qNat R b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    change qNat R a = R.add (qNat R a) R.zero
    exact (qr_add_zero R _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change R.add (qNat R (a + k)) R.one = R.add (qNat R a) (R.add (qNat R k) R.one)
    rw [ih, R.add_assoc]

private lemma qNat_mul (R : QCRing) (a b : Nat) :
    qNat R (a * b) = R.mul (qNat R a) (qNat R b) := by
  induction b with
  | zero =>
    rw [Nat.mul_zero]
    dsimp [qNat, natSmul]
    exact (qr_mul_zero R _).symm
  | succ k ih =>
    rw [Nat.mul_succ, qNat_add, ih]
    change R.add (R.mul (qNat R a) (qNat R k)) (qNat R a) =
           R.mul (qNat R a) (R.add (qNat R k) R.one)
    rw [R.left_distrib, qr_mul_one]

private lemma qNat_mul_invNat (R : QCRing) {n : Nat} (hn : n ≠ 0) :
    R.mul (qNat R n) (R.invNat n) = R.one := by
  rw [← natSmul_eq_mul_qNat]
  exact R.natSmul_invNat n hn

private lemma qNat_cancel (R : QCRing) {n : Nat} (hn : n ≠ 0) {x y : R.R}
    (h : R.mul (qNat R n) x = R.mul (qNat R n) y) : x = y := by
  have h1 := congrArg (R.mul (R.invNat n)) h
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.invNat n) (qNat R n),
      qNat_mul_invNat R hn, R.one_mul, R.one_mul] at h1
  exact h1

private lemma qNat_div_mul (R : QCRing) {m d n : Nat} (hmd : m * d = n) (hd : d ≠ 0) (x : R.R) :
    R.mul (qNat R n) (qDiv R x d) = R.mul (qNat R m) x := by
  dsimp [qDiv]
  rw [← hmd, qNat_mul, R.mul_assoc (qNat R m) (qNat R d),
      ← R.mul_assoc (qNat R d) (R.invNat d) x, qNat_mul_invNat R hd, R.one_mul]

private lemma qNat_one (R : QCRing) : qNat R 1 = R.one := by
  dsimp [qNat, natSmul]; exact R.zero_add R.one

private lemma qDiv_one (R : QCRing) (x : R.R) : qDiv R x 1 = x := by
  have h := qNat_div_mul R (m := 1) (d := 1) (n := 1) rfl (by decide) x
  rw [qNat_one, R.one_mul, R.one_mul] at h
  exact h

private lemma qDiv_zero (R : QCRing) (n : Nat) : qDiv R R.zero n = R.zero := by
  dsimp [qDiv]; exact qr_mul_zero R _

private lemma qr_mul_qNat_two (R : QCRing) (x : R.R) :
    R.mul (qNat R 2) x = R.add x x := by
  dsimp [qNat, natSmul]
  rw [R.zero_add, qr_right_distrib, R.one_mul]

private lemma qr_mul_qNat_three (R : QCRing) (x : R.R) :
    R.mul (qNat R 3) x = R.add (R.add x x) x := by
  dsimp [qNat, natSmul]
  rw [R.zero_add, qr_right_distrib, qr_right_distrib, R.one_mul]

/-! ## Section 2: Newton–Girard Chern Classes & Part 1 -/

private lemma chernTable_stable (R : QCRing) (ch : Nat → R.R) :
    ∀ n m, m ≤ n → chernTable R ch n m = chernFromCh R ch m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; rfl
  | succ k ih =>
    intro m hm
    cases Nat.eq_or_lt_of_le hm with
    | inl heq =>
      subst heq; rfl
    | inr hlt =>
      have hne : (m == k + 1) = false := by
        have : m ≠ k + 1 := Nat.ne_of_lt hlt
        cases h : (m == k + 1) with
        | false => rfl
        | true => exact False.elim (this (eq_of_beq h))
      dsimp [chernTable]
      rw [hne]
      exact ih m (Nat.le_of_lt_succ hlt)

private lemma newtonSumLoop_congr (R : QCRing) (c₁ c₂ ch : Nat → R.R) (k m : Nat)
    (h : ∀ j, j < m → c₁ (k - j) = c₂ (k - j)) :
    newtonSumLoop R c₁ ch k m = newtonSumLoop R c₂ ch k m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp [newtonSumLoop]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h r (Nat.lt_succ_self r)]

private lemma chernFromCh_succ (R : QCRing) (ch : Nat → R.R) (k : Nat) :
    chernFromCh R ch (k + 1) =
      qDiv R (newtonSumLoop R (chernFromCh R ch) ch k (k + 1)) (k + 1) := by
  dsimp [chernFromCh, chernTable]
  have hbeq : ((k + 1) == (k + 1)) = true := beq_self_eq_true (k + 1)
  rw [hbeq]
  simp only [↓reduceIte]
  congr 1
  exact newtonSumLoop_congr R (chernTable R ch k) (chernFromCh R ch) ch k (k + 1)
    (fun j _ => chernTable_stable R ch k (k - j) (Nat.sub_le k j))

private lemma chernFromCh_zero (R : QCRing) (ch : Nat → R.R) :
    chernFromCh R ch 0 = R.one := rfl

private lemma chernFromCh_one (R : QCRing) (ch : Nat → R.R) :
    chernFromCh R ch 1 = ch 1 := by
  rw [chernFromCh_succ]
  dsimp [newtonSumLoop, altSign, natFact, natSmul]
  rw [chernFromCh_zero, R.zero_add, R.zero_add, R.one_mul, qDiv_one]

private lemma chernFromCh_two (R : QCRing) (ch : Nat → R.R) :
    chernFromCh R ch 2 = qSub R (qDiv R (R.mul (ch 1) (ch 1)) 2) (ch 2) := by
  apply qNat_cancel R (n := 2) (by decide)
  rw [chernFromCh_succ]
  rw [qNat_div_mul R (m := 1) (d := 2) (n := 2) rfl (by decide), qNat_one, R.one_mul]
  dsimp [newtonSumLoop, altSign, natFact, natSmul, qSub]
  rw [chernFromCh_one, chernFromCh_zero, R.zero_add, R.zero_add, R.zero_add,
      R.one_mul, R.left_distrib,
      qNat_div_mul R (m := 1) (d := 2) (n := 2) rfl (by decide), qNat_one, R.one_mul,
      qr_mul_neg, qr_mul_qNat_two]

private lemma chernFromCh_three (R : QCRing) (ch : Nat → R.R) :
    chernFromCh R ch 3 =
      R.add (qSub R (qDiv R (R.mul (R.mul (ch 1) (ch 1)) (ch 1)) 6) (R.mul (ch 1) (ch 2)))
            (R.mul (qNat R 2) (ch 3)) := by
  apply qNat_cancel R (n := 6) (by decide)
  rw [chernFromCh_succ]
  rw [qNat_div_mul R (m := 2) (d := 3) (n := 6) rfl (by decide)]
  dsimp [newtonSumLoop, altSign, natFact]
  rw [chernFromCh_two, chernFromCh_one, chernFromCh_zero, R.zero_add, R.one_mul]
  rw [natSmul_eq_mul_qNat, natSmul_eq_mul_qNat, natSmul_eq_mul_qNat]
  rw [qNat_one, R.one_mul]
  dsimp [qSub]
  rw [R.left_distrib (qNat R 2), R.left_distrib (qNat R 2), qr_mul_neg,
      qr_right_distrib R, qr_neg_mul, R.left_distrib (qNat R 2)]
  rw [R.left_distrib (qNat R 6), R.left_distrib (qNat R 6), qr_mul_neg]
  rw [qNat_div_mul R (m := 1) (d := 6) (n := 6) rfl (by decide), qNat_one, R.one_mul]
  have h1 : R.mul (qNat R 2) (R.mul (qDiv R (R.mul (ch 1) (ch 1)) 2) (ch 1)) =
      R.mul (R.mul (ch 1) (ch 1)) (ch 1) := by
    rw [← R.mul_assoc, qNat_div_mul R (m := 1) (d := 2) (n := 2) rfl (by decide),
        qNat_one, R.one_mul]
  have h2 : R.mul (ch 2) (ch 1) = R.mul (ch 1) (ch 2) := R.mul_comm _ _
  have h3 : R.mul (qNat R 2) (R.mul (ch 1) (R.mul (qNat R 2) (ch 2))) =
      R.mul (qNat R 4) (R.mul (ch 1) (ch 2)) := by
    rw [R.mul_comm (qNat R 2) (ch 2), ← R.mul_assoc (ch 1) (ch 2) (qNat R 2),
        R.mul_comm (R.mul (ch 1) (ch 2)) (qNat R 2), ← R.mul_assoc, ← qNat_mul]
  have h4 : R.mul (qNat R 2) (R.mul (qNat R 6) (ch 3)) =
      R.mul (qNat R 6) (R.mul (qNat R 2) (ch 3)) := by
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (qNat R 2) (qNat R 6)]
  rw [h1, h2, h3, h4, qr_mul_neg R (qNat R 6)]
  have h24 : R.add (R.neg (R.mul (qNat R 2) (R.mul (ch 1) (ch 2))))
                   (R.neg (R.mul (qNat R 4) (R.mul (ch 1) (ch 2)))) =
             R.neg (R.mul (qNat R 6) (R.mul (ch 1) (ch 2))) := by
    rw [← qr_neg_add, ← qr_right_distrib, ← qNat_add]
  rw [R.add_assoc (R.mul (R.mul (ch 1) (ch 1)) (ch 1)), h24]

private theorem prove_part1 : Part1ChernNewtonAndAdditivityObstruction := by
  refine ⟨?_, ?_, ?_⟩
  · intro R ch
    exact ⟨chernFromCh_zero R ch, chernFromCh_one R ch,
           chernFromCh_two R ch, chernFromCh_three R ch⟩
  · intro R chA chB
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    have : Std.Associative R.mul := ⟨R.mul_assoc⟩
    have : Std.Commutative R.mul := ⟨R.mul_comm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [chernFromCh_one, chernFromCh_one, chernFromCh_one]; rfl
    · apply qNat_cancel R (n := 2) (by decide)
      rw [chernFromCh_two, chernFromCh_two, chernFromCh_two,
          chernFromCh_one, chernFromCh_one]
      dsimp [chAdd, qSub]
      rw [R.left_distrib (qNat R 2), R.left_distrib (qNat R 2),
          R.left_distrib (qNat R 2), R.left_distrib (qNat R 2), R.left_distrib (qNat R 2),
          qr_mul_neg, qr_mul_neg, qr_mul_neg]
      rw [qNat_div_mul R (m := 1) (d := 2) (n := 2) rfl (by decide),
          qNat_div_mul R (m := 1) (d := 2) (n := 2) rfl (by decide),
          qNat_div_mul R (m := 1) (d := 2) (n := 2) rfl (by decide),
          qNat_one, R.one_mul, R.one_mul, R.one_mul]
      rw [R.left_distrib (R.add (chA 1) (chB 1)), qr_right_distrib R, qr_right_distrib R,
          R.mul_comm (chB 1) (chA 1), qr_mul_qNat_two R (R.mul (chA 1) (chB 1)),
          R.left_distrib (qNat R 2), qr_neg_add]
      ac_rfl
    · apply qNat_cancel R (n := 6) (by decide)
      rw [chernFromCh_three, chernFromCh_three, chernFromCh_three,
          chernFromCh_two, chernFromCh_two, chernFromCh_one, chernFromCh_one]
      dsimp [chAdd, qSub]
      let a1 := chA 1; let a2 := chA 2; let a3 := chA 3
      let b1 := chB 1; let b2 := chB 2; let b3 := chB 3
      change R.mul (qNat R 6)
        (R.add (R.add (qDiv R (R.mul (R.mul (R.add a1 b1) (R.add a1 b1)) (R.add a1 b1)) 6)
                      (R.neg (R.mul (R.add a1 b1) (R.add a2 b2))))
               (R.mul (qNat R 2) (R.add a3 b3))) =
        R.mul (qNat R 6)
          (R.add
            (R.add (R.add (R.add (qDiv R (R.mul (R.mul a1 a1) a1) 6) (R.neg (R.mul a1 a2)))
                          (R.mul (qNat R 2) a3))
                   (R.mul (R.add (qDiv R (R.mul a1 a1) 2) (R.neg a2)) b1))
            (R.add (R.mul a1 (R.add (qDiv R (R.mul b1 b1) 2) (R.neg b2)))
                   (R.add (R.add (qDiv R (R.mul (R.mul b1 b1) b1) 6) (R.neg (R.mul b1 b2)))
                          (R.mul (qNat R 2) b3))))
      have hcube :
          R.mul (R.mul (R.add a1 b1) (R.add a1 b1)) (R.add a1 b1) =
          R.add (R.add (R.mul (R.mul a1 a1) a1) (R.mul (qNat R 3) (R.mul (R.mul a1 a1) b1)))
                (R.add (R.mul (qNat R 3) (R.mul a1 (R.mul b1 b1))) (R.mul (R.mul b1 b1) b1)) := by
        rw [R.left_distrib (R.add a1 b1) a1 b1, qr_right_distrib R a1 b1 a1, qr_right_distrib R a1 b1 b1]
        rw [qr_right_distrib R, qr_right_distrib R, qr_right_distrib R,
            R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib]
        have t1 : R.mul (R.mul b1 a1) a1 = R.mul (R.mul a1 a1) b1 := by ac_rfl
        have t2 : R.mul (R.mul a1 b1) a1 = R.mul (R.mul a1 a1) b1 := by ac_rfl
        have t3 : R.mul (R.mul a1 b1) b1 = R.mul a1 (R.mul b1 b1) := by ac_rfl
        have t4 : R.mul (R.mul b1 a1) b1 = R.mul a1 (R.mul b1 b1) := by ac_rfl
        have t5 : R.mul (R.mul b1 b1) a1 = R.mul a1 (R.mul b1 b1) := by ac_rfl
        rw [t1, t2, t3, t4, t5, qr_mul_qNat_three, qr_mul_qNat_three]
        ac_rfl
      have h6_a2b1 :
          R.mul (qNat R 6) (R.mul (R.add (qDiv R (R.mul a1 a1) 2) (R.neg a2)) b1) =
          R.add (R.mul (qNat R 3) (R.mul (R.mul a1 a1) b1))
                (R.neg (R.mul (qNat R 6) (R.mul a2 b1))) := by
        rw [qr_right_distrib R, R.left_distrib, qr_neg_mul, qr_mul_neg,
            ← R.mul_assoc (qNat R 6) (qDiv R (R.mul a1 a1) 2) b1,
            qNat_div_mul R (m := 3) (d := 2) (n := 6) rfl (by decide),
            R.mul_assoc (qNat R 3) (R.mul a1 a1) b1]
      have h6_a1b2 :
          R.mul (qNat R 6) (R.mul a1 (R.add (qDiv R (R.mul b1 b1) 2) (R.neg b2))) =
          R.add (R.mul (qNat R 3) (R.mul a1 (R.mul b1 b1)))
                (R.neg (R.mul (qNat R 6) (R.mul a1 b2))) := by
        rw [R.left_distrib a1, R.left_distrib (qNat R 6), qr_mul_neg, qr_mul_neg,
            R.mul_comm a1 (qDiv R (R.mul b1 b1) 2),
            ← R.mul_assoc (qNat R 6) (qDiv R (R.mul b1 b1) 2) a1,
            qNat_div_mul R (m := 3) (d := 2) (n := 6) rfl (by decide),
            R.mul_assoc (qNat R 3), R.mul_comm (R.mul b1 b1) a1]
      rw [R.left_distrib (qNat R 6), R.left_distrib (qNat R 6),
          qNat_div_mul R (m := 1) (d := 6) (n := 6) rfl (by decide), qNat_one, R.one_mul,
          hcube, qr_mul_neg, R.left_distrib (R.add a1 b1) a2 b2,
          qr_right_distrib R a1 b1 a2, qr_right_distrib R a1 b1 b2,
          R.left_distrib (qNat R 6), R.left_distrib (qNat R 6), R.left_distrib (qNat R 6),
          qr_neg_add, qr_neg_add, qr_neg_add,
          R.left_distrib (qNat R 2) a3 b3, R.left_distrib (qNat R 6)]
      rw [R.left_distrib (qNat R 6), R.left_distrib (qNat R 6), R.left_distrib (qNat R 6),
          R.left_distrib (qNat R 6), R.left_distrib (qNat R 6),
          R.left_distrib (qNat R 6), R.left_distrib (qNat R 6),
          qNat_div_mul R (m := 1) (d := 6) (n := 6) rfl (by decide),
          qNat_div_mul R (m := 1) (d := 6) (n := 6) rfl (by decide),
          qNat_one, R.one_mul, R.one_mul, qr_mul_neg, qr_mul_neg,
          h6_a2b1, h6_a1b2]
      have hba : R.mul b1 a2 = R.mul a2 b1 := by ac_rfl
      rw [hba]
      ac_rfl
  · let f : Nat → ratQCRing.R := fun k => if k == 1 then (1 : Rat) else (0 : Rat)
    refine ⟨f, f, ?_⟩
    intro h
    have hmul : chernFromCh ratQCRing (chAdd ratQCRing f f) 2 =
        ratQCRing.add (ratQCRing.add (chernFromCh ratQCRing f 2)
          (ratQCRing.mul (chernFromCh ratQCRing f 1) (chernFromCh ratQCRing f 1)))
          (chernFromCh ratQCRing f 2) := by
      apply qNat_cancel ratQCRing (n := 2) (by decide)
      have : Std.Associative ratQCRing.add := ⟨ratQCRing.add_assoc⟩
      have : Std.Commutative ratQCRing.add := ⟨ratQCRing.add_comm⟩
      rw [chernFromCh_two, chernFromCh_two, chernFromCh_one]
      dsimp [chAdd, qSub]
      rw [ratQCRing.left_distrib (qNat ratQCRing 2), ratQCRing.left_distrib (qNat ratQCRing 2),
          ratQCRing.left_distrib (qNat ratQCRing 2), ratQCRing.left_distrib (qNat ratQCRing 2),
          qr_mul_neg, qr_mul_neg,
          qNat_div_mul ratQCRing (m := 1) (d := 2) (n := 2) rfl (by decide),
          qNat_div_mul ratQCRing (m := 1) (d := 2) (n := 2) rfl (by decide),
          qNat_one, ratQCRing.one_mul, ratQCRing.one_mul,
          ratQCRing.left_distrib (ratQCRing.add (f 1) (f 1)),
          qr_right_distrib ratQCRing,
          qr_mul_qNat_two ratQCRing (ratQCRing.mul (f 1) (f 1)),
          ratQCRing.left_distrib (qNat ratQCRing 2), qr_neg_add]
      ac_rfl
    have heq : ratQCRing.add (ratQCRing.add (chernFromCh ratQCRing f 2)
          (ratQCRing.mul (chernFromCh ratQCRing f 1) (chernFromCh ratQCRing f 1)))
          (chernFromCh ratQCRing f 2) =
        ratQCRing.add (chernFromCh ratQCRing f 2) (chernFromCh ratQCRing f 2) :=
      hmul.symm.trans h
    have h1 := qr_add_right_cancel ratQCRing heq
    have h2 : ratQCRing.add (ratQCRing.mul (chernFromCh ratQCRing f 1) (chernFromCh ratQCRing f 1))
                (chernFromCh ratQCRing f 2) =
              ratQCRing.add ratQCRing.zero (chernFromCh ratQCRing f 2) := by
      rw [ratQCRing.add_comm, ratQCRing.zero_add]; exact h1
    have h3 := qr_add_right_cancel ratQCRing h2
    rw [chernFromCh_one] at h3
    change (1 : Rat) * 1 = 0 at h3
    rw [Rat.one_mul] at h3
    exact absurd (congrArg Rat.num h3) (by decide)

/-! ## Section 3: Even/Odd CDGA Helpers & Local Family Index Theorem for Chern Classes (Part 2) -/

private lemma cdga_closed_natSmul (Ω : EvenOddCDGA) (n : Nat) (α : Ω.Even.R)
    (hα : IsClosedEven Ω α) : IsClosedEven Ω (natSmul Ω.Even.zero Ω.Even.add n α) := by
  induction n with
  | zero => exact Ω.dEven_zero
  | succ k ih =>
    dsimp [IsClosedEven, natSmul]
    rw [Ω.dEven_add, ih, hα, Ω.oddZero_add]

private lemma cdga_closed_mul (Ω : EvenOddCDGA) {α β : Ω.Even.R}
    (hα : IsClosedEven Ω α) (hβ : IsClosedEven Ω β) :
    IsClosedEven Ω (Ω.Even.mul α β) := by
  dsimp [IsClosedEven] at hα hβ ⊢
  rw [Ω.dEven_mul, hα, hβ, Ω.smul_zero, Ω.smul_zero, Ω.oddZero_add]

private lemma cdga_closed_neg (Ω : EvenOddCDGA) {α : Ω.Even.R}
    (hα : IsClosedEven Ω α) : IsClosedEven Ω (Ω.Even.neg α) := by
  dsimp [IsClosedEven] at hα ⊢
  rw [Ω.dEven_neg, hα]
  have h1 : Ω.oddAdd Ω.oddZero (Ω.oddNeg Ω.oddZero) = Ω.oddZero := Ω.oddAdd_neg Ω.oddZero
  rw [Ω.oddZero_add] at h1
  exact h1

private lemma cdga_closed_altSign (Ω : EvenOddCDGA) (j : Nat) {α : Ω.Even.R}
    (hα : IsClosedEven Ω α) : IsClosedEven Ω (altSign Ω.Even j α) := by
  dsimp [altSign]
  cases j % 2 == 0 with
  | true => exact hα
  | false => exact cdga_closed_neg Ω hα

private lemma cdga_closed_qDiv (Ω : EvenOddCDGA) {α : Ω.Even.R} (n : Nat)
    (hα : IsClosedEven Ω α) : IsClosedEven Ω (qDiv Ω.Even α n) :=
  cdga_closed_mul Ω (Ω.dEven_invNat n) hα

private lemma cdga_closed_newtonSumLoop (Ω : EvenOddCDGA) (c ch : Nat → Ω.Even.R)
    (hc : ∀ j, IsClosedEven Ω (c j)) (hch : ∀ j, IsClosedEven Ω (ch j)) (k m : Nat) :
    IsClosedEven Ω (newtonSumLoop Ω.Even c ch k m) := by
  induction m with
  | zero => exact Ω.dEven_zero
  | succ r ih =>
    dsimp [IsClosedEven, newtonSumLoop]
    rw [Ω.dEven_add, ih]
    have hterm : IsClosedEven Ω
        (altSign Ω.Even r (Ω.Even.mul (c (k - r)) (natSmul Ω.Even.zero Ω.Even.add (natFact (r + 1)) (ch (r + 1))))) :=
      cdga_closed_altSign Ω r (cdga_closed_mul Ω (hc (k - r)) (cdga_closed_natSmul Ω _ _ (hch (r + 1))))
    rw [hterm, Ω.oddZero_add]

private lemma cdga_closed_chernTable (Ω : EvenOddCDGA) (ch : Nat → Ω.Even.R)
    (hch : ∀ j, IsClosedEven Ω (ch j)) :
    ∀ n m, IsClosedEven Ω (chernTable Ω.Even ch n m) := by
  intro n
  induction n with
  | zero => intro _; exact Ω.dEven_one
  | succ k ih =>
    intro m
    dsimp [chernTable]
    cases m == k + 1 with
    | true =>
      exact cdga_closed_qDiv Ω (k + 1) (cdga_closed_newtonSumLoop Ω _ ch ih hch k (k + 1))
    | false =>
      exact ih m

private lemma prod_transgression (Ω : EvenOddCDGA) (α₁ α₀ β₁ β₀ : Ω.Even.R) (ηA ηB : Ω.Odd)
    (hα₀ : IsClosedEven Ω α₀) (hβ₁ : IsClosedEven Ω β₁)
    (hA : IsTransgressed Ω α₁ α₀ ηA) (hB : IsTransgressed Ω β₁ β₀ ηB) :
    IsTransgressed Ω (Ω.Even.mul α₁ β₁) (Ω.Even.mul α₀ β₀)
      (Ω.oddAdd (Ω.smul β₁ ηA) (Ω.smul α₀ ηB)) := by
  have : Std.Associative Ω.Even.add := ⟨Ω.Even.add_assoc⟩
  have : Std.Commutative Ω.Even.add := ⟨Ω.Even.add_comm⟩
  dsimp [IsTransgressed] at hA hB ⊢
  rw [Ω.dOdd_add, Ω.dOdd_smul_closed β₁ ηA hβ₁, Ω.dOdd_smul_closed α₀ ηB hα₀, ← hA, ← hB]
  dsimp [qSub]
  rw [Ω.Even.left_distrib β₁, Ω.Even.left_distrib α₀,
      qr_mul_neg, qr_mul_neg, Ω.Even.mul_comm β₁ α₁, Ω.Even.mul_comm β₁ α₀]
  have hmid : Ω.Even.add (Ω.Even.add (Ω.Even.mul α₁ β₁) (Ω.Even.neg (Ω.Even.mul α₀ β₁)))
                         (Ω.Even.add (Ω.Even.mul α₀ β₁) (Ω.Even.neg (Ω.Even.mul α₀ β₀))) =
              Ω.Even.add (Ω.Even.add (Ω.Even.mul α₁ β₁) (Ω.Even.neg (Ω.Even.mul α₀ β₀)))
                         (Ω.Even.add (Ω.Even.neg (Ω.Even.mul α₀ β₁)) (Ω.Even.mul α₀ β₁)) := by ac_rfl
  rw [hmid, qr_neg_add_cancel, qr_add_zero]

private def altSignOdd (Ω : EvenOddCDGA) (j : Nat) (η : Ω.Odd) : Ω.Odd :=
  if j % 2 == 0 then η else Ω.oddNeg η

private lemma trans_altSign (Ω : EvenOddCDGA) (j : Nat) {α₁ α₀ : Ω.Even.R} {η : Ω.Odd}
    (h : IsTransgressed Ω α₁ α₀ η) :
    IsTransgressed Ω (altSign Ω.Even j α₁) (altSign Ω.Even j α₀) (altSignOdd Ω j η) := by
  dsimp [altSign, altSignOdd, IsTransgressed, qSub] at h ⊢
  cases j % 2 == 0 with
  | true => exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Ω.dOdd_neg, ← h, qr_neg_add, qr_neg_neg]

private def natSmulOdd (Ω : EvenOddCDGA) : Nat → Ω.Odd → Ω.Odd
  | 0, _ => Ω.oddZero
  | n + 1, η => Ω.oddAdd (natSmulOdd Ω n η) η

private lemma trans_natSmul (Ω : EvenOddCDGA) (n : Nat) {α₁ α₀ : Ω.Even.R} {η : Ω.Odd}
    (h : IsTransgressed Ω α₁ α₀ η) :
    IsTransgressed Ω (natSmul Ω.Even.zero Ω.Even.add n α₁)
                     (natSmul Ω.Even.zero Ω.Even.add n α₀)
                     (natSmulOdd Ω n η) := by
  have : Std.Associative Ω.Even.add := ⟨Ω.Even.add_assoc⟩
  have : Std.Commutative Ω.Even.add := ⟨Ω.Even.add_comm⟩
  dsimp [IsTransgressed, qSub] at h ⊢
  induction n with
  | zero =>
    dsimp [natSmul, natSmulOdd]
    rw [Ω.dOdd_zero, qr_neg_zero, Ω.Even.zero_add]
  | succ k ih =>
    dsimp [natSmul, natSmulOdd] at ih ⊢
    rw [Ω.dOdd_add, ← ih, ← h, qr_neg_add]
    ac_rfl

private def newtonThetaLoop (Ω : EvenOddCDGA) (c₁ c₀ ch₁ ch₀ : Nat → Ω.Even.R)
    (θ η : Nat → Ω.Odd) (k : Nat) : Nat → Ω.Odd
  | 0 => Ω.oddZero
  | m + 1 =>
    let factM := natFact (m + 1)
    let p1 := natSmul Ω.Even.zero Ω.Even.add factM (ch₁ (m + 1))
    let pEta := natSmulOdd Ω factM (η (m + 1))
    let termOdd := Ω.oddAdd (Ω.smul p1 (θ (k - m))) (Ω.smul (c₀ (k - m)) pEta)
    Ω.oddAdd (newtonThetaLoop Ω c₁ c₀ ch₁ ch₀ θ η k m) (altSignOdd Ω m termOdd)

private lemma trans_newtonSumLoop (Ω : EvenOddCDGA) (c₁ c₀ ch₁ ch₀ : Nat → Ω.Even.R)
    (θ η : Nat → Ω.Odd) (k m : Nat)
    (hc₀ : ∀ j, j < m → IsClosedEven Ω (c₀ (k - j)))
    (hch₁ : ∀ j, j < m → IsClosedEven Ω (ch₁ (j + 1)))
    (hθ : ∀ j, j < m → IsTransgressed Ω (c₁ (k - j)) (c₀ (k - j)) (θ (k - j)))
    (hη : ∀ j, j < m → IsTransgressed Ω (ch₁ (j + 1)) (ch₀ (j + 1)) (η (j + 1))) :
    IsTransgressed Ω (newtonSumLoop Ω.Even c₁ ch₁ k m) (newtonSumLoop Ω.Even c₀ ch₀ k m)
                     (newtonThetaLoop Ω c₁ c₀ ch₁ ch₀ θ η k m) := by
  have : Std.Associative Ω.Even.add := ⟨Ω.Even.add_assoc⟩
  have : Std.Commutative Ω.Even.add := ⟨Ω.Even.add_comm⟩
  induction m with
  | zero =>
    dsimp [newtonSumLoop, newtonThetaLoop, IsTransgressed, qSub]
    rw [Ω.dOdd_zero, qr_neg_zero, Ω.Even.zero_add]
  | succ r ih =>
    have hprev := ih
      (fun j hj => hc₀ j (Nat.lt_succ_of_lt hj))
      (fun j hj => hch₁ j (Nat.lt_succ_of_lt hj))
      (fun j hj => hθ j (Nat.lt_succ_of_lt hj))
      (fun j hj => hη j (Nat.lt_succ_of_lt hj))
    have hterm : IsTransgressed Ω
        (altSign Ω.Even r (Ω.Even.mul (c₁ (k - r)) (natSmul Ω.Even.zero Ω.Even.add (natFact (r + 1)) (ch₁ (r + 1)))))
        (altSign Ω.Even r (Ω.Even.mul (c₀ (k - r)) (natSmul Ω.Even.zero Ω.Even.add (natFact (r + 1)) (ch₀ (r + 1)))))
        (altSignOdd Ω r (Ω.oddAdd
          (Ω.smul (natSmul Ω.Even.zero Ω.Even.add (natFact (r + 1)) (ch₁ (r + 1))) (θ (k - r)))
          (Ω.smul (c₀ (k - r)) (natSmulOdd Ω (natFact (r + 1)) (η (r + 1)))))) := by
      apply trans_altSign Ω r
      exact prod_transgression Ω _ _ _ _ _ _
        (hc₀ r (Nat.lt_succ_self r))
        (cdga_closed_natSmul Ω _ _ (hch₁ r (Nat.lt_succ_self r)))
        (hθ r (Nat.lt_succ_self r))
        (trans_natSmul Ω _ (hη r (Nat.lt_succ_self r)))
    dsimp [newtonSumLoop, newtonThetaLoop, IsTransgressed, qSub] at hprev hterm ⊢
    rw [Ω.dOdd_add, ← hprev, ← hterm, qr_neg_add]
    ac_rfl

private def thetaTable (Ω : EvenOddCDGA) (ch₁ ch₀ : Nat → Ω.Even.R) (η : Nat → Ω.Odd) :
    Nat → Nat → Ω.Odd
  | 0, _ => Ω.oddZero
  | n + 1, m =>
    if m == n + 1 then
      Ω.smul (Ω.Even.invNat (n + 1))
        (newtonThetaLoop Ω (chernTable Ω.Even ch₁ n) (chernTable Ω.Even ch₀ n)
                           ch₁ ch₀ (thetaTable Ω ch₁ ch₀ η n) η n (n + 1))
    else
      thetaTable Ω ch₁ ch₀ η n m

private lemma trans_thetaTable (Ω : EvenOddCDGA) (ch₁ ch₀ : Nat → Ω.Even.R) (η : Nat → Ω.Odd)
    (hch₁ : ∀ k, IsClosedEven Ω (ch₁ k))
    (hch₀ : ∀ k, IsClosedEven Ω (ch₀ k))
    (hη : ∀ k, 1 ≤ k → IsTransgressed Ω (ch₁ k) (ch₀ k) (η k)) :
    ∀ n m, m ≤ n →
      IsTransgressed Ω (chernTable Ω.Even ch₁ n m) (chernTable Ω.Even ch₀ n m)
                       (thetaTable Ω ch₁ ch₀ η n m) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    dsimp [chernTable, thetaTable, IsTransgressed]
    rw [qr_sub_self, Ω.dOdd_zero]
  | succ k ih =>
    intro m hm
    cases Nat.eq_or_lt_of_le hm with
    | inl heq =>
      subst heq
      dsimp [chernTable, thetaTable]
      have hbeq : ((k + 1) == (k + 1)) = true := beq_self_eq_true (k + 1)
      rw [hbeq]
      simp only [↓reduceIte]
      have hloop := trans_newtonSumLoop Ω
        (chernTable Ω.Even ch₁ k) (chernTable Ω.Even ch₀ k)
        ch₁ ch₀ (thetaTable Ω ch₁ ch₀ η k) η k (k + 1)
        (fun j _ => cdga_closed_chernTable Ω ch₀ hch₀ k (k - j))
        (fun j _ => hch₁ (j + 1))
        (fun j _ => ih (k - j) (Nat.sub_le k j))
        (fun j _ => hη (j + 1) (Nat.succ_le_succ (Nat.zero_le j)))
      dsimp [IsTransgressed, qDiv, qSub] at hloop ⊢
      rw [Ω.dOdd_smul_closed (Ω.Even.invNat (k + 1)) _ (Ω.dEven_invNat (k + 1)), ← hloop,
          Ω.Even.left_distrib, qr_mul_neg]
    | inr hlt =>
      have hne : (m == k + 1) = false := by
        have : m ≠ k + 1 := Nat.ne_of_lt hlt
        cases h : (m == k + 1) with
        | false => rfl
        | true => exact False.elim (this (eq_of_beq h))
      dsimp [chernTable, thetaTable]
      rw [hne]
      exact ih m (Nat.le_of_lt_succ hlt)

private theorem prove_part2 : Part2LocalIndexChernTransgression := by
  refine ⟨?_, ?_⟩
  · intro Ω α₁ α₀ β₁ β₀ ηA ηB hα₀ hβ₁ hA hB
    exact prod_transgression Ω α₁ α₀ β₁ β₀ ηA ηB hα₀ hβ₁ hA hB
  · intro Ω ch₁ ch₀ η hch₁ hch₀ hη
    refine ⟨fun k => thetaTable Ω ch₁ ch₀ η k k, ?_, ?_, ?_⟩
    · intro k
      exact trans_thetaTable Ω ch₁ ch₀ η hch₁ hch₀ hη k k (Nat.le_refl k)
    · rw [chernFromCh_one, chernFromCh_one]
      exact hη 1 (Nat.le_refl 1)
    · have : Std.Associative Ω.Even.add := ⟨Ω.Even.add_assoc⟩
      have : Std.Commutative Ω.Even.add := ⟨Ω.Even.add_comm⟩
      rw [chernFromCh_two, chernFromCh_two]
      have hcl_sum : IsClosedEven Ω (qDiv Ω.Even (Ω.Even.add (ch₁ 1) (ch₀ 1)) 2) := by
        apply cdga_closed_qDiv Ω 2
        dsimp [IsClosedEven]
        rw [Ω.dEven_add, hch₁ 1, hch₀ 1, Ω.oddZero_add]
      have h1 := hη 1 (Nat.le_refl 1)
      have h2 := hη 2 (by decide)
      dsimp [IsTransgressed, qSub] at h1 h2 ⊢
      rw [Ω.dOdd_add, Ω.dOdd_smul_closed _ _ hcl_sum, Ω.dOdd_neg, ← h1, ← h2]
      dsimp [qDiv]
      rw [Ω.Even.mul_assoc, qr_right_distrib Ω.Even (ch₁ 1) (ch₀ 1),
          Ω.Even.left_distrib (ch₁ 1), Ω.Even.left_distrib (ch₀ 1),
          qr_mul_neg, qr_mul_neg, Ω.Even.mul_comm (ch₀ 1) (ch₁ 1)]
      have hdiff : Ω.Even.add (Ω.Even.add (Ω.Even.mul (ch₁ 1) (ch₁ 1))
                                          (Ω.Even.neg (Ω.Even.mul (ch₁ 1) (ch₀ 1))))
                              (Ω.Even.add (Ω.Even.mul (ch₁ 1) (ch₀ 1))
                                          (Ω.Even.neg (Ω.Even.mul (ch₀ 1) (ch₀ 1)))) =
                   Ω.Even.add (Ω.Even.mul (ch₁ 1) (ch₁ 1))
                              (Ω.Even.neg (Ω.Even.mul (ch₀ 1) (ch₀ 1))) := by
        have hm : Ω.Even.add (Ω.Even.add (Ω.Even.mul (ch₁ 1) (ch₁ 1))
                                         (Ω.Even.neg (Ω.Even.mul (ch₁ 1) (ch₀ 1))))
                             (Ω.Even.add (Ω.Even.mul (ch₁ 1) (ch₀ 1))
                                         (Ω.Even.neg (Ω.Even.mul (ch₀ 1) (ch₀ 1)))) =
                  Ω.Even.add (Ω.Even.add (Ω.Even.mul (ch₁ 1) (ch₁ 1))
                                         (Ω.Even.neg (Ω.Even.mul (ch₀ 1) (ch₀ 1))))
                             (Ω.Even.add (Ω.Even.neg (Ω.Even.mul (ch₁ 1) (ch₀ 1)))
                                         (Ω.Even.mul (ch₁ 1) (ch₀ 1))) := by ac_rfl
        rw [hm, qr_neg_add_cancel, qr_add_zero]
      rw [hdiff, Ω.Even.left_distrib (Ω.Even.invNat 2), qr_mul_neg,
          qr_neg_add, qr_neg_neg, qr_neg_add, qr_neg_neg]
      ac_rfl

/-! ## Section 4: Other Dirac Operators (`Â`, `L`, and de Rham / Bismut–Lott — Part 3) -/

private lemma chernFromCh_zero_ch (R : QCRing) (ch : Nat → R.R)
    (hch : ∀ k, 1 ≤ k → ch k = R.zero) :
    ∀ k, 1 ≤ k → chernFromCh R ch k = R.zero := by
  intro k hk
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ m =>
    rw [chernFromCh_succ]
    have hloop : ∀ r, newtonSumLoop R (chernFromCh R ch) ch m r = R.zero := by
      intro r
      induction r with
      | zero => rfl
      | succ s ih =>
        dsimp [newtonSumLoop]
        rw [ih, hch (s + 1) (Nat.succ_le_succ (Nat.zero_le s)),
            natSmul_eq_mul_qNat, qr_mul_zero, qr_mul_zero]
        dsimp [altSign]
        cases s % 2 == 0 with
        | true => simp only [↓reduceIte]; exact R.zero_add R.zero
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [qr_neg_zero, R.zero_add]
    rw [hloop (m + 1), qDiv_zero]

private theorem prove_part3 : Part3DiracGeneraAndOtherOperators := by
  refine ⟨?_, ?_, ?_⟩
  · intro R p1 p2 q1 q2
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    have : Std.Associative R.mul := ⟨R.mul_assoc⟩
    have : Std.Commutative R.mul := ⟨R.mul_comm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [aHat1, qDiv]
      rw [R.left_distrib, qr_neg_add]
    · apply qNat_cancel R (n := 5760) (by decide)
      dsimp [aHat2, aHat1, qSub]
      rw [qNat_div_mul R (m := 1) (d := 5760) (n := 5760) rfl (by decide), qNat_one, R.one_mul]
      rw [R.left_distrib (qNat R 5760), R.left_distrib (qNat R 5760),
          qNat_div_mul R (m := 1) (d := 5760) (n := 5760) rfl (by decide),
          qNat_div_mul R (m := 1) (d := 5760) (n := 5760) rfl (by decide),
          qNat_one, R.one_mul, R.one_mul]
      have hcross : R.mul (qNat R 5760) (R.mul (R.neg (qDiv R p1 24)) (R.neg (qDiv R q1 24))) =
          R.mul (qNat R 10) (R.mul p1 q1) := by
        rw [qr_neg_mul R (qDiv R p1 24), qr_mul_neg R (qDiv R p1 24), qr_neg_neg]
        have h1 : R.mul (qNat R 5760) (R.mul (qDiv R p1 24) (qDiv R q1 24)) =
            R.mul (R.mul (qNat R 240) p1) (qDiv R q1 24) := by
          rw [← R.mul_assoc, qNat_div_mul R (m := 240) (d := 24) (n := 5760) rfl (by decide)]
        rw [h1, R.mul_comm (qNat R 240) p1, R.mul_assoc p1 (qNat R 240) (qDiv R q1 24),
            qNat_div_mul R (m := 10) (d := 24) (n := 240) rfl (by decide)]
        ac_rfl
      rw [hcross]
      rw [R.left_distrib (R.add p1 q1) p1 q1, qr_right_distrib R p1 q1 p1, qr_right_distrib R p1 q1 q1]
      rw [R.left_distrib (qNat R 7), R.left_distrib (qNat R 7), R.left_distrib (qNat R 7),
          R.left_distrib (qNat R 4), R.left_distrib (qNat R 4), qr_neg_add, qr_neg_add]
      have hqp : R.mul q1 p1 = R.mul p1 q1 := by ac_rfl
      rw [hqp]
      have h74 : R.add (R.add (R.mul (qNat R 7) (R.mul p1 q1)) (R.mul (qNat R 7) (R.mul p1 q1)))
                       (R.neg (R.mul (qNat R 4) (R.mul p1 q1))) =
                 R.mul (qNat R 10) (R.mul p1 q1) := by
        rw [← qr_right_distrib, ← qNat_add]
        have h14 : qNat R (7 + 7) = R.add (qNat R 10) (qNat R 4) := qNat_add R 10 4
        rw [h14, qr_right_distrib, R.add_assoc, R.add_neg, qr_add_zero]
      have hre :
          R.add (R.add (R.add (R.mul (qNat R 7) (R.mul p1 p1)) (R.mul (qNat R 7) (R.mul p1 q1)))
                       (R.add (R.mul (qNat R 7) (R.mul p1 q1)) (R.mul (qNat R 7) (R.mul q1 q1))))
                (R.add (R.add (R.neg (R.mul (qNat R 4) p2)) (R.neg (R.mul (qNat R 4) (R.mul p1 q1))))
                       (R.neg (R.mul (qNat R 4) q2))) =
          R.add (R.add (R.add (R.mul (qNat R 7) (R.mul p1 p1)) (R.neg (R.mul (qNat R 4) p2)))
                       (R.add (R.add (R.mul (qNat R 7) (R.mul p1 q1)) (R.mul (qNat R 7) (R.mul p1 q1)))
                              (R.neg (R.mul (qNat R 4) (R.mul p1 q1)))))
                (R.add (R.mul (qNat R 7) (R.mul q1 q1)) (R.neg (R.mul (qNat R 4) q2))) := by ac_rfl
      rw [hre, h74]
    · dsimp [lGenus1, qDiv]
      exact R.left_distrib _ _ _
    · apply qNat_cancel R (n := 45) (by decide)
      dsimp [lGenus2, lGenus1, qSub]
      rw [qNat_div_mul R (m := 1) (d := 45) (n := 45) rfl (by decide), qNat_one, R.one_mul]
      rw [R.left_distrib (qNat R 45), R.left_distrib (qNat R 45),
          qNat_div_mul R (m := 1) (d := 45) (n := 45) rfl (by decide),
          qNat_div_mul R (m := 1) (d := 45) (n := 45) rfl (by decide),
          qNat_one, R.one_mul, R.one_mul]
      have hcross : R.mul (qNat R 45) (R.mul (qDiv R p1 3) (qDiv R q1 3)) =
          R.mul (qNat R 5) (R.mul p1 q1) := by
        have h1 : R.mul (qNat R 45) (R.mul (qDiv R p1 3) (qDiv R q1 3)) =
            R.mul (R.mul (qNat R 15) p1) (qDiv R q1 3) := by
          rw [← R.mul_assoc, qNat_div_mul R (m := 15) (d := 3) (n := 45) rfl (by decide)]
        rw [h1, R.mul_comm (qNat R 15) p1, R.mul_assoc p1 (qNat R 15) (qDiv R q1 3),
            qNat_div_mul R (m := 5) (d := 3) (n := 15) rfl (by decide)]
        ac_rfl
      rw [hcross]
      rw [R.left_distrib (qNat R 7), R.left_distrib (qNat R 7),
          R.left_distrib (R.add p1 q1) p1 q1, qr_right_distrib R p1 q1 p1, qr_right_distrib R p1 q1 q1,
          qr_neg_add, qr_neg_add, qr_neg_add]
      have hqp : R.mul q1 p1 = R.mul p1 q1 := by ac_rfl
      rw [hqp]
      have h72 : R.add (R.mul (qNat R 7) (R.mul p1 q1))
                       (R.add (R.neg (R.mul p1 q1)) (R.neg (R.mul p1 q1))) =
                 R.mul (qNat R 5) (R.mul p1 q1) := by
        have h7 : qNat R 7 = R.add (qNat R 5) (qNat R 2) := qNat_add R 5 2
        rw [h7, qr_right_distrib, qr_mul_qNat_two]
        have hm : R.add (R.add (R.mul (qNat R 5) (R.mul p1 q1)) (R.add (R.mul p1 q1) (R.mul p1 q1)))
                        (R.add (R.neg (R.mul p1 q1)) (R.neg (R.mul p1 q1))) =
                  R.add (R.mul (qNat R 5) (R.mul p1 q1))
                        (R.add (R.add (R.mul p1 q1) (R.neg (R.mul p1 q1)))
                               (R.add (R.mul p1 q1) (R.neg (R.mul p1 q1)))) := by ac_rfl
        rw [hm, R.add_neg, R.zero_add, qr_add_zero]
      have hre :
          R.add (R.add (R.add (R.mul (qNat R 7) p2) (R.mul (qNat R 7) (R.mul p1 q1)))
                       (R.mul (qNat R 7) q2))
                (R.add (R.add (R.neg (R.mul p1 p1)) (R.neg (R.mul p1 q1)))
                       (R.add (R.neg (R.mul p1 q1)) (R.neg (R.mul q1 q1)))) =
          R.add (R.add (R.add (R.mul (qNat R 7) p2) (R.neg (R.mul p1 p1)))
                       (R.add (R.mul (qNat R 7) (R.mul p1 q1))
                              (R.add (R.neg (R.mul p1 q1)) (R.neg (R.mul p1 q1)))))
                (R.add (R.mul (qNat R 7) q2) (R.neg (R.mul q1 q1))) := by ac_rfl
      rw [hre, h72]
  · intro R x
    have : Std.Associative R.add := ⟨R.add_assoc⟩
    have : Std.Commutative R.add := ⟨R.add_comm⟩
    have : Std.Associative R.mul := ⟨R.mul_assoc⟩
    have : Std.Commutative R.mul := ⟨R.mul_comm⟩
    constructor
    · apply qNat_cancel R (n := 6) (by decide)
      dsimp [aHat1, lGenus1]
      rw [R.left_distrib, qr_mul_neg,
          qNat_div_mul R (m := 3) (d := 2) (n := 6) rfl (by decide),
          qNat_div_mul R (m := 2) (d := 3) (n := 6) rfl (by decide)]
      have h1 : R.mul (qNat R 6) (qDiv R (R.mul (qNat R 4) x) 24) = x := by
        dsimp [qDiv]
        have hm : R.mul (qNat R 6) (R.mul (R.invNat 24) (R.mul (qNat R 4) x)) =
            R.mul (R.mul (R.mul (qNat R 6) (qNat R 4)) (R.invNat 24)) x := by ac_rfl
        rw [hm, ← qNat_mul, qNat_mul_invNat R (by decide), R.one_mul]
      rw [h1]
      have h3 : qNat R 3 = R.add (qNat R 2) R.one := by
        rw [← qNat_one R, ← qNat_add]
      rw [h3, qr_right_distrib, R.one_mul]
      have hm : R.add (R.neg x) (R.add (R.mul (qNat R 2) x) x) =
          R.add (R.mul (qNat R 2) x) (R.add (R.neg x) x) := by ac_rfl
      rw [hm, qr_neg_add_cancel, qr_add_zero]
    · apply qNat_cancel R (n := 360) (by decide)
      dsimp [aHat2, aHat1, lGenus2, qSub]
      rw [qr_mul_zero, qr_neg_zero, qr_add_zero, qr_mul_zero, R.zero_add]
      rw [R.left_distrib (qNat R 360), R.left_distrib (qNat R 360),
          qNat_div_mul R (m := 15) (d := 24) (n := 360) rfl (by decide),
          qNat_div_mul R (m := 8) (d := 45) (n := 360) rfl (by decide),
          qr_mul_neg]
      have ha2 : R.mul (qNat R 360)
          (qDiv R (R.mul (qNat R 7) (R.mul (R.mul (qNat R 4) x) (R.mul (qNat R 4) x))) 5760) =
          R.mul (qNat R 7) (R.mul x x) := by
        dsimp [qDiv]
        have hm : R.mul (qNat R 360)
            (R.mul (R.invNat 5760)
              (R.mul (qNat R 7) (R.mul (R.mul (qNat R 4) x) (R.mul (qNat R 4) x)))) =
            R.mul (R.mul (R.mul (qNat R 360) (R.mul (qNat R 4) (qNat R 4))) (R.invNat 5760))
                  (R.mul (qNat R 7) (R.mul x x)) := by ac_rfl
        rw [hm, ← qNat_mul, ← qNat_mul, qNat_mul_invNat R (by decide), R.one_mul]
      have ha1 : R.mul (qNat R 360)
          (R.mul (R.neg (qDiv R (R.mul (qNat R 4) x) 24)) (qDiv R x 2)) =
          R.neg (R.mul (qNat R 30) (R.mul x x)) := by
        rw [qr_neg_mul, qr_mul_neg]
        congr 1
        dsimp [qDiv]
        have hm : R.mul (qNat R 360)
            (R.mul (R.mul (R.invNat 24) (R.mul (qNat R 4) x)) (R.mul (R.invNat 2) x)) =
            R.mul (R.mul (qNat R 30) (R.mul (R.mul (qNat R 48) (R.invNat 24)) (R.invNat 2)))
                  (R.mul x x) := by
          have h1440 : R.mul (qNat R 360) (qNat R 4) = R.mul (qNat R 30) (qNat R 48) := by
            rw [← qNat_mul, ← qNat_mul]
          calc
            R.mul (qNat R 360) (R.mul (R.mul (R.invNat 24) (R.mul (qNat R 4) x)) (R.mul (R.invNat 2) x))
                = R.mul (R.mul (R.mul (qNat R 360) (qNat R 4)) (R.mul (R.invNat 24) (R.invNat 2))) (R.mul x x) := by ac_rfl
            _ = R.mul (R.mul (R.mul (qNat R 30) (qNat R 48)) (R.mul (R.invNat 24) (R.invNat 2))) (R.mul x x) := by rw [h1440]
            _ = R.mul (R.mul (qNat R 30) (R.mul (R.mul (qNat R 48) (R.invNat 24)) (R.invNat 2))) (R.mul x x) := by ac_rfl
        rw [hm]
        have h48 : qNat R 48 = R.mul (qNat R 2) (qNat R 24) := qNat_mul R 2 24
        rw [h48, R.mul_assoc (qNat R 2) (qNat R 24) (R.invNat 24),
            qNat_mul_invNat R (by decide), qr_mul_one, qNat_mul_invNat R (by decide), qr_mul_one]
      rw [ha2, ha1]
      have h30 : qNat R 30 = R.add (qNat R 22) (qNat R 8) := qNat_add R 22 8
      have h22 : R.add (qNat R 7) (qNat R 15) = qNat R 22 := (qNat_add R 7 15).symm
      rw [h30, qr_right_distrib, qr_neg_add]
      have hm : R.add (R.add (R.mul (qNat R 7) (R.mul x x))
                             (R.add (R.neg (R.mul (qNat R 22) (R.mul x x)))
                                    (R.neg (R.mul (qNat R 8) (R.mul x x)))))
                      (R.mul (qNat R 15) (R.mul x x)) =
                R.add (R.neg (R.mul (qNat R 8) (R.mul x x)))
                      (R.add (R.add (R.mul (qNat R 7) (R.mul x x)) (R.mul (qNat R 15) (R.mul x x)))
                             (R.neg (R.mul (qNat R 22) (R.mul x x)))) := by ac_rfl
      rw [hm, ← qr_right_distrib, h22, R.add_neg, qr_add_zero]
  · intro Ω ch₁ ch₀ η hch₁ hch₀ hη
    have hzero : ∀ k, 1 ≤ k → chernFromCh Ω.Even ch₁ k = Ω.Even.zero :=
      chernFromCh_zero_ch Ω.Even ch₁ hch₁
    refine ⟨hzero, ?_⟩
    let zch : Nat → Ω.Even.R := fun _ => Ω.Even.zero
    have hzcl : ∀ k, IsClosedEven Ω (zch k) := fun _ => Ω.dEven_zero
    have hzη : ∀ k, 1 ≤ k → IsTransgressed Ω (zch k) (ch₀ k) (η k) := by
      intro k hk
      have := hη k hk
      rw [hch₁ k hk] at this
      exact this
    obtain ⟨θ, hθ, _, _⟩ := prove_part2.2 Ω zch ch₀ η hzcl hch₀ hzη
    refine ⟨fun k => Ω.oddNeg (θ k), ?_⟩
    intro k hk
    have hzk : chernFromCh Ω.Even zch k = Ω.Even.zero :=
      chernFromCh_zero_ch Ω.Even zch (fun _ _ => rfl) k hk
    have htk := hθ k
    dsimp [IsTransgressed, qSub] at htk
    rw [hzk, Ω.Even.zero_add] at htk
    rw [Ω.dOdd_neg, ← htk, qr_neg_neg]

/-! ## Section 5: Concrete Non-Trivial Instantiation on `TruncPolyCDGA` (Part 4) -/

private def teZero : TruncEven := ⟨0, 0, 0, 0⟩
private def teOne : TruncEven := ⟨1, 0, 0, 0⟩
private def teAdd (x y : TruncEven) : TruncEven :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
private def teNeg (x : TruncEven) : TruncEven :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
private def teMul (x y : TruncEven) : TruncEven :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩
private def teInvNat (n : Nat) : TruncEven := ⟨((n : Rat))⁻¹, 0, 0, 0⟩

private lemma truncEven_ext {x y : TruncEven}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

private def truncEvenQCRing : QCRing where
  R := TruncEven
  zero := teZero
  one := teOne
  add := teAdd
  neg := teNeg
  mul := teMul
  invNat := teInvNat
  add_assoc a b c := by
    apply truncEven_ext <;> dsimp [teAdd] <;> exact Rat.add_assoc _ _ _
  add_comm a b := by
    apply truncEven_ext <;> dsimp [teAdd] <;> exact Rat.add_comm _ _
  zero_add a := by
    apply truncEven_ext <;> dsimp [teAdd, teZero] <;> exact Rat.zero_add _
  add_neg a := by
    apply truncEven_ext <;> dsimp [teAdd, teNeg, teZero] <;>
      (rw [Rat.add_comm]; exact Rat.neg_add_cancel _)
  mul_assoc a b c := by
    have : Std.Associative (· + · : Rat → Rat → Rat) := ⟨Rat.add_assoc⟩
    have : Std.Commutative (· + · : Rat → Rat → Rat) := ⟨Rat.add_comm⟩
    apply truncEven_ext <;> dsimp [teMul] <;>
      simp only [Rat.add_mul, Rat.mul_add, Rat.mul_assoc] <;> ac_rfl
  mul_comm a b := by
    have : Std.Associative (· + · : Rat → Rat → Rat) := ⟨Rat.add_assoc⟩
    have : Std.Commutative (· + · : Rat → Rat → Rat) := ⟨Rat.add_comm⟩
    apply truncEven_ext <;> dsimp [teMul] <;>
      simp only [Rat.mul_comm] <;> ac_rfl
  one_mul a := by
    apply truncEven_ext <;> dsimp [teMul, teOne] <;>
      simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero]
  left_distrib a b c := by
    have : Std.Associative (· + · : Rat → Rat → Rat) := ⟨Rat.add_assoc⟩
    have : Std.Commutative (· + · : Rat → Rat → Rat) := ⟨Rat.add_comm⟩
    apply truncEven_ext <;> dsimp [teMul, teAdd] <;>
      simp only [Rat.mul_add] <;> ac_rfl
  natSmul_invNat n hn := by
    have hsmul : ∀ m (x : Rat),
        natSmul teZero teAdd m ⟨x, 0, 0, 0⟩ = ⟨(m : Rat) * x, 0, 0, 0⟩ := by
      intro m x
      induction m with
      | zero =>
        apply truncEven_ext <;> simp [natSmul, teZero]
      | succ k ih =>
        dsimp [natSmul]
        rw [ih]
        apply truncEven_ext <;> simp [teAdd, Rat.natCast_add, Rat.add_mul, Rat.one_mul, Rat.add_zero]
    dsimp [teInvNat]
    rw [hsmul]
    have hne : (n : Rat) ≠ 0 := by
      intro h
      exact hn (Int.ofNat.inj (congrArg Rat.num h))
    apply truncEven_ext
    · exact Rat.mul_inv_cancel (n : Rat) hne
    · rfl
    · rfl
    · rfl

private def toZero : TruncOdd := ⟨0, 0, 0⟩
private def toAdd (x y : TruncOdd) : TruncOdd := ⟨x.u1 + y.u1, x.u2 + y.u2, x.u3 + y.u3⟩
private def toNeg (x : TruncOdd) : TruncOdd := ⟨-x.u1, -x.u2, -x.u3⟩
private def toSmul (c : TruncEven) (u : TruncOdd) : TruncOdd :=
  ⟨c.c0 * u.u1,
   c.c0 * u.u2 + c.c1 * u.u1,
   c.c0 * u.u3 + c.c1 * u.u2 + c.c2 * u.u1⟩
private def toDOdd (u : TruncOdd) : TruncEven := ⟨0, u.u1, u.u2, u.u3⟩

private lemma truncOdd_ext {x y : TruncOdd}
    (h1 : x.u1 = y.u1) (h2 : x.u2 = y.u2) (h3 : x.u3 = y.u3) : x = y := by
  cases x; cases y; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

private def truncPolyCDGA : EvenOddCDGA where
  Even := truncEvenQCRing
  Odd := TruncOdd
  oddZero := toZero
  oddAdd := toAdd
  oddNeg := toNeg
  smul := toSmul
  dEven _ := toZero
  dOdd := toDOdd
  oddAdd_assoc a b c := by apply truncOdd_ext <;> dsimp [toAdd] <;> exact Rat.add_assoc _ _ _
  oddAdd_comm a b := by apply truncOdd_ext <;> dsimp [toAdd] <;> exact Rat.add_comm _ _
  oddZero_add a := by apply truncOdd_ext <;> dsimp [toAdd, toZero] <;> exact Rat.zero_add _
  oddAdd_neg a := by
    apply truncOdd_ext <;> dsimp [toAdd, toNeg, toZero] <;>
      (rw [Rat.add_comm]; exact Rat.neg_add_cancel _)
  smul_zero α := by
    apply truncOdd_ext <;> dsimp [toSmul, toZero] <;> simp [Rat.mul_zero, Rat.add_zero]
  dOdd_zero := rfl
  dOdd_add a b := by
    apply truncEven_ext <;> dsimp [toDOdd, toAdd, truncEvenQCRing, teAdd] <;> simp [Rat.add_zero]
  dOdd_neg a := by
    apply truncEven_ext
    · exact Rat.neg_zero.symm
    · rfl
    · rfl
    · rfl
  dOdd_dEven _ := rfl
  dEven_dOdd _ := rfl
  dEven_zero := rfl
  dEven_one := rfl
  dEven_invNat _ := rfl
  dEven_add _ _ := by apply truncOdd_ext <;> dsimp [toAdd, toZero] <;> exact (Rat.add_zero 0).symm
  dEven_neg _ := by apply truncOdd_ext <;> exact Rat.neg_zero.symm
  dEven_mul α β := by
    apply truncOdd_ext <;> dsimp [toAdd, toSmul, toZero] <;> simp [Rat.mul_zero, Rat.add_zero]
  dOdd_smul_closed α η _ := by
    apply truncEven_ext <;> dsimp [toDOdd, toSmul, truncEvenQCRing, teMul] <;>
      simp [Rat.mul_zero, Rat.add_zero]

private theorem prove_part4 : Part4ConcreteInstantiation := by
  refine ⟨truncPolyCDGA, rfl, rfl, ?_⟩
  let ch₁ : Nat → truncPolyCDGA.Even.R := fun k =>
    match k with
    | 1 => (⟨0, 1, 0, 0⟩ : TruncEven)
    | 2 => (⟨0, 0, 1, 0⟩ : TruncEven)
    | 3 => (⟨0, 0, 0, 1⟩ : TruncEven)
    | _ => teZero
  let ch₀ : Nat → truncPolyCDGA.Even.R := fun _ => teZero
  let η : Nat → truncPolyCDGA.Odd := fun k =>
    match k with
    | 1 => (⟨1, 0, 0⟩ : TruncOdd)
    | 2 => (⟨0, 1, 0⟩ : TruncOdd)
    | 3 => (⟨0, 0, 1⟩ : TruncOdd)
    | _ => toZero
  have hη : ∀ k, 1 ≤ k → IsTransgressed truncPolyCDGA (ch₁ k) (ch₀ k) (η k) := by
    intro k hk
    match k with
    | 0 => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | 1 =>
      apply truncEven_ext <;>
        simp [ch₁, ch₀, η, truncPolyCDGA, truncEvenQCRing, qSub, teAdd, teNeg, teZero,
              toDOdd, Rat.neg_zero, Rat.add_zero]
    | 2 =>
      apply truncEven_ext <;>
        simp [ch₁, ch₀, η, truncPolyCDGA, truncEvenQCRing, qSub, teAdd, teNeg, teZero,
              toDOdd, Rat.neg_zero, Rat.add_zero]
    | 3 =>
      apply truncEven_ext <;>
        simp [ch₁, ch₀, η, truncPolyCDGA, truncEvenQCRing, qSub, teAdd, teNeg, teZero,
              toDOdd, Rat.neg_zero, Rat.add_zero]
    | _ + 4 =>
      apply truncEven_ext <;>
        simp [ch₁, ch₀, η, truncPolyCDGA, truncEvenQCRing, qSub, teAdd, teNeg, teZero,
              toDOdd, toZero, Rat.neg_zero, Rat.add_zero]
  obtain ⟨θ, hθ, _, _⟩ := prove_part2.2 truncPolyCDGA ch₁ ch₀ η (fun _ => rfl) (fun _ => rfl) hη
  refine ⟨ch₁, ch₀, η, θ, fun _ => rfl, fun _ => rfl, hη, hθ, ?_, ?_, ?_⟩
  · rw [chernFromCh_one, chernFromCh_one]
    intro h
    have hc := congrArg TruncEven.c1 h
    simp [ch₁, ch₀, truncPolyCDGA, truncEvenQCRing, qSub, teAdd, teNeg, teZero,
          Rat.neg_zero, Rat.add_zero] at hc
  · rw [chernFromCh_zero_ch truncPolyCDGA.Even ch₀ (fun _ _ => rfl) 2 (by decide),
        chernFromCh_two]
    dsimp [qSub]
    rw [qr_neg_zero, qr_add_zero]
    intro h
    have h2 := congrArg (fun x => truncPolyCDGA.Even.mul (qNat truncPolyCDGA.Even 2) x) h
    rw [truncPolyCDGA.Even.left_distrib,
        qNat_div_mul truncPolyCDGA.Even (m := 1) (d := 2) (n := 2) rfl (by decide),
        qNat_one, truncPolyCDGA.Even.one_mul, qr_mul_zero] at h2
    have hc := congrArg TruncEven.c2 h2
    simp [ch₁, truncPolyCDGA, truncEvenQCRing, qNat, natSmul, teAdd, teNeg, teMul, teZero, teOne,
          Rat.zero_add, Rat.add_zero, Rat.neg_zero, Rat.mul_zero, Rat.zero_mul] at hc
    change ((1 : Int) : Rat) + (((1 : Int) : Rat) + ((1 : Int) : Rat)) * ((-1 : Int) : Rat) = ((0 : Int) : Rat) at hc
    simp only [← Rat.intCast_add, ← Rat.intCast_mul] at hc
    exact absurd (congrArg Rat.num hc) (by decide)
  · rw [chernFromCh_zero_ch truncPolyCDGA.Even ch₀ (fun _ _ => rfl) 3 (by decide),
        chernFromCh_three]
    dsimp [qSub]
    rw [qr_neg_zero, qr_add_zero]
    intro h
    have h6 := congrArg (fun x => truncPolyCDGA.Even.mul (qNat truncPolyCDGA.Even 6) x) h
    rw [truncPolyCDGA.Even.left_distrib, truncPolyCDGA.Even.left_distrib,
        qNat_div_mul truncPolyCDGA.Even (m := 1) (d := 6) (n := 6) rfl (by decide),
        qNat_one, truncPolyCDGA.Even.one_mul, qr_mul_zero] at h6
    have hc := congrArg TruncEven.c3 h6
    simp [ch₁, truncPolyCDGA, truncEvenQCRing, qNat, natSmul, teAdd, teNeg, teMul, teZero, teOne,
          Rat.zero_add, Rat.add_zero, Rat.neg_zero, Rat.mul_zero] at hc
    change ((1 : Int) : Rat) +
      ((((((1 : Int) : Rat) + ((1 : Int) : Rat)) + ((1 : Int) : Rat)) + ((1 : Int) : Rat)) + ((1 : Int) : Rat) + ((1 : Int) : Rat)) * ((-1 : Int) : Rat) +
      ((((((1 : Int) : Rat) + ((1 : Int) : Rat)) + ((1 : Int) : Rat)) + ((1 : Int) : Rat)) + ((1 : Int) : Rat) + ((1 : Int) : Rat)) * (((1 : Int) : Rat) + ((1 : Int) : Rat)) =
      ((0 : Int) : Rat) at hc
    simp only [← Rat.intCast_add, ← Rat.intCast_mul] at hc
    exact absurd (congrArg Rat.num hc) (by decide)

end OMA.S_mo_275739

/-! ## Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_275739.main :=
  ⟨OMA.S_mo_275739.prove_part1,
   OMA.S_mo_275739.prove_part2,
   OMA.S_mo_275739.prove_part3,
   OMA.S_mo_275739.prove_part4⟩
