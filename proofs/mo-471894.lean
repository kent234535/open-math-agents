import OMAStatements.S_mo_471894

namespace OMA.P_mo_471894

open OMA.S_mo_471894

/-! ### Section 1: Rational Equivalence, Ring Laws & Order Lemmas -/

private theorem qEq_refl (a : Q) : qEq a a := rfl

private theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

private theorem qEq_trans {a b c : Q} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  have hb0 : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb0) h1

private theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
      (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den, Int.add_comm]

private theorem qMul_comm (a b : Q) : qEq (qMul a b) (qMul b a) := by
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
      (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den, Int.mul_comm a.num b.num]

private theorem qAdd_compat_left {a a' b : Q} (h : qEq a a') : qEq (qAdd a b) (qAdd a' b) := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den * b.den : Nat) : Int) =
      (a'.num * (b.den : Int) + b.num * (a'.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b.den : Int)) =
      a'.num * (b.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b.den : Int)) := by
          rw [Int.mul_assoc a.num, Int.mul_comm (b.den : Int) ((a'.den : Int) * (b.den : Int)),
              Int.mul_assoc (a'.den : Int), ← Int.mul_assoc a.num]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b.den : Int)) := by rw [h]
      _ = a'.num * (b.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_assoc a'.num, Int.mul_comm (a.den : Int) ((b.den : Int) * (b.den : Int)),
              Int.mul_assoc (b.den : Int), ← Int.mul_assoc a'.num, Int.mul_comm (b.den : Int) (a.den : Int)]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b.den : Int)) =
      b.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc b.num (a.den : Int), ← Int.mul_assoc (a.den : Int) (a'.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (a'.den : Int), Int.mul_assoc (a'.den : Int) (a.den : Int) (b.den : Int),
        ← Int.mul_assoc b.num (a'.den : Int)]
  rw [h1, h2]

private theorem qAdd_compat_right {a b b' : Q} (h : qEq b b') : qEq (qAdd a b) (qAdd a b') :=
  qEq_trans (qAdd_comm a b) (qEq_trans (qAdd_compat_left h) (qAdd_comm b' a))

private theorem qMul_compat_left {a a' b : Q} (h : qEq a a') : qEq (qMul a b) (qMul a' b) := by
  change (a.num * b.num) * ((a'.den * b.den : Nat) : Int) =
      (a'.num * b.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b.den : Int)) := by
        rw [Int.mul_assoc a.num, Int.mul_comm b.num ((a'.den : Int) * (b.den : Int)),
            Int.mul_assoc (a'.den : Int), ← Int.mul_assoc a.num, Int.mul_comm (b.den : Int) b.num]
    _ = (a'.num * (a.den : Int)) * (b.num * (b.den : Int)) := by rw [h]
    _ = a'.num * b.num * ((a.den : Int) * (b.den : Int)) := by
        rw [Int.mul_assoc a'.num, Int.mul_comm (a.den : Int) (b.num * (b.den : Int)),
            Int.mul_assoc b.num, ← Int.mul_assoc a'.num, Int.mul_comm (b.den : Int) (a.den : Int)]

private theorem qMul_compat_right {a b b' : Q} (h : qEq b b') : qEq (qMul a b) (qMul a b') :=
  qEq_trans (qMul_comm a b) (qEq_trans (qMul_compat_left h) (qMul_comm b' a))

private theorem qAdd_assoc (a b c : Q) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
      (a.num * ((b.den * c.den : Nat) : Int) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
      (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den]
  apply congrArg (· * ((a.den * (b.den * c.den) : Nat) : Int))
  rw [Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
    Int.mul_assoc _ _ _
  have h2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  rw [Int.natCast_mul]
  omega

private theorem qMul_assoc (a b c : Q) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  change (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
      (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den, Int.mul_assoc a.num b.num c.num]

private theorem qMul_add (a b c : Q) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
      (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
      ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
      (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
      ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul]
  have t1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int), Int.mul_assoc (a.num * b.num) (c.den : Int),
        Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg ((a.num * b.num) * ·)
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int)) (c.den : Int)]
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) (((a.den : Int) * (c.den : Int)) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) (c.den : Int) ((a.den : Int) * (b.den : Int))]
    apply congrArg (((a.den : Int) * (c.den : Int)) * ·)
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have t2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int), Int.mul_assoc (a.num * c.num) (b.den : Int),
        Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg ((a.num * c.num) * ·)
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))]
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) ((a.den : Int) * (b.den : Int)) (b.den : Int)]
    rw [Int.mul_comm ((a.den : Int) * (c.den : Int)) (((a.den : Int) * (b.den : Int)) * (b.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) (b.den : Int) ((a.den : Int) * (c.den : Int))]
    apply congrArg (((a.den : Int) * (b.den : Int)) * ·)
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (c.den : Int)),
        Int.mul_assoc (a.den : Int) (c.den : Int) (b.den : Int),
        Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [t1, t2, ← Int.add_mul]

private theorem qNeg_neg (a : Q) : qEq (qNeg (qNeg a)) a := by
  change (- -a.num) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

private theorem qNeg_add (a b : Q) : qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) := by
  change (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
      ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

private theorem qMul_neg_neg (a b : Q) : qEq (qMul (qNeg a) (qNeg b)) (qMul a b) := by
  change ((-a.num) * (-b.num)) * ((a.den * b.den : Nat) : Int) =
      (a.num * b.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul_neg]

private theorem qSub_add_cancel (a b : Q) : qEq (qAdd (qSub a b) b) a := by
  change ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (b.den : Int) +
      b.num * ((a.den * b.den : Nat) : Int)) * (a.den : Int) =
      a.num * (((a.den * b.den) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : (-b.num) * (a.den : Int) * (b.den : Int) * (a.den : Int) +
      b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) = 0 := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc b.num (a.den : Int) (b.den : Int)]
    omega
  rw [Int.add_assoc, h1, Int.add_zero, Int.mul_assoc a.num, Int.mul_assoc a.num,
      Int.mul_comm ((b.den : Int) * (b.den : Int)) (a.den : Int),
      ← Int.mul_assoc (a.den : Int) (b.den : Int) (b.den : Int)]

private theorem qAdd_zero (a : Q) : qEq (qAdd a (qOfInt 0)) a := by
  change (a.num * (1 : Int) + 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Nat.mul_one, Int.mul_one, Int.zero_mul, Int.add_zero]

private theorem qMul_one (a : Q) : qEq (qMul a (qOfInt 1)) a := by
  change (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Nat.mul_one, Int.mul_one]

private theorem qLe_of_qEq_left {a a' b : Q} (heq : qEq a a') (hle : qLe a' b) : qLe a b := by
  have ha0 : (a'.den : Int) > 0 := Int.natCast_pos.mpr a'.den_pos
  have h1 : a.num * (b.den : Int) * (a'.den : Int) ≤ b.num * (a.den : Int) * (a'.den : Int) := by
    calc a.num * (b.den : Int) * (a'.den : Int)
        = (a.num * (a'.den : Int)) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a'.den : Int), ← Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * (b.den : Int) := by rw [heq]
      _ = (a'.num * (b.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ ≤ (b.num * (a'.den : Int)) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg a.den)
      _ = b.num * (a.den : Int) * (a'.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.le_of_mul_le_mul_right h1 ha0

private theorem qLe_of_qEq_right {a b b' : Q} (hle : qLe a b') (heq : qEq b' b) : qLe a b := by
  have hb0 : (b'.den : Int) > 0 := Int.natCast_pos.mpr b'.den_pos
  have h1 : a.num * (b.den : Int) * (b'.den : Int) ≤ b.num * (a.den : Int) * (b'.den : Int) := by
    calc a.num * (b.den : Int) * (b'.den : Int)
        = (a.num * (b'.den : Int)) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (b'.den : Int), ← Int.mul_assoc]
      _ ≤ (b'.num * (a.den : Int)) * (b.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg b.den)
      _ = (b'.num * (b.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (b'.den : Int)) * (a.den : Int) := by rw [heq]
      _ = b.num * (a.den : Int) * (b'.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b'.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.le_of_mul_le_mul_right h1 hb0

private theorem qLt_not_qLe {a b : Q} (hlt : qLt a b) (hle : qLe b a) : False := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at hlt
  change b.num * (a.den : Int) ≤ a.num * (b.den : Int) at hle
  omega

private theorem qLe_add_compat {a b c d : Q} (hab : qLe a b) (hcd : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
      (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg d.den))
  have h2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den))
  rw [Int.natCast_mul, Int.natCast_mul]
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
      (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      rw [Int.mul_assoc a.num, Int.mul_comm (c.den : Int) ((b.den : Int) * (d.den : Int)),
          Int.mul_assoc (b.den : Int), ← Int.mul_assoc a.num (b.den : Int), Int.mul_comm (d.den : Int) (c.den : Int)]
    have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
        c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_assoc c.num, Int.mul_comm (b.den : Int) (d.den : Int),
          Int.mul_comm (a.den : Int) ((d.den : Int) * (b.den : Int)),
          Int.mul_assoc (d.den : Int) (b.den : Int) (a.den : Int),
          ← Int.mul_assoc c.num (d.den : Int), Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [t1, t2]
  have hR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    have t1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      rw [Int.mul_assoc b.num, Int.mul_comm (d.den : Int) ((a.den : Int) * (c.den : Int)),
          Int.mul_assoc (a.den : Int), Int.mul_comm (c.den : Int) (d.den : Int), ← Int.mul_assoc b.num]
    have t2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
        d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_assoc d.num, Int.mul_comm (b.den : Int) ((a.den : Int) * (c.den : Int)),
          Int.mul_comm (a.den : Int) (c.den : Int), Int.mul_assoc (c.den : Int),
          ← Int.mul_assoc d.num]
    rw [t1, t2]
  rw [hL, hR]
  exact Int.add_le_add h1 h2

private theorem qLe_mul_nonneg {a b c : Q} (hc : qLe (qOfInt 0) c) (hab : qLe a b) :
    qLe (qMul c a) (qMul c b) := by
  change (0 : Int) * (c.den : Int) ≤ c.num * (1 : Int) at hc
  have hc0 : 0 ≤ c.num := by omega
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
      (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have hcast1 : ((c.den * b.den : Nat) : Int) = (b.den : Int) * (c.den : Int) := by
    rw [Nat.mul_comm c.den b.den, Int.natCast_mul]
  have hcast2 : ((c.den * a.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := by
    rw [Nat.mul_comm c.den a.den, Int.natCast_mul]
  rw [hcast1, hcast2]
  have hL : c.num * a.num * ((b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_comm c.num (a.num * ((b.den : Int) * (c.den : Int))),
        Int.mul_assoc a.num ((b.den : Int) * (c.den : Int)) c.num,
        Int.mul_assoc (b.den : Int) (c.den : Int) c.num,
        Int.mul_comm (c.den : Int) c.num,
        ← Int.mul_assoc a.num (b.den : Int) (c.num * (c.den : Int))]
  have hR : c.num * b.num * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_comm c.num (b.num * ((a.den : Int) * (c.den : Int))),
        Int.mul_assoc b.num ((a.den : Int) * (c.den : Int)) c.num,
        Int.mul_assoc (a.den : Int) (c.den : Int) c.num,
        Int.mul_comm (c.den : Int) c.num,
        ← Int.mul_assoc b.num (a.den : Int) (c.num * (c.den : Int))]
  rw [hL, hR]
  exact Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc0 (Int.natCast_nonneg c.den))

private theorem qLe_convex_comb {t x y c : Q}
    (ht0 : qLe (qOfInt 0) t) (ht1 : qLe t (qOfInt 1))
    (hx : qLe x c) (hy : qLe y c) :
    qLe (qAdd (qMul (qSub (qOfInt 1) t) x) (qMul t y)) c := by
  have h1t : qLe (qOfInt 0) (qSub (qOfInt 1) t) := by
    change (0 : Int) * (1 * t.den : Nat) ≤ (1 * (t.den : Int) + (-t.num) * (1 : Int)) * 1
    change t.num * 1 ≤ 1 * (t.den : Int) at ht1
    omega
  have hsum : qLe (qAdd (qMul (qSub (qOfInt 1) t) x) (qMul t y))
      (qAdd (qMul (qSub (qOfInt 1) t) c) (qMul t c)) :=
    qLe_add_compat (qLe_mul_nonneg h1t hx) (qLe_mul_nonneg ht0 hy)
  refine qLe_of_qEq_right hsum ?_
  change (((1 * (t.den : Int) + (-t.num) * 1) * c.num) * ((t.den * c.den : Nat) : Int) +
      (t.num * c.num) * (((1 * t.den) * c.den : Nat) : Int)) * (c.den : Int) =
      c.num * ((((1 * t.den) * c.den) * (t.den * c.den) : Nat) : Int)
  have hc1 : ((t.den * c.den : Nat) : Int) = (t.den : Int) * (c.den : Int) := Int.natCast_mul t.den c.den
  have hc2 : (((1 * t.den) * c.den : Nat) : Int) = (t.den : Int) * (c.den : Int) := by
    rw [Nat.one_mul, Int.natCast_mul]
  have hc3 : ((((1 * t.den) * c.den) * (t.den * c.den) : Nat) : Int) =
      ((t.den : Int) * (c.den : Int)) * ((t.den : Int) * (c.den : Int)) := by
    rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul]
  rw [hc1, hc2, hc3]
  have hf : ((1 * (t.den : Int) + (-t.num) * 1) * c.num) * ((t.den : Int) * (c.den : Int)) +
      (t.num * c.num) * ((t.den : Int) * (c.den : Int)) =
      c.num * ((t.den : Int) * ((t.den : Int) * (c.den : Int))) := by
    rw [← Int.add_mul, ← Int.add_mul]
    have hs : 1 * (t.den : Int) + (-t.num) * 1 + t.num = (t.den : Int) := by omega
    rw [hs, Int.mul_comm (t.den : Int) c.num, Int.mul_assoc c.num]
  rw [hf, Int.mul_assoc c.num]
  apply congrArg (c.num * ·)
  rw [Int.mul_assoc (t.den : Int) ((t.den : Int) * (c.den : Int)) (c.den : Int),
      Int.mul_comm ((t.den : Int) * (c.den : Int)) (c.den : Int),
      ← Int.mul_assoc (t.den : Int) (c.den : Int) ((t.den : Int) * (c.den : Int))]

private theorem qLe_neg {a b : Q} (h : qLe a b) : qLe (qNeg b) (qNeg a) := by
  change (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  rw [Int.neg_mul, Int.neg_mul]
  omega

private theorem qLe_convex_comb_rev {t x y c : Q}
    (ht0 : qLe (qOfInt 0) t) (ht1 : qLe t (qOfInt 1))
    (hx : qLe c x) (hy : qLe c y) :
    qLe c (qAdd (qMul (qSub (qOfInt 1) t) x) (qMul t y)) := by
  have h := qLe_convex_comb ht0 ht1 (qLe_neg hx) (qLe_neg hy)
  change c.num * ((((1 * t.den) * x.den) * (t.den * y.den) : Nat) : Int) ≤
      (((1 * (t.den : Int) + (-t.num) * 1) * x.num) * ((t.den * y.den : Nat) : Int) +
      (t.num * y.num) * (((1 * t.den) * x.den : Nat) : Int)) * (c.den : Int)
  change (((1 * (t.den : Int) + (-t.num) * 1) * (-x.num)) * ((t.den * y.den : Nat) : Int) +
      (t.num * (-y.num)) * (((1 * t.den) * x.den : Nat) : Int)) * (c.den : Int) ≤
      (-c.num) * ((((1 * t.den) * x.den) * (t.den * y.den) : Nat) : Int) at h
  rw [Int.mul_neg _ x.num, Int.mul_neg _ y.num,
      Int.neg_mul _ ((t.den * y.den : Nat) : Int),
      Int.neg_mul _ (((1 * t.den) * x.den : Nat) : Int),
      ← Int.neg_add, Int.neg_mul _ (c.den : Int), Int.neg_mul c.num] at h
  rw [Int.neg_mul t.num 1] at h ⊢
  omega

private theorem qLe_interval_sq_bound {lo hi x y : Q}
    (hx1 : qLe lo x) (hx2 : qLe x hi) (hy1 : qLe lo y) (hy2 : qLe y hi) :
    qLe (qMul (qSub x y) (qSub x y)) (qMul (qSub hi lo) (qSub hi lo)) := by
  have hdiff1 : qLe (qSub x y) (qSub hi lo) :=
    qLe_add_compat hx2 (qLe_neg hy1)
  have hdiff2 : qLe (qSub y x) (qSub hi lo) :=
    qLe_add_compat hy2 (qLe_neg hx1)
  have hpos1 : qLe (qOfInt 0) (qSub (qSub hi lo) (qSub x y)) := by
    have h := qLe_add_compat hdiff1 (qLe_neg (qLe_of_qEq_left (qEq_refl (qSub x y)) (qLe_of_qEq_right (by change (qSub x y).num * ((qSub x y).den : Int) ≤ (qSub x y).num * ((qSub x y).den : Int); omega) (qEq_refl _))))
    -- Directly check sign from hdiff1
    change (0 : Int) * (((hi.den * lo.den) * (x.den * y.den) : Nat) : Int) ≤
        ((hi.num * (lo.den : Int) + (-lo.num) * (hi.den : Int)) * ((x.den * y.den : Nat) : Int) +
        (-(x.num * (y.den : Int) + (-y.num) * (x.den : Int))) * ((hi.den * lo.den : Nat) : Int)) * 1
    change (x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * ((hi.den * lo.den : Nat) : Int) ≤
        (hi.num * (lo.den : Int) + (-lo.num) * (hi.den : Int)) * ((x.den * y.den : Nat) : Int) at hdiff1
    rw [Int.neg_mul, Int.add_mul, Int.neg_mul, Int.mul_one, Int.zero_mul, Int.neg_mul, Int.neg_mul]
    rw [Int.neg_mul, Int.neg_mul] at hdiff1
    omega
  have hpos2 : qLe (qOfInt 0) (qAdd (qSub hi lo) (qSub x y)) := by
    change (0 : Int) * (((hi.den * lo.den) * (x.den * y.den) : Nat) : Int) ≤
        ((hi.num * (lo.den : Int) + (-lo.num) * (hi.den : Int)) * ((x.den * y.den : Nat) : Int) +
        (x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * ((hi.den * lo.den : Nat) : Int)) * 1
    change (y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * ((hi.den * lo.den : Nat) : Int) ≤
        (hi.num * (lo.den : Int) + (-lo.num) * (hi.den : Int)) * ((y.den * x.den : Nat) : Int) at hdiff2
    rw [Nat.mul_comm y.den x.den] at hdiff2
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul] at hdiff2
    rw [Int.add_mul, Int.mul_one, Int.zero_mul, Int.add_mul, Int.add_mul, Int.mul_one,
        Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    omega
  have hprod0 := qLe_mul_nonneg hpos1 hpos2
  have h0eq : qEq (qOfInt 0) (qMul (qSub (qSub hi lo) (qSub x y)) (qOfInt 0)) := by
    change 0 * (((hi.den * lo.den) * (x.den * y.den) * 1 : Nat) : Int) = (_ * 0) * 1
    rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]
  have hprod : qLe (qOfInt 0) (qMul (qSub (qSub hi lo) (qSub x y)) (qAdd (qSub hi lo) (qSub x y))) :=
    qLe_of_qEq_left h0eq hprod0
  change (0 : Int) * ((qMul (qSub (qSub hi lo) (qSub x y)) (qAdd (qSub hi lo) (qSub x y))).den : Int) ≤
      (qMul (qSub (qSub hi lo) (qSub x y)) (qAdd (qSub hi lo) (qSub x y))).num * (1 : Int) at hprod
  have h0num : 0 ≤ (qMul (qSub (qSub hi lo) (qSub x y)) (qAdd (qSub hi lo) (qSub x y))).num := by
    rw [Int.zero_mul, Int.mul_one] at hprod
    exact hprod
  change ((qSub (qSub hi lo) (qSub x y)).num * (qAdd (qSub hi lo) (qSub x y)).num) ≥ 0 at h0num
  -- Expand (A - B)*(A + B) = A^2 - B^2 on numerators
  let A := qSub hi lo
  let B := qSub x y
  have hA2B2 : 0 ≤ (A.num * (B.den : Int) - B.num * (A.den : Int)) *
      (A.num * (B.den : Int) + B.num * (A.den : Int)) := by
    change 0 ≤ (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) *
        (A.num * (B.den : Int) + B.num * (A.den : Int)) at h0num
    rw [Int.neg_mul] at h0num
    exact h0num
  have hsq : (A.num * (B.den : Int) - B.num * (A.den : Int)) *
      (A.num * (B.den : Int) + B.num * (A.den : Int)) =
      (A.num * A.num) * ((B.den : Int) * (B.den : Int)) -
      (B.num * B.num) * ((A.den : Int) * (A.den : Int)) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have t1 : A.num * (B.den : Int) * (A.num * (B.den : Int)) =
        A.num * A.num * ((B.den : Int) * (B.den : Int)) := by
      rw [Int.mul_assoc A.num, Int.mul_comm (B.den : Int) (A.num * (B.den : Int)),
          Int.mul_assoc A.num (B.den : Int) (B.den : Int), ← Int.mul_assoc A.num]
    have t2 : B.num * (A.den : Int) * (B.num * (A.den : Int)) =
        B.num * B.num * ((A.den : Int) * (A.den : Int)) := by
      rw [Int.mul_assoc B.num, Int.mul_comm (A.den : Int) (B.num * (A.den : Int)),
          Int.mul_assoc B.num (A.den : Int) (A.den : Int), ← Int.mul_assoc B.num]
    have t3 : A.num * (B.den : Int) * (B.num * (A.den : Int)) =
        B.num * (A.den : Int) * (A.num * (B.den : Int)) := Int.mul_comm _ _
    rw [t1, t2, t3]
    omega
  rw [hsq] at hA2B2
  change (B.num * B.num) * ((A.den * A.den : Nat) : Int) ≤
      (A.num * A.num) * ((B.den * B.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  omega

/-! ### Section 2: Half-Space Convexity -/

private theorem convex_inter_halfspace (S : QPt → Prop) (u v c : Q) (hS : IsConvex S) :
    IsConvex (fun p => S p ∧ qLe (qAdd (qMul u p.1) (qMul v p.2)) c) := by
  intro p q hp hq t ht0 ht1
  refine ⟨hS p q hp.1 hq.1 t ht0 ht1, ?_⟩
  have hcomb : qLe (qAdd (qMul (qSub (qOfInt 1) t) (qAdd (qMul u p.1) (qMul v p.2)))
      (qMul t (qAdd (qMul u q.1) (qMul v q.2)))) c :=
    qLe_convex_comb ht0 ht1 hp.2 hq.2
  refine qLe_of_qEq_left ?_ hcomb
  -- u*((1-t)*p1 + t*q1) + v*((1-t)*p2 + t*q2) == (1-t)*(u*p1 + v*p2) + t*(u*q1 + v*q2)
  have hu : qEq (qMul u (qAdd (qMul (qSub (qOfInt 1) t) p.1) (qMul t q.1)))
      (qAdd (qMul (qSub (qOfInt 1) t) (qMul u p.1)) (qMul t (qMul u q.1))) := by
    refine qEq_trans (qMul_add u _ _) ?_
    refine qEq_trans (qAdd_compat_left (qEq_trans (qEq_symm (qMul_assoc u _ _))
      (qEq_trans (qMul_compat_left (qMul_comm u _)) (qMul_assoc _ u p.1)))) ?_
    exact qAdd_compat_right (qEq_trans (qEq_symm (qMul_assoc u t q.1))
      (qEq_trans (qMul_compat_left (qMul_comm u t)) (qMul_assoc t u q.1)))
  have hv : qEq (qMul v (qAdd (qMul (qSub (qOfInt 1) t) p.2) (qMul t q.2)))
      (qAdd (qMul (qSub (qOfInt 1) t) (qMul v p.2)) (qMul t (qMul v q.2))) := by
    refine qEq_trans (qMul_add v _ _) ?_
    refine qEq_trans (qAdd_compat_left (qEq_trans (qEq_symm (qMul_assoc v _ _))
      (qEq_trans (qMul_compat_left (qMul_comm v _)) (qMul_assoc _ v p.2)))) ?_
    exact qAdd_compat_right (qEq_trans (qEq_symm (qMul_assoc v t q.2))
      (qEq_trans (qMul_compat_left (qMul_comm v t)) (qMul_assoc t v q.2)))
  have huv := qEq_trans (qAdd_compat_left hu) (qAdd_compat_right hv)
  have hrhs : qEq (qAdd (qMul (qSub (qOfInt 1) t) (qAdd (qMul u p.1) (qMul v p.2)))
      (qMul t (qAdd (qMul u q.1) (qMul v q.2))))
      (qAdd (qAdd (qMul (qSub (qOfInt 1) t) (qMul u p.1)) (qMul (qSub (qOfInt 1) t) (qMul v p.2)))
      (qAdd (qMul t (qMul u q.1)) (qMul t (qMul v q.2)))) :=
    qEq_trans (qAdd_compat_left (qMul_add _ _ _)) (qAdd_compat_right (qMul_add _ _ _))
  -- Reassociate (A + B) + (C + D) == (A + C) + (B + D)
  have hswap (A B C D : Q) : qEq (qAdd (qAdd A B) (qAdd C D)) (qAdd (qAdd A C) (qAdd B D)) := by
    refine qEq_trans (qAdd_assoc A B (qAdd C D)) ?_
    refine qEq_trans (qAdd_compat_right (qEq_trans (qEq_symm (qAdd_assoc B C D))
      (qEq_trans (qAdd_compat_left (qAdd_comm B C)) (qAdd_assoc C B D)))) ?_
    exact qEq_symm (qAdd_assoc A C (qAdd B D))
  exact qEq_trans huv (qEq_trans (hswap _ _ _ _) (qEq_symm hrhs))

/-! ### Section 3: Non-Square Rectangle m-Partitions -/

private theorem box_isConvex (x0 x1 y0 y1 : Q) :
    IsConvex (fun p => qLe x0 p.1 ∧ qLe p.1 x1 ∧ qLe y0 p.2 ∧ qLe p.2 y1) := by
  intro p q hp hq t ht0 ht1
  refine ⟨qLe_convex_comb_rev ht0 ht1 hp.1 hq.1,
    qLe_convex_comb ht0 ht1 hp.2.1 hq.2.1,
    qLe_convex_comb_rev ht0 ht1 hp.2.2.1 hq.2.2.1,
    qLe_convex_comb ht0 ht1 hp.2.2.2 hq.2.2.2⟩

private theorem translation_isIsometry (v : QPt) :
    IsIsometry (fun p => (qAdd p.1 v.1, qAdd p.2 v.2)) := by
  refine ⟨?_, ?_⟩
  · intro p q
    have hdx : qEq (qSub (qAdd p.1 v.1) (qAdd q.1 v.1)) (qSub p.1 q.1) := by
      refine qEq_trans (qAdd_compat_right (qNeg_add q.1 v.1)) ?_
      refine qEq_trans (qAdd_assoc p.1 v.1 (qAdd (qNeg q.1) (qNeg v.1))) ?_
      refine qEq_trans (qAdd_compat_right (qEq_trans (qEq_symm (qAdd_assoc v.1 (qNeg q.1) (qNeg v.1)))
        (qEq_trans (qAdd_compat_left (qAdd_comm v.1 (qNeg q.1)))
          (qAdd_assoc (qNeg q.1) v.1 (qNeg v.1))))) ?_
      refine qEq_trans (qEq_symm (qAdd_assoc p.1 (qNeg q.1) (qSub v.1 v.1))) ?_
      have hv0 : qEq (qSub v.1 v.1) (qOfInt 0) := by
        change (v.1.num * (v.1.den : Int) + (-v.1.num) * (v.1.den : Int)) * 1 =
            0 * ((v.1.den * v.1.den : Nat) : Int)
        rw [Int.neg_mul]; omega
      exact qEq_trans (qAdd_compat_right hv0) (qAdd_zero _)
    have hdy : qEq (qSub (qAdd p.2 v.2) (qAdd q.2 v.2)) (qSub p.2 q.2) := by
      refine qEq_trans (qAdd_compat_right (qNeg_add q.2 v.2)) ?_
      refine qEq_trans (qAdd_assoc p.2 v.2 (qAdd (qNeg q.2) (qNeg v.2))) ?_
      refine qEq_trans (qAdd_compat_right (qEq_trans (qEq_symm (qAdd_assoc v.2 (qNeg q.2) (qNeg v.2)))
        (qEq_trans (qAdd_compat_left (qAdd_comm v.2 (qNeg q.2)))
          (qAdd_assoc (qNeg q.2) v.2 (qNeg v.2))))) ?_
      refine qEq_trans (qEq_symm (qAdd_assoc p.2 (qNeg q.2) (qSub v.2 v.2))) ?_
      have hv0 : qEq (qSub v.2 v.2) (qOfInt 0) := by
        change (v.2.num * (v.2.den : Int) + (-v.2.num) * (v.2.den : Int)) * 1 =
            0 * ((v.2.den * v.2.den : Nat) : Int)
        rw [Int.neg_mul]; omega
      exact qEq_trans (qAdd_compat_right hv0) (qAdd_zero _)
    exact qEq_trans (qAdd_compat_left (qEq_trans (qMul_compat_left hdx) (qMul_compat_right hdx)))
      (qAdd_compat_right (qEq_trans (qMul_compat_left hdy) (qMul_compat_right hdy)))
  · intro y
    refine ⟨(qSub y.1 v.1, qSub y.2 v.2), ?_, ?_⟩
    · dsimp only; exact qSub_add_cancel y.1 v.1
    · dsimp only; exact qSub_add_cancel y.2 v.2

private theorem vertStrip_congruent (a b : Q) (m j : Nat) (hm : m > 0) :
    IsCongruent (vertStrip a b m 0 hm) (vertStrip a b m j hm) := by
  let dx := qMul (qOfNatPair j m hm) a
  refine ⟨fun p => (qAdd p.1 dx, qAdd p.2 (qOfInt 0)),
    translation_isIsometry (dx, qOfInt 0), ?_, ?_⟩
  · intro p hp
    have h0 : qEq (qMul (qOfNatPair 0 m hm) a) (qOfInt 0) := by
      change (0 * a.num) * 1 = 0 * ((m * a.den : Nat) : Int)
      omega
    have h1 : qEq (qMul (qOfNatPair (0 + 1) m hm) a) (qMul (qOfNatPair 1 m hm) a) := rfl
    have hsum : qEq (qAdd (qMul (qOfNatPair 1 m hm) a) dx)
        (qMul (qOfNatPair (j + 1) m hm) a) := by
      change ((1 * a.num) * ((m * a.den : Nat) : Int) +
          ((j : Int) * a.num) * ((m * a.den : Nat) : Int)) * ((m * a.den : Nat) : Int) =
          (((j + 1 : Nat) : Int) * a.num) * (((m * a.den) * (m * a.den) : Nat) : Int)
      rw [Int.natCast_mul]
      have hju : (((j + 1 : Nat) : Int)) = 1 + (j : Int) := by omega
      rw [hju, Int.add_mul, Int.one_mul, Int.add_mul]
      rw [Int.natCast_mul, Int.natCast_mul, Int.one_mul,
          Int.mul_assoc a.num, Int.mul_assoc ((j : Int) * a.num), ← Int.add_mul]
    have hp1_nonneg : qLe (qOfInt 0) p.1 := qLe_of_qEq_left (qEq_symm h0) hp.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact qLe_of_qEq_left (qEq_symm (qAdd_zero dx)) (qLe_of_qEq_right
        (qLe_add_compat (by change dx.num * (dx.den : Int) ≤ dx.num * (dx.den : Int); omega) hp1_nonneg)
        (qAdd_comm dx p.1))
    · exact qLe_of_qEq_right (qLe_add_compat hp.2.1 (by change dx.num * (dx.den : Int) ≤ dx.num * (dx.den : Int); omega)) hsum
    · exact qLe_of_qEq_right hp.2.2.1 (qEq_symm (qAdd_zero p.2))
    · exact qLe_of_qEq_left (qAdd_zero p.2) hp.2.2.2
  · intro q hq
    refine ⟨(qSub q.1 dx, qSub q.2 (qOfInt 0)), ?_, ?_, ?_⟩
    have h0 : qEq (qMul (qOfNatPair 0 m hm) a) (qOfInt 0) := by
      change (0 * a.num) * 1 = 0 * ((m * a.den : Nat) : Int)
      omega
    have hsum : qEq (qSub (qMul (qOfNatPair (j + 1) m hm) a) dx)
        (qMul (qOfNatPair (0 + 1) m hm) a) := by
      change ((((j + 1 : Nat) : Int) * a.num) * ((m * a.den : Nat) : Int) +
          (-((j : Int) * a.num)) * ((m * a.den : Nat) : Int)) * ((m * a.den : Nat) : Int) =
          (1 * a.num) * (((m * a.den) * (m * a.den) : Nat) : Int)
      rw [Int.natCast_mul]
      have hju : (((j + 1 : Nat) : Int)) = (j : Int) + 1 := by omega
      rw [hju, Int.add_mul, Int.neg_mul]
      rw [Int.natCast_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          Int.mul_assoc (1 * a.num), Int.natCast_mul, Int.neg_mul,
          Int.mul_assoc ((j : Int) * a.num)]
      omega
    have hsub0 : qEq (qSub dx dx) (qOfInt 0) := by
      change (dx.num * (dx.den : Int) + (-dx.num) * (dx.den : Int)) * 1 = 0 * ((dx.den * dx.den : Nat) : Int)
      rw [Int.neg_mul]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact qLe_of_qEq_left (qEq_trans h0 (qEq_symm hsub0))
        (qLe_add_compat hq.1 (by change (-dx.num) * (dx.den : Int) ≤ (-dx.num) * (dx.den : Int); omega))
    · exact qLe_of_qEq_right (qLe_add_compat hq.2.1 (by change (-dx.num) * (dx.den : Int) ≤ (-dx.num) * (dx.den : Int); omega)) hsum
    · have hsub_z : qEq (qSub q.2 (qOfInt 0)) q.2 := by
        change (q.2.num * (1 : Int) + (-0 : Int) * (q.2.den : Int)) * (q.2.den : Int) =
            q.2.num * ((q.2.den * 1 : Nat) : Int)
        rw [Nat.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
      exact qLe_of_qEq_right hq.2.2.1 (qEq_symm hsub_z)
    · have hsub_z : qEq (qSub q.2 (qOfInt 0)) q.2 := by
        change (q.2.num * (1 : Int) + (-0 : Int) * (q.2.den : Int)) * (q.2.den : Int) =
            q.2.num * ((q.2.den * 1 : Nat) : Int)
        rw [Nat.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
      exact qLe_of_qEq_left hsub_z hq.2.2.2
    · dsimp only; exact qSub_add_cancel q.1 dx
    · dsimp only; exact qSub_add_cancel q.2 (qOfInt 0)

private theorem horizStrip_congruent (a b : Q) (m j : Nat) (hm : m > 0) :
    IsCongruent (horizStrip a b m 0 hm) (horizStrip a b m j hm) := by
  let dy := qMul (qOfNatPair j m hm) b
  refine ⟨fun p => (qAdd p.1 (qOfInt 0), qAdd p.2 dy),
    translation_isIsometry (qOfInt 0, dy), ?_, ?_⟩
  · intro p hp
    have h0 : qEq (qMul (qOfNatPair 0 m hm) b) (qOfInt 0) := by
      change (0 * b.num) * 1 = 0 * ((m * b.den : Nat) : Int)
      omega
    have hsum : qEq (qAdd (qMul (qOfNatPair 1 m hm) b) dy)
        (qMul (qOfNatPair (j + 1) m hm) b) := by
      change ((1 * b.num) * ((m * b.den : Nat) : Int) +
          ((j : Int) * b.num) * ((m * b.den : Nat) : Int)) * ((m * b.den : Nat) : Int) =
          (((j + 1 : Nat) : Int) * b.num) * (((m * b.den) * (m * b.den) : Nat) : Int)
      rw [Int.natCast_mul]
      have hju : (((j + 1 : Nat) : Int)) = 1 + (j : Int) := by omega
      rw [hju, Int.add_mul, Int.one_mul, Int.add_mul]
      rw [Int.natCast_mul, Int.natCast_mul, Int.one_mul,
          Int.mul_assoc b.num, Int.mul_assoc ((j : Int) * b.num), ← Int.add_mul]
    have hp2_nonneg : qLe (qOfInt 0) p.2 := qLe_of_qEq_left (qEq_symm h0) hp.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact qLe_of_qEq_right hp.1 (qEq_symm (qAdd_zero p.1))
    · exact qLe_of_qEq_left (qAdd_zero p.1) hp.2.1
    · exact qLe_of_qEq_left (qEq_symm (qAdd_zero dy))
        (qLe_of_qEq_right (qLe_add_compat
          (by change dy.num * (dy.den : Int) ≤ dy.num * (dy.den : Int); omega) hp2_nonneg)
          (qAdd_comm dy p.2))
    · exact qLe_of_qEq_right (qLe_add_compat hp.2.2.2
        (by change dy.num * (dy.den : Int) ≤ dy.num * (dy.den : Int); omega)) hsum
  · intro q hq
    refine ⟨(qSub q.1 (qOfInt 0), qSub q.2 dy), ?_, ?_, ?_⟩
    have h0 : qEq (qMul (qOfNatPair 0 m hm) b) (qOfInt 0) := by
      change (0 * b.num) * 1 = 0 * ((m * b.den : Nat) : Int)
      omega
    have hsum : qEq (qSub (qMul (qOfNatPair (j + 1) m hm) b) dy)
        (qMul (qOfNatPair (0 + 1) m hm) b) := by
      change ((((j + 1 : Nat) : Int) * b.num) * ((m * b.den : Nat) : Int) +
          (-((j : Int) * b.num)) * ((m * b.den : Nat) : Int)) * ((m * b.den : Nat) : Int) =
          (1 * b.num) * (((m * b.den) * (m * b.den) : Nat) : Int)
      rw [Int.natCast_mul]
      have hju : (((j + 1 : Nat) : Int)) = (j : Int) + 1 := by omega
      rw [hju, Int.add_mul, Int.neg_mul]
      rw [Int.natCast_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          Int.mul_assoc (1 * b.num), Int.natCast_mul, Int.neg_mul,
          Int.mul_assoc ((j : Int) * b.num)]
      omega
    have hsub0 : qEq (qSub dy dy) (qOfInt 0) := by
      change (dy.num * (dy.den : Int) + (-dy.num) * (dy.den : Int)) * 1 = 0 * ((dy.den * dy.den : Nat) : Int)
      rw [Int.neg_mul]; omega
    have hsub_z : qEq (qSub q.1 (qOfInt 0)) q.1 := by
      change (q.1.num * (1 : Int) + (-0 : Int) * (q.1.den : Int)) * (q.1.den : Int) =
          q.1.num * ((q.1.den * 1 : Nat) : Int)
      rw [Nat.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact qLe_of_qEq_right hq.1 (qEq_symm hsub_z)
    · exact qLe_of_qEq_left hsub_z hq.2.1
    · exact qLe_of_qEq_left (qEq_trans h0 (qEq_symm hsub0))
        (qLe_add_compat hq.2.2.1 (by change (-dy.num) * (dy.den : Int) ≤ (-dy.num) * (dy.den : Int); omega))
    · exact qLe_of_qEq_right (qLe_add_compat hq.2.2.2
        (by change (-dy.num) * (dy.den : Int) ≤ (-dy.num) * (dy.den : Int); omega)) hsum
    · dsimp only; exact qSub_add_cancel q.1 (qOfInt 0)
    · dsimp only; exact qSub_add_cancel q.2 dy

private theorem rect_noncongruent (a b : Q) (m : Nat) (hm : m ≥ 2)
    (ha : qLt (qOfInt 0) a) (hab : qLt a b) :
    ¬ IsCongruent (vertStrip a b m 0 (by omega)) (horizStrip a b m 0 (by omega)) := by
  intro ⟨T, hTiso, hTmap, _⟩
  let am := qMul (qOfNatPair 1 m (by omega)) a
  let bm := qMul (qOfNatPair 1 m (by omega)) b
  have ha0 : (0 : Int) < a.num := by
    change (0 : Int) * (a.den : Int) < a.num * 1 at ha
    omega
  have hab_int : a.num * (b.den : Int) < b.num * (a.den : Int) := hab
  have hb0 : (0 : Int) < b.num := by
    have h1 : (0 : Int) < a.num * (b.den : Int) := Int.mul_pos ha0 (Int.natCast_pos.mpr b.den_pos)
    have h2 : (0 : Int) < b.num * (a.den : Int) := Int.lt_trans h1 hab_int
    exact Int.pos_of_mul_pos_left h2 (Int.natCast_pos.mpr a.den_pos)
  have h0a_eq : qEq (qMul (qOfNatPair 0 m (by omega)) a) (qOfInt 0) := by
    change (0 * a.num) * 1 = 0 * ((m * a.den : Nat) : Int)
    omega
  have h0b_eq : qEq (qMul (qOfNatPair 0 m (by omega)) b) (qOfInt 0) := by
    change (0 * b.num) * 1 = 0 * ((m * b.den : Nat) : Int)
    omega
  have ham_nonneg : qLe (qOfInt 0) am := by
    change (0 : Int) * ((m * a.den : Nat) : Int) ≤ (1 * a.num) * 1
    omega
  have h0_le_b : qLe (qOfInt 0) b := by
    change (0 : Int) * (b.den : Int) ≤ b.num * 1
    omega
  have hp1 : vertStrip a b m 0 (by omega) (qOfInt 0, qOfInt 0) := by
    refine ⟨qLe_of_qEq_left h0a_eq (by change (0 : Int) * 1 ≤ 0 * 1; omega),
      ham_nonneg, by change (0 : Int) * 1 ≤ 0 * 1; omega, h0_le_b⟩
  have hp2 : vertStrip a b m 0 (by omega) (am, b) := by
    refine ⟨qLe_of_qEq_left h0a_eq ham_nonneg,
      by change am.num * (am.den : Int) ≤ am.num * (am.den : Int); omega,
      h0_le_b, by change b.num * (b.den : Int) ≤ b.num * (b.den : Int); omega⟩
  have hq1 := hTmap _ hp1
  have hq2 := hTmap _ hp2
  have hdx_bound : qLe (qMul (qSub (T (qOfInt 0, qOfInt 0)).1 (T (am, b)).1)
      (qSub (T (qOfInt 0, qOfInt 0)).1 (T (am, b)).1)) (qMul (qSub a (qOfInt 0)) (qSub a (qOfInt 0))) :=
    qLe_interval_sq_bound hq1.1 hq1.2.1 hq2.1 hq2.2.1
  have hdy_bound : qLe (qMul (qSub (T (qOfInt 0, qOfInt 0)).2 (T (am, b)).2)
      (qSub (T (qOfInt 0, qOfInt 0)).2 (T (am, b)).2)) (qMul (qSub bm (qOfInt 0)) (qSub bm (qOfInt 0))) :=
    qLe_interval_sq_bound (qLe_of_qEq_left (qEq_symm h0b_eq) hq1.2.2.1) hq1.2.2.2
      (qLe_of_qEq_left (qEq_symm h0b_eq) hq2.2.2.1) hq2.2.2.2
  have hdist_le : qLe (dist2 (T (qOfInt 0, qOfInt 0)) (T (am, b)))
      (qAdd (qMul a a) (qMul bm bm)) := by
    have hsum := qLe_add_compat hdx_bound hdy_bound
    refine qLe_of_qEq_right hsum ?_
    have ha_sub0 : qEq (qSub a (qOfInt 0)) a := by
      change (a.num * 1 + (-0 : Int) * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
      rw [Nat.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
    have hbm_sub0 : qEq (qSub bm (qOfInt 0)) bm := by
      change (bm.num * 1 + (-0 : Int) * (bm.den : Int)) * (bm.den : Int) = bm.num * ((bm.den * 1 : Nat) : Int)
      rw [Nat.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
    exact qEq_trans (qAdd_compat_left (qEq_trans (qMul_compat_left ha_sub0) (qMul_compat_right ha_sub0)))
      (qAdd_compat_right (qEq_trans (qMul_compat_left hbm_sub0) (qMul_compat_right hbm_sub0)))
  have hdist_eq : qEq (dist2 (T (qOfInt 0, qOfInt 0)) (T (am, b)))
      (qAdd (qMul am am) (qMul b b)) := by
    refine qEq_trans (hTiso.1 _ _) ?_
    have h0sub_am : qEq (qSub (qOfInt 0) am) (qNeg am) := by
      change (0 * (am.den : Int) + (-am.num) * 1) * (am.den : Int) = (-am.num) * ((1 * am.den : Nat) : Int)
      rw [Nat.one_mul, Int.zero_mul, Int.zero_add, Int.mul_one]
    have h0sub_b : qEq (qSub (qOfInt 0) b) (qNeg b) := by
      change (0 * (b.den : Int) + (-b.num) * 1) * (b.den : Int) = (-b.num) * ((1 * b.den : Nat) : Int)
      rw [Nat.one_mul, Int.zero_mul, Int.zero_add, Int.mul_one]
    have hxsq : qEq (qMul (qSub (qOfInt 0) am) (qSub (qOfInt 0) am)) (qMul am am) :=
      qEq_trans (qEq_trans (qMul_compat_left h0sub_am) (qMul_compat_right h0sub_am)) (qMul_neg_neg am am)
    have hysq : qEq (qMul (qSub (qOfInt 0) b) (qSub (qOfInt 0) b)) (qMul b b) :=
      qEq_trans (qEq_trans (qMul_compat_left h0sub_b) (qMul_compat_right h0sub_b)) (qMul_neg_neg b b)
    exact qEq_trans (qAdd_compat_left hxsq) (qAdd_compat_right hysq)
  have hbad : qLe (qAdd (qMul am am) (qMul b b)) (qAdd (qMul a a) (qMul bm bm)) :=
    qLe_of_qEq_left (qEq_symm hdist_eq) hdist_le
  have hgood : qLt (qAdd (qMul a a) (qMul bm bm)) (qAdd (qMul am am) (qMul b b)) := by
    -- Compare numerators after noting both denominators equal (a.den*a.den) * ((m*b.den)*(m*b.den))
    -- vs ((m*a.den)*(m*a.den)) * (b.den*b.den).
    change ((a.num * a.num) * (((m * b.den) * (m * b.den) : Nat) : Int) +
        ((1 * b.num) * (1 * b.num)) * ((a.den * a.den : Nat) : Int)) *
        ((((m * a.den) * (m * a.den)) * (b.den * b.den) : Nat) : Int) <
        (((1 * a.num) * (1 * a.num)) * ((b.den * b.den : Nat) : Int) +
        (b.num * b.num) * (((m * a.den) * (m * a.den) : Nat) : Int)) *
        (((a.den * a.den) * ((m * b.den) * (m * b.den)) : Nat) : Int)
    have hden_eq : ((m * a.den) * (m * a.den)) * (b.den * b.den) =
        (a.den * a.den) * ((m * b.den) * (m * b.den)) := by
      have s1 : (m * a.den) * (m * a.den) = (m * m) * (a.den * a.den) := by
        rw [Nat.mul_assoc m a.den (m * a.den), Nat.mul_comm a.den (m * a.den),
            Nat.mul_assoc m a.den a.den, ← Nat.mul_assoc m m (a.den * a.den)]
      have s2 : (m * b.den) * (m * b.den) = (m * m) * (b.den * b.den) := by
        rw [Nat.mul_assoc m b.den (m * b.den), Nat.mul_comm b.den (m * b.den),
            Nat.mul_assoc m b.den b.den, ← Nat.mul_assoc m m (b.den * b.den)]
      rw [s1, s2, Nat.mul_assoc (m * m) (a.den * a.den) (b.den * b.den),
          Nat.mul_comm (m * m) ((a.den * a.den) * (b.den * b.den)),
          Nat.mul_assoc (a.den * a.den) (b.den * b.den) (m * m),
          Nat.mul_comm (b.den * b.den) (m * m)]
    rw [hden_eq]
    have hden_pos : (0 : Int) < (((a.den * a.den) * ((m * b.den) * (m * b.den)) : Nat) : Int) := by
      exact Int.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos a.den_pos a.den_pos)
        (Nat.mul_pos (Nat.mul_pos (by omega) b.den_pos) (Nat.mul_pos (by omega) b.den_pos)))
    refine Int.mul_lt_mul_of_pos_right ?_ hden_pos
    have hcast1 : (((m * b.den) * (m * b.den) : Nat) : Int) = ((m : Int) * (m : Int)) * ((b.den : Int) * (b.den : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]
      rw [Int.mul_assoc (m : Int) (b.den : Int), Int.mul_comm (b.den : Int) ((m : Int) * (b.den : Int)),
          Int.mul_assoc (m : Int) (b.den : Int) (b.den : Int), ← Int.mul_assoc (m : Int)]
    have hcast2 : (((m * a.den) * (m * a.den) : Nat) : Int) = ((m : Int) * (m : Int)) * ((a.den : Int) * (a.den : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]
      rw [Int.mul_assoc (m : Int) (a.den : Int), Int.mul_comm (a.den : Int) ((m : Int) * (a.den : Int)),
          Int.mul_assoc (m : Int) (a.den : Int) (a.den : Int), ← Int.mul_assoc (m : Int)]
    rw [hcast1, hcast2, Int.natCast_mul, Int.natCast_mul, Int.one_mul, Int.one_mul]
    have hsq_lt : (a.num * (b.den : Int)) * (a.num * (b.den : Int)) <
        (b.num * (a.den : Int)) * (b.num * (a.den : Int)) := by
      have hpos_l : 0 < a.num * (b.den : Int) := Int.mul_pos ha0 (Int.natCast_pos.mpr b.den_pos)
      have hpos_r : 0 < b.num * (a.den : Int) := Int.mul_pos hb0 (Int.natCast_pos.mpr a.den_pos)
      exact Int.mul_lt_mul hab_int (Int.le_of_lt hab_int) hpos_l (Int.le_of_lt hpos_r)
    have hAB : (a.num * a.num) * ((b.den : Int) * (b.den : Int)) <
        (b.num * b.num) * ((a.den : Int) * (a.den : Int)) := by
      have e1 : (a.num * (b.den : Int)) * (a.num * (b.den : Int)) =
          (a.num * a.num) * ((b.den : Int) * (b.den : Int)) := by
        rw [Int.mul_assoc a.num, Int.mul_comm (b.den : Int) (a.num * (b.den : Int)),
            Int.mul_assoc a.num (b.den : Int) (b.den : Int), ← Int.mul_assoc a.num]
      have e2 : (b.num * (a.den : Int)) * (b.num * (a.den : Int)) =
          (b.num * b.num) * ((a.den : Int) * (a.den : Int)) := by
        rw [Int.mul_assoc b.num, Int.mul_comm (a.den : Int) (b.num * (a.den : Int)),
            Int.mul_assoc b.num (a.den : Int) (a.den : Int), ← Int.mul_assoc b.num]
      rw [← e1, ← e2]
      exact hsq_lt
    have hm2 : (1 : Int) < (m : Int) * (m : Int) := by
      have hm_int : (2 : Int) ≤ (m : Int) := Int.ofNat_le.mpr hm
      have h4 : (4 : Int) ≤ (m : Int) * (m : Int) :=
        Int.mul_le_mul hm_int hm_int (by omega) (by omega)
      omega
    let A := (a.num * a.num) * ((b.den : Int) * (b.den : Int))
    let B := (b.num * b.num) * ((a.den : Int) * (a.den : Int))
    let M := (m : Int) * (m : Int)
    have hL : (a.num * a.num) * (M * ((b.den : Int) * (b.den : Int))) + B = A * M + B := by
      rw [Int.mul_comm M ((b.den : Int) * (b.den : Int)),
          ← Int.mul_assoc (a.num * a.num) ((b.den : Int) * (b.den : Int)) M]
    have hR : A + (b.num * b.num) * (M * ((a.den : Int) * (a.den : Int))) = A + B * M := by
      rw [Int.mul_comm M ((a.den : Int) * (a.den : Int)),
          ← Int.mul_assoc (b.num * b.num) ((a.den : Int) * (a.den : Int)) M]
    rw [hL, hR]
    have hdiff : 0 < (B - A) * (M - 1) := Int.mul_pos (by omega) (by omega)
    have hexp : (B - A) * (M - 1) = (A + B * M) - (A * M + B) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      omega
    omega
  exact qLt_not_qLe hgood hbad

/-! ### Section 4: Central-Symmetry Halves of Unit Square -/

private theorem central_inv_isometry :
    IsIsometry (fun p => (qNeg p.1, qNeg p.2)) := by
  refine ⟨?_, ?_⟩
  · intro p q
    have hdx : qEq (qSub (qNeg p.1) (qNeg q.1)) (qNeg (qSub p.1 q.1)) :=
      qEq_symm (qNeg_add p.1 (qNeg q.1))
    have hdy : qEq (qSub (qNeg p.2) (qNeg q.2)) (qNeg (qSub p.2 q.2)) :=
      qEq_symm (qNeg_add p.2 (qNeg q.2))
    have hxsq : qEq (qMul (qSub (qNeg p.1) (qNeg q.1)) (qSub (qNeg p.1) (qNeg q.1)))
        (qMul (qSub p.1 q.1) (qSub p.1 q.1)) :=
      qEq_trans (qEq_trans (qMul_compat_left hdx) (qMul_compat_right hdx))
        (qMul_neg_neg (qSub p.1 q.1) (qSub p.1 q.1))
    have hysq : qEq (qMul (qSub (qNeg p.2) (qNeg q.2)) (qSub (qNeg p.2) (qNeg q.2)))
        (qMul (qSub p.2 q.2) (qSub p.2 q.2)) :=
      qEq_trans (qEq_trans (qMul_compat_left hdy) (qMul_compat_right hdy))
        (qMul_neg_neg (qSub p.2 q.2) (qSub p.2 q.2))
    exact qEq_trans (qAdd_compat_left hxsq) (qAdd_compat_right hysq)
  · intro y
    exact ⟨(qNeg y.1, qNeg y.2), qNeg_neg y.1, qNeg_neg y.2⟩

private theorem unitSquare_neg {p : QPt} (hp : unitSquare p) :
    unitSquare (qNeg p.1, qNeg p.2) := by
  have hneg1 : qEq (qNeg (qOfInt 1)) (qOfInt (-1)) := rfl
  have hnegm1 : qEq (qNeg (qOfInt (-1))) (qOfInt 1) := rfl
  refine ⟨qLe_of_qEq_left hneg1 (qLe_neg hp.2.1),
    qLe_of_qEq_right (qLe_neg hp.1) hnegm1,
    qLe_of_qEq_left hneg1 (qLe_neg hp.2.2.2),
    qLe_of_qEq_right (qLe_neg hp.2.2.1) hnegm1⟩

private theorem central_inv_congruent (k : Nat) :
    IsCongruent (halfPos k) (halfNeg k) := by
  refine ⟨fun p => (qNeg p.1, qNeg p.2), central_inv_isometry, ?_, ?_⟩
  · intro p hp
    refine ⟨unitSquare_neg hp.1, ?_⟩
    have hlin : qEq (qAdd (qNeg p.1) (qMul (qOfInt k) (qNeg p.2)))
        (qNeg (qAdd p.1 (qMul (qOfInt k) p.2))) := by
      have hk : qEq (qMul (qOfInt k) (qNeg p.2)) (qNeg (qMul (qOfInt k) p.2)) := by
        change ((k : Int) * (-p.2.num)) * ((1 * p.2.den : Nat) : Int) = (-((k : Int) * p.2.num)) * ((1 * p.2.den : Nat) : Int)
        rw [Int.mul_neg]
      exact qEq_trans (qAdd_compat_right hk) (qEq_symm (qNeg_add p.1 (qMul (qOfInt k) p.2)))
    have hneg0 : qEq (qNeg (qOfInt 0)) (qOfInt 0) := rfl
    exact qLe_of_qEq_left hlin (qLe_of_qEq_right (qLe_neg hp.2) hneg0)
  · intro q hq
    refine ⟨(qNeg q.1, qNeg q.2), ⟨unitSquare_neg hq.1, ?_⟩, qNeg_neg q.1, qNeg_neg q.2⟩
    have hlin : qEq (qNeg (qAdd q.1 (qMul (qOfInt k) q.2)))
        (qAdd (qNeg q.1) (qMul (qOfInt k) (qNeg q.2))) := by
      have hk : qEq (qNeg (qMul (qOfInt k) q.2)) (qMul (qOfInt k) (qNeg q.2)) := by
        change (-((k : Int) * q.2.num)) * ((1 * q.2.den : Nat) : Int) = ((k : Int) * (-q.2.num)) * ((1 * q.2.den : Nat) : Int)
        rw [Int.mul_neg]
      exact qEq_trans (qNeg_add q.1 (qMul (qOfInt k) q.2)) (qAdd_compat_right hk)
    have hneg0 : qEq (qOfInt 0) (qNeg (qOfInt 0)) := rfl
    exact qLe_of_qEq_left hneg0 (qLe_of_qEq_right (qLe_neg hq.2) hlin)

private theorem halfPos_isConvex (k : Nat) : IsConvex (halfPos k) := by
  have huniv : IsConvex unitSquare := box_isConvex (qOfInt (-1)) (qOfInt 1) (qOfInt (-1)) (qOfInt 1)
  have hhalf := convex_inter_halfspace unitSquare (qOfInt (-1)) (qOfInt (-(k : Int))) (qOfInt 0) huniv
  intro p q hp hq t ht0 ht1
  have to_neg {r : QPt} (hr : qLe (qOfInt 0) (qAdd r.1 (qMul (qOfInt k) r.2))) :
      qLe (qAdd (qMul (qOfInt (-1)) r.1) (qMul (qOfInt (-(k : Int))) r.2)) (qOfInt 0) := by
    change (0 : Int) * ((r.1.den * (1 * r.2.den) : Nat) : Int) ≤
        (r.1.num * ((1 * r.2.den : Nat) : Int) + ((k : Int) * r.2.num) * (r.1.den : Int)) * 1 at hr
    change (((-1 : Int) * r.1.num) * ((1 * r.2.den : Nat) : Int) +
        ((-(k : Int)) * r.2.num) * ((1 * r.1.den : Nat) : Int)) * 1 ≤
        (0 : Int) * (((1 * r.1.den) * (1 * r.2.den) : Nat) : Int)
    rw [Nat.one_mul, Int.natCast_mul] at hr ⊢
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul, Int.neg_mul, Int.one_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    omega
  have from_neg {r : QPt}
      (hr : qLe (qAdd (qMul (qOfInt (-1)) r.1) (qMul (qOfInt (-(k : Int))) r.2)) (qOfInt 0)) :
      qLe (qOfInt 0) (qAdd r.1 (qMul (qOfInt k) r.2)) := by
    change (((-1 : Int) * r.1.num) * ((1 * r.2.den : Nat) : Int) +
        ((-(k : Int)) * r.2.num) * ((1 * r.1.den : Nat) : Int)) * 1 ≤
        (0 : Int) * (((1 * r.1.den) * (1 * r.2.den) : Nat) : Int) at hr
    change (0 : Int) * ((r.1.den * (1 * r.2.den) : Nat) : Int) ≤
        (r.1.num * ((1 * r.2.den : Nat) : Int) + ((k : Int) * r.2.num) * (r.1.den : Int)) * 1
    rw [Nat.one_mul, Int.natCast_mul] at hr ⊢
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul, Int.neg_mul, Int.one_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul] at hr
    omega
  have hres := hhalf p q ⟨hp.1, to_neg hp.2⟩ ⟨hq.1, to_neg hq.2⟩ t ht0 ht1
  exact ⟨hres.1, from_neg hres.2⟩

private theorem halfNeg_isConvex (k : Nat) : IsConvex (halfNeg k) := by
  have huniv : IsConvex unitSquare := box_isConvex (qOfInt (-1)) (qOfInt 1) (qOfInt (-1)) (qOfInt 1)
  have hhalf := convex_inter_halfspace unitSquare (qOfInt 1) (qOfInt k) (qOfInt 0) huniv
  intro p q hp hq t ht0 ht1
  have to_one {r : QPt} (hr : qLe (qAdd r.1 (qMul (qOfInt k) r.2)) (qOfInt 0)) :
      qLe (qAdd (qMul (qOfInt 1) r.1) (qMul (qOfInt k) r.2)) (qOfInt 0) := by
    refine qLe_of_qEq_left ?_ hr
    exact qAdd_compat_left (qEq_trans (qMul_comm (qOfInt 1) r.1) (qMul_one r.1))
  have from_one {r : QPt} (hr : qLe (qAdd (qMul (qOfInt 1) r.1) (qMul (qOfInt k) r.2)) (qOfInt 0)) :
      qLe (qAdd r.1 (qMul (qOfInt k) r.2)) (qOfInt 0) := by
    refine qLe_of_qEq_left ?_ hr
    exact qAdd_compat_left (qEq_symm (qEq_trans (qMul_comm (qOfInt 1) r.1) (qMul_one r.1)))
  have hres := hhalf p q ⟨hp.1, to_one hp.2⟩ ⟨hq.1, to_one hq.2⟩ t ht0 ht1
  exact ⟨hres.1, from_one hres.2⟩

private theorem halfPos_noncongruent (k1 k2 : Nat) (hk1 : 1 ≤ k1) (hk12 : k1 < k2) :
    ¬ IsCongruent (halfPos k1) (halfPos k2) := by
  intro ⟨T, hTiso, hTmap, _⟩
  let p1 : QPt := (qOfInt (-1), qOfInt 1)
  let mk1 := qNeg (qOfNatPair 1 k1 (by omega))
  let p2 : QPt := (qOfInt 1, mk1)
  have hp1 : halfPos k1 p1 := by
    refine ⟨⟨by change (-1 : Int) * 1 ≤ (-1) * 1; omega,
      by change (-1 : Int) * 1 ≤ 1 * 1; omega,
      by change (-1 : Int) * 1 ≤ 1 * 1; omega,
      by change (1 : Int) * 1 ≤ 1 * 1; omega⟩, ?_⟩
    change (0 : Int) * 1 ≤ (-1 * 1 + ((k1 : Int) * 1) * 1) * 1
    omega
  have hp2 : halfPos k1 p2 := by
    refine ⟨⟨by change (-1 : Int) * 1 ≤ 1 * 1; omega,
      by change (1 : Int) * 1 ≤ 1 * 1; omega,
      ?_, ?_⟩, ?_⟩
    · change (-1 : Int) * (k1 : Int) ≤ (-1 : Int) * 1
      omega
    · change (-1 : Int) * 1 ≤ (1 : Int) * (k1 : Int)
      omega
    · change (0 : Int) * ((1 * (1 * k1) : Nat) : Int) ≤
          (1 * ((1 * k1 : Nat) : Int) + ((k1 : Int) * (-1)) * 1) * 1
      rw [Nat.one_mul]
      omega
  have hq1 := hTmap p1 hp1
  have hq2 := hTmap p2 hp2
  let mk2 := qNeg (qOfNatPair 1 k2 (by omega))
  have h_y_ge {q : QPt} (hq : halfPos k2 q) : qLe mk2 q.2 := by
    have hq1_le : qLe q.1 (qOfInt 1) := hq.1.2.1
    have hq_lin : qLe (qOfInt 0) (qAdd q.1 (qMul (qOfInt k2) q.2)) := hq.2
    change q.1.num * 1 ≤ 1 * (q.1.den : Int) at hq1_le
    change (0 : Int) * ((q.1.den * (1 * q.2.den) : Nat) : Int) ≤
        (q.1.num * ((1 * q.2.den : Nat) : Int) + ((k2 : Int) * q.2.num) * (q.1.den : Int)) * 1 at hq_lin
    rw [Nat.one_mul, Int.natCast_mul] at hq_lin
    have hk2_pos : (0 : Int) < (k2 : Int) := by omega
    have hq1_bound : q.1.num * (q.2.den : Int) ≤ (q.1.den : Int) * (q.2.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg q.2.den)
    have hstep : 0 ≤ (q.1.den : Int) * (q.2.den : Int) + ((k2 : Int) * q.2.num) * (q.1.den : Int) := by
      omega
    have hfac : (q.1.den : Int) * (q.2.den : Int) + ((k2 : Int) * q.2.num) * (q.1.den : Int) =
        ((q.2.den : Int) + (k2 : Int) * q.2.num) * (q.1.den : Int) := by
      rw [Int.add_mul, Int.mul_comm (q.2.den : Int) (q.1.den : Int)]
    rw [hfac] at hstep
    have hnn : 0 ≤ (q.2.den : Int) + (k2 : Int) * q.2.num :=
      Int.nonneg_of_mul_nonneg_left hstep (Int.natCast_pos.mpr q.1.den_pos)
    change (-1 : Int) * (q.2.den : Int) ≤ q.2.num * (k2 : Int)
    rw [Int.mul_comm q.2.num (k2 : Int)]
    omega
  have hdx_bound : qLe (qMul (qSub (T p1).1 (T p2).1) (qSub (T p1).1 (T p2).1))
      (qMul (qSub (qOfInt 1) (qOfInt (-1))) (qSub (qOfInt 1) (qOfInt (-1)))) :=
    qLe_interval_sq_bound hq1.1.1 hq1.1.2.1 hq2.1.1 hq2.1.2.1
  have hdy_bound : qLe (qMul (qSub (T p1).2 (T p2).2) (qSub (T p1).2 (T p2).2))
      (qMul (qSub (qOfInt 1) mk2) (qSub (qOfInt 1) mk2)) :=
    qLe_interval_sq_bound (h_y_ge hq1) hq1.1.2.2.2 (h_y_ge hq2) hq2.1.2.2.2
  have hdist_le : qLe (dist2 (T p1) (T p2))
      (qAdd (qOfInt 4) (qMul (qOfNatPair (k2 + 1) k2 (by omega)) (qOfNatPair (k2 + 1) k2 (by omega)))) := by
    have hsum := qLe_add_compat hdx_bound hdy_bound
    refine qLe_of_qEq_right hsum ?_
    have hx4 : qEq (qMul (qSub (qOfInt 1) (qOfInt (-1))) (qSub (qOfInt 1) (qOfInt (-1)))) (qOfInt 4) := rfl
    have hyk2 : qEq (qSub (qOfInt 1) mk2) (qOfNatPair (k2 + 1) k2 (by omega)) := by
      change (1 * (k2 : Int) + (-(-1 : Int)) * 1) * (k2 : Int) = ((k2 + 1 : Nat) : Int) * ((1 * k2 : Nat) : Int)
      rw [Nat.one_mul, Int.one_mul, Int.neg_neg, Int.one_mul]
      have hk2s : (((k2 + 1 : Nat) : Int)) = (k2 : Int) + 1 := by omega
      rw [hk2s]
    exact qEq_trans (qAdd_compat_left hx4)
      (qAdd_compat_right (qEq_trans (qMul_compat_left hyk2) (qMul_compat_right hyk2)))
  have hdist_eq : qEq (dist2 (T p1) (T p2))
      (qAdd (qOfInt 4) (qMul (qOfNatPair (k1 + 1) k1 (by omega)) (qOfNatPair (k1 + 1) k1 (by omega)))) := by
    refine qEq_trans (hTiso.1 p1 p2) ?_
    have hx4 : qEq (qMul (qSub (qOfInt (-1)) (qOfInt 1)) (qSub (qOfInt (-1)) (qOfInt 1))) (qOfInt 4) := rfl
    have hyk1 : qEq (qSub (qOfInt 1) mk1) (qOfNatPair (k1 + 1) k1 (by omega)) := by
      change (1 * (k1 : Int) + (-(-1 : Int)) * 1) * (k1 : Int) = ((k1 + 1 : Nat) : Int) * ((1 * k1 : Nat) : Int)
      rw [Nat.one_mul, Int.one_mul, Int.neg_neg, Int.one_mul]
      have hk1s : (((k1 + 1 : Nat) : Int)) = (k1 : Int) + 1 := by omega
      rw [hk1s]
    exact qEq_trans (qAdd_compat_left hx4)
      (qAdd_compat_right (qEq_trans (qMul_compat_left hyk1) (qMul_compat_right hyk1)))
  have hbad : qLe (qAdd (qOfInt 4) (qMul (qOfNatPair (k1 + 1) k1 (by omega)) (qOfNatPair (k1 + 1) k1 (by omega))))
      (qAdd (qOfInt 4) (qMul (qOfNatPair (k2 + 1) k2 (by omega)) (qOfNatPair (k2 + 1) k2 (by omega)))) :=
    qLe_of_qEq_left (qEq_symm hdist_eq) hdist_le
  have hgood : qLt (qAdd (qOfInt 4) (qMul (qOfNatPair (k2 + 1) k2 (by omega)) (qOfNatPair (k2 + 1) k2 (by omega))))
      (qAdd (qOfInt 4) (qMul (qOfNatPair (k1 + 1) k1 (by omega)) (qOfNatPair (k1 + 1) k1 (by omega)))) := by
    have hlt_frac : qLt (qOfNatPair (k2 + 1) k2 (by omega)) (qOfNatPair (k1 + 1) k1 (by omega)) := by
      change ((k2 + 1 : Nat) : Int) * (k1 : Int) < ((k1 + 1 : Nat) : Int) * (k2 : Int)
      have s1 : (((k2 + 1 : Nat) : Int)) = (k2 : Int) + 1 := by omega
      have s2 : (((k1 + 1 : Nat) : Int)) = (k1 : Int) + 1 := by omega
      rw [s1, s2, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, Int.mul_comm (k2 : Int) (k1 : Int)]
      omega
    have hlt_sq : qLt (qMul (qOfNatPair (k2 + 1) k2 (by omega)) (qOfNatPair (k2 + 1) k2 (by omega)))
        (qMul (qOfNatPair (k1 + 1) k1 (by omega)) (qOfNatPair (k1 + 1) k1 (by omega))) := by
      change (((k2 + 1 : Nat) : Int) * ((k2 + 1 : Nat) : Int)) * ((k1 * k1 : Nat) : Int) <
          (((k1 + 1 : Nat) : Int) * ((k1 + 1 : Nat) : Int)) * ((k2 * k2 : Nat) : Int)
      change ((k2 + 1 : Nat) : Int) * (k1 : Int) < ((k1 + 1 : Nat) : Int) * (k2 : Int) at hlt_frac
      have hpos1 : (0 : Int) < ((k2 + 1 : Nat) : Int) * (k1 : Int) := by
        exact Int.mul_pos (by omega) (by omega)
      have hpos2 : (0 : Int) < ((k1 + 1 : Nat) : Int) * (k2 : Int) := by
        exact Int.mul_pos (by omega) (by omega)
      have hsq := Int.mul_lt_mul hlt_frac (Int.le_of_lt hlt_frac) hpos1 (Int.le_of_lt hpos2)
      rw [Int.natCast_mul, Int.natCast_mul]
      have e1 : (((k2 + 1 : Nat) : Int) * (k1 : Int)) * (((k2 + 1 : Nat) : Int) * (k1 : Int)) =
          (((k2 + 1 : Nat) : Int) * ((k2 + 1 : Nat) : Int)) * ((k1 : Int) * (k1 : Int)) := by
        rw [Int.mul_assoc ((k2 + 1 : Nat) : Int), Int.mul_comm (k1 : Int) (((k2 + 1 : Nat) : Int) * (k1 : Int)),
            Int.mul_assoc ((k2 + 1 : Nat) : Int) (k1 : Int) (k1 : Int), ← Int.mul_assoc ((k2 + 1 : Nat) : Int)]
      have e2 : (((k1 + 1 : Nat) : Int) * (k2 : Int)) * (((k1 + 1 : Nat) : Int) * (k2 : Int)) =
          (((k1 + 1 : Nat) : Int) * ((k1 + 1 : Nat) : Int)) * ((k2 : Int) * (k2 : Int)) := by
        rw [Int.mul_assoc ((k1 + 1 : Nat) : Int), Int.mul_comm (k2 : Int) (((k1 + 1 : Nat) : Int) * (k2 : Int)),
            Int.mul_assoc ((k1 + 1 : Nat) : Int) (k2 : Int) (k2 : Int), ← Int.mul_assoc ((k1 + 1 : Nat) : Int)]
      rw [← e1, ← e2]
      exact hsq
    let F2 := qMul (qOfNatPair (k2 + 1) k2 (by omega)) (qOfNatPair (k2 + 1) k2 (by omega))
    let F1 := qMul (qOfNatPair (k1 + 1) k1 (by omega)) (qOfNatPair (k1 + 1) k1 (by omega))
    change (4 * (F2.den : Int) + F2.num * 1) * ((1 * F1.den : Nat) : Int) <
        (4 * (F1.den : Int) + F1.num * 1) * ((1 * F2.den : Nat) : Int)
    change F2.num * (F1.den : Int) < F1.num * (F2.den : Int) at hlt_sq
    rw [Nat.one_mul, Nat.one_mul, Int.add_mul, Int.add_mul, Int.mul_one, Int.mul_one,
        Int.mul_assoc 4 (F2.den : Int) (F1.den : Int), Int.mul_assoc 4 (F1.den : Int) (F2.den : Int),
        Int.mul_comm (F2.den : Int) (F1.den : Int)]
    omega
  exact qLt_not_qLe hgood hbad

/-! ### Section 5: Main Theorem Proof -/

private theorem main_proof :
    (∀ (S : QPt → Prop) (u v c : Q), IsConvex S →
      IsConvex (fun p => S p ∧ qLe (qAdd (qMul u p.1) (qMul v p.2)) c)) ∧
    (∀ (a b : Q) (m : Nat) (hm : m ≥ 2),
      qLt (qOfInt 0) a → qLt a b →
      IsConvex (rectRegion a b) ∧
      (∀ j, j < m → IsConvex (vertStrip a b m j (by omega)) ∧
        IsCongruent (vertStrip a b m 0 (by omega)) (vertStrip a b m j (by omega))) ∧
      (∀ j, j < m → IsConvex (horizStrip a b m j (by omega)) ∧
        IsCongruent (horizStrip a b m 0 (by omega)) (horizStrip a b m j (by omega))) ∧
      ¬ IsCongruent (vertStrip a b m 0 (by omega)) (horizStrip a b m 0 (by omega))) ∧
    (∀ k : Nat, k ≥ 1 →
      IsConvex (halfPos k) ∧ IsConvex (halfNeg k) ∧
      IsCongruent (halfPos k) (halfNeg k)) ∧
    (∀ k1 k2 : Nat, 1 ≤ k1 → k1 < k2 →
      ¬ IsCongruent (halfPos k1) (halfPos k2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun S u v c hS => convex_inter_halfspace S u v c hS
  · intro a b m hm ha hab
    refine ⟨box_isConvex (qOfInt 0) a (qOfInt 0) b, ?_, ?_, rect_noncongruent a b m hm ha hab⟩
    · intro j _
      exact ⟨box_isConvex _ _ _ _, vertStrip_congruent a b m j (by omega)⟩
    · intro j _
      exact ⟨box_isConvex _ _ _ _, horizStrip_congruent a b m j (by omega)⟩
  · intro k _
    exact ⟨halfPos_isConvex k, halfNeg_isConvex k, central_inv_congruent k⟩
  · exact halfPos_noncongruent

end OMA.P_mo_471894

theorem OMA.solution : type_of% @OMA.S_mo_471894.main :=
  OMA.P_mo_471894.main_proof
