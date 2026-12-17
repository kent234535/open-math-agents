import OMAStatements.S_mo_402619

namespace OMA.P_mo_402619

open OMA.S_mo_402619

/-! ### Section 1: `Rat` and `RatC` Algebra Helpers -/

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]
  change a + 0 = a
  rw [Rat.add_zero]

private theorem rat_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_intCast_sub (a b : Int) : ((a - b : Int) : Rat) = (a : Rat) - (b : Rat) := by
  rw [Int.sub_eq_add_neg, Rat.intCast_add, Rat.intCast_neg, ← Rat.sub_eq_add_neg]

private theorem ratC_ext {x y : RatC} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp at hre him; rw [hre, him]

private theorem ratC_mul_zero (c : RatC) : ratCMul c (ratCOfInt 0) = ratCOfInt 0 := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
  · change c.re * 0 - c.im * 0 = 0
    rw [Rat.mul_zero, Rat.mul_zero, rat_sub_self]
  · change c.re * 0 + c.im * 0 = 0
    rw [Rat.mul_zero, Rat.mul_zero, Rat.zero_add]

private theorem ratC_one_mul (z : RatC) : ratCMul (ratCOfInt 1) z = z := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
  · change (1 : Rat) * z.re - (0 : Rat) * z.im = z.re
    rw [Rat.one_mul, Rat.zero_mul, rat_sub_zero]
  · change (1 : Rat) * z.im + (0 : Rat) * z.re = z.im
    rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]

private theorem ratC_add_zero (z : RatC) : ratCAdd z (ratCOfInt 0) = z := by
  apply ratC_ext <;> dsimp only [ratCAdd, ratCOfInt]
  · change z.re + 0 = z.re; rw [Rat.add_zero]
  · rw [Rat.add_zero]

private theorem ratC_sub_zero (z : RatC) : ratCSub z (ratCOfInt 0) = z := by
  apply ratC_ext <;> dsimp only [ratCSub, ratCOfInt]
  · change z.re - 0 = z.re; rw [rat_sub_zero]
  · rw [rat_sub_zero]

private theorem ratC_zero_sub (z : RatC) : ratCSub (ratCOfInt 0) z = ratCMul (ratCOfInt (-1)) z := by
  apply ratC_ext <;> dsimp only [ratCSub, ratCMul, ratCOfInt]
  · change 0 - z.re = (-1 : Rat) * z.re - 0 * z.im
    rw [rat_zero_sub, Rat.neg_mul, Rat.one_mul, Rat.zero_mul, rat_sub_zero]
  · change 0 - z.im = (-1 : Rat) * z.im + 0 * z.re
    rw [rat_zero_sub, Rat.neg_mul, Rat.one_mul, Rat.zero_mul, Rat.add_zero]

private theorem ratC_sub_self (z : RatC) : ratCSub z z = ratCOfInt 0 := by
  apply ratC_ext <;> dsimp only [ratCSub, ratCOfInt]
  · exact rat_sub_self z.re
  · exact rat_sub_self z.im

private theorem ratC_add_comm (x y : RatC) : ratCAdd x y = ratCAdd y x := by
  apply ratC_ext <;> dsimp only [ratCAdd]
  · exact Rat.add_comm x.re y.re
  · exact Rat.add_comm x.im y.im

private theorem ratC_int_mul_assoc (a b : Int) (z : RatC) :
    ratCMul (ratCOfInt a) (ratCMul (ratCOfInt b) z) = ratCMul (ratCOfInt (a * b)) z := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
  · simp only [Rat.zero_mul, rat_sub_zero, Rat.intCast_mul, Rat.mul_assoc]
  · simp only [Rat.zero_mul, Rat.add_zero, Rat.intCast_mul, Rat.mul_assoc]

private theorem ratC_int_sub_mul (a b : Int) (z : RatC) :
    ratCSub (ratCMul (ratCOfInt a) z) (ratCMul (ratCOfInt b) z) =
    ratCMul (ratCOfInt (a - b)) z := by
  apply ratC_ext <;> dsimp only [ratCSub, ratCMul, ratCOfInt]
  · simp only [Rat.zero_mul, rat_sub_zero, rat_intCast_sub, rat_sub_mul]
  · simp only [Rat.zero_mul, Rat.add_zero, rat_intCast_sub, rat_sub_mul]

private theorem ratC_mul_add (c x y : RatC) :
    ratCMul c (ratCAdd x y) = ratCAdd (ratCMul c x) (ratCMul c y) := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCAdd]
  · rw [Rat.mul_add, Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.add_assoc (c.re * x.re), Rat.add_assoc (c.re * x.re)]
    apply congrArg (c.re * x.re + ·)
    rw [← Rat.add_assoc (c.re * y.re), Rat.add_comm (c.re * y.re) (-(c.im * x.im)), Rat.add_assoc]
  · rw [Rat.mul_add, Rat.mul_add, Rat.add_assoc (c.re * x.im), Rat.add_assoc (c.re * x.im)]
    apply congrArg (c.re * x.im + ·)
    rw [← Rat.add_assoc (c.re * y.im), Rat.add_comm (c.re * y.im) (c.im * x.re), Rat.add_assoc]

private theorem ratC_mul_sub (c x y : RatC) :
    ratCMul c (ratCSub x y) = ratCSub (ratCMul c x) (ratCMul c y) := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCSub]
  · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.neg_neg]
    rw [Rat.add_assoc (c.re * x.re), Rat.add_assoc (c.re * x.re)]
    apply congrArg (c.re * x.re + ·)
    rw [← Rat.add_assoc (-(c.re * y.re)), Rat.add_comm (-(c.re * y.re)) (-(c.im * x.im)), Rat.add_assoc]
  · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.neg_add]
    rw [Rat.add_assoc (c.re * x.im), Rat.add_assoc (c.re * x.im)]
    apply congrArg (c.re * x.im + ·)
    rw [← Rat.add_assoc (-(c.re * y.im)), Rat.add_comm (-(c.re * y.im)) (c.im * x.re), Rat.add_assoc]

private theorem ratC_mul_comm (x y : RatC) : ratCMul x y = ratCMul y x := by
  apply ratC_ext <;> dsimp only [ratCMul]
  · rw [Rat.mul_comm x.re y.re, Rat.mul_comm x.im y.im]
  · rw [Rat.mul_comm x.re y.im, Rat.mul_comm x.im y.re, Rat.add_comm]

private theorem ratC_mul_assoc (x y z : RatC) :
    ratCMul (ratCMul x y) z = ratCMul x (ratCMul y z) := by
  apply ratC_ext <;> dsimp only [ratCMul]
  · rw [rat_sub_mul, Rat.add_mul,
        Rat.sub_eq_add_neg (y.re * z.re), Rat.mul_add x.re, Rat.mul_neg, Rat.mul_add x.im,
        Rat.sub_eq_add_neg (x.re * (y.re * z.re) + -(x.re * (y.im * z.im))),
        Rat.neg_add, Rat.sub_eq_add_neg ((x.re * y.re) * z.re),
        Rat.sub_eq_add_neg ((x.re * y.re) * z.re + -((x.im * y.im) * z.re)),
        Rat.neg_add, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
    rw [Rat.add_assoc (x.re * (y.re * z.re)), Rat.add_assoc (x.re * (y.re * z.re))]
    apply congrArg (x.re * (y.re * z.re) + ·)
    rw [Rat.add_comm (-(x.im * (y.im * z.re))), Rat.add_assoc]
  · rw [rat_sub_mul, Rat.add_mul,
        Rat.sub_eq_add_neg (y.re * z.re), Rat.mul_add x.re, Rat.mul_add x.im, Rat.mul_neg,
        Rat.sub_eq_add_neg ((x.re * y.re) * z.im),
        Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
    rw [Rat.add_assoc (x.re * (y.re * z.im)), Rat.add_assoc (x.re * (y.re * z.im))]
    apply congrArg (x.re * (y.re * z.im) + ·)
    rw [Rat.add_comm (-(x.im * (y.im * z.im))), Rat.add_assoc]

private theorem ratC_I_mul_I : ratCMul ratCI ratCI = ratCOfInt (-1) := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCI, ratCOfInt]
  · change (0 : Rat) * 0 - 1 * 1 = (-1 : Rat)
    rw [Rat.zero_mul, Rat.one_mul, rat_zero_sub]
  · rw [Rat.zero_mul, Rat.mul_zero, Rat.zero_add]

private theorem ratC_neg_sub (x y : RatC) :
    ratCMul (ratCOfInt (-1)) (ratCSub x y) = ratCSub y x := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCSub, ratCOfInt]
  · change (-1 : Rat) * (x.re - y.re) - 0 * (x.im - y.im) = y.re - x.re
    rw [Rat.zero_mul, rat_sub_zero, Rat.neg_mul, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  · change (-1 : Rat) * (x.im - y.im) + 0 * (x.re - y.re) = y.im - x.im
    rw [Rat.zero_mul, Rat.add_zero, Rat.neg_mul, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem ratC_sub_add_cancel (a b c d : RatC) :
    ratCSub (ratCAdd a b) (ratCAdd c d) = ratCAdd (ratCSub a c) (ratCSub b d) := by
  apply ratC_ext <;> dsimp only [ratCSub, ratCAdd]
  · rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc a.re, Rat.add_assoc a.re]
    apply congrArg (a.re + ·)
    rw [← Rat.add_assoc b.re, Rat.add_comm b.re (-c.re), Rat.add_assoc]
  · rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc a.im, Rat.add_assoc a.im]
    apply congrArg (a.im + ·)
    rw [← Rat.add_assoc b.im, Rat.add_comm b.im (-c.im), Rat.add_assoc]

private theorem ratC_sub_sub_cancel (a b c d : RatC) :
    ratCSub (ratCSub a b) (ratCSub c d) = ratCSub (ratCSub a c) (ratCSub b d) := by
  apply ratC_ext <;> dsimp only [ratCSub]
  · rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_assoc a.re, Rat.add_assoc a.re]
    apply congrArg (a.re + ·)
    rw [← Rat.add_assoc (-b.re), Rat.add_comm (-b.re) (-c.re), Rat.add_assoc]
  · rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_assoc a.im, Rat.add_assoc a.im]
    apply congrArg (a.im + ·)
    rw [← Rat.add_assoc (-b.im), Rat.add_comm (-b.im) (-c.im), Rat.add_assoc]

private theorem ratC_sub_neg_eq_add (x y : RatC) :
    ratCSub x (ratCMul (ratCOfInt (-1)) y) = ratCAdd x y := by
  apply ratC_ext <;> dsimp only [ratCSub, ratCMul, ratCAdd, ratCOfInt]
  · change x.re - ((-1 : Rat) * y.re - 0 * y.im) = x.re + y.re
    rw [Rat.zero_mul, rat_sub_zero, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
  · change x.im - ((-1 : Rat) * y.im + 0 * y.re) = x.im + y.im
    rw [Rat.zero_mul, Rat.add_zero, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg]

private theorem ratC_two_mul (z : RatC) : ratCMul (ratCOfInt 2) z = ratCAdd z z := by
  apply ratC_ext <;> dsimp only [ratCMul, ratCAdd, ratCOfInt]
  · change (2 : Rat) * z.re - 0 * z.im = z.re + z.re
    have htwo : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
    rw [Rat.zero_mul, rat_sub_zero, htwo, Rat.add_mul, Rat.one_mul]
  · change (2 : Rat) * z.im + 0 * z.re = z.im + z.im
    have htwo : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
    rw [Rat.zero_mul, Rat.add_zero, htwo, Rat.add_mul, Rat.one_mul]

private theorem ratC_conj_conj (z : RatC) : ratCConj (ratCConj z) = z :=
  ratC_ext rfl (Rat.neg_neg z.im)

private theorem ratC_conj_add (x y : RatC) :
    ratCConj (ratCAdd x y) = ratCAdd (ratCConj x) (ratCConj y) :=
  ratC_ext rfl (Rat.neg_add)

private theorem ratC_conj_sub (x y : RatC) :
    ratCConj (ratCSub x y) = ratCSub (ratCConj x) (ratCConj y) :=
  ratC_ext rfl (by dsimp only [ratCConj, ratCSub]; rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add])

private theorem ratC_conj_mul (x y : RatC) :
    ratCConj (ratCMul x y) = ratCMul (ratCConj x) (ratCConj y) := by
  apply ratC_ext <;> dsimp only [ratCConj, ratCMul]
  · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · rw [Rat.neg_add, Rat.mul_neg, Rat.neg_mul]

private theorem ratC_conj_int (a : Int) : ratCConj (ratCOfInt a) = ratCOfInt a :=
  ratC_ext rfl rfl

private theorem ratC_conj_I : ratCConj ratCI = ratCMul (ratCOfInt (-1)) ratCI := by
  apply ratC_ext <;> dsimp only [ratCConj, ratCMul, ratCOfInt, ratCI]
  · change (0 : Rat) = (-1 : Rat) * 0 - 0 * 1
    rw [Rat.mul_zero, Rat.zero_mul, rat_sub_self]
  · change (-1 : Rat) = (-1 : Rat) * 1 + 0 * 0
    rw [Rat.mul_one, Rat.zero_mul, Rat.add_zero]

private theorem ratC_eq_zero_of_neg_eq {z : RatC} (h : ratCMul (ratCOfInt (-1)) z = z) :
    z = ratCOfInt 0 := by
  have hre : -z.re = z.re := by
    have h1 := congrArg RatC.re h
    dsimp only [ratCMul, ratCOfInt] at h1
    change (-1 : Rat) * z.re - 0 * z.im = z.re at h1
    rw [Rat.neg_mul, Rat.one_mul, Rat.zero_mul, rat_sub_zero] at h1
    exact h1
  have him : -z.im = z.im := by
    have h1 := congrArg RatC.im h
    dsimp only [ratCMul, ratCOfInt] at h1
    change (-1 : Rat) * z.im + 0 * z.re = z.im at h1
    rw [Rat.neg_mul, Rat.one_mul, Rat.zero_mul, Rat.add_zero] at h1
    exact h1
  have hzero : ∀ r : Rat, -r = r → r = 0 := by
    intro r hr
    have h2 : (2 : Rat) * r = 0 := by
      have htwo : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
      rw [htwo, Rat.add_mul, Rat.one_mul]
      calc
        r + r = -r + r := by rw [hr]
        _ = 0 := Rat.neg_add_cancel r
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have h3 := congrArg ((2 : Rat)⁻¹ * ·) h2
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 h2ne, Rat.one_mul, Rat.mul_zero] at h3
    exact h3
  exact ratC_ext (hzero z.re hre) (hzero z.im him)

/-! ### Section 2: Part 1 — Exact `sl₂` and `su(2)` Lie Bracket Relations -/

private theorem sl2H_E_bracket (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (sl2H m) (sl2E m) v = vecSmul (ratCOfInt 2) (sl2E m v) := by
  funext k
  dsimp only [opBracket, vecSub, vecSmul, sl2H, sl2E]
  if hk : k.val < m then
    simp only [dif_pos hk]
    rw [ratC_int_mul_assoc, ratC_int_mul_assoc, ratC_int_sub_mul, ratC_int_mul_assoc]
    have hcoeff :
        sl2Weight m k * ((k.val + 1 : Nat) : Int) -
        ((k.val + 1 : Nat) : Int) * sl2Weight m ⟨k.val + 1, Nat.succ_lt_succ hk⟩ =
        2 * ((k.val + 1 : Nat) : Int) := by
      rw [Int.mul_comm ((k.val + 1 : Nat) : Int) (sl2Weight m ⟨k.val + 1, Nat.succ_lt_succ hk⟩),
          ← Int.sub_mul]
      have hdiff : sl2Weight m k - sl2Weight m ⟨k.val + 1, Nat.succ_lt_succ hk⟩ = 2 := by
        dsimp only [sl2Weight]; omega
      rw [hdiff]
    rw [hcoeff]
  else
    simp only [dif_neg hk, ratC_mul_zero, ratC_sub_self]

private theorem sl2H_F_bracket (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (sl2H m) (sl2F m) v = vecSmul (ratCOfInt (-2)) (sl2F m v) := by
  funext k
  dsimp only [opBracket, vecSub, vecSmul, sl2H, sl2F]
  if hk : 0 < k.val then
    simp only [dif_pos hk]
    rw [ratC_int_mul_assoc, ratC_int_mul_assoc, ratC_int_sub_mul, ratC_int_mul_assoc]
    have hcoeff :
        sl2Weight m k * ((m - k.val + 1 : Nat) : Int) -
        ((m - k.val + 1 : Nat) : Int) *
          sl2Weight m ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩ =
        (-2) * ((m - k.val + 1 : Nat) : Int) := by
      rw [Int.mul_comm ((m - k.val + 1 : Nat) : Int), ← Int.sub_mul]
      have hdiff :
          sl2Weight m k -
          sl2Weight m ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩ = -2 := by
        dsimp only [sl2Weight]; omega
      rw [hdiff]
    rw [hcoeff]
  else
    simp only [dif_neg hk, ratC_mul_zero, ratC_sub_self]

private theorem sl2E_F_bracket (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (sl2E m) (sl2F m) v = sl2H m v := by
  funext k
  dsimp only [opBracket, vecSub, sl2E, sl2F, sl2H]
  if hlt : k.val < m then
    have hgt1 : 0 < k.val + 1 := Nat.zero_lt_succ k.val
    rw [dif_pos hlt, dif_pos hgt1]
    have hidx1 : (⟨(k.val + 1) - 1, Nat.lt_trans (Nat.sub_lt hgt1 Nat.zero_lt_one) (Nat.succ_lt_succ hlt)⟩ : Fin (m + 1)) = k := by
      apply Fin.ext; dsimp only; omega
    rw [hidx1, ratC_int_mul_assoc]
    if hgt : 0 < k.val then
      have hlt1 : k.val - 1 < m := by have := k.isLt; omega
      rw [dif_pos hgt, dif_pos hlt1]
      have hidx2 : (⟨(k.val - 1) + 1, Nat.succ_lt_succ hlt1⟩ : Fin (m + 1)) = k := by
        apply Fin.ext; dsimp only; omega
      rw [hidx2, ratC_int_mul_assoc, ratC_int_sub_mul]
      have hcoeff :
          ((k.val + 1 : Nat) : Int) * ((m - (k.val + 1) + 1 : Nat) : Int) -
          ((m - k.val + 1 : Nat) : Int) * (((k.val - 1) + 1 : Nat) : Int) =
          sl2Weight m k := by
        have h1 : ((k.val + 1 : Nat) : Int) = (k.val : Int) + 1 := by omega
        have h2 : ((m - (k.val + 1) + 1 : Nat) : Int) = (m : Int) - (k.val : Int) := by omega
        have h3 : ((m - k.val + 1 : Nat) : Int) = ((m : Int) - (k.val : Int)) + 1 := by omega
        have h4 : (((k.val - 1) + 1 : Nat) : Int) = (k.val : Int) := by omega
        rw [h1, h2, h3, h4, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul,
            Int.mul_comm ((m : Int) - (k.val : Int)) (k.val : Int)]
        dsimp only [sl2Weight]; omega
      rw [hcoeff]
    else
      rw [dif_neg hgt, ratC_sub_zero]
      have hk0 : k.val = 0 := by omega
      have hcoeff :
          ((k.val + 1 : Nat) : Int) * ((m - (k.val + 1) + 1 : Nat) : Int) =
          sl2Weight m k := by
        dsimp only [sl2Weight]; rw [hk0]; omega
      rw [hcoeff]
  else
    rw [dif_neg hlt]
    have hkm : k.val = m := by have := k.isLt; omega
    if hgt : 0 < k.val then
      have hlt1 : k.val - 1 < m := by omega
      rw [dif_pos hgt, dif_pos hlt1]
      have hidx2 : (⟨(k.val - 1) + 1, Nat.succ_lt_succ hlt1⟩ : Fin (m + 1)) = k := by
        apply Fin.ext; dsimp only; omega
      rw [hidx2, ratC_int_mul_assoc, ratC_zero_sub, ratC_int_mul_assoc]
      have hcoeff :
          (-1 : Int) * (((m - k.val + 1 : Nat) : Int) * (((k.val - 1) + 1 : Nat) : Int)) =
          sl2Weight m k := by
        dsimp only [sl2Weight]
        have h1 : ((m - k.val + 1 : Nat) : Int) = 1 := by omega
        have h2 : (((k.val - 1) + 1 : Nat) : Int) = (m : Int) := by omega
        rw [h1, h2, Int.one_mul]; omega
      rw [hcoeff]
    else
      rw [dif_neg hgt, ratC_sub_self]
      have hm0 : m = 0 := by omega
      have hw : sl2Weight m k = 0 := by dsimp only [sl2Weight]; omega
      rw [hw, ratC_mul_comm, ratC_mul_zero]

private theorem sl2H_linear (m : Nat) :
    (∀ u v, sl2H m (vecAdd u v) = vecAdd (sl2H m u) (sl2H m v)) ∧
    (∀ u v, sl2H m (vecSub u v) = vecSub (sl2H m u) (sl2H m v)) ∧
    (∀ c v, sl2H m (vecSmul c v) = vecSmul c (sl2H m v)) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun c v => ?_⟩
  · funext k; exact ratC_mul_add _ _ _
  · funext k; exact ratC_mul_sub _ _ _
  · funext k; dsimp only [sl2H, vecSmul]; rw [← ratC_mul_assoc, ratC_mul_comm _ c, ratC_mul_assoc]

private theorem sl2E_linear (m : Nat) :
    (∀ u v, sl2E m (vecAdd u v) = vecAdd (sl2E m u) (sl2E m v)) ∧
    (∀ u v, sl2E m (vecSub u v) = vecSub (sl2E m u) (sl2E m v)) ∧
    (∀ c v, sl2E m (vecSmul c v) = vecSmul c (sl2E m v)) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun c v => ?_⟩
  · funext k; dsimp only [sl2E, vecAdd]
    if hk : k.val < m then simp only [dif_pos hk, ratC_mul_add]
    else simp only [dif_neg hk, ratC_add_zero]
  · funext k; dsimp only [sl2E, vecSub]
    if hk : k.val < m then simp only [dif_pos hk, ratC_mul_sub]
    else simp only [dif_neg hk, ratC_sub_self]
  · funext k; dsimp only [sl2E, vecSmul]
    if hk : k.val < m then simp only [dif_pos hk]; rw [← ratC_mul_assoc, ratC_mul_comm _ c, ratC_mul_assoc]
    else simp only [dif_neg hk, ratC_mul_zero]

private theorem sl2F_linear (m : Nat) :
    (∀ u v, sl2F m (vecAdd u v) = vecAdd (sl2F m u) (sl2F m v)) ∧
    (∀ u v, sl2F m (vecSub u v) = vecSub (sl2F m u) (sl2F m v)) ∧
    (∀ c v, sl2F m (vecSmul c v) = vecSmul c (sl2F m v)) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun c v => ?_⟩
  · funext k; dsimp only [sl2F, vecAdd]
    if hk : 0 < k.val then simp only [dif_pos hk, ratC_mul_add]
    else simp only [dif_neg hk, ratC_add_zero]
  · funext k; dsimp only [sl2F, vecSub]
    if hk : 0 < k.val then simp only [dif_pos hk, ratC_mul_sub]
    else simp only [dif_neg hk, ratC_sub_self]
  · funext k; dsimp only [sl2F, vecSmul]
    if hk : 0 < k.val then simp only [dif_pos hk]; rw [← ratC_mul_assoc, ratC_mul_comm _ c, ratC_mul_assoc]
    else simp only [dif_neg hk, ratC_mul_zero]

private theorem vecAdd_comm {n : Nat} (u v : Fin n → RatC) : vecAdd u v = vecAdd v u := by
  funext k; exact ratC_add_comm (u k) (v k)

private theorem vecSmul_add {n : Nat} (c : RatC) (u v : Fin n → RatC) :
    vecSmul c (vecAdd u v) = vecAdd (vecSmul c u) (vecSmul c v) := by
  funext k; exact ratC_mul_add c (u k) (v k)

private theorem vecSmul_sub {n : Nat} (c : RatC) (u v : Fin n → RatC) :
    vecSmul c (vecSub u v) = vecSub (vecSmul c u) (vecSmul c v) := by
  funext k; exact ratC_mul_sub c (u k) (v k)

private theorem vecSmul_smul {n : Nat} (a b : RatC) (v : Fin n → RatC) :
    vecSmul a (vecSmul b v) = vecSmul (ratCMul a b) v := by
  funext k; exact (ratC_mul_assoc a b (v k)).symm

private theorem vecSub_add_cancel {n : Nat} (a b c d : Fin n → RatC) :
    vecSub (vecAdd a b) (vecAdd c d) = vecAdd (vecSub a c) (vecSub b d) := by
  funext k; exact ratC_sub_add_cancel (a k) (b k) (c k) (d k)

private theorem vecSub_sub_cancel {n : Nat} (a b c d : Fin n → RatC) :
    vecSub (vecSub a b) (vecSub c d) = vecSub (vecSub a c) (vecSub b d) := by
  funext k; exact ratC_sub_sub_cancel (a k) (b k) (c k) (d k)

private theorem vecSub_self {n : Nat} (u : Fin n → RatC) :
    vecSub u u = fun _ => ratCOfInt 0 := by
  funext k; exact ratC_sub_self (u k)

private theorem vecSub_neg_eq_add {n : Nat} (u v : Fin n → RatC) :
    vecSub u (vecSmul (ratCOfInt (-1)) v) = vecAdd u v := by
  funext k; exact ratC_sub_neg_eq_add (u k) (v k)

private theorem vecNeg_sub {n : Nat} (u v : Fin n → RatC) :
    vecSmul (ratCOfInt (-1)) (vecSub u v) = vecSub v u := by
  funext k; exact ratC_neg_sub (u k) (v k)

private theorem vecTwo_smul {n : Nat} (u : Fin n → RatC) :
    vecSmul (ratCOfInt 2) u = vecAdd u u := by
  funext k; exact ratC_two_mul (u k)

private theorem su2_brackets (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (su2X1 m) (su2X2 m) v = vecSmul (ratCOfInt 2) (su2X3 m v) ∧
    opBracket (su2X2 m) (su2X3 m) v = vecSmul (ratCOfInt 2) (su2X1 m v) ∧
    opBracket (su2X3 m) (su2X1 m) v = vecSmul (ratCOfInt 2) (su2X2 m v) := by
  have hH := sl2H_linear m
  have hE := sl2E_linear m
  have hF := sl2F_linear m
  have hEF : ∀ w, vecSub (sl2E m (sl2F m w)) (sl2F m (sl2E m w)) = sl2H m w := sl2E_F_bracket m
  have hHE : ∀ w, vecSub (sl2H m (sl2E m w)) (sl2E m (sl2H m w)) = vecSmul (ratCOfInt 2) (sl2E m w) :=
    sl2H_E_bracket m
  have hHF : ∀ w, vecSub (sl2H m (sl2F m w)) (sl2F m (sl2H m w)) = vecSmul (ratCOfInt (-2)) (sl2F m w) :=
    sl2H_F_bracket m
  refine ⟨?_, ?_, ?_⟩
  · -- [X1, X2] = [i(E + F), F - E] = i([E, F] - [F, E]) = 2i H = 2 X3
    dsimp only [opBracket, su2X1, su2X2, su2X3]
    rw [hF.2.2, hE.2.2, hF.1, hE.1, hE.2.1, hF.2.1, ← vecSmul_sub, ← vecSmul_sub]
    rw [vecSub_add_cancel, vecSub_add_cancel,
        vecSub_sub_cancel (sl2E m (sl2F m v)), vecSub_sub_cancel (sl2F m (sl2F m v))]
    have h1 : vecSub (sl2E m (sl2F m v)) (sl2F m (sl2E m v)) = sl2H m v := hEF v
    have h2 : vecSub (sl2F m (sl2E m v)) (sl2E m (sl2F m v)) = vecSmul (ratCOfInt (-1)) (sl2H m v) := by
      rw [← vecNeg_sub, hEF v]
    have hzero : ∀ u : Fin (m + 1) → RatC, vecSub u (fun _ => ratCOfInt 0) = u := by
      intro u; funext k; exact ratC_sub_zero (u k)
    have hzero2 : ∀ u : Fin (m + 1) → RatC, vecSub (fun _ => ratCOfInt 0) u = vecSmul (ratCOfInt (-1)) u := by
      intro u; funext k; exact ratC_zero_sub (u k)
    have hneg_neg : vecSmul (ratCOfInt (-1)) (vecSmul (ratCOfInt (-1)) (sl2H m v)) = sl2H m v := by
      funext k; dsimp only [vecSmul]; rw [ratC_int_mul_assoc]; exact ratC_one_mul _
    rw [vecSub_self (sl2E m (sl2E m v)), vecSub_self (sl2F m (sl2F m v)),
        h1, h2, hzero, hzero2, hneg_neg, ← vecTwo_smul,
        vecSmul_smul, ratC_mul_comm ratCI, ← vecSmul_smul]
  · -- [X2, X3] = [F - E, i H] = i([F, H] - [E, H]) = 2i(E + F) = 2 X1
    dsimp only [opBracket, su2X1, su2X2, su2X3]
    rw [hF.2.2, hE.2.2, hH.2.1, ← vecSmul_sub, ← vecSmul_sub, vecSub_sub_cancel]
    have hFH : vecSub (sl2F m (sl2H m v)) (sl2H m (sl2F m v)) = vecSmul (ratCOfInt 2) (sl2F m v) := by
      rw [← vecNeg_sub, hHF v, vecSmul_smul]
      have : ratCMul (ratCOfInt (-1)) (ratCOfInt (-2)) = ratCOfInt 2 := by
        apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
        · change (-1 : Rat) * (-2 : Rat) - 0 * 0 = 2
          rw [Rat.zero_mul, rat_sub_zero, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
        · change (-1 : Rat) * 0 + 0 * (-2 : Rat) = 0
          rw [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
      rw [this]
    have hEH : vecSub (sl2E m (sl2H m v)) (sl2H m (sl2E m v)) =
        vecSmul (ratCOfInt (-1)) (vecSmul (ratCOfInt 2) (sl2E m v)) := by
      rw [← vecNeg_sub, hHE v]
    rw [hFH, hEH, vecSub_neg_eq_add, vecAdd_comm, ← vecSmul_add,
        vecSmul_smul, ratC_mul_comm ratCI, ← vecSmul_smul]
  · -- [X3, X1] = [i H, i(E + F)] = -[H, E + F] = -(2E - 2F) = 2(F - E) = 2 X2
    dsimp only [opBracket, su2X1, su2X2, su2X3]
    rw [hH.2.2, hE.2.2, hF.2.2, hH.1, ← vecSmul_add, vecSmul_smul, vecSmul_smul,
        ratC_I_mul_I, ← vecSmul_sub, vecSub_add_cancel, hHE v, hHF v]
    have hneg2 : vecSmul (ratCOfInt (-2)) (sl2F m v) =
        vecSmul (ratCOfInt (-1)) (vecSmul (ratCOfInt 2) (sl2F m v)) := by
      rw [vecSmul_smul]
      have : ratCMul (ratCOfInt (-1)) (ratCOfInt 2) = ratCOfInt (-2) := by
        apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
        · change (-1 : Rat) * 2 - 0 * 0 = -2
          rw [Rat.zero_mul, rat_sub_zero, Rat.neg_mul, Rat.one_mul]
        · change (-1 : Rat) * 0 + 0 * 2 = 0
          rw [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
      rw [this]
    have hneg1sq : ratCMul (ratCOfInt (-1)) (ratCOfInt (-1)) = ratCOfInt 1 := by
      apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
      · change (-1 : Rat) * (-1 : Rat) - 0 * 0 = 1
        rw [Rat.zero_mul, rat_sub_zero, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
      · change (-1 : Rat) * 0 + 0 * (-1 : Rat) = 0
        rw [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
    have hone : ∀ u : Fin (m + 1) → RatC, vecSmul (ratCOfInt 1) u = u := by
      intro u; funext k; exact ratC_one_mul (u k)
    rw [hneg2, vecSmul_add, vecSmul_smul, vecSmul_smul, hneg1sq, hone]
    funext k
    dsimp only [vecAdd, vecSub, vecSmul]
    rw [ratC_add_comm, ratC_mul_comm (ratCOfInt (-1)) (ratCOfInt 2), ratC_mul_assoc,
        ← ratC_sub_neg_eq_add, ratC_int_mul_assoc, ratC_int_mul_assoc]
    have h2 : (-1 : Int) * 2 * -1 = 2 := by decide
    rw [h2, ← ratC_mul_sub]

/-! ### Section 3: Part 2 — Real (`sl₂(ℝ)`) vs. Quaternionic (`su(2)`) Structures -/

private theorem splitConj_laws (m : Nat) (v : Fin (m + 1) → RatC) :
    splitConj m (sl2H m v) = sl2H m (splitConj m v) ∧
    splitConj m (sl2E m v) = sl2E m (splitConj m v) ∧
    splitConj m (sl2F m v) = sl2F m (splitConj m v) ∧
    splitConj m (splitConj m v) = v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k; dsimp only [splitConj, sl2H]; rw [ratC_conj_mul, ratC_conj_int]
  · funext k; dsimp only [splitConj, sl2E]
    if hk : k.val < m then rw [dif_pos hk, dif_pos hk, ratC_conj_mul, ratC_conj_int]
    else rw [dif_neg hk, dif_neg hk, ratC_conj_int]
  · funext k; dsimp only [splitConj, sl2F]
    if hk : 0 < k.val then rw [dif_pos hk, dif_pos hk, ratC_conj_mul, ratC_conj_int]
    else rw [dif_neg hk, dif_neg hk, ratC_conj_int]
  · funext k; exact ratC_conj_conj (v k)

private theorem su2Struct_add (m : Nat) (u v : Fin (m + 1) → RatC) :
    su2Struct m (vecAdd u v) = vecAdd (su2Struct m u) (su2Struct m v) := by
  funext k; dsimp only [su2Struct, vecAdd]; rw [ratC_conj_add, ratC_mul_add]

private theorem su2Struct_sub (m : Nat) (u v : Fin (m + 1) → RatC) :
    su2Struct m (vecSub u v) = vecSub (su2Struct m u) (su2Struct m v) := by
  funext k; dsimp only [su2Struct, vecSub]; rw [ratC_conj_sub, ratC_mul_sub]

private theorem su2Struct_smul_I (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (vecSmul ratCI v) = vecSmul (ratCMul (ratCOfInt (-1)) ratCI) (su2Struct m v) := by
  funext k
  dsimp only [su2Struct, vecSmul]
  rw [ratC_conj_mul, ratC_conj_I, ← ratC_mul_assoc, ratC_mul_comm _ (ratCMul (ratCOfInt (-1)) ratCI),
      ratC_mul_assoc]

private theorem su2Struct_sl2H (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (sl2H m v) = vecSmul (ratCOfInt (-1)) (sl2H m (su2Struct m v)) := by
  funext k
  dsimp only [su2Struct, sl2H, vecSmul]
  rw [ratC_conj_mul, ratC_conj_int, ratC_int_mul_assoc, ratC_int_mul_assoc, ratC_int_mul_assoc]
  have h1 : sl2Weight m ⟨m - k.val, Nat.lt_succ_of_le (Nat.sub_le m k.val)⟩ = -sl2Weight m k := by
    dsimp only [sl2Weight]; have := k.isLt; omega
  rw [h1]
  have h2 : (if k.val % 2 = 0 then (1 : Int) else -1) * -sl2Weight m k =
      (-1 : Int) * sl2Weight m k * (if k.val % 2 = 0 then (1 : Int) else -1) := by
    if h : k.val % 2 = 0 then
      rw [if_pos h]; omega
    else
      rw [if_neg h]; omega
  rw [h2]

private theorem su2Struct_sl2E (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (sl2E m v) = vecSmul (ratCOfInt (-1)) (sl2F m (su2Struct m v)) := by
  funext k
  dsimp only [su2Struct, sl2E, sl2F, vecSmul]
  if hk : 0 < k.val then
    have hlt : m - k.val < m := by have := k.isLt; omega
    rw [dif_pos hlt, dif_pos hk]
    rw [ratC_conj_mul, ratC_conj_int, ratC_int_mul_assoc, ratC_int_mul_assoc, ratC_int_mul_assoc]
    have hidx : (⟨m - k.val + 1, Nat.succ_lt_succ hlt⟩ : Fin (m + 1)) =
        ⟨m - (k.val - 1), Nat.lt_succ_of_le (Nat.sub_le m (k.val - 1))⟩ := by
      apply Fin.ext; dsimp only; have := k.isLt; omega
    rw [hidx]
    have hcoeff :
        (if k.val % 2 = 0 then (1 : Int) else -1) * ((m - k.val + 1 : Nat) : Int) =
        (-1 : Int) * ((m - k.val + 1 : Nat) : Int) *
          (if (k.val - 1) % 2 = 0 then (1 : Int) else -1) := by
      cases Nat.mod_two_eq_zero_or_one k.val with
      | inl h =>
        have hprev : ¬ (k.val - 1) % 2 = 0 := by omega
        rw [if_pos h, if_neg hprev]; omega
      | inr h =>
        have hne : ¬ k.val % 2 = 0 := by omega
        have hprev : (k.val - 1) % 2 = 0 := by omega
        rw [if_neg hne, if_pos hprev]; omega
    rw [hcoeff]
  else
    have hnot : ¬ (m - k.val < m) := by omega
    rw [dif_neg hnot, dif_neg hk, ratC_conj_int, ratC_mul_zero, ratC_mul_zero]

private theorem su2Struct_sl2F (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (sl2F m v) = vecSmul (ratCOfInt (-1)) (sl2E m (su2Struct m v)) := by
  funext k
  dsimp only [su2Struct, sl2E, sl2F, vecSmul]
  if hk : k.val < m then
    have hgt : 0 < m - k.val := by omega
    rw [dif_pos hgt, dif_pos hk]
    rw [ratC_conj_mul, ratC_conj_int, ratC_int_mul_assoc, ratC_int_mul_assoc, ratC_int_mul_assoc]
    have hidx : (⟨m - k.val - 1, Nat.lt_trans (Nat.sub_lt hgt Nat.zero_lt_one)
          (Nat.lt_succ_of_le (Nat.sub_le m k.val))⟩ : Fin (m + 1)) =
        ⟨m - (k.val + 1), Nat.lt_succ_of_le (Nat.sub_le m (k.val + 1))⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hidx]
    have hcoeff :
        (if k.val % 2 = 0 then (1 : Int) else -1) * ((m - (m - k.val) + 1 : Nat) : Int) =
        (-1 : Int) * ((k.val + 1 : Nat) : Int) *
          (if (k.val + 1) % 2 = 0 then (1 : Int) else -1) := by
      have hlen : ((m - (m - k.val) + 1 : Nat) : Int) = ((k.val + 1 : Nat) : Int) := by omega
      rw [hlen]
      cases Nat.mod_two_eq_zero_or_one k.val with
      | inl h =>
        have hnext : ¬ (k.val + 1) % 2 = 0 := by omega
        rw [if_pos h, if_neg hnext]; omega
      | inr h =>
        have hne : ¬ k.val % 2 = 0 := by omega
        have hnext : (k.val + 1) % 2 = 0 := by omega
        rw [if_neg hne, if_pos hnext]; omega
    rw [hcoeff]
  else
    have hnot : ¬ (0 < m - k.val) := by have := k.isLt; omega
    rw [dif_neg hnot, dif_neg hk, ratC_conj_int, ratC_mul_zero, ratC_mul_zero]

private theorem su2Struct_commutes_su2 (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (su2X1 m v) = su2X1 m (su2Struct m v) ∧
    su2Struct m (su2X2 m v) = su2X2 m (su2Struct m v) ∧
    su2Struct m (su2X3 m v) = su2X3 m (su2Struct m v) := by
  have hnegI : ratCMul (ratCMul (ratCOfInt (-1)) ratCI) (ratCOfInt (-1)) = ratCI := by
    rw [ratC_mul_comm (ratCMul (ratCOfInt (-1)) ratCI), ← ratC_mul_assoc]
    have h1 : ratCMul (ratCOfInt (-1)) (ratCOfInt (-1)) = ratCOfInt 1 := by
      apply ratC_ext <;> dsimp only [ratCMul, ratCOfInt]
      · change (-1 : Rat) * (-1 : Rat) - 0 * 0 = 1
        rw [Rat.zero_mul, rat_sub_zero, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
      · change (-1 : Rat) * 0 + 0 * (-1 : Rat) = 0
        rw [Rat.mul_zero, Rat.zero_mul, Rat.zero_add]
    rw [h1, ratC_one_mul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [su2X1]
    rw [su2Struct_smul_I, su2Struct_add, su2Struct_sl2E, su2Struct_sl2F,
        ← vecSmul_add, vecSmul_smul, hnegI, vecAdd_comm]
  · dsimp only [su2X2]
    rw [su2Struct_sub, su2Struct_sl2F, su2Struct_sl2E, ← vecSmul_sub, vecNeg_sub]
  · dsimp only [su2X3]
    rw [su2Struct_smul_I, su2Struct_sl2H, vecSmul_smul, hnegI]

private theorem su2Struct_sq_even (r : Nat) (v : Fin (2 * r + 1) → RatC) :
    su2Struct (2 * r) (su2Struct (2 * r) v) = v := by
  funext k
  dsimp only [su2Struct]
  rw [ratC_conj_mul, ratC_conj_int, ratC_conj_conj, ratC_int_mul_assoc]
  have hidx : (⟨2 * r - (2 * r - k.val), Nat.lt_succ_of_le (Nat.sub_le (2 * r) (2 * r - k.val))⟩ :
      Fin (2 * r + 1)) = k := by
    apply Fin.ext; dsimp only; have := k.isLt; omega
  rw [hidx]
  have hsign :
      (if k.val % 2 = 0 then (1 : Int) else -1) *
      (if (2 * r - k.val) % 2 = 0 then (1 : Int) else -1) = 1 := by
    have := k.isLt
    cases Nat.mod_two_eq_zero_or_one k.val with
    | inl h =>
      have h2 : (2 * r - k.val) % 2 = 0 := by omega
      rw [if_pos h, if_pos h2]; decide
    | inr h =>
      have hne : ¬ k.val % 2 = 0 := by omega
      have h2 : ¬ (2 * r - k.val) % 2 = 0 := by omega
      rw [if_neg hne, if_neg h2]; decide
  rw [hsign, ratC_one_mul]

private theorem su2Struct_sq_odd (r : Nat) (v : Fin (2 * r + 1 + 1) → RatC) :
    su2Struct (2 * r + 1) (su2Struct (2 * r + 1) v) = vecSmul (ratCOfInt (-1)) v ∧
    (su2Struct (2 * r + 1) v = v → ∀ k : Fin (2 * r + 1 + 1), v k = ratCOfInt 0) := by
  have hsq : su2Struct (2 * r + 1) (su2Struct (2 * r + 1) v) = vecSmul (ratCOfInt (-1)) v := by
    funext k
    dsimp only [su2Struct, vecSmul]
    rw [ratC_conj_mul, ratC_conj_int, ratC_conj_conj, ratC_int_mul_assoc]
    have hidx : (⟨2 * r + 1 - (2 * r + 1 - k.val),
          Nat.lt_succ_of_le (Nat.sub_le (2 * r + 1) (2 * r + 1 - k.val))⟩ :
        Fin (2 * r + 1 + 1)) = k := by
      apply Fin.ext; dsimp only; have := k.isLt; omega
    rw [hidx]
    have hsign :
        (if k.val % 2 = 0 then (1 : Int) else -1) *
        (if (2 * r + 1 - k.val) % 2 = 0 then (1 : Int) else -1) = -1 := by
      have := k.isLt
      cases Nat.mod_two_eq_zero_or_one k.val with
      | inl h =>
        have h2 : ¬ (2 * r + 1 - k.val) % 2 = 0 := by omega
        rw [if_pos h, if_neg h2]; decide
      | inr h =>
        have hne : ¬ k.val % 2 = 0 := by omega
        have h2 : (2 * r + 1 - k.val) % 2 = 0 := by omega
        rw [if_neg hne, if_pos h2]; decide
    rw [hsign]
  refine ⟨hsq, fun hfix k => ?_⟩
  have h1 : vecSmul (ratCOfInt (-1)) v = v := by
    rw [← hsq, hfix, hfix]
  exact ratC_eq_zero_of_neg_eq (congrFun h1 k)

/-! ### Section 4: Part 3 — Exact Real Weyl Character Formulas -/

private theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => h i.castSucc), h ⟨n', Nat.lt_succ_self n'⟩]

private theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => dsimp only [finSumInt]; rw [Int.mul_zero]
  | succ n' ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc), ← Int.mul_add]

private theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction n with
  | zero => dsimp only [finSumInt]; rw [Int.zero_mul]
  | succ n' ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc), ← Int.add_mul]

private theorem finSumInt_const (n : Nat) (c : Int) :
    finSumInt (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => dsimp only [finSumInt]; exact (Int.zero_mul c).symm
  | succ n' ih =>
    dsimp only [finSumInt]
    rw [ih]
    have hsucc : ((n' + 1 : Nat) : Int) = (n' : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]

private theorem finSumInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
    finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [finSumInt]
    have hz : finSumInt (fun _ : Fin n => (0 : Int)) = 0 := by
      rw [finSumInt_const, Int.mul_zero]
    exact hz.symm
  | succ m' ih =>
    dsimp only [finSumInt]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSumInt_add (fun j => finSumInt (fun i : Fin m' => f i.castSucc j))
      (fun j => f ⟨m', Nat.lt_succ_self m'⟩ j)).symm

private theorem finCount_eq_finSumInt {n : Nat} (p : Fin n → Bool) :
    (finCount p : Int) = finSumInt (fun i => if p i then (1 : Int) else 0) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finCount, finSumInt]
    rw [Int.natCast_add, ih (fun i => p i.castSucc)]
    cases p ⟨n', Nat.lt_succ_self n'⟩ <;> rfl

private theorem finCount_arith_prog (n : Nat) (a k : Int) :
    finCount (fun j : Fin n => decide (a - 2 * (j.val : Int) = k)) =
    if a - 2 * ((n : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 then 1 else 0 := by
  induction n with
  | zero =>
    dsimp only [finCount]
    have hnot : ¬ (a - 2 * (((0 : Nat) : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0) := by omega
    rw [if_neg hnot]
  | succ n' ih =>
    dsimp only [finCount]
    have hih : finCount (fun i : Fin n' => decide (a - 2 * (i.castSucc.val : Int) = k)) =
        if a - 2 * ((n' : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 then 1 else 0 := ih
    rw [hih]
    if hlast : a - 2 * (n' : Int) = k then
      have hcond_new : a - 2 * (((n' + 1 : Nat) : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 := by
        omega
      have hcond_old : ¬ (a - 2 * ((n' : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0) := by omega
      rw [if_neg hcond_old, if_pos hcond_new, if_pos (decide_eq_true hlast)]
    else
      have h0 : (if decide (a - 2 * (n' : Int) = k) = true then 1 else 0) = 0 := if_neg (by simp [hlast])
      rw [h0]
      change (if a - 2 * ((n' : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 then 1 else 0) + 0 =
        if a - 2 * (((n' + 1 : Nat) : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 then 1 else 0
      rw [Nat.add_zero]
      if hold : a - 2 * ((n' : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 then
        have hnew : a - 2 * (((n' + 1 : Nat) : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0 := by omega
        rw [if_pos hold, if_pos hnew]
      else
        have hnew : ¬ (a - 2 * (((n' + 1 : Nat) : Int) - 1) ≤ k ∧ k ≤ a ∧ (a - k) % 2 = 0) := by
          omega
        rw [if_neg hold, if_neg hnew]

private theorem weightMult_eq (m : Nat) (k : Int) :
    weightMult m k = if -(m : Int) ≤ k ∧ k ≤ (m : Int) ∧ ((m : Int) - k) % 2 = 0 then 1 else 0 := by
  dsimp only [weightMult]
  have hfun : (fun j : Fin (m + 1) => decide (sl2Weight m j = k)) =
      (fun j : Fin (m + 1) => decide ((m : Int) - 2 * (j.val : Int) = k)) := rfl
  rw [hfun, finCount_arith_prog (m + 1) (m : Int) k]
  have heq : ((m : Int) - 2 * (((m + 1 : Nat) : Int) - 1)) = -(m : Int) := by omega
  rw [heq]
  split <;> rfl

private theorem weightMult_neg (m : Nat) (k : Int) : weightMult m (-k) = weightMult m k := by
  rw [weightMult_eq, weightMult_eq]
  if h : -(m : Int) ≤ k ∧ k ≤ (m : Int) ∧ ((m : Int) - k) % 2 = 0 then
    have h' : -(m : Int) ≤ -k ∧ -k ≤ (m : Int) ∧ ((m : Int) - -k) % 2 = 0 := by omega
    rw [if_pos h, if_pos h']
  else
    have h' : ¬ (-(m : Int) ≤ -k ∧ -k ≤ (m : Int) ∧ ((m : Int) - -k) % 2 = 0) := by omega
    rw [if_neg h, if_neg h']

private theorem laurentMul_weylDenom (g : Int → Int) (k : Int) :
    laurentMul 1 weylDenom g k = g (k - 1) - g (k + 1) := by
  dsimp only [laurentMul, finSumInt, weylDenom]
  change (0 + (((if (0 : Int) - 1 = 1 then (1 : Int) else 0) -
                (if (0 : Int) - 1 = -1 then 1 else 0)) * g (k - (0 - 1))) +
              (((if (1 : Int) - 1 = 1 then (1 : Int) else 0) -
                (if (1 : Int) - 1 = -1 then 1 else 0)) * g (k - (1 - 1)))) +
              (((if (2 : Int) - 1 = 1 then (1 : Int) else 0) -
                (if (2 : Int) - 1 = -1 then 1 else 0)) * g (k - (2 - 1))) =
    g (k - 1) - g (k + 1)
  have hk1 : k - ((0 : Int) - 1) = k + 1 := by omega
  have hk2 : k - ((2 : Int) - 1) = k - 1 := by omega
  have hc0 : ((if (0 : Int) - 1 = 1 then (1 : Int) else 0) -
              (if (0 : Int) - 1 = -1 then 1 else 0)) = -1 := by decide
  have hc1 : ((if (1 : Int) - 1 = 1 then (1 : Int) else 0) -
              (if (1 : Int) - 1 = -1 then 1 else 0)) = 0 := by decide
  have hc2 : ((if (2 : Int) - 1 = 1 then (1 : Int) else 0) -
              (if (2 : Int) - 1 = -1 then 1 else 0)) = 1 := by decide
  rw [hk1, hk2, hc0, hc1, hc2]
  omega

private theorem weyl_char_formula (m : Nat) (k : Int) :
    laurentMul 1 weylDenom (weightMult m) k = weylNum m k := by
  rw [laurentMul_weylDenom, weightMult_eq, weightMult_eq]
  dsimp only [weylNum]
  if hL : -(m : Int) ≤ k - 1 ∧ k - 1 ≤ (m : Int) ∧ ((m : Int) - (k - 1)) % 2 = 0 then
    rw [if_pos hL]
    if hR : -(m : Int) ≤ k + 1 ∧ k + 1 ≤ (m : Int) ∧ ((m : Int) - (k + 1)) % 2 = 0 then
      rw [if_pos hR]
      have hne1 : k ≠ (m : Int) + 1 := by omega
      have hne2 : k ≠ -((m : Int) + 1) := by omega
      rw [if_neg hne1, if_neg hne2]; rfl
    else
      rw [if_neg hR]
      have heq1 : k = (m : Int) + 1 := by omega
      have hne2 : k ≠ -((m : Int) + 1) := by omega
      rw [if_pos heq1, if_neg hne2]
  else
    rw [if_neg hL]
    if hR : -(m : Int) ≤ k + 1 ∧ k + 1 ≤ (m : Int) ∧ ((m : Int) - (k + 1)) % 2 = 0 then
      rw [if_pos hR]
      have hne1 : k ≠ (m : Int) + 1 := by omega
      have heq2 : k = -((m : Int) + 1) := by omega
      rw [if_neg hne1, if_pos heq2]
    else
      rw [if_neg hR]
      have hne1 : k ≠ (m : Int) + 1 := by omega
      have hne2 : k ≠ -((m : Int) + 1) := by omega
      rw [if_neg hne1, if_neg hne2]

private theorem finCount_unique_shift (n : Nat) (x : Int) (B : Int) :
    finCount (fun j : Fin n => decide (x = (j.val : Int) - B)) =
    if -B ≤ x ∧ x < (n : Int) - B then 1 else 0 := by
  induction n with
  | zero =>
    dsimp only [finCount]
    have hnot : ¬ (-B ≤ x ∧ x < ((0 : Nat) : Int) - B) := by omega
    rw [if_neg hnot]
  | succ n' ih =>
    dsimp only [finCount]
    have hih : finCount (fun i : Fin n' => decide (x = (i.castSucc.val : Int) - B)) =
        if -B ≤ x ∧ x < (n' : Int) - B then 1 else 0 := ih
    rw [hih]
    if hlast : x = (n' : Int) - B then
      have hold : ¬ (-B ≤ x ∧ x < (n' : Int) - B) := by omega
      have hnew : -B ≤ x ∧ x < ((n' + 1 : Nat) : Int) - B := by omega
      rw [if_neg hold, if_pos hnew, if_pos (decide_eq_true hlast)]
    else
      have h0 : (if decide (x = (n' : Int) - B) = true then 1 else 0) = 0 := if_neg (by simp [hlast])
      rw [h0]
      change (if -B ≤ x ∧ x < (n' : Int) - B then 1 else 0) + 0 =
        if -B ≤ x ∧ x < ((n' + 1 : Nat) : Int) - B then 1 else 0
      rw [Nat.add_zero]
      if hold : -B ≤ x ∧ x < (n' : Int) - B then
        have hnew : -B ≤ x ∧ x < ((n' + 1 : Nat) : Int) - B := by omega
        rw [if_pos hold, if_pos hnew]
      else
        have hnew : ¬ (-B ≤ x ∧ x < ((n' + 1 : Nat) : Int) - B) := by omega
        rw [if_neg hold, if_neg hnew]

private theorem evalOne_weightMult (B m : Nat) (h : m ≤ B) :
    evalOne B (weightMult m) = (m : Int) + 1 := by
  dsimp only [evalOne, weightMult]
  calc
    finSumInt (fun j : Fin (2 * B + 1) =>
        (finCount (fun i : Fin (m + 1) => decide (sl2Weight m i = (j.val : Int) - (B : Int))) : Int))
      = finSumInt (fun j : Fin (2 * B + 1) =>
          finSumInt (fun i : Fin (m + 1) =>
            if decide (sl2Weight m i = (j.val : Int) - (B : Int)) then (1 : Int) else 0)) :=
        finSumInt_congr (fun j => finCount_eq_finSumInt _)
    _ = finSumInt (fun i : Fin (m + 1) =>
          finSumInt (fun j : Fin (2 * B + 1) =>
            if decide (sl2Weight m i = (j.val : Int) - (B : Int)) then (1 : Int) else 0)) :=
        finSumInt_swap _
    _ = finSumInt (fun i : Fin (m + 1) =>
          (finCount (fun j : Fin (2 * B + 1) =>
            decide (sl2Weight m i = (j.val : Int) - (B : Int))) : Int)) :=
        finSumInt_congr (fun i => (finCount_eq_finSumInt _).symm)
    _ = finSumInt (fun _ : Fin (m + 1) => (1 : Int)) := by
        apply finSumInt_congr
        intro i
        rw [finCount_unique_shift (2 * B + 1) (sl2Weight m i) (B : Int)]
        have hin : -(B : Int) ≤ sl2Weight m i ∧ sl2Weight m i < ((2 * B + 1 : Nat) : Int) - (B : Int) := by
          dsimp only [sl2Weight]; have := i.isLt; omega
        rw [if_pos hin]
        rfl
    _ = (m : Int) + 1 := by
        rw [finSumInt_const, Int.mul_one]
        omega

private theorem selfConjRealChar_laws (m : Nat) :
    evalOne m (selfConjRealChar .realType m) = (m : Int) + 1 ∧
    (∀ k : Int, laurentMul 1 weylDenom (selfConjRealChar .realType m) k = weylNum m k) ∧
    evalOne m (selfConjRealChar .quaternionicType m) = 2 * ((m : Int) + 1) ∧
    (∀ k : Int, laurentMul 1 weylDenom (selfConjRealChar .quaternionicType m) k = 2 * weylNum m k) := by
  refine ⟨evalOne_weightMult m m (Nat.le_refl m), weyl_char_formula m, ?_, ?_⟩
  · dsimp only [evalOne, selfConjRealChar]
    rw [finSumInt_mul_left 2]
    change 2 * evalOne m (weightMult m) = 2 * ((m : Int) + 1)
    rw [evalOne_weightMult m m (Nat.le_refl m)]
  · intro k
    rw [laurentMul_weylDenom]
    dsimp only [selfConjRealChar]
    rw [← Int.mul_sub, ← laurentMul_weylDenom, weyl_char_formula m k]

private theorem complexPairChar_laws (a b : Nat) :
    (∀ k1 k2 : Int, complexPairChar a b k1 k2 = complexPairChar a b k2 k1) ∧
    (a ≠ b → ∃ k1 k2 : Int,
      weightMult a k1 * weightMult b k2 ≠ weightMult b k1 * weightMult a k2) ∧
    evalOne2D (Nat.max a b) (complexPairChar a b) = 2 * (((a : Int) + 1) * ((b : Int) + 1)) ∧
    (∀ k1 k2 : Int,
      laurentMul2D 1 weylDenom weylDenom (complexPairChar a b) k1 k2 =
      weylNum a k1 * weylNum b k2 + weylNum b k1 * weylNum a k2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k1 k2
    dsimp only [complexPairChar]
    rw [Int.mul_comm (weightMult a k1), Int.mul_comm (weightMult b k1), Int.add_comm]
  · intro hne
    if hlt : b < a then
      refine ⟨(a : Int), (b : Int), ?_⟩
      rw [weightMult_eq a (a : Int), weightMult_eq b (b : Int), weightMult_eq b (a : Int)]
      have ha : -(a : Int) ≤ (a : Int) ∧ (a : Int) ≤ (a : Int) ∧ ((a : Int) - (a : Int)) % 2 = 0 := by omega
      have hb : -(b : Int) ≤ (b : Int) ∧ (b : Int) ≤ (b : Int) ∧ ((b : Int) - (b : Int)) % 2 = 0 := by omega
      have hba : ¬ (-(b : Int) ≤ (a : Int) ∧ (a : Int) ≤ (b : Int) ∧ ((b : Int) - (a : Int)) % 2 = 0) := by omega
      rw [if_pos ha, if_pos hb, if_neg hba, Int.one_mul, Int.zero_mul]
      decide
    else
      have hgt : a < b := by omega
      refine ⟨(b : Int), (a : Int), ?_⟩
      rw [weightMult_eq a (b : Int), weightMult_eq b (b : Int), weightMult_eq a (a : Int)]
      have ha : -(a : Int) ≤ (a : Int) ∧ (a : Int) ≤ (a : Int) ∧ ((a : Int) - (a : Int)) % 2 = 0 := by omega
      have hb : -(b : Int) ≤ (b : Int) ∧ (b : Int) ≤ (b : Int) ∧ ((b : Int) - (b : Int)) % 2 = 0 := by omega
      have hab : ¬ (-(a : Int) ≤ (b : Int) ∧ (b : Int) ≤ (a : Int) ∧ ((a : Int) - (b : Int)) % 2 = 0) := by omega
      rw [if_neg hab, if_pos hb, if_pos ha, Int.zero_mul, Int.one_mul]
      decide
  · dsimp only [evalOne2D, complexPairChar]
    let B := Nat.max a b
    have haB : a ≤ B := Nat.le_max_left a b
    have hbB : b ≤ B := Nat.le_max_right a b
    calc
      finSumInt (fun j1 : Fin (2 * B + 1) =>
          finSumInt (fun j2 : Fin (2 * B + 1) =>
            weightMult a ((j1.val : Int) - (B : Int)) * weightMult b ((j2.val : Int) - (B : Int)) +
            weightMult b ((j1.val : Int) - (B : Int)) * weightMult a ((j2.val : Int) - (B : Int))))
        = finSumInt (fun j1 : Fin (2 * B + 1) =>
            weightMult a ((j1.val : Int) - (B : Int)) * evalOne B (weightMult b) +
            weightMult b ((j1.val : Int) - (B : Int)) * evalOne B (weightMult a)) := by
          apply finSumInt_congr
          intro j1
          rw [finSumInt_add, finSumInt_mul_left, finSumInt_mul_left]
          rfl
      _ = evalOne B (weightMult a) * evalOne B (weightMult b) +
          evalOne B (weightMult b) * evalOne B (weightMult a) := by
          rw [finSumInt_add, finSumInt_mul_right, finSumInt_mul_right]
          rfl
      _ = ((a : Int) + 1) * ((b : Int) + 1) + ((b : Int) + 1) * ((a : Int) + 1) := by
          rw [evalOne_weightMult B a haB, evalOne_weightMult B b hbB]
      _ = 2 * (((a : Int) + 1) * ((b : Int) + 1)) := by
          rw [Int.mul_comm ((b : Int) + 1) ((a : Int) + 1)]
          omega
  · intro k1 k2
    dsimp only [laurentMul2D, complexPairChar]
    have hfactor : ∀ (p q : Int → Int),
        finSumInt (fun j1 : Fin (2 * 1 + 1) =>
          finSumInt (fun j2 : Fin (2 * 1 + 1) =>
            weylDenom ((j1.val : Int) - (1 : Nat)) * weylDenom ((j2.val : Int) - (1 : Nat)) *
              (p (k1 - ((j1.val : Int) - (1 : Nat))) * q (k2 - ((j2.val : Int) - (1 : Nat)))))) =
        laurentMul 1 weylDenom p k1 * laurentMul 1 weylDenom q k2 := by
      intro p q
      calc
        _ = finSumInt (fun j1 : Fin (2 * 1 + 1) =>
              finSumInt (fun j2 : Fin (2 * 1 + 1) =>
                (weylDenom ((j1.val : Int) - (1 : Nat)) * p (k1 - ((j1.val : Int) - (1 : Nat)))) *
                (weylDenom ((j2.val : Int) - (1 : Nat)) * q (k2 - ((j2.val : Int) - (1 : Nat)))))) := by
          apply finSumInt_congr; intro j1; apply finSumInt_congr; intro j2
          rw [Int.mul_assoc (weylDenom ((j1.val : Int) - (1 : Nat))),
              Int.mul_assoc (weylDenom ((j1.val : Int) - (1 : Nat)))]
          apply congrArg (weylDenom ((j1.val : Int) - (1 : Nat)) * ·)
          rw [← Int.mul_assoc (weylDenom ((j2.val : Int) - (1 : Nat))),
              Int.mul_comm (weylDenom ((j2.val : Int) - (1 : Nat))) (p (k1 - ((j1.val : Int) - (1 : Nat)))),
              Int.mul_assoc]
        _ = finSumInt (fun j1 : Fin (2 * 1 + 1) =>
              (weylDenom ((j1.val : Int) - (1 : Nat)) * p (k1 - ((j1.val : Int) - (1 : Nat)))) *
              laurentMul 1 weylDenom q k2) := by
          apply finSumInt_congr; intro j1
          rw [finSumInt_mul_left]
          rfl
        _ = laurentMul 1 weylDenom p k1 * laurentMul 1 weylDenom q k2 := by
          rw [finSumInt_mul_right]
          rfl
    calc
      finSumInt (fun j1 : Fin (2 * 1 + 1) =>
          finSumInt (fun j2 : Fin (2 * 1 + 1) =>
            weylDenom ((j1.val : Int) - (1 : Nat)) * weylDenom ((j2.val : Int) - (1 : Nat)) *
              (weightMult a (k1 - ((j1.val : Int) - (1 : Nat))) *
               weightMult b (k2 - ((j2.val : Int) - (1 : Nat))) +
               weightMult b (k1 - ((j1.val : Int) - (1 : Nat))) *
               weightMult a (k2 - ((j2.val : Int) - (1 : Nat))))))
        = finSumInt (fun j1 : Fin (2 * 1 + 1) =>
            finSumInt (fun j2 : Fin (2 * 1 + 1) =>
              weylDenom ((j1.val : Int) - (1 : Nat)) * weylDenom ((j2.val : Int) - (1 : Nat)) *
                (weightMult a (k1 - ((j1.val : Int) - (1 : Nat))) *
                 weightMult b (k2 - ((j2.val : Int) - (1 : Nat))))) +
            finSumInt (fun j2 : Fin (2 * 1 + 1) =>
              weylDenom ((j1.val : Int) - (1 : Nat)) * weylDenom ((j2.val : Int) - (1 : Nat)) *
                (weightMult b (k1 - ((j1.val : Int) - (1 : Nat))) *
                 weightMult a (k2 - ((j2.val : Int) - (1 : Nat)))))) := by
          apply finSumInt_congr; intro j1
          rw [← finSumInt_add]
          apply finSumInt_congr; intro j2
          exact Int.mul_add _ _ _
      _ = laurentMul 1 weylDenom (weightMult a) k1 * laurentMul 1 weylDenom (weightMult b) k2 +
          laurentMul 1 weylDenom (weightMult b) k1 * laurentMul 1 weylDenom (weightMult a) k2 := by
          rw [finSumInt_add, hfactor (weightMult a) (weightMult b), hfactor (weightMult b) (weightMult a)]
      _ = weylNum a k1 * weylNum b k2 + weylNum b k1 * weylNum a k2 := by
          rw [weyl_char_formula a k1, weyl_char_formula b k2,
              weyl_char_formula b k1, weyl_char_formula a k2]

end OMA.P_mo_402619

theorem OMA.solution : type_of% @OMA.S_mo_402619.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m v
    have hsu := OMA.P_mo_402619.su2_brackets m v
    exact ⟨OMA.P_mo_402619.sl2H_E_bracket m v,
           OMA.P_mo_402619.sl2H_F_bracket m v,
           OMA.P_mo_402619.sl2E_F_bracket m v,
           hsu.1, hsu.2.1, hsu.2.2⟩
  · exact ⟨OMA.P_mo_402619.splitConj_laws,
           OMA.P_mo_402619.su2Struct_commutes_su2,
           OMA.P_mo_402619.su2Struct_sq_even,
           OMA.P_mo_402619.su2Struct_sq_odd⟩
  · refine ⟨fun m => ⟨OMA.P_mo_402619.weightMult_neg m,
                      OMA.P_mo_402619.evalOne_weightMult m m (Nat.le_refl m),
                      OMA.P_mo_402619.weyl_char_formula m⟩,
            OMA.P_mo_402619.selfConjRealChar_laws,
            OMA.P_mo_402619.complexPairChar_laws⟩
