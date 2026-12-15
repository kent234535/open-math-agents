import OMAStatements.S_mo_337275

namespace OMA.P_mo_337275

open OMA.S_mo_337275

/-! ## Rational Algebra, Numeral, and Order Helpers -/

private theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [← Rat.not_le] at hbc ⊢
  intro hca
  exact hbc (Rat.le_trans hca hab)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [← Rat.not_le] at hab ⊢
  intro hca
  exact hab (Rat.le_trans hbc hca)

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  rat_lt_of_lt_of_le hab (Rat.le_of_lt hbc)

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

private theorem rat_add_lt_add {a b c d : Rat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  rat_lt_trans ((Rat.add_lt_add_right (c := c)).mpr h1) ((Rat.add_lt_add_left (c := b)).mpr h2)

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]; exact Rat.add_zero a

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_neg_add (a b : Rat) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [Rat.add_assoc, ← Rat.add_assoc b (-a), Rat.add_comm b (-a),
        Rat.add_assoc (-a), Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel]
  calc -(a + b) = -(a + b) + 0 := (Rat.add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := by rw [← Rat.add_assoc]
    _ = 0 + (-a + -b) := by rw [Rat.neg_add_cancel]
    _ = -a + -b := Rat.zero_add _

private theorem rat_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, rat_neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem rat_mul_le_mul_of_nonneg_left {c a b : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rw [Rat.le_iff_sub_nonneg] at hab ⊢
  rw [← rat_mul_sub]
  exact Rat.mul_nonneg hc hab

private theorem rat_mul_lt_mul_of_pos_left {c a b : Rat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have hpos : 0 < b - a := by
    have h := (Rat.add_lt_add_right (c := -a)).mpr hab
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
    exact h
  have hmul : 0 < c * (b - a) := Rat.mul_pos hc hpos
  rw [rat_mul_sub] at hmul
  have h2 := (Rat.add_lt_add_right (c := c * a)).mpr hmul
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h2
  exact h2

private theorem rat_le_of_mul_pos_le {c a b : Rat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  rw [← Rat.not_lt]
  intro hba
  have hlt := rat_mul_lt_mul_of_pos_left hc hba
  exact (Rat.not_le.mpr hlt) h

private theorem rat_lt_of_mul_pos_lt {c a b : Rat} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  rw [← Rat.not_le]
  intro hba
  have hle := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hc) hba
  exact (Rat.not_le.mpr h) hle

private theorem rat_eq_of_mul_pos_eq {c a b : Rat} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  Rat.le_antisymm
    (rat_le_of_mul_pos_le hc (h ▸ Rat.le_refl))
    (rat_le_of_mul_pos_le hc (h ▸ Rat.le_refl))

private theorem rat_lt_of_add_nonneg_lt {a b c : Rat} (hb : 0 ≤ b) (h : a + b < c) : a < c := by
  have h1 : a ≤ a + b := by
    have := (Rat.add_le_add_left (c := a)).mpr hb
    rw [Rat.add_zero] at this
    exact this
  exact rat_lt_of_le_of_lt h1 h

private theorem rat_eq_zero_of_mul_pos_le_zero {c a : Rat} (hc : 0 < c) (ha0 : 0 ≤ a)
    (h : c * a ≤ 0) : a = 0 := by
  have hle : a ≤ 0 := rat_le_of_mul_pos_le hc (by rw [Rat.mul_zero]; exact h)
  exact Rat.le_antisymm hle ha0

/-! ### Exact Rational Numeral Lemmas -/

private theorem r2_eq : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
private theorem r4_eq_2_2 : (4 : Rat) = 2 * 2 := Rat.intCast_mul 2 2
private theorem r4_eq_2_add_2 : (4 : Rat) = 2 + 2 := Rat.intCast_add 2 2
private theorem r8_eq_2_4 : (8 : Rat) = 2 * 4 := Rat.intCast_mul 2 4
private theorem r8_eq_4_4 : (8 : Rat) = 4 + 4 := Rat.intCast_add 4 4
private theorem r16_eq_4_4 : (16 : Rat) = 4 * 4 := Rat.intCast_mul 4 4

private theorem r2_mul_half : (2 : Rat) * ((1 : Rat) / 2) = 1 := by
  change (2 : Rat) * (1 * (2 : Rat)⁻¹) = 1
  rw [Rat.one_mul, Rat.mul_inv_cancel (2 : Rat) (by decide)]

private theorem r4_mul_qtr : (4 : Rat) * ((1 : Rat) / 4) = 1 := by
  change (4 : Rat) * (1 * (4 : Rat)⁻¹) = 1
  rw [Rat.one_mul, Rat.mul_inv_cancel (4 : Rat) (by decide)]

private theorem r4_mul_3qtr : (4 : Rat) * ((3 : Rat) / 4) = 3 := by
  change (4 : Rat) * (3 * (4 : Rat)⁻¹) = 3
  rw [Rat.mul_comm 3, ← Rat.mul_assoc, Rat.mul_inv_cancel (4 : Rat) (by decide), Rat.one_mul]

private theorem r16_mul_sxt : (16 : Rat) * ((1 : Rat) / 16) = 1 := by
  change (16 : Rat) * (1 * (16 : Rat)⁻¹) = 1
  rw [Rat.one_mul, Rat.mul_inv_cancel (16 : Rat) (by decide)]

private theorem r2_mul_qtr : (2 : Rat) * ((1 : Rat) / 4) = (1 : Rat) / 2 := by
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 2)
  rw [← Rat.mul_assoc, ← r4_eq_2_2, r4_mul_qtr, r2_mul_half]

private theorem rqtr_add_qtr : (1 : Rat) / 4 + (1 : Rat) / 4 = (1 : Rat) / 2 := by
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 2)
  rw [Rat.mul_add, r2_mul_qtr, r2_mul_half]
  have : (1 : Rat) / 2 + (1 : Rat) / 2 = 2 * ((1 : Rat) / 2) := by
    rw [r2_eq, Rat.add_mul, Rat.one_mul]
  rw [this, r2_mul_half]

private theorem rnqtr_add_nqtr : -((1 : Rat) / 4) + -((1 : Rat) / 4) = -((1 : Rat) / 2) := by
  rw [← rat_neg_add, rqtr_add_qtr]

private theorem r2_mul_nqtr : (2 : Rat) * -((1 : Rat) / 4) = -((1 : Rat) / 2) := by
  rw [Rat.mul_neg, r2_mul_qtr]

private theorem rqtr_sq : ((1 : Rat) / 4) * ((1 : Rat) / 4) = (1 : Rat) / 16 := by
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 16)
  rw [r16_mul_sxt, r16_eq_4_4]
  calc (4 * 4) * (((1 : Rat) / 4) * ((1 : Rat) / 4))
      = (4 * ((1 : Rat) / 4)) * (4 * ((1 : Rat) / 4)) := by
          simp only [Rat.mul_assoc, rat_mul_left_comm]
    _ = 1 * 1 := by rw [r4_mul_qtr]
    _ = 1 := Rat.one_mul 1

private theorem r_half_pos : (0 : Rat) < (1 : Rat) / 2 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
  rw [Rat.mul_zero, r2_mul_half]; decide

private theorem r_qtr_pos : (0 : Rat) < (1 : Rat) / 4 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 4)
  rw [Rat.mul_zero, r4_mul_qtr]; decide

private theorem r_sxt_pos : (0 : Rat) < (1 : Rat) / 16 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 16)
  rw [Rat.mul_zero, r16_mul_sxt]; decide

private theorem r_half_lt_one : (1 : Rat) / 2 < 1 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
  rw [r2_mul_half, Rat.mul_one]; decide

private theorem r_qtr_lt_one : (1 : Rat) / 4 < 1 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 4)
  rw [r4_mul_qtr, Rat.mul_one]; decide

private theorem r_3qtr_nonneg : (0 : Rat) ≤ (3 : Rat) / 4 := by
  apply rat_le_of_mul_pos_le (by decide : (0 : Rat) < 4)
  rw [Rat.mul_zero, r4_mul_3qtr]; decide

private theorem r_3qtr_lt_one : (3 : Rat) / 4 < 1 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 4)
  rw [r4_mul_3qtr, Rat.mul_one]; decide

private theorem r_nhalf_lt_zero : -((1 : Rat) / 2) < 0 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
  rw [Rat.mul_neg, r2_mul_half, Rat.mul_zero]; decide

private theorem r_neg1_lt_nhalf : (-1 : Rat) < -((1 : Rat) / 2) := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
  rw [Rat.mul_neg, Rat.mul_neg, Rat.mul_one, r2_mul_half]; decide

private theorem r_neg1_le_nqtr : (-1 : Rat) ≤ -((1 : Rat) / 4) := by
  apply rat_le_of_mul_pos_le (by decide : (0 : Rat) < 4)
  rw [Rat.mul_neg, Rat.mul_neg, Rat.mul_one, r4_mul_qtr]; decide

private theorem r_one_add_qtr_lt_two : (1 : Rat) + (1 : Rat) / 4 < 2 := by
  apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 4)
  rw [Rat.mul_add, Rat.mul_one, r4_mul_qtr]
  have h1 : (4 : Rat) + 1 = 5 := (Rat.intCast_add 4 1).symm
  have h2 : (4 : Rat) * 2 = 8 := (Rat.intCast_mul 4 2).symm
  rw [h1, h2]; decide

private theorem r_nhalf_add_one : -((1 : Rat) / 2) + 1 = (1 : Rat) / 2 := by
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 2)
  rw [Rat.mul_add, Rat.mul_neg, r2_mul_half, Rat.mul_one]
  exact (Rat.intCast_add (-1) 2).symm

private theorem r_half_add_neg1 : (1 : Rat) / 2 + -1 = -((1 : Rat) / 2) := by
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 2)
  rw [Rat.mul_add, Rat.mul_neg, Rat.mul_neg, r2_mul_half, Rat.mul_one]
  exact (Rat.intCast_add 1 (-2)).symm

private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := (Rat.add_le_add_right (c := -a)).mpr h
      rw [Rat.zero_add, Rat.add_neg_cancel] at this
      exact this
    have hsq : (-a) * (-a) = a * a := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← hsq]
    exact Rat.mul_nonneg hn hn

private theorem rat_sq_eq_zero_iff (a : Rat) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · exfalso
      rcases Rat.le_total (a := 0) (b := a) with h0 | h0
      · have hpos : 0 < a := by
          rw [← Rat.not_le]
          intro hle
          exact ha (Rat.le_antisymm hle h0)
        have hlt := Rat.mul_pos hpos hpos
        rw [h] at hlt
        exact (Rat.not_le.mpr hlt) Rat.le_refl
      · have hpos : 0 < -a := by
          rw [← Rat.not_le]
          intro hle
          have ha0 : 0 ≤ a := by
            have := (Rat.add_le_add_right (c := a)).mpr hle
            rw [Rat.neg_add_cancel, Rat.zero_add] at this
            exact this
          exact ha (Rat.le_antisymm h0 ha0)
        have hlt := Rat.mul_pos hpos hpos
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, h] at hlt
        exact (Rat.not_le.mpr hlt) Rat.le_refl
  · intro h; rw [h, Rat.mul_zero]

private theorem rat_sq_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Rat.le_trans ha hab
  have h1 : a * a ≤ a * b := rat_mul_le_mul_of_nonneg_left ha hab
  have h2 : a * b ≤ b * b := by
    rw [Rat.mul_comm a b, Rat.mul_comm b b]
    exact rat_mul_le_mul_of_nonneg_left hb hab
  exact Rat.le_trans h1 h2

private theorem rat_sq_add_le (a b : Rat) : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  rw [Rat.le_iff_sub_nonneg]
  have hid : 2 * (a * a) + 2 * (b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_sub_mul, rat_mul_sub, rat_mul_sub,
        Rat.mul_comm b a]
    have h1a : 2 * (a * a) = a * a + a * a := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
    have h1b : 2 * (b * b) = b * b + b * b := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
    rw [h1a, h1b, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        rat_neg_add, rat_neg_add, rat_neg_add, rat_neg_add, Rat.neg_neg]
    have cancel_a : a * a + a * a + -(a * a) = a * a := by
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have cancel_b : b * b + b * b + -(b * b) = b * b := by
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    calc (a * a + a * a) + (b * b + b * b) +
          ((-(a * a) + -(a * b)) + (-(a * b) + -(b * b)))
        = ((a * a + a * a) + -(a * a)) +
          (((b * b + b * b) + -(b * b)) + (-(a * b) + -(a * b))) := by
            simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = a * a + (b * b + (-(a * b) + -(a * b))) := by rw [cancel_a, cancel_b]
      _ = (a * a + -(a * b)) + (-(a * b) + b * b) := by
            simp only [Rat.add_assoc, Rat.add_comm (b * b)]
  rw [hid]
  exact rat_sq_nonneg (a - b)

private theorem rat_parallelogram_uv (u v : Rat) :
    (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u) + 2 * (v * v) := by
  have h1u : 2 * (u * u) = u * u + u * u := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
  have h1v : 2 * (v * v) = v * v + v * v := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
  rw [h1u, h1v, Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_sub_mul, rat_mul_sub, rat_mul_sub,
      Rat.mul_comm v u, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      rat_neg_add, Rat.neg_neg]
  calc (u * u + u * v) + (u * v + v * v) + ((u * u + -(u * v)) + (-(u * v) + v * v))
      = (u * u + u * u) + (v * v + v * v) +
        ((u * v + -(u * v)) + (u * v + -(u * v))) := by
          simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
    _ = (u * u + u * u) + (v * v + v * v) := by
          rw [Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]

private theorem rat_cn_eq (x y z : Rat) :
    let m := (x + y) / 2
    4 * ((z - m) * (z - m)) + (x - y) * (x - y) =
    2 * ((z - x) * (z - x)) + 2 * ((z - y) * (z - y)) := by
  intro m
  have h2m : 2 * (z - m) = (z - x) + (z - y) := by
    have h2div : 2 * ((x + y) / 2) = x + y := by
      have : (x + y) / 2 = (x + y) * (2 : Rat)⁻¹ := rfl
      rw [this, ← Rat.mul_assoc, Rat.mul_comm 2 (x + y), Rat.mul_assoc,
          Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]
    have h2z : 2 * z = z + z := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
    rw [rat_mul_sub, h2z, h2div, Rat.sub_eq_add_neg, rat_neg_add,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    simp only [Rat.add_assoc, Rat.add_left_comm]
  have h4 : 4 * ((z - m) * (z - m)) = (2 * (z - m)) * (2 * (z - m)) := by
    rw [r4_eq_2_2]
    simp only [Rat.mul_assoc, rat_mul_left_comm]
  have hxy : (x - y) * (x - y) = ((z - x) - (z - y)) * ((z - x) - (z - y)) := by
    have hdiff : (z - x) - (z - y) = -(x - y) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          rat_neg_add, Rat.neg_neg, Rat.sub_eq_add_neg, rat_neg_add, Rat.neg_neg]
      calc (z + -x) + (-z + y) = (z + -z) + (-x + y) := by
            simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = -x + y := by rw [Rat.add_neg_cancel, Rat.zero_add]
    rw [hdiff, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rw [h4, h2m, hxy]
  exact rat_parallelogram_uv (z - x) (z - y)

private theorem rat_mid_eq (x y : Rat) :
    let m := (x + y) / 2
    4 * ((x - m) * (x - m)) = (x - y) * (x - y) ∧
    4 * ((m - y) * (m - y)) = (x - y) * (x - y) := by
  intro m
  have h2div : 2 * ((x + y) / 2) = x + y := by
    have : (x + y) / 2 = (x + y) * (2 : Rat)⁻¹ := rfl
    rw [this, ← Rat.mul_assoc, Rat.mul_comm 2 (x + y), Rat.mul_assoc,
        Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]
  have h2x : 2 * x = x + x := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
  have h2y : 2 * y = y + y := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
  have h2xm : 2 * (x - m) = x - y := by
    rw [rat_mul_sub, h2x, h2div, Rat.sub_eq_add_neg, rat_neg_add, Rat.sub_eq_add_neg]
    calc (x + x) + (-x + -y) = (x + -x) + (x + -y) := by
          simp only [Rat.add_assoc, Rat.add_left_comm]
      _ = x + -y := by rw [Rat.add_neg_cancel, Rat.zero_add]
  have h2my : 2 * (m - y) = x - y := by
    rw [rat_mul_sub, h2div, h2y, Rat.sub_eq_add_neg, rat_neg_add, Rat.sub_eq_add_neg]
    calc (x + y) + (-y + -y) = (y + -y) + (x + -y) := by
          simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = x + -y := by rw [Rat.add_neg_cancel, Rat.zero_add]
  have h4a : 4 * ((x - m) * (x - m)) = (2 * (x - m)) * (2 * (x - m)) := by
    rw [r4_eq_2_2]; simp only [Rat.mul_assoc, rat_mul_left_comm]
  have h4b : 4 * ((m - y) * (m - y)) = (2 * (m - y)) * (2 * (m - y)) := by
    rw [r4_eq_2_2]; simp only [Rat.mul_assoc, rat_mul_left_comm]
  rw [h4a, h4b, h2xm, h2my]
  exact ⟨rfl, rfl⟩

/-! ## Part 1: Structural Laws of Global and Local `CAT(0)` Spaces -/

private theorem cn_midpoint_unique {X : SqMetricSpace} {x y m1 m2 : X.carrier}
    (hm2 : IsMidpoint X x y m2)
    (hcn : CNIneq X x y m1 m2) : m2 = m1 := by
  have h2cn : 2 * (4 * X.q m2 m1 + X.q x y) ≤ 2 * (2 * X.q m2 x + 2 * X.q m2 y) :=
    rat_mul_le_mul_of_nonneg_left (by decide : (0 : Rat) ≤ 2) hcn
  have hlhs : 2 * (4 * X.q m2 m1 + X.q x y) = 8 * X.q m2 m1 + 2 * X.q x y := by
    rw [Rat.mul_add, ← Rat.mul_assoc, ← r8_eq_2_4]
  have hrhs : 2 * (2 * X.q m2 x + 2 * X.q m2 y) = 4 * X.q x m2 + 4 * X.q m2 y := by
    rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, ← r4_eq_2_2, X.symm m2 x]
  rw [hlhs, hrhs, hm2.1, hm2.2] at h2cn
  have h2q : X.q x y + X.q x y = 2 * X.q x y := by rw [r2_eq, Rat.add_mul, Rat.one_mul]
  rw [h2q] at h2cn
  have h8le : 8 * X.q m2 m1 ≤ 0 := by
    have hsub := (Rat.add_le_add_right (c := -(2 * X.q x y))).mpr h2cn
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
    exact hsub
  have hq0 : X.q m2 m1 = 0 :=
    rat_eq_zero_of_mul_pos_le_zero (by decide : (0 : Rat) < 8) (X.nonneg m2 m1) h8le
  exact (X.eq_zero_iff m2 m1).mp hq0

private theorem part1_midpoint_unique (X : SqMetricSpace) (x y m1 m2 : X.carrier)
    (hcat : IsCAT0 X) (hm1 : IsMidpoint X x y m1) (hm2 : IsMidpoint X x y m2) : m1 = m2 := by
  rcases hcat x y with ⟨m0, hm0, hcn0⟩
  have h1 := cn_midpoint_unique hm1 (hcn0 m1)
  have h2 := cn_midpoint_unique hm2 (hcn0 m2)
  exact h1.trans h2.symm

private theorem part1_global_to_local (X : SqMetricSpace) (hcat : IsCAT0 X) : IsLocallyCAT0 X := by
  intro _
  refine ⟨1, fun _ => True, by decide, fun _ _ => trivial, ?_⟩
  intro x y _ _
  rcases hcat x y with ⟨m, hm, hcn⟩
  exact ⟨m, trivial, hm, fun z _ => hcn z⟩

private theorem part1_ball_convex (X : SqMetricSpace) (hloc : IsLocallyCAT0 X) :
    ∀ p : X.carrier, ∃ r : Rat, 0 < r ∧
      ∀ x y, X.q p x < r → X.q p y < r →
        ∃ m, X.q p m < r ∧ IsMidpoint X x y m ∧
          (∀ z, X.q p z < r → CNIneq X x y m z) ∧
          (∀ m', X.q p m' < r → IsMidpoint X x y m' → m' = m) := by
  intro p
  rcases hloc p with ⟨r, U, hr, hball, hconv⟩
  refine ⟨r, hr, fun x y hx hy => ?_⟩
  rcases hconv x y (hball x hx) (hball y hy) with ⟨m, _, hmid, hcn⟩
  have hpU : U p := hball p (by rw [(X.eq_zero_iff p p).mpr rfl]; exact hr)
  have hcnp := hcn p hpU
  have h4lt : 4 * X.q p m + X.q x y < 4 * r := by
    have h2x : 2 * X.q p x < 2 * r := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hx
    have h2y : 2 * X.q p y < 2 * r := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hy
    have hsum : 2 * X.q p x + 2 * X.q p y < 2 * r + 2 * r := rat_add_lt_add h2x h2y
    have h4r : 2 * r + 2 * r = 4 * r := by rw [← Rat.add_mul, ← r4_eq_2_add_2]
    rw [h4r] at hsum
    exact rat_lt_of_le_of_lt hcnp hsum
  have h4m : 4 * X.q p m < 4 * r := rat_lt_of_add_nonneg_lt (X.nonneg x y) h4lt
  have hpm : X.q p m < r := rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 4) h4m
  refine ⟨m, hpm, hmid, fun z hz => hcn z (hball z hz), ?_⟩
  intro m' hm' hmid'
  exact cn_midpoint_unique hmid' (hcn m' (hball m' hm'))

/-! ## Part 2: Product Splitting for Global and Local `CAT(0)` Spaces -/

private theorem prod_slice_midpoint_y {X Y : SqMetricSpace}
    {x1 x2 mx : X.carrier} {y0 my : Y.carrier}
    (hmid : IsMidpoint (prodSqMetric X Y) (x1, y0) (x2, y0) (mx, my)) :
    my = y0 := by
  have hy00 : Y.q y0 y0 = 0 := (Y.eq_zero_iff y0 y0).mpr rfl
  have h1 : 4 * (X.q x1 mx + Y.q y0 my) = X.q x1 x2 := by
    have := hmid.1; dsimp [prodSqMetric] at this; rw [hy00, Rat.add_zero] at this; exact this
  have h2 : 4 * (X.q mx x2 + Y.q my y0) = X.q x1 x2 := by
    have := hmid.2; dsimp [prodSqMetric] at this; rw [hy00, Rat.add_zero] at this; exact this
  rw [Y.symm my y0] at h2
  have hsum : 4 * X.q x1 mx + 4 * X.q mx x2 + 8 * Y.q y0 my = 2 * X.q x1 x2 := by
    have ha : 4 * (X.q x1 mx + Y.q y0 my) + 4 * (X.q mx x2 + Y.q y0 my) =
        X.q x1 x2 + X.q x1 x2 := by rw [h1, h2]
    rw [Rat.mul_add, Rat.mul_add] at ha
    have h8 : 4 * Y.q y0 my + 4 * Y.q y0 my = 8 * Y.q y0 my := by
      rw [← Rat.add_mul, ← r8_eq_4_4]
    have h2x : X.q x1 x2 + X.q x1 x2 = 2 * X.q x1 x2 := by
      rw [r2_eq, Rat.add_mul, Rat.one_mul]
    rw [h2x] at ha
    calc 4 * X.q x1 mx + 4 * X.q mx x2 + 8 * Y.q y0 my
        = 4 * X.q x1 mx + 4 * X.q mx x2 + (4 * Y.q y0 my + 4 * Y.q y0 my) := by rw [h8]
      _ = (4 * X.q x1 mx + 4 * Y.q y0 my) + (4 * X.q mx x2 + 4 * Y.q y0 my) := by
            simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = 2 * X.q x1 x2 := ha
  have htri : 2 * X.q x1 x2 ≤ 4 * X.q x1 mx + 4 * X.q mx x2 := by
    have ht := rat_mul_le_mul_of_nonneg_left (by decide : (0 : Rat) ≤ 2) (X.quad_tri x1 mx x2)
    rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, ← r4_eq_2_2] at ht
    exact ht
  have h8le : 8 * Y.q y0 my ≤ 0 := by
    have hle : 4 * X.q x1 mx + 4 * X.q mx x2 + 8 * Y.q y0 my ≤
        4 * X.q x1 mx + 4 * X.q mx x2 := by rw [hsum]; exact htri
    have hsub := (Rat.add_le_add_left (c := -(4 * X.q x1 mx + 4 * X.q mx x2))).mpr hle
    rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at hsub
    exact hsub
  have hq0 : Y.q y0 my = 0 :=
    rat_eq_zero_of_mul_pos_le_zero (by decide : (0 : Rat) < 8) (Y.nonneg y0 my) h8le
  exact ((Y.eq_zero_iff y0 my).mp hq0).symm

private theorem prod_slice_midpoint_x {X Y : SqMetricSpace}
    {x1 x2 mx : X.carrier} {y0 my : Y.carrier}
    (hmid : IsMidpoint (prodSqMetric X Y) (x1, y0) (x2, y0) (mx, my))
    (hmy : my = y0) :
    IsMidpoint X x1 x2 mx := by
  rw [hmy] at hmid
  have hy00 : Y.q y0 y0 = 0 := (Y.eq_zero_iff y0 y0).mpr rfl
  constructor
  · have := hmid.1; dsimp [prodSqMetric] at this; rw [hy00, Rat.add_zero, Rat.add_zero] at this; exact this
  · have := hmid.2; dsimp [prodSqMetric] at this; rw [hy00, Rat.add_zero, Rat.add_zero] at this; exact this

private theorem prod_slice_cn_x {X Y : SqMetricSpace}
    {x1 x2 mx zx : X.carrier} {y0 : Y.carrier}
    (hcn : CNIneq (prodSqMetric X Y) (x1, y0) (x2, y0) (mx, y0) (zx, y0)) :
    CNIneq X x1 x2 mx zx := by
  have hy00 : Y.q y0 y0 = 0 := (Y.eq_zero_iff y0 y0).mpr rfl
  dsimp [CNIneq, prodSqMetric] at hcn ⊢
  rw [hy00, Rat.add_zero, Rat.add_zero, Rat.add_zero, Rat.add_zero] at hcn
  exact hcn

private theorem prod_cat0_of_factors {X Y : SqMetricSpace}
    (hX : IsCAT0 X) (hY : IsCAT0 Y) : IsCAT0 (prodSqMetric X Y) := by
  intro ⟨x1, y1⟩ ⟨x2, y2⟩
  rcases hX x1 x2 with ⟨mx, hmx, hcnx⟩
  rcases hY y1 y2 with ⟨my, hmy, hcny⟩
  refine ⟨(mx, my), ?_, ?_⟩
  · constructor
    · dsimp [prodSqMetric]; rw [Rat.mul_add, hmx.1, hmy.1]
    · dsimp [prodSqMetric]; rw [Rat.mul_add, hmx.2, hmy.2]
  · intro ⟨zx, zy⟩
    show 4 * (X.q zx mx + Y.q zy my) + (X.q x1 x2 + Y.q y1 y2) ≤
      2 * (X.q zx x1 + Y.q zy y1) + 2 * (X.q zx x2 + Y.q zy y2)
    have hsum := rat_add_le_add (hcnx zx) (hcny zy)
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add]
    calc 4 * X.q zx mx + 4 * Y.q zy my + (X.q x1 x2 + Y.q y1 y2)
        = (4 * X.q zx mx + X.q x1 x2) + (4 * Y.q zy my + Y.q y1 y2) := by
            simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ ≤ (2 * X.q zx x1 + 2 * X.q zx x2) + (2 * Y.q zy y1 + 2 * Y.q zy y2) := hsum
      _ = (2 * X.q zx x1 + 2 * Y.q zy y1) + (2 * X.q zx x2 + 2 * Y.q zy y2) := by
            simp only [Rat.add_assoc, Rat.add_left_comm]

private theorem factor_left_cat0_of_prod {X Y : SqMetricSpace}
    (y0 : Y.carrier) (hP : IsCAT0 (prodSqMetric X Y)) : IsCAT0 X := by
  intro x1 x2
  rcases hP (x1, y0) (x2, y0) with ⟨⟨mx, my⟩, hmid, hcn⟩
  have hmy : my = y0 := prod_slice_midpoint_y hmid
  refine ⟨mx, prod_slice_midpoint_x hmid hmy, fun z => ?_⟩
  have hcnz := hcn (z, y0)
  rw [hmy] at hcnz
  exact prod_slice_cn_x hcnz

private theorem prod_swap_cat0 {X Y : SqMetricSpace}
    (hP : IsCAT0 (prodSqMetric X Y)) : IsCAT0 (prodSqMetric Y X) := by
  intro ⟨y1, x1⟩ ⟨y2, x2⟩
  rcases hP (x1, y1) (x2, y2) with ⟨⟨mx, my⟩, hmid, hcn⟩
  refine ⟨(my, mx), ?_, ?_⟩
  · constructor
    · dsimp [prodSqMetric] at hmid ⊢
      rw [Rat.add_comm (Y.q y1 my), Rat.add_comm (Y.q y1 y2)]
      exact hmid.1
    · dsimp [prodSqMetric] at hmid ⊢
      rw [Rat.add_comm (Y.q my y2), Rat.add_comm (Y.q y1 y2)]
      exact hmid.2
  · intro ⟨zy, zx⟩
    have hcnz := hcn (zx, zy)
    dsimp [CNIneq, prodSqMetric] at hcnz ⊢
    rw [Rat.add_comm (Y.q zy my), Rat.add_comm (Y.q y1 y2),
        Rat.add_comm (Y.q zy y1), Rat.add_comm (Y.q zy y2)]
    exact hcnz

private theorem part2_global_prod_iff (X Y : SqMetricSpace)
    (hXne : ∃ _ : X.carrier, True) (hYne : ∃ _ : Y.carrier, True) :
    IsCAT0 (prodSqMetric X Y) ↔ IsCAT0 X ∧ IsCAT0 Y := by
  constructor
  · intro hP
    rcases hXne with ⟨x0, _⟩
    rcases hYne with ⟨y0, _⟩
    exact ⟨factor_left_cat0_of_prod y0 hP, factor_left_cat0_of_prod x0 (prod_swap_cat0 hP)⟩
  · rintro ⟨hX, hY⟩
    exact prod_cat0_of_factors hX hY

private theorem part2_local_prod_descent (X Y : SqMetricSpace)
    (hYne : ∃ _ : Y.carrier, True)
    (hloc : IsLocallyCAT0 (prodSqMetric X Y)) : IsLocallyCAT0 X := by
  rcases hYne with ⟨y0, _⟩
  intro p
  rcases hloc (p, y0) with ⟨r, U, hr, hball, hconv⟩
  refine ⟨r, fun x => U (x, y0), hr, ?_, ?_⟩
  · intro x hx
    apply hball (x, y0)
    dsimp [prodSqMetric]
    rw [(Y.eq_zero_iff y0 y0).mpr rfl, Rat.add_zero]
    exact hx
  · intro x1 x2 hx1 hx2
    rcases hconv (x1, y0) (x2, y0) hx1 hx2 with ⟨⟨mx, my⟩, hmU, hmid, hcn⟩
    have hmy : my = y0 := prod_slice_midpoint_y hmid
    rw [hmy] at hmU
    refine ⟨mx, hmU, prod_slice_midpoint_x hmid hmy, fun z hz => ?_⟩
    have hcnz := hcn (z, y0) hz
    rw [hmy] at hcnz
    exact prod_slice_cn_x hcnz

private theorem part2_local_prod_ascent (X Y : SqMetricSpace)
    (hX : IsLocallyCAT0 X) (hY : IsLocallyCAT0 Y) :
    IsLocallyCAT0 (prodSqMetric X Y) := by
  intro ⟨px, py⟩
  rcases hX px with ⟨rx, Ux, hrx, hbx, hcx⟩
  rcases hY py with ⟨ry, Uy, hry, hby, hcy⟩
  let r : Rat := if rx ≤ ry then rx else ry
  have hr_pos : 0 < r := by
    dsimp only [r]
    by_cases h : rx ≤ ry
    · rw [if_pos h]; exact hrx
    · rw [if_neg h]; exact hry
  have hr_x : r ≤ rx := by
    dsimp only [r]
    by_cases h : rx ≤ ry
    · rw [if_pos h]; exact Rat.le_refl
    · rw [if_neg h]; exact Rat.le_of_lt (Rat.not_le.mp h)
  have hr_y : r ≤ ry := by
    dsimp only [r]
    by_cases h : rx ≤ ry
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact Rat.le_refl
  refine ⟨r, fun p => Ux p.1 ∧ Uy p.2, hr_pos, ?_, ?_⟩
  · intro ⟨x, y⟩ hlt
    dsimp [prodSqMetric] at hlt
    have hxlt : X.q px x < rx :=
      rat_lt_of_lt_of_le (rat_lt_of_add_nonneg_lt (Y.nonneg py y) hlt) hr_x
    have hylt : Y.q py y < ry := by
      rw [Rat.add_comm] at hlt
      exact rat_lt_of_lt_of_le (rat_lt_of_add_nonneg_lt (X.nonneg px x) hlt) hr_y
    exact ⟨hbx x hxlt, hby y hylt⟩
  · intro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    rcases hcx x1 x2 hx1 hx2 with ⟨mx, hmxU, hmidx, hcnx⟩
    rcases hcy y1 y2 hy1 hy2 with ⟨my, hmyU, hmidy, hcny⟩
    refine ⟨(mx, my), ⟨hmxU, hmyU⟩, ?_, ?_⟩
    · constructor
      · dsimp [prodSqMetric]; rw [Rat.mul_add, hmidx.1, hmidy.1]
      · dsimp [prodSqMetric]; rw [Rat.mul_add, hmidx.2, hmidy.2]
    · intro ⟨zx, zy⟩ ⟨hzx, hzy⟩
      show 4 * (X.q zx mx + Y.q zy my) + (X.q x1 x2 + Y.q y1 y2) ≤
        2 * (X.q zx x1 + Y.q zy y1) + 2 * (X.q zx x2 + Y.q zy y2)
      have hsum := rat_add_le_add (hcnx zx hzx) (hcny zy hzy)
      rw [Rat.mul_add, Rat.mul_add, Rat.mul_add]
      calc 4 * X.q zx mx + 4 * Y.q zy my + (X.q x1 x2 + Y.q y1 y2)
          = (4 * X.q zx mx + X.q x1 x2) + (4 * Y.q zy my + Y.q y1 y2) := by
              simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ ≤ (2 * X.q zx x1 + 2 * X.q zx x2) + (2 * Y.q zy y1 + 2 * Y.q zy y2) := hsum
        _ = (2 * X.q zx x1 + 2 * Y.q zy y1) + (2 * X.q zx x2 + 2 * Y.q zy y2) := by
              simp only [Rat.add_assoc, Rat.add_left_comm]

/-! ## Part 3: Isometric Fixed-Point Descent for Non-Product Locally `CAT(0)` Metrics -/

private theorem part3_fix_locally_cat0 (W : SqMetricSpace) (σ : W.carrier → W.carrier)
    (hloc : IsLocallyCAT0 W) (hiso : IsIsometry W σ) :
    IsLocallyCAT0 (subSqMetric W (fun w => σ w = w)) := by
  intro ⟨p, hpfix⟩
  rcases part1_ball_convex W hloc p with ⟨r, hr, hball⟩
  refine ⟨r, fun x => W.q p x.val < r, hr, fun _ hx => hx, ?_⟩
  intro ⟨x, hxfix⟩ ⟨y, hyfix⟩ hxlt hylt
  rcases hball x y hxlt hylt with ⟨m, hmlt, hmid, hcn, huniq⟩
  have hσm_lt : W.q p (σ m) < r := by
    rw [show W.q p (σ m) = W.q (σ p) (σ m) by rw [hpfix], hiso p m]
    exact hmlt
  have hσm_mid : IsMidpoint W x y (σ m) := by
    constructor
    · rw [show W.q x (σ m) = W.q (σ x) (σ m) by rw [hxfix], hiso x m]; exact hmid.1
    · rw [show W.q (σ m) y = W.q (σ m) (σ y) by rw [hyfix], hiso m y]; exact hmid.2
  have hmfix : σ m = m := huniq (σ m) hσm_lt hσm_mid
  refine ⟨⟨m, hmfix⟩, hmlt, hmid, fun ⟨z, _⟩ hzlt => hcn z hzlt⟩

/-! ## Part 4: Concrete Witness — Flat Line `Q` and Flat Circle `S^1_Q` -/

private def ratAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

private theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  dsimp only [ratAbs]
  by_cases h : 0 ≤ x
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    have hlt := Rat.not_le.mp h
    have h2 := (Rat.add_lt_add_right (c := -x)).mpr hlt
    rw [Rat.add_neg_cancel, Rat.zero_add] at h2
    exact Rat.le_of_lt h2

private theorem ratAbs_sq (x : Rat) : ratAbs x * ratAbs x = x * x := by
  dsimp only [ratAbs]
  by_cases h : 0 ≤ x
  · rw [if_pos h]
  · rw [if_neg h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by
  dsimp only [ratAbs]
  by_cases h : 0 ≤ x
  · by_cases hn : 0 ≤ -x
    · rw [if_pos hn, if_pos h]
      have hx0 : x ≤ 0 := by
        have := (Rat.add_le_add_right (c := x)).mpr hn
        rw [Rat.neg_add_cancel, Rat.zero_add] at this
        exact this
      have heq : x = 0 := Rat.le_antisymm hx0 h
      rw [heq]; rfl
    · rw [if_neg hn, if_pos h, Rat.neg_neg]
  · have hn : 0 ≤ -x := by
      have hlt := Rat.not_le.mp h
      have h2 := (Rat.add_lt_add_right (c := -x)).mpr hlt
      rw [Rat.add_neg_cancel, Rat.zero_add] at h2
      exact Rat.le_of_lt h2
    rw [if_pos hn, if_neg h]

private theorem ratAbs_eq_zero_iff (x : Rat) : ratAbs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : x * x = 0 := by rw [← ratAbs_sq, h, Rat.mul_zero]
    exact (rat_sq_eq_zero_iff x).mp hsq
  · intro h; rw [h]; rfl

private theorem le_ratAbs (x : Rat) : x ≤ ratAbs x := by
  dsimp only [ratAbs]
  by_cases h : 0 ≤ x
  · rw [if_pos h]; exact Rat.le_refl
  · rw [if_neg h]
    have hlt := Rat.not_le.mp h
    have hn : 0 ≤ -x := by
      have := (Rat.add_lt_add_right (c := -x)).mpr hlt
      rw [Rat.add_neg_cancel, Rat.zero_add] at this
      exact Rat.le_of_lt this
    exact Rat.le_trans (Rat.le_of_lt hlt) hn

private theorem neg_le_ratAbs (x : Rat) : -x ≤ ratAbs x := by
  rw [← ratAbs_neg]; exact le_ratAbs (-x)

private theorem ratAbs_le_iff {x b : Rat} : ratAbs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Rat.le_trans (le_ratAbs x) h⟩
    have hn := Rat.le_trans (neg_le_ratAbs x) h
    have h2 := (Rat.add_le_add_right (c := x + -b)).mpr hn
    have hlhs : -x + (x + -b) = -b := by
      rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
    have hrhs : b + (x + -b) = x := by
      calc b + (x + -b) = (b + -b) + x := by
            rw [Rat.add_comm x (-b), ← Rat.add_assoc]
        _ = x := by rw [Rat.add_neg_cancel, Rat.zero_add]
    rw [hlhs, hrhs] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    dsimp only [ratAbs]
    by_cases h : 0 ≤ x
    · rw [if_pos h]; exact h2
    · rw [if_neg h]
      have h3 := (Rat.add_le_add_right (c := b + -x)).mpr h1
      have hlhs : -b + (b + -x) = -x := by
        rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      have hrhs : x + (b + -x) = b := by
        calc x + (b + -x) = (x + -x) + b := by
              rw [Rat.add_comm b (-x), ← Rat.add_assoc]
          _ = b := by rw [Rat.add_neg_cancel, Rat.zero_add]
      rw [hlhs, hrhs] at h3
      exact h3

private theorem ratAbs_lt_iff {x b : Rat} : ratAbs x < b ↔ -b < x ∧ x < b := by
  constructor
  · intro h
    refine ⟨?_, rat_lt_of_le_of_lt (le_ratAbs x) h⟩
    have hn := rat_lt_of_le_of_lt (neg_le_ratAbs x) h
    have h2 := (Rat.add_lt_add_right (c := x + -b)).mpr hn
    have hlhs : -x + (x + -b) = -b := by
      rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
    have hrhs : b + (x + -b) = x := by
      calc b + (x + -b) = (b + -b) + x := by
            rw [Rat.add_comm x (-b), ← Rat.add_assoc]
        _ = x := by rw [Rat.add_neg_cancel, Rat.zero_add]
    rw [hlhs, hrhs] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    dsimp only [ratAbs]
    by_cases h : 0 ≤ x
    · rw [if_pos h]; exact h2
    · rw [if_neg h]
      have h3 := (Rat.add_lt_add_right (c := b + -x)).mpr h1
      have hlhs : -b + (b + -x) = -x := by
        rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      have hrhs : x + (b + -x) = b := by
        calc x + (b + -x) = (x + -x) + b := by
              rw [Rat.add_comm b (-x), ← Rat.add_assoc]
          _ = b := by rw [Rat.add_neg_cancel, Rat.zero_add]
      rw [hlhs, hrhs] at h3
      exact h3

private theorem ratAbs_add_le (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  rw [ratAbs_le_iff]
  constructor
  · rw [rat_neg_add]
    have hx := (ratAbs_le_iff.mp (Rat.le_refl : ratAbs x ≤ ratAbs x)).1
    have hy := (ratAbs_le_iff.mp (Rat.le_refl : ratAbs y ≤ ratAbs y)).1
    exact rat_add_le_add hx hy
  · exact rat_add_le_add (le_ratAbs x) (le_ratAbs y)

/-- Euclidean rational line `Q`. -/
private abbrev euclidLine : SqMetricSpace where
  carrier := Rat
  q x y := (x - y) * (x - y)
  nonneg x y := rat_sq_nonneg (x - y)
  eq_zero_iff x y := by
    rw [rat_sq_eq_zero_iff]
    constructor
    · intro h
      have h2 := congrArg (· + y) h
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h2
      exact h2
    · intro h; rw [h, rat_sub_self]
  symm x y := by
    rw [← rat_neg_sub y x, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  quad_tri x y z := by
    have hsplit : x - z = (x - y) + (y - z) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-y), Rat.neg_add_cancel, Rat.zero_add]
    rw [hsplit]
    exact rat_sq_add_le (x - y) (y - z)

private theorem euclidLine_cat0 : IsCAT0 euclidLine := by
  intro x y
  refine ⟨(x + y) / 2, rat_mid_eq x y, fun z => ?_⟩
  dsimp [CNIneq, euclidLine]
  rw [rat_cn_eq x y z]
  exact Rat.le_refl

/-! ### Flat Circle `S^1_Q = [0, 1) subset Q` -/

private abbrev CircPt : Type := { x : Rat // 0 ≤ x ∧ x < 1 }

private def circDist (x y : Rat) : Rat :=
  let d := ratAbs (x - y)
  if 2 * d ≤ 1 then d else 1 - d

private theorem circDist_symm (x y : Rat) : circDist x y = circDist y x := by
  dsimp only [circDist]
  have h : ratAbs (x - y) = ratAbs (y - x) := by rw [← rat_neg_sub y x, ratAbs_neg]
  rw [h]

private theorem circDist_le_half (x y : Rat) : circDist x y ≤ (1 : Rat) / 2 := by
  dsimp only [circDist]
  by_cases h : 2 * ratAbs (x - y) ≤ 1
  · rw [if_pos h]
    exact rat_le_of_mul_pos_le (by decide : (0 : Rat) < 2) (by rw [r2_mul_half]; exact h)
  · rw [if_neg h]
    have hgt : 1 < 2 * ratAbs (x - y) := Rat.not_le.mp h
    apply rat_le_of_mul_pos_le (by decide : (0 : Rat) < 2)
    rw [r2_mul_half, rat_mul_sub, Rat.mul_one]
    have hsub := (Rat.add_le_add_right (c := -(2 * ratAbs (x - y)) + 1)).mpr (Rat.le_of_lt hgt)
    have hlhs : 1 + (-(2 * ratAbs (x - y)) + 1) = 2 - 2 * ratAbs (x - y) := by
      rw [Rat.add_comm (-(2 * ratAbs (x - y))) 1, ← Rat.add_assoc, ← r2_eq, Rat.sub_eq_add_neg (2 : Rat)]
    have hrhs : 2 * ratAbs (x - y) + (-(2 * ratAbs (x - y)) + 1) = 1 := by
      rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [hlhs, hrhs] at hsub
    exact hsub

private theorem unit_diff_bounds {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) : -1 < x - y ∧ x - y < 1 := by
  constructor
  · have hny : -1 < -y := by
      have := (Rat.add_lt_add_right (c := -1 + -y)).mpr hy1
      have hl : y + (-1 + -y) = -1 := by
        rw [Rat.add_comm (-1), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hr : 1 + (-1 + -y) = -y := by
        rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hl, hr] at this; exact this
    have hx' := (Rat.add_le_add_right (c := -y)).mpr hx0
    rw [Rat.zero_add, ← Rat.sub_eq_add_neg] at hx'
    exact rat_lt_of_lt_of_le hny hx'
  · have hny : -y ≤ 0 := by
      have := (Rat.add_le_add_right (c := -y)).mpr hy0
      rw [Rat.zero_add, Rat.add_neg_cancel] at this; exact this
    have h1 := (Rat.add_le_add_left (c := x)).mpr hny
    rw [Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
    exact rat_lt_of_le_of_lt h1 hx1

private theorem circDist_nonneg {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) : 0 ≤ circDist x y := by
  dsimp only [circDist]
  by_cases h : 2 * ratAbs (x - y) ≤ 1
  · rw [if_pos h]; exact ratAbs_nonneg _
  · rw [if_neg h]
    have hb := unit_diff_bounds hx0 hx1 hy0 hy1
    have hd : ratAbs (x - y) ≤ 1 := ratAbs_le_iff.mpr ⟨Rat.le_of_lt hb.1, Rat.le_of_lt hb.2⟩
    exact (Rat.le_iff_sub_nonneg _ _).mp hd

private theorem circDist_eq_zero_iff {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) : circDist x y = 0 ↔ x = y := by
  have hdlt : ratAbs (x - y) < 1 := ratAbs_lt_iff.mpr (unit_diff_bounds hx0 hx1 hy0 hy1)
  constructor
  · intro h
    dsimp only [circDist] at h
    by_cases h2 : 2 * ratAbs (x - y) ≤ 1
    · rw [if_pos h2] at h
      have hxy := (ratAbs_eq_zero_iff (x - y)).mp h
      have hadd := congrArg (· + y) hxy
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at hadd
      exact hadd
    · rw [if_neg h2] at h
      have hpos : 0 < 1 - ratAbs (x - y) := by
        have := (Rat.add_lt_add_right (c := -ratAbs (x - y))).mpr hdlt
        rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
        exact this
      rw [h] at hpos
      exact False.elim ((Rat.not_le.mpr hpos) Rat.le_refl)
  · intro h; subst h
    dsimp only [circDist]
    rw [rat_sub_self]
    have ha0 : ratAbs 0 = 0 := by dsimp only [ratAbs]; rw [if_pos Rat.le_refl]
    rw [ha0, Rat.mul_zero, if_pos (by decide : (0 : Rat) ≤ 1)]

private theorem circDist_le_shift {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (k : Rat) (hk : k = -1 ∨ k = 0 ∨ k = 1) :
    circDist x y ≤ ratAbs (x - y + k) := by
  have hbound := unit_diff_bounds hx0 hx1 hy0 hy1
  have hle_d : circDist x y ≤ ratAbs (x - y) := by
    dsimp only [circDist]
    by_cases h : 2 * ratAbs (x - y) ≤ 1
    · rw [if_pos h]; exact Rat.le_refl
    · rw [if_neg h]
      have hgt := Rat.not_le.mp h
      have h2d : 2 * ratAbs (x - y) = ratAbs (x - y) + ratAbs (x - y) := by
        rw [r2_eq, Rat.add_mul, Rat.one_mul]
      rw [h2d] at hgt
      have hsub := (Rat.add_lt_add_right (c := -ratAbs (x - y))).mpr hgt
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hsub
      exact Rat.le_of_lt hsub
  have hle_1d : circDist x y ≤ 1 - ratAbs (x - y) := by
    dsimp only [circDist]
    by_cases h : 2 * ratAbs (x - y) ≤ 1
    · rw [if_pos h]
      have h2d : 2 * ratAbs (x - y) = ratAbs (x - y) + ratAbs (x - y) := by
        rw [r2_eq, Rat.add_mul, Rat.one_mul]
      rw [h2d] at h
      have hsub := (Rat.add_le_add_right (c := -ratAbs (x - y))).mpr h
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hsub
      exact hsub
    · rw [if_neg h]; exact Rat.le_refl
  rcases hk with rfl | rfl | rfl
  · have hneg : ¬ (0 ≤ x - y + -1) := by
      rw [Rat.not_le]
      have := (Rat.add_lt_add_right (c := -1)).mpr hbound.2
      rw [Rat.add_neg_cancel] at this; exact this
    have habs : ratAbs (x - y + -1) = 1 - (x - y) := by
      dsimp only [ratAbs]; rw [if_neg hneg, rat_neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
    rw [habs]
    by_cases hxy : 0 ≤ x - y
    · have : ratAbs (x - y) = x - y := by dsimp only [ratAbs]; rw [if_pos hxy]
      rw [← this]; exact hle_1d
    · have h1 : ratAbs (x - y) ≤ 1 - (x - y) := by
        dsimp only [ratAbs]; rw [if_neg hxy, Rat.sub_eq_add_neg (1 : Rat) (x - y)]
        have := (Rat.add_le_add_right (c := -(x - y))).mpr (by decide : (0 : Rat) ≤ 1)
        rw [Rat.zero_add] at this
        exact this
      exact Rat.le_trans hle_d h1
  · rw [Rat.add_zero]; exact hle_d
  · have hpos : 0 ≤ x - y + 1 := by
      have := (Rat.add_lt_add_right (c := 1)).mpr hbound.1
      rw [Rat.neg_add_cancel] at this; exact Rat.le_of_lt this
    have habs : ratAbs (x - y + 1) = x - y + 1 := by
      dsimp only [ratAbs]; rw [if_pos hpos]
    rw [habs]
    by_cases hxy : 0 ≤ x - y
    · have h1 : ratAbs (x - y) ≤ x - y + 1 := by
        dsimp only [ratAbs]; rw [if_pos hxy]
        have := (Rat.add_le_add_left (c := x - y)).mpr (by decide : (0 : Rat) ≤ 1)
        rw [Rat.add_zero] at this; exact this
      exact Rat.le_trans hle_d h1
    · have : 1 - ratAbs (x - y) = x - y + 1 := by
        dsimp only [ratAbs]; rw [if_neg hxy, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]
      rw [← this]; exact hle_1d

private theorem circDist_exists_shift_unit {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃ k : Rat, (k = -1 ∨ k = 0 ∨ k = 1) ∧ circDist x y = ratAbs (x - y + k) := by
  have hb := unit_diff_bounds hx0 hx1 hy0 hy1
  dsimp only [circDist]
  by_cases h : 2 * ratAbs (x - y) ≤ 1
  · rw [if_pos h]
    exact ⟨0, Or.inr (Or.inl rfl), by rw [Rat.add_zero]⟩
  · rw [if_neg h]
    by_cases hxy : 0 ≤ x - y
    · refine ⟨-1, Or.inl rfl, ?_⟩
      have h1 : ratAbs (x - y) = x - y := by dsimp only [ratAbs]; rw [if_pos hxy]
      have hneg : ¬ (0 ≤ x - y + -1) := by
        rw [Rat.not_le]
        have := (Rat.add_lt_add_right (c := -1)).mpr hb.2
        rw [Rat.add_neg_cancel] at this; exact this
      have h2 : ratAbs (x - y + -1) = 1 - (x - y) := by
        dsimp only [ratAbs]
        rw [if_neg hneg, rat_neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
      rw [h1, h2]
    · refine ⟨1, Or.inr (Or.inr rfl), ?_⟩
      have h1 : ratAbs (x - y) = -(x - y) := by dsimp only [ratAbs]; rw [if_neg hxy]
      have hpos : 0 ≤ x - y + 1 := by
        have := (Rat.add_lt_add_right (c := 1)).mpr hb.1
        rw [Rat.neg_add_cancel] at this; exact Rat.le_of_lt this
      have h2 : ratAbs (x - y + 1) = x - y + 1 := by dsimp only [ratAbs]; rw [if_pos hpos]
      rw [h1, h2, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]

private theorem circDist_tri {x y z : Rat}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    circDist x z ≤ circDist x y + circDist y z := by
  by_cases hhalf : (1 : Rat) / 2 ≤ circDist x y + circDist y z
  · exact Rat.le_trans (circDist_le_half x z) hhalf
  · have hlt : circDist x y + circDist y z < (1 : Rat) / 2 := Rat.not_le.mp hhalf
    rcases circDist_exists_shift_unit hx0 hx1 hy0 hy1 with ⟨k1, hk1, heq1⟩
    rcases circDist_exists_shift_unit hy0 hy1 hz0 hz1 with ⟨k2, hk2, heq2⟩
    have hsum_eq : (x - y + k1) + (y - z + k2) = x - z + (k1 + k2) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      calc (x + -y + k1) + (y + -z + k2)
          = (-y + y) + (x + -z + (k1 + k2)) := by
              simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = x + -z + (k1 + k2) := by rw [Rat.neg_add_cancel, Rat.zero_add]
    have habs_le : ratAbs (x - z + (k1 + k2)) ≤ circDist x y + circDist y z := by
      rw [← hsum_eq, heq1, heq2]
      exact ratAbs_add_le _ _
    have habs_lt : ratAbs (x - z + (k1 + k2)) < (1 : Rat) / 2 := rat_lt_of_le_of_lt habs_le hlt
    have hxz := unit_diff_bounds hx0 hx1 hz0 hz1
    have hbounds := ratAbs_lt_iff.mp habs_lt
    have hk12 : k1 + k2 = -1 ∨ k1 + k2 = 0 ∨ k1 + k2 = 1 := by
      rcases hk1 with rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl
      · exfalso
        have h1 : x - z + (-1 + -1) < -1 := by
          have := (Rat.add_lt_add_right (c := (-1 : Rat) + -1)).mpr hxz.2
          have hr : (1 : Rat) + (-1 + -1) = -1 := by
            rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hr] at this; exact this
        exact (Rat.not_le.mpr (rat_lt_trans hbounds.1 h1)) (Rat.le_of_lt r_neg1_lt_nhalf)
      · left; exact Rat.add_zero _
      · right; left; exact Rat.neg_add_cancel 1
      · left; exact Rat.zero_add _
      · right; left; exact Rat.add_zero 0
      · right; right; exact Rat.zero_add 1
      · right; left; exact Rat.add_neg_cancel 1
      · right; right; exact Rat.add_zero 1
      · exfalso
        have h1 : 1 < x - z + (1 + 1) := by
          have := (Rat.add_lt_add_right (c := (1 : Rat) + 1)).mpr hxz.1
          have hl : (-1 : Rat) + (1 + 1) = 1 := by
            rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
          rw [hl] at this; exact this
        exact (Rat.not_le.mpr (rat_lt_trans h1 hbounds.2)) (Rat.le_of_lt r_half_lt_one)
    exact Rat.le_trans (circDist_le_shift hx0 hx1 hz0 hz1 (k1 + k2) hk12) habs_le

private abbrev flatCircle : SqMetricSpace where
  carrier := CircPt
  q x y := circDist x.val y.val * circDist x.val y.val
  nonneg x y := rat_sq_nonneg _
  eq_zero_iff x y := by
    rw [rat_sq_eq_zero_iff, circDist_eq_zero_iff x.property.1 x.property.2 y.property.1 y.property.2]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  symm x y := by rw [circDist_symm]
  quad_tri x y z := by
    have htri := circDist_tri x.property.1 x.property.2 y.property.1 y.property.2
      z.property.1 z.property.2
    have hsq := rat_sq_mono (circDist_nonneg x.property.1 x.property.2 z.property.1 z.property.2) htri
    exact Rat.le_trans hsq (rat_sq_add_le _ _)

private def circLift (p x : Rat) : Rat :=
  if 1 < 2 * (x - p) then x - p - 1
  else if 1 < 2 * (p - x) then x - p + 1
  else x - p

private theorem circLift_shift (p x : Rat) :
    ∃ k : Rat, (k = -1 ∨ k = 0 ∨ k = 1) ∧ circLift p x = x - p + k := by
  dsimp only [circLift]
  by_cases h1 : 1 < 2 * (x - p)
  · rw [if_pos h1]; exact ⟨-1, Or.inl rfl, by rw [Rat.sub_eq_add_neg]⟩
  · rw [if_neg h1]
    by_cases h2 : 1 < 2 * (p - x)
    · rw [if_pos h2]; exact ⟨1, Or.inr (Or.inr rfl), rfl⟩
    · rw [if_neg h2]; exact ⟨0, Or.inr (Or.inl rfl), by rw [Rat.add_zero]⟩

private theorem circLift_abs {p x : Rat} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ratAbs (circLift p x) = circDist p x := by
  rw [circDist_symm]
  have hxp := unit_diff_bounds hx0 hx1 hp0 hp1
  dsimp only [circLift, circDist]
  by_cases h1 : 1 < 2 * (x - p)
  · rw [if_pos h1]
    have hpos : 0 ≤ x - p := by
      apply rat_le_of_mul_pos_le (by decide : (0 : Rat) < 2)
      rw [Rat.mul_zero]
      exact Rat.le_trans (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt h1)
    have ha1 : ratAbs (x - p) = x - p := by dsimp only [ratAbs]; rw [if_pos hpos]
    rw [ha1, if_neg (Rat.not_le.mpr h1)]
    have hneg : ¬ (0 ≤ x - p - 1) := by
      rw [Rat.not_le, Rat.sub_eq_add_neg]
      have := (Rat.add_lt_add_right (c := -1)).mpr hxp.2
      rw [Rat.add_neg_cancel] at this; exact this
    dsimp only [ratAbs]; rw [if_neg hneg, rat_neg_sub]
  · rw [if_neg h1]
    by_cases h2 : 1 < 2 * (p - x)
    · rw [if_pos h2]
      have hneg : ¬ (0 ≤ x - p) := by
        rw [Rat.not_le]
        have hpos : 0 < p - x := rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2) (by
          rw [Rat.mul_zero]; exact rat_lt_trans (by decide : (0 : Rat) < 1) h2)
        have := (Rat.add_lt_add_right (c := -(p - x))).mpr hpos
        rw [Rat.zero_add, Rat.add_neg_cancel, rat_neg_sub] at this; exact this
      have ha1 : ratAbs (x - p) = p - x := by
        dsimp only [ratAbs]; rw [if_neg hneg, rat_neg_sub]
      rw [ha1, if_neg (Rat.not_le.mpr h2)]
      have hpos1 : 0 ≤ x - p + 1 := by
        have := (Rat.add_lt_add_right (c := 1)).mpr hxp.1
        rw [Rat.neg_add_cancel] at this; exact Rat.le_of_lt this
      dsimp only [ratAbs]
      rw [if_pos hpos1, Rat.sub_eq_add_neg 1 (p - x), rat_neg_sub, Rat.sub_eq_add_neg,
          Rat.add_comm]
    · rw [if_neg h2]
      have hle1 : 2 * ratAbs (x - p) ≤ 1 := by
        dsimp only [ratAbs]
        by_cases hxp0 : 0 ≤ x - p
        · rw [if_pos hxp0]; exact Rat.not_lt.mp h1
        · rw [if_neg hxp0, rat_neg_sub]; exact Rat.not_lt.mp h2
      rw [if_pos hle1]

private theorem circDist_eq_lift_diff {p x y : Rat}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hxU : circDist p x < (1 : Rat) / 4) (hyU : circDist p y < (1 : Rat) / 4) :
    circDist x y = ratAbs (circLift p x - circLift p y) := by
  have hax : ratAbs (circLift p x) < (1 : Rat) / 4 := by
    rw [circLift_abs hp0 hp1 hx0 hx1]; exact hxU
  have hay : ratAbs (circLift p y) < (1 : Rat) / 4 := by
    rw [circLift_abs hp0 hp1 hy0 hy1]; exact hyU
  have hdiff_lt : ratAbs (circLift p x - circLift p y) < (1 : Rat) / 2 := by
    have h1 : ratAbs (circLift p x + -circLift p y) ≤
        ratAbs (circLift p x) + ratAbs (-circLift p y) := ratAbs_add_le _ _
    rw [← Rat.sub_eq_add_neg, ratAbs_neg] at h1
    have hsum : ratAbs (circLift p x) + ratAbs (circLift p y) < (1 : Rat) / 4 + (1 : Rat) / 4 :=
      rat_add_lt_add hax hay
    rw [rqtr_add_qtr] at hsum
    exact rat_lt_of_le_of_lt h1 hsum
  rcases circLift_shift p x with ⟨kx, hkx, heqx⟩
  rcases circLift_shift p y with ⟨ky, hky, heqy⟩
  have hdiff_eq : circLift p x - circLift p y = x - y + (kx - ky) := by
    rw [heqx, heqy, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add, rat_neg_add, Rat.neg_neg]
    calc (x + -p + kx) + ((-y + p) + -ky)
        = (-p + p) + (x + -y + (kx + -ky)) := by
            simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = x + -y + (kx + -ky) := by rw [Rat.neg_add_cancel, Rat.zero_add]
  have hxy := unit_diff_bounds hx0 hx1 hy0 hy1
  rw [hdiff_eq] at hdiff_lt ⊢
  have hb := ratAbs_lt_iff.mp hdiff_lt
  have hk_cases : kx - ky = -1 ∨ kx - ky = 0 ∨ kx - ky = 1 := by
    rcases hkx with rfl | rfl | rfl <;> rcases hky with rfl | rfl | rfl
    · right; left; exact rat_sub_self _
    · left; exact rat_sub_zero _
    · exfalso
      have h1 : x - y + (-1 - 1) < -1 := by
        have := (Rat.add_lt_add_right (c := (-1 : Rat) - 1)).mpr hxy.2
        have hr : (1 : Rat) + (-1 - 1) = -1 := by
          rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [hr] at this; exact this
      exact (Rat.not_le.mpr (rat_lt_trans hb.1 h1)) (Rat.le_of_lt r_neg1_lt_nhalf)
    · right; right; rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]
    · right; left; exact rat_sub_self _
    · left; rw [Rat.sub_eq_add_neg, Rat.zero_add]
    · exfalso
      have h1 : 1 < x - y + (1 - -1) := by
        have := (Rat.add_lt_add_right (c := (1 : Rat) - -1)).mpr hxy.1
        have hl : (-1 : Rat) + (1 - -1) = 1 := by
          rw [Rat.sub_eq_add_neg, Rat.neg_neg, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
        rw [hl] at this; exact this
      exact (Rat.not_le.mpr (rat_lt_trans h1 hb.2)) (Rat.le_of_lt r_half_lt_one)
    · right; right; exact rat_sub_zero _
    · right; left; exact rat_sub_self _
  rcases hk_cases with hkm1 | hk0 | hk1
  · rw [hkm1] at hb ⊢
    have hgt_half : (1 : Rat) / 2 < x - y := by
      have := (Rat.add_lt_add_right (c := (1 : Rat))).mpr hb.1
      have hr : x - y + -1 + 1 = x - y := by
        rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      rw [r_nhalf_add_one, hr] at this; exact this
    have hpos : 0 ≤ x - y := Rat.le_trans (Rat.le_of_lt r_half_pos) (Rat.le_of_lt hgt_half)
    have ha1 : ratAbs (x - y) = x - y := by dsimp only [ratAbs]; rw [if_pos hpos]
    have h2gt : 1 < 2 * ratAbs (x - y) := by
      rw [ha1]
      have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hgt_half
      rw [r2_mul_half] at this; exact this
    dsimp only [circDist]; rw [if_neg (Rat.not_le.mpr h2gt), ha1]
    have hneg : ¬ (0 ≤ x - y + -1) := by
      rw [Rat.not_le]
      have := (Rat.add_lt_add_right (c := -1)).mpr hxy.2
      rw [Rat.add_neg_cancel] at this; exact this
    dsimp only [ratAbs]; rw [if_neg hneg, rat_neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  · rw [hk0] at hdiff_lt ⊢
    rw [Rat.add_zero] at hdiff_lt ⊢
    have h2le : 2 * ratAbs (x - y) ≤ 1 := by
      have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hdiff_lt
      rw [r2_mul_half] at this; exact Rat.le_of_lt this
    dsimp only [circDist]; rw [if_pos h2le]
  · rw [hk1] at hb ⊢
    have hlt_nhalf : x - y < -((1 : Rat) / 2) := by
      have := (Rat.add_lt_add_right (c := (-1 : Rat))).mpr hb.2
      have hl : x - y + 1 + -1 = x - y := by
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [hl, r_half_add_neg1] at this; exact this
    have hneg : ¬ (0 ≤ x - y) := by
      rw [Rat.not_le]
      exact rat_lt_trans hlt_nhalf r_nhalf_lt_zero
    have ha1 : ratAbs (x - y) = -(x - y) := by dsimp only [ratAbs]; rw [if_neg hneg]
    have hgt_half : (1 : Rat) / 2 < -(x - y) := by
      have := (Rat.add_lt_add_right (c := (1 : Rat) / 2 + -(x - y))).mpr hlt_nhalf
      have hl : (x - y) + ((1 : Rat) / 2 + -(x - y)) = (1 : Rat) / 2 := by
        rw [Rat.add_comm ((1 : Rat) / 2), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hr : -((1 : Rat) / 2) + ((1 : Rat) / 2 + -(x - y)) = -(x - y) := by
        rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      rw [hl, hr] at this; exact this
    have h2gt : 1 < 2 * ratAbs (x - y) := by
      rw [ha1]
      have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hgt_half
      rw [r2_mul_half] at this; exact this
    dsimp only [circDist]; rw [if_neg (Rat.not_le.mpr h2gt), ha1]
    have hpos1 : 0 ≤ x - y + 1 := by
      have := (Rat.add_lt_add_right (c := 1)).mpr hxy.1
      rw [Rat.neg_add_cancel] at this; exact Rat.le_of_lt this
    dsimp only [ratAbs]; rw [if_pos hpos1, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]

private def wrapUnit (t : Rat) : Rat :=
  if t < 0 then t + 1 else if 1 ≤ t then t - 1 else t

private theorem wrapUnit_bounds {t : Rat} (hlo : -1 ≤ t) (hhi : t < 2) :
    0 ≤ wrapUnit t ∧ wrapUnit t < 1 := by
  dsimp only [wrapUnit]
  by_cases h1 : t < 0
  · rw [if_pos h1]
    constructor
    · have := (Rat.add_le_add_right (c := 1)).mpr hlo
      rw [Rat.neg_add_cancel] at this; exact this
    · have := (Rat.add_lt_add_right (c := 1)).mpr h1
      rw [Rat.zero_add] at this; exact this
  · rw [if_neg h1]
    by_cases h2 : 1 ≤ t
    · rw [if_pos h2]
      constructor
      · have := (Rat.add_le_add_right (c := -1)).mpr h2
        rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this; exact this
      · have := (Rat.add_lt_add_right (c := -1)).mpr hhi
        have hr : (2 : Rat) + -1 = 1 := (Rat.intCast_add 2 (-1)).symm
        rw [hr, ← Rat.sub_eq_add_neg] at this; exact this
    · rw [if_neg h2]
      exact ⟨Rat.not_lt.mp h1, Rat.not_le.mp h2⟩

private theorem circLift_wrapUnit {p u : Rat} (hu : ratAbs u < (1 : Rat) / 4) :
    circLift p (wrapUnit (p + u)) = u := by
  have hbu := ratAbs_lt_iff.mp hu
  have h2u_lt1 : 2 * u < 1 := by
    have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hbu.2
    rw [r2_mul_qtr] at this; exact rat_lt_trans this r_half_lt_one
  have h2u_gtm1 : -1 < 2 * u := by
    have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hbu.1
    rw [r2_mul_nqtr] at this; exact rat_lt_trans r_neg1_lt_nhalf this
  dsimp only [wrapUnit, circLift]
  by_cases h1 : p + u < 0
  · rw [if_pos h1]
    have hdiff : (p + u + 1) - p = u + 1 := by
      rw [Rat.sub_eq_add_neg]
      calc (p + u + 1) + -p = (p + -p) + (u + 1) := by
            simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = u + 1 := by rw [Rat.add_neg_cancel, Rat.zero_add]
    rw [hdiff]
    have hgt1 : 1 < 2 * (u + 1) := by
      rw [Rat.mul_add, Rat.mul_one]
      have := (Rat.add_lt_add_right (c := (2 : Rat))).mpr h2u_gtm1
      have hl : (-1 : Rat) + 2 = 1 := (Rat.intCast_add (-1) 2).symm
      rw [hl] at this; exact this
    rw [if_pos hgt1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  · rw [if_neg h1]
    by_cases h2 : 1 ≤ p + u
    · rw [if_pos h2]
      have hdiff1 : (p + u - 1) - p = u - 1 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        calc (p + u + -1) + -p = (p + -p) + (u + -1) := by
              simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
          _ = u + -1 := by rw [Rat.add_neg_cancel, Rat.zero_add]
      have hdiff2 : p - (p + u - 1) = 1 - u := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            rat_neg_add, rat_neg_add, Rat.neg_neg]
        calc p + ((-p + -u) + 1) = (p + -p) + (1 + -u) := by
              simp only [Rat.add_assoc, Rat.add_comm]
          _ = 1 + -u := by rw [Rat.add_neg_cancel, Rat.zero_add]
      rw [hdiff1, hdiff2]
      have hnot1 : ¬ (1 < 2 * (u - 1)) := by
        rw [Rat.not_lt, rat_mul_sub, Rat.mul_one]
        have := (Rat.add_lt_add_right (c := (-2 : Rat))).mpr h2u_lt1
        have hr : (1 : Rat) + -2 = -1 := (Rat.intCast_add 1 (-2)).symm
        rw [hr, ← Rat.sub_eq_add_neg] at this
        exact Rat.le_trans (Rat.le_of_lt this) (by decide)
      have hgt2 : 1 < 2 * (1 - u) := by
        rw [rat_mul_sub, Rat.mul_one]
        have hsub := (Rat.add_lt_add_right (c := -(2 * u) + 1)).mpr h2u_lt1
        have hl' : 2 * u + (-(2 * u) + 1) = 1 := by
          rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        have hr' : 1 + (-(2 * u) + 1) = 2 - 2 * u := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm (-(2 * u)) 1, ← Rat.add_assoc, ← r2_eq]
        rw [hl', hr'] at hsub; exact hsub
      rw [if_neg hnot1, if_pos hgt2, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    · rw [if_neg h2]
      have hdiff1 : (p + u) - p = u := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm p u, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hdiff2 : p - (p + u) = -u := by
        rw [Rat.sub_eq_add_neg, rat_neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hdiff1, hdiff2]
      have hnot1 : ¬ (1 < 2 * u) := Rat.not_lt.mpr (Rat.le_of_lt h2u_lt1)
      have hnot2 : ¬ (1 < 2 * -u) := by
        rw [Rat.not_lt, Rat.mul_neg]
        have := (Rat.add_lt_add_right (c := 1 + -(2 * u))).mpr h2u_gtm1
        have hl : -1 + (1 + -(2 * u)) = -(2 * u) := by
          rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
        have hr : 2 * u + (1 + -(2 * u)) = 1 := by
          rw [Rat.add_comm (1 : Rat), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [hl, hr] at this; exact Rat.le_of_lt this
      rw [if_neg hnot1, if_neg hnot2]

private theorem flatCircle_locally_cat0 : IsLocallyCAT0 flatCircle := by
  intro ⟨p, hp0, hp1⟩
  refine ⟨(1 : Rat) / 16, fun x => circDist p x.val < (1 : Rat) / 4, r_sxt_pos, ?_, ?_⟩
  · intro ⟨x, _, _⟩ hq
    dsimp [flatCircle] at hq
    rw [← Rat.not_le]
    intro hge
    have hsq := rat_sq_mono (Rat.le_of_lt r_qtr_pos) hge
    rw [rqtr_sq] at hsq
    exact (Rat.not_le.mpr hq) hsq
  · intro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩ hxU hyU
    let ux := circLift p x
    let uy := circLift p y
    let um := (ux + uy) / 2
    have hux : ratAbs ux < (1 : Rat) / 4 := by
      dsimp only [ux]; rw [circLift_abs hp0 hp1 hx0 hx1]; exact hxU
    have huy : ratAbs uy < (1 : Rat) / 4 := by
      dsimp only [uy]; rw [circLift_abs hp0 hp1 hy0 hy1]; exact hyU
    have hum : ratAbs um < (1 : Rat) / 4 := by
      have hbx := ratAbs_lt_iff.mp hux
      have hby := ratAbs_lt_iff.mp huy
      have hsum_lo : -((1 : Rat) / 2) < ux + uy := by
        have h := rat_add_lt_add hbx.1 hby.1
        rw [rnqtr_add_nqtr] at h; exact h
      have hsum_hi : ux + uy < (1 : Rat) / 2 := by
        have h := rat_add_lt_add hbx.2 hby.2
        rw [rqtr_add_qtr] at h; exact h
      have h2um : 2 * um = ux + uy := by
        have : um = (ux + uy) * (2 : Rat)⁻¹ := rfl
        rw [this, ← Rat.mul_assoc, Rat.mul_comm 2 (ux + uy), Rat.mul_assoc,
            Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]
      rw [ratAbs_lt_iff]
      constructor
      · apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
        rw [r2_mul_nqtr, h2um]; exact hsum_lo
      · apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
        rw [r2_mul_qtr, h2um]; exact hsum_hi
    have hbum := ratAbs_lt_iff.mp hum
    have hlo : -1 ≤ p + um := by
      have h1 := rat_add_le_add hp0 (Rat.le_of_lt hbum.1)
      rw [Rat.zero_add] at h1
      exact Rat.le_trans r_neg1_le_nqtr h1
    have hhi : p + um < 2 := by
      have h1 := rat_add_lt_add hp1 hbum.2
      exact rat_lt_trans h1 r_one_add_qtr_lt_two
    have hwb := wrapUnit_bounds hlo hhi
    let m : CircPt := ⟨wrapUnit (p + um), hwb⟩
    have hlift_m : circLift p m.val = um := circLift_wrapUnit hum
    have hmU : circDist p m.val < (1 : Rat) / 4 := by
      rw [← circLift_abs hp0 hp1 hwb.1 hwb.2, hlift_m]; exact hum
    refine ⟨m, hmU, ?_, ?_⟩
    · have hqxm : flatCircle.q ⟨x, hx0, hx1⟩ m = (ux - um) * (ux - um) := by
        dsimp [flatCircle]
        rw [circDist_eq_lift_diff hp0 hp1 hx0 hx1 hwb.1 hwb.2 hxU hmU, hlift_m, ratAbs_sq]
      have hqmy : flatCircle.q m ⟨y, hy0, hy1⟩ = (um - uy) * (um - uy) := by
        dsimp [flatCircle]
        rw [circDist_eq_lift_diff hp0 hp1 hwb.1 hwb.2 hy0 hy1 hmU hyU, hlift_m, ratAbs_sq]
      have hqxy : flatCircle.q ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩ = (ux - uy) * (ux - uy) := by
        dsimp [flatCircle]
        rw [circDist_eq_lift_diff hp0 hp1 hx0 hx1 hy0 hy1 hxU hyU, ratAbs_sq]
      constructor
      · rw [hqxm, hqxy]; exact (rat_mid_eq ux uy).1
      · rw [hqmy, hqxy]; exact (rat_mid_eq ux uy).2
    · intro ⟨z, hz0, hz1⟩ hzU
      let uz := circLift p z
      have hqzm : circDist z m.val * circDist z m.val = (uz - um) * (uz - um) := by
        rw [circDist_eq_lift_diff hp0 hp1 hz0 hz1 hwb.1 hwb.2 hzU hmU, hlift_m, ratAbs_sq]
      have hqxy : circDist x y * circDist x y = (ux - uy) * (ux - uy) := by
        rw [circDist_eq_lift_diff hp0 hp1 hx0 hx1 hy0 hy1 hxU hyU, ratAbs_sq]
      have hqzx : circDist z x * circDist z x = (uz - ux) * (uz - ux) := by
        rw [circDist_eq_lift_diff hp0 hp1 hz0 hz1 hx0 hx1 hzU hxU, ratAbs_sq]
      have hqzy : circDist z y * circDist z y = (uz - uy) * (uz - uy) := by
        rw [circDist_eq_lift_diff hp0 hp1 hz0 hz1 hy0 hy1 hzU hyU, ratAbs_sq]
      show 4 * (circDist z m.val * circDist z m.val) + circDist x y * circDist x y ≤
        2 * (circDist z x * circDist z x) + 2 * (circDist z y * circDist z y)
      rw [hqzm, hqxy, hqzx, hqzy, rat_cn_eq ux uy uz]
      exact Rat.le_refl

private theorem circDist_zero_half : circDist 0 ((1 : Rat) / 2) = (1 : Rat) / 2 := by
  dsimp only [circDist]
  have hsub : (0 : Rat) - (1 : Rat) / 2 = -((1 : Rat) / 2) := by
    rw [Rat.sub_eq_add_neg, Rat.zero_add]
  have habs : ratAbs (-((1 : Rat) / 2)) = (1 : Rat) / 2 := by
    rw [ratAbs_neg]; dsimp only [ratAbs]; rw [if_pos (Rat.le_of_lt r_half_pos)]
  rw [hsub, habs, r2_mul_half, if_pos Rat.le_refl]

private theorem circDist_zero_qtr : circDist 0 ((1 : Rat) / 4) = (1 : Rat) / 4 := by
  dsimp only [circDist]
  have hsub : (0 : Rat) - (1 : Rat) / 4 = -((1 : Rat) / 4) := by
    rw [Rat.sub_eq_add_neg, Rat.zero_add]
  have habs : ratAbs (-((1 : Rat) / 4)) = (1 : Rat) / 4 := by
    rw [ratAbs_neg]; dsimp only [ratAbs]; rw [if_pos (Rat.le_of_lt r_qtr_pos)]
  rw [hsub, habs, r2_mul_qtr, if_pos (Rat.le_of_lt r_half_lt_one)]

private theorem circDist_qtr_half : circDist ((1 : Rat) / 4) ((1 : Rat) / 2) = (1 : Rat) / 4 := by
  dsimp only [circDist]
  have hsub : (1 : Rat) / 4 - (1 : Rat) / 2 = -((1 : Rat) / 4) := by
    rw [← rqtr_add_qtr, Rat.sub_eq_add_neg, rat_neg_add, ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
  have habs : ratAbs (-((1 : Rat) / 4)) = (1 : Rat) / 4 := by
    rw [ratAbs_neg]; dsimp only [ratAbs]; rw [if_pos (Rat.le_of_lt r_qtr_pos)]
  rw [hsub, habs, r2_mul_qtr, if_pos (Rat.le_of_lt r_half_lt_one)]

private theorem circDist_zero_3qtr : circDist 0 ((3 : Rat) / 4) = (1 : Rat) / 4 := by
  dsimp only [circDist]
  have hsub : (0 : Rat) - (3 : Rat) / 4 = -((3 : Rat) / 4) := by
    rw [Rat.sub_eq_add_neg, Rat.zero_add]
  have habs : ratAbs (-((3 : Rat) / 4)) = (3 : Rat) / 4 := by
    rw [ratAbs_neg]; dsimp only [ratAbs]; rw [if_pos r_3qtr_nonneg]
  have hgt : ¬ (2 * ((3 : Rat) / 4) ≤ 1) := by
    rw [Rat.not_le]
    apply rat_lt_of_mul_pos_lt (by decide : (0 : Rat) < 2)
    rw [Rat.mul_one, ← Rat.mul_assoc, ← r4_eq_2_2, r4_mul_3qtr]; decide
  rw [hsub, habs, if_neg hgt]
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 4)
  rw [rat_mul_sub, Rat.mul_one, r4_mul_3qtr, r4_mul_qtr, Rat.sub_eq_add_neg]
  exact (Rat.intCast_add 4 (-3)).symm

private theorem circDist_3qtr_half : circDist ((3 : Rat) / 4) ((1 : Rat) / 2) = (1 : Rat) / 4 := by
  dsimp only [circDist]
  have hsub : (3 : Rat) / 4 - (1 : Rat) / 2 = (1 : Rat) / 4 := by
    apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 4)
    rw [rat_mul_sub, r4_mul_3qtr, r4_mul_qtr, r4_eq_2_2, Rat.mul_assoc, r2_mul_half, Rat.mul_one,
        Rat.sub_eq_add_neg]
    exact (Rat.intCast_add 3 (-2)).symm
  have habs : ratAbs ((1 : Rat) / 4) = (1 : Rat) / 4 := by
    dsimp only [ratAbs]; rw [if_pos (Rat.le_of_lt r_qtr_pos)]
  rw [hsub, habs, r2_mul_qtr, if_pos (Rat.le_of_lt r_half_lt_one)]

private theorem r4_qtr_sq_eq_half_sq :
    4 * (((1 : Rat) / 4) * ((1 : Rat) / 4)) = ((1 : Rat) / 2) * ((1 : Rat) / 2) := by
  apply rat_eq_of_mul_pos_eq (by decide : (0 : Rat) < 4)
  rw [← Rat.mul_assoc, ← r16_eq_4_4, rqtr_sq, r16_mul_sxt, r4_eq_2_2]
  symm
  calc (2 * 2) * (((1 : Rat) / 2) * ((1 : Rat) / 2))
      = (2 * ((1 : Rat) / 2)) * (2 * ((1 : Rat) / 2)) := by
          simp only [Rat.mul_assoc, rat_mul_left_comm]
    _ = 1 * 1 := by rw [r2_mul_half]
    _ = 1 := Rat.one_mul 1

private theorem flatCircle_not_cat0 : ¬ IsCAT0 flatCircle := by
  intro hcat
  let p0 : CircPt := ⟨0, Rat.le_refl, by decide⟩
  let p2 : CircPt := ⟨(1 : Rat) / 2, Rat.le_of_lt r_half_pos, r_half_lt_one⟩
  let m1 : CircPt := ⟨(1 : Rat) / 4, Rat.le_of_lt r_qtr_pos, r_qtr_lt_one⟩
  let m2 : CircPt := ⟨(3 : Rat) / 4, r_3qtr_nonneg, r_3qtr_lt_one⟩
  have hm1 : IsMidpoint flatCircle p0 p2 m1 := by
    constructor
    · dsimp [flatCircle, p0, p2, m1]
      rw [circDist_zero_qtr, circDist_zero_half]; exact r4_qtr_sq_eq_half_sq
    · dsimp [flatCircle, p0, p2, m1]
      rw [circDist_qtr_half, circDist_zero_half]; exact r4_qtr_sq_eq_half_sq
  have hm2 : IsMidpoint flatCircle p0 p2 m2 := by
    constructor
    · dsimp [flatCircle, p0, p2, m2]
      rw [circDist_zero_3qtr, circDist_zero_half]; exact r4_qtr_sq_eq_half_sq
    · dsimp [flatCircle, p0, p2, m2]
      rw [circDist_3qtr_half, circDist_zero_half]; exact r4_qtr_sq_eq_half_sq
  have heq := part1_midpoint_unique flatCircle p0 p2 m1 m2 hcat hm1 hm2
  have hval : ((1 : Rat) / 4) = ((3 : Rat) / 4) := congrArg Subtype.val heq
  have h4 := congrArg (4 * ·) hval
  rw [r4_mul_qtr, r4_mul_3qtr] at h4
  exact (by decide : (1 : Rat) ≠ 3) h4

private theorem part4_witness :
    ∃ (E C : SqMetricSpace),
      (∃ _ : E.carrier, True) ∧
      (∃ _ : C.carrier, True) ∧
      IsCAT0 E ∧
      IsLocallyCAT0 C ∧
      ¬ IsCAT0 C ∧
      IsLocallyCAT0 (prodSqMetric E C) ∧
      ¬ IsCAT0 (prodSqMetric E C) := by
  have hEne : ∃ _ : euclidLine.carrier, True := ⟨0, trivial⟩
  have hCne : ∃ _ : flatCircle.carrier, True := ⟨⟨0, Rat.le_refl, by decide⟩, trivial⟩
  refine ⟨euclidLine, flatCircle, hEne, hCne, euclidLine_cat0, flatCircle_locally_cat0,
    flatCircle_not_cat0, ?_, ?_⟩
  · exact part2_local_prod_ascent euclidLine flatCircle
      (part1_global_to_local euclidLine euclidLine_cat0) flatCircle_locally_cat0
  · intro hprod
    exact flatCircle_not_cat0
      ((part2_global_prod_iff euclidLine flatCircle hEne hCne).mp hprod).2

/-! ## Assembly of Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_337275.main :=
  ⟨part1_midpoint_unique, part1_global_to_local, part1_ball_convex,
   part2_global_prod_iff, part2_local_prod_descent, part2_local_prod_ascent,
   part3_fix_locally_cat0, part4_witness⟩

end OMA.P_mo_337275

theorem OMA.solution : type_of% @OMA.S_mo_337275.main :=
  OMA.P_mo_337275.main_proof
