import OMAStatements.S_mo_318960

open OMA.S_mo_318960

/-! ## Section 1: Elementary field arithmetic helpers -/

private theorem div_eq_div_of_mul_eq {k : Type} [Field k] {a b c d : k}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    a * b⁻¹ = a * d * d⁻¹ * b⁻¹ := by
      rw [mul_assoc a d d⁻¹, mul_inv_cancel₀ hd, mul_one]
    _ = c * b * d⁻¹ * b⁻¹ := by rw [h]
    _ = c * d⁻¹ * (b * b⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = c * d⁻¹ := by rw [mul_inv_cancel₀ hb, mul_one]

private theorem two_mul_eq_zero_imp {k : Type} [Field k] {a : k}
    (h2 : (2 : k) ≠ 0) (h : a = -a) : a = 0 := by
  have hsum : (2 : k) * a = 0 := by
    calc
      (2 : k) * a = (1 + 1) * a := by rw [one_add_one_eq_two]
      _ = a + a := by rw [add_mul, one_mul]
      _ = a + (-a) := congrArg (a + ·) h
      _ = 0 := add_neg_cancel a
  rcases mul_eq_zero.mp hsum with h20 | ha0
  · exact False.elim (h2 h20)
  · exact ha0

private theorem one_sub_ne_zero {k : Type} [Field k] {lam : k} (hlam1 : lam ≠ 1) :
    (1 : k) - lam ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm hlam1)

private theorem lam_sub_one_ne_zero {k : Type} [Field k] {lam : k} (hlam1 : lam ≠ 1) :
    lam - 1 ≠ 0 :=
  sub_ne_zero.mpr hlam1

private theorem neg_sub_eq {k : Type} [Field k] (a b : k) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

/-! ## Section 2: Geometric 2-torsion translations on `E : y^2 = x(x - 1)(x - λ)` -/

private theorem transX_sub_one_p0 {k : Type} [Field k] (lam x : k) (hx0 : x ≠ 0) :
    lam / x - 1 = (lam - x) / x := by
  rw [sub_div, div_self hx0]

private theorem transX_sub_lam_p0 {k : Type} [Field k] (lam x : k) (hx0 : x ≠ 0) :
    lam / x - lam = lam * (1 - x) / x := by
  rw [mul_sub, mul_one, sub_div, mul_div_cancel_right₀ lam hx0]

private theorem transX_sub_one_p1 {k : Type} [Field k] (lam x : k) (hx1 : x ≠ 1) :
    (x - lam) / (x - 1) - 1 = (1 - lam) / (x - 1) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  calc
    (x - lam) / (x - 1) - 1 = (x - lam) / (x - 1) - (x - 1) / (x - 1) := by
      rw [div_self hx1']
    _ = ((x - lam) - (x - 1)) / (x - 1) := (sub_div _ _ _).symm
    _ = (1 - lam) / (x - 1) := by
      congr 1
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc
        x + -lam + (-x + 1) = (x + -x) + (1 + -lam) := by
          simp only [add_assoc, add_left_comm, add_comm]
        _ = 1 + -lam := by rw [add_neg_cancel, zero_add]
        _ = 1 - lam := (sub_eq_add_neg 1 lam).symm

private theorem transX_sub_lam_p1 {k : Type} [Field k] (lam x : k) (hx1 : x ≠ 1) :
    (x - lam) / (x - 1) - lam = (1 - lam) * x / (x - 1) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  calc
    (x - lam) / (x - 1) - lam = (x - lam) / (x - 1) - lam * (x - 1) / (x - 1) := by
      rw [mul_div_cancel_right₀ lam hx1']
    _ = ((x - lam) - lam * (x - 1)) / (x - 1) := (sub_div _ _ _).symm
    _ = (1 - lam) * x / (x - 1) := by
      congr 1
      rw [mul_sub, mul_one, sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc
        x + -lam + (-(lam * x) + lam) = (-lam + lam) + (x + -(lam * x)) := by
          simp only [add_assoc, add_left_comm, add_comm]
        _ = x + -(lam * x) := by rw [neg_add_cancel, zero_add]

private theorem transX_sub_one_plam {k : Type} [Field k] (lam x : k) (hxlam : x ≠ lam) :
    lam * (x - 1) / (x - lam) - 1 = (lam - 1) * x / (x - lam) := by
  have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  calc
    lam * (x - 1) / (x - lam) - 1 = lam * (x - 1) / (x - lam) - (x - lam) / (x - lam) := by
      rw [div_self hxl]
    _ = (lam * (x - 1) - (x - lam)) / (x - lam) := (sub_div _ _ _).symm
    _ = (lam - 1) * x / (x - lam) := by
      congr 1
      rw [mul_sub, mul_one, sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc
        lam * x + -lam + (-x + lam) = (-lam + lam) + (lam * x + -x) := by
          simp only [add_assoc, add_left_comm, add_comm]
        _ = lam * x + -x := by rw [neg_add_cancel, zero_add]

private theorem transX_sub_lam_plam {k : Type} [Field k] (lam x : k) (hxlam : x ≠ lam) :
    lam * (x - 1) / (x - lam) - lam = lam * (lam - 1) / (x - lam) := by
  have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  calc
    lam * (x - 1) / (x - lam) - lam
      = lam * (x - 1) / (x - lam) - lam * (x - lam) / (x - lam) := by
          rw [mul_div_cancel_right₀ lam hxl]
    _ = (lam * (x - 1) - lam * (x - lam)) / (x - lam) := (sub_div _ _ _).symm
    _ = lam * (lam - 1) / (x - lam) := by
      congr 1
      rw [mul_sub, mul_one, mul_sub, mul_sub, mul_one, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc
        lam * x + -lam + (-(lam * x) + lam * lam)
          = (lam * x + -(lam * x)) + (lam * lam + -lam) := by
              simp only [add_assoc, add_left_comm, add_comm]
        _ = lam * lam + -lam := by rw [add_neg_cancel, zero_add]

private theorem onLegendre_trans {k : Type} [Field k] (lam : k) (P : E2) (x y : k)
    (hE : OnLegendre lam x y) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxlam : x ≠ lam) :
    OnLegendre lam (transX lam P x) (transY lam P x y) := by
  cases P with
  | inf => exact hE
  | p0 =>
    show (-(lam * y) / (x * x)) * (-(lam * y) / (x * x)) =
      (lam / x) * (lam / x - 1) * (lam / x - lam)
    rw [transX_sub_one_p0 lam x hx0, transX_sub_lam_p0 lam x hx0]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, neg_mul_neg]
    have hx2 : x * x ≠ 0 := mul_ne_zero hx0 hx0
    apply div_eq_div_of_mul_eq (mul_ne_zero hx2 hx2) (mul_ne_zero hx2 hx0)
    have hprod : (lam - x) * (1 - x) = (x - 1) * (x - lam) := by
      rw [← neg_sub_eq x lam, ← neg_sub_eq x 1, neg_mul_neg, mul_comm]
    calc
      lam * y * (lam * y) * (x * x * x)
        = (lam * lam) * (y * y) * (x * x * x) := by
            simp only [mul_left_comm, mul_comm]
      _ = (lam * lam) * (x * (x - 1) * (x - lam)) * (x * x * x) := by rw [hE]
      _ = (lam * lam) * ((lam - x) * (1 - x)) * (x * x * (x * x)) := by
            rw [hprod]
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = lam * (lam - x) * (lam * (1 - x)) * (x * x * (x * x)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
  | p1 =>
    show (-((1 - lam) * y) / ((x - 1) * (x - 1))) * (-((1 - lam) * y) / ((x - 1) * (x - 1))) =
      ((x - lam) / (x - 1)) * ((x - lam) / (x - 1) - 1) * ((x - lam) / (x - 1) - lam)
    rw [transX_sub_one_p1 lam x hx1, transX_sub_lam_p1 lam x hx1]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, neg_mul_neg]
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hx12 : (x - 1) * (x - 1) ≠ 0 := mul_ne_zero hx1' hx1'
    apply div_eq_div_of_mul_eq (mul_ne_zero hx12 hx12) (mul_ne_zero hx12 hx1')
    calc
      (1 - lam) * y * ((1 - lam) * y) * ((x - 1) * (x - 1) * (x - 1))
        = (1 - lam) * (1 - lam) * (y * y) * ((x - 1) * (x - 1) * (x - 1)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (1 - lam) * (1 - lam) * (x * (x - 1) * (x - lam)) * ((x - 1) * (x - 1) * (x - 1)) := by
            rw [hE]
      _ = (x - lam) * (1 - lam) * ((1 - lam) * x) * ((x - 1) * (x - 1) * ((x - 1) * (x - 1))) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
  | plam =>
    show (-(lam * (lam - 1) * y) / ((x - lam) * (x - lam))) *
        (-(lam * (lam - 1) * y) / ((x - lam) * (x - lam))) =
      (lam * (x - 1) / (x - lam)) * (lam * (x - 1) / (x - lam) - 1) *
        (lam * (x - 1) / (x - lam) - lam)
    rw [transX_sub_one_plam lam x hxlam, transX_sub_lam_plam lam x hxlam]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, neg_mul_neg]
    have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
    have hxl2 : (x - lam) * (x - lam) ≠ 0 := mul_ne_zero hxl hxl
    apply div_eq_div_of_mul_eq (mul_ne_zero hxl2 hxl2) (mul_ne_zero hxl2 hxl)
    calc
      lam * (lam - 1) * y * (lam * (lam - 1) * y) * ((x - lam) * (x - lam) * (x - lam))
        = (lam * (lam - 1)) * (lam * (lam - 1)) * (y * y) * ((x - lam) * (x - lam) * (x - lam)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (lam * (lam - 1)) * (lam * (lam - 1)) * (x * (x - 1) * (x - lam)) *
            ((x - lam) * (x - lam) * (x - lam)) := by rw [hE]
      _ = lam * (x - 1) * ((lam - 1) * x) * (lam * (lam - 1)) *
            ((x - lam) * (x - lam) * ((x - lam) * (x - lam))) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem transX_comp {k : Type} [Field k] (lam : k) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (P Q : E2) (x : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxlam : x ≠ lam) :
    transX lam P (transX lam Q x) = transX lam (e2Add P Q) x := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have h1l : (1 : k) - lam ≠ 0 := one_sub_ne_zero hlam1
  have hl1 : lam - 1 ≠ 0 := lam_sub_one_ne_zero hlam1
  cases P <;> cases Q <;> simp only [transX, e2Add]
  · -- p0, p0
    rw [div_div_eq_mul_div, mul_comm lam x, mul_div_cancel_right₀ x hlam0]
  · -- p0, p1
    rw [div_div_eq_mul_div]
  · -- p0, plam
    rw [div_div_eq_mul_div, mul_comm lam (x - lam), mul_comm lam (x - 1),
      mul_div_mul_right (x - lam) (x - 1) hlam0]
  · -- p1, p0
    rw [transX_sub_lam_p0 lam x hx0, transX_sub_one_p0 lam x hx0,
      div_div_div_cancel_right₀ hx0, ← neg_sub_eq x 1, ← neg_sub_eq x lam,
      mul_neg, neg_div_neg_eq]
  · -- p1, p1
    rw [transX_sub_lam_p1 lam x hx1, transX_sub_one_p1 lam x hx1,
      div_div_div_cancel_right₀ hx1', mul_div_cancel_left₀ x h1l]
  · -- p1, plam
    rw [transX_sub_lam_plam lam x hxlam, transX_sub_one_plam lam x hxlam,
      div_div_div_cancel_right₀ hxl, mul_comm (lam - 1) x,
      mul_div_mul_right lam x hl1]
  · -- plam, p0
    rw [transX_sub_one_p0 lam x hx0, transX_sub_lam_p0 lam x hx0,
      ← mul_div_assoc, div_div_div_cancel_right₀ hx0,
      mul_div_mul_left (lam - x) (1 - x) hlam0, ← neg_sub_eq x lam, ← neg_sub_eq x 1,
      neg_div_neg_eq]
  · -- plam, p1
    rw [transX_sub_one_p1 lam x hx1, transX_sub_lam_p1 lam x hx1,
      ← mul_div_assoc, div_div_div_cancel_right₀ hx1', mul_comm (1 - lam) x,
      mul_div_mul_right lam x h1l]
  · -- plam, plam
    rw [transX_sub_one_plam lam x hxlam, transX_sub_lam_plam lam x hxlam,
      ← mul_div_assoc, div_div_div_cancel_right₀ hxl,
      mul_comm (lam - 1) x, ← mul_assoc lam x (lam - 1), mul_comm lam x,
      mul_assoc x lam (lam - 1), mul_div_cancel_right₀ x (mul_ne_zero hlam0 hl1)]

private theorem transY_comp {k : Type} [Field k] (lam : k) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (P Q : E2) (x y : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxlam : x ≠ lam) :
    transY lam P (transX lam Q x) (transY lam Q x y) = transY lam (e2Add P Q) x y := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have h1l : (1 : k) - lam ≠ 0 := one_sub_ne_zero hlam1
  have hl1 : lam - 1 ≠ 0 := lam_sub_one_ne_zero hlam1
  have hnl : (1 : k) - lam = -(lam - 1) := (neg_sub_eq lam 1).symm
  cases P <;> cases Q <;> simp only [transX, transY, e2Add]
  · -- p0, p0
    have hd : (lam / x) * (lam / x) ≠ 0 :=
      mul_ne_zero (div_ne_zero hlam0 hx0) (div_ne_zero hlam0 hx0)
    apply div_eq_of_eq_mul hd
    simp only [div_eq_mul_inv, mul_inv_rev, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- p0, p1
    have hd : ((x - lam) / (x - 1)) * ((x - lam) / (x - 1)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hxl hx1') (div_ne_zero hxl hx1')
    apply div_eq_div_of_mul_eq hd (mul_ne_zero hxl hxl)
    simp only [hnl, div_eq_mul_inv, mul_inv_rev, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- p0, plam
    have hd : (lam * (x - 1) / (x - lam)) * (lam * (x - 1) / (x - lam)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hlam0 hx1') hxl)
        (div_ne_zero (mul_ne_zero hlam0 hx1') hxl)
    apply div_eq_div_of_mul_eq hd (mul_ne_zero hx1' hx1')
    simp only [hnl, div_eq_mul_inv, mul_inv_rev, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- p1, p0
    rw [transX_sub_one_p0 lam x hx0]
    have hd : ((lam - x) / x) * ((lam - x) / x) ≠ 0 :=
      mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (Ne.symm hxlam)) hx0)
        (div_ne_zero (sub_ne_zero.mpr (Ne.symm hxlam)) hx0)
    apply div_eq_div_of_mul_eq hd (mul_ne_zero hxl hxl)
    have hnx : lam - x = -(x - lam) := (neg_sub_eq x lam).symm
    simp only [hnl, hnx, div_eq_mul_inv, mul_inv_rev, neg_mul, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- p1, p1
    rw [transX_sub_one_p1 lam x hx1]
    have hd : ((1 - lam) / (x - 1)) * ((1 - lam) / (x - 1)) ≠ 0 :=
      mul_ne_zero (div_ne_zero h1l hx1') (div_ne_zero h1l hx1')
    apply div_eq_of_eq_mul hd
    simp only [div_eq_mul_inv, mul_inv_rev, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- p1, plam
    rw [transX_sub_one_plam lam x hxlam]
    have hd : ((lam - 1) * x / (x - lam)) * ((lam - 1) * x / (x - lam)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hl1 hx0) hxl)
        (div_ne_zero (mul_ne_zero hl1 hx0) hxl)
    apply div_eq_div_of_mul_eq hd (mul_ne_zero hx0 hx0)
    simp only [hnl, div_eq_mul_inv, mul_inv_rev, neg_mul, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- plam, p0
    rw [transX_sub_lam_p0 lam x hx0]
    have hd : (lam * (1 - x) / x) * (lam * (1 - x) / x) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hlam0 (sub_ne_zero.mpr (Ne.symm hx1))) hx0)
        (div_ne_zero (mul_ne_zero hlam0 (sub_ne_zero.mpr (Ne.symm hx1))) hx0)
    apply div_eq_div_of_mul_eq hd (mul_ne_zero hx1' hx1')
    have hnx : (1 : k) - x = -(x - 1) := (neg_sub_eq x 1).symm
    simp only [hnl, hnx, div_eq_mul_inv, mul_inv_rev, neg_mul, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- plam, p1
    rw [transX_sub_lam_p1 lam x hx1]
    have hd : ((1 - lam) * x / (x - 1)) * ((1 - lam) * x / (x - 1)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero h1l hx0) hx1')
        (div_ne_zero (mul_ne_zero h1l hx0) hx1')
    apply div_eq_div_of_mul_eq hd (mul_ne_zero hx0 hx0)
    simp only [hnl, div_eq_mul_inv, mul_inv_rev, neg_mul, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]
  · -- plam, plam
    rw [transX_sub_lam_plam lam x hxlam]
    have hd : (lam * (lam - 1) / (x - lam)) * (lam * (lam - 1) / (x - lam)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hlam0 hl1) hxl)
        (div_ne_zero (mul_ne_zero hlam0 hl1) hxl)
    apply div_eq_of_eq_mul hd
    simp only [div_eq_mul_inv, mul_inv_rev, mul_neg, neg_neg,
      mul_assoc, mul_left_comm, mul_comm]

/-! ## Section 3: Function-field 2-cocycle and Theta group `G(D)` -/

private theorem canonFn_cocycle {k : Type} [Field k] (lam : k) (hlam0 : lam ≠ 0)
    (P Q : E2) (x : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxlam : x ≠ lam) :
    canonFn lam P x * canonFn lam Q (transX lam P x) =
      thetaCocycle lam P Q * canonFn lam (e2Add P Q) x := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  cases P <;> cases Q <;> simp only [canonFn, transX, thetaCocycle, e2Add, one_mul, mul_one]
  · -- p0, p0
    rw [div_mul_div_comm, one_mul, mul_div_cancel₀ lam hx0]
  · -- p0, p1
    rw [transX_sub_lam_p0 lam x hx0, div_div_div_cancel_right₀ hx0,
      mul_div_cancel_left₀ (1 - x) hlam0, ← neg_sub_eq x 1]
    simp only [div_eq_mul_inv, mul_neg, one_mul, mul_one, mul_comm]
  · -- p0, plam
    rw [transX_sub_one_p0 lam x hx0, div_div_div_cancel_right₀ hx0, ← neg_sub_eq x lam]
    simp only [div_eq_mul_inv, mul_neg, mul_one, mul_assoc, mul_left_comm, mul_comm]
  · -- p1, p0
    rw [div_mul_div_comm, mul_one]
    apply div_eq_div_of_mul_eq (mul_ne_zero hx0 (div_ne_zero hxl hx1')) hx0
    calc
      (x - lam) * x = (x - lam) * x * ((x - 1) * (x - 1)⁻¹) := by
        rw [mul_inv_cancel₀ hx1', mul_one]
      _ = (x - 1) * (x * ((x - lam) / (x - 1))) := by
        simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · -- p1, p1
    rw [transX_sub_lam_p1 lam x hx1, div_div_div_cancel_right₀ hx1', div_mul_div_comm,
      mul_comm x (x - lam), mul_div_mul_left ((1 - lam) * x) x hxl,
      mul_div_cancel_right₀ (1 - lam) hx0]
  · -- p1, plam
    rw [transX_sub_one_p1 lam x hx1, div_div_div_cancel_right₀ hx1', div_mul_div_comm,
      mul_comm x (x - lam), mul_div_mul_left (1 - lam) x hxl, mul_one_div]
  · -- plam, p0
    rw [div_mul_div_comm, mul_one, div_mul_div_comm, one_mul]
    apply div_eq_div_of_mul_eq (mul_ne_zero hx0 (div_ne_zero (mul_ne_zero hlam0 hx1') hxl))
      (mul_ne_zero hlam0 hx0)
    calc
      (x - 1) * (lam * x) = (x - 1) * (lam * x) * ((x - lam) * (x - lam)⁻¹) := by
        rw [mul_inv_cancel₀ hxl, mul_one]
      _ = (x - lam) * (x * (lam * (x - 1) / (x - lam))) := by
        simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · -- plam, p1
    rw [transX_sub_lam_plam lam x hxlam, div_div_div_cancel_right₀ hxl, div_mul_div_comm,
      mul_comm x (lam * (x - 1)), mul_comm lam (x - 1), mul_assoc (x - 1) lam x,
      mul_div_mul_left (lam * (lam - 1)) (lam * x) hx1',
      mul_div_mul_left (lam - 1) x hlam0, mul_one_div]
  · -- plam, plam
    rw [transX_sub_one_plam lam x hxlam, div_div_div_cancel_right₀ hxl, div_mul_div_comm,
      mul_comm x (lam * (x - 1)), mul_comm lam (x - 1), mul_assoc (x - 1) lam x,
      mul_div_mul_left ((lam - 1) * x) (lam * x) hx1',
      mul_div_mul_right (lam - 1) lam hx0]

private theorem thetaCocycle_ne_zero {k : Type} [Field k] (lam : k)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (P Q : E2) :
    thetaCocycle lam P Q ≠ 0 := by
  have h1l : (1 : k) - lam ≠ 0 := one_sub_ne_zero hlam1
  have hl1 : lam - 1 ≠ 0 := lam_sub_one_ne_zero hlam1
  cases P <;> cases Q <;> simp only [thetaCocycle]
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero
  · exact div_ne_zero one_ne_zero hlam0
  · exact neg_ne_zero.mpr one_ne_zero
  · exact neg_ne_zero.mpr (div_ne_zero one_ne_zero hlam0)
  · exact one_ne_zero
  · exact one_ne_zero
  · exact h1l
  · exact h1l
  · exact one_ne_zero
  · exact div_ne_zero one_ne_zero hlam0
  · exact hl1
  · exact div_ne_zero hl1 hlam0

private theorem e2Add_assoc (P Q R : E2) : e2Add (e2Add P Q) R = e2Add P (e2Add Q R) := by
  cases P <;> cases Q <;> cases R <;> rfl

private theorem e2Add_comm (P Q : E2) : e2Add P Q = e2Add Q P := by
  cases P <;> cases Q <;> rfl

private theorem e2Add_self (P : E2) : e2Add P P = .inf := by
  cases P <;> rfl

private theorem thetaCocycle_assoc {k : Type} [Field k] (lam : k)
    (P Q R : E2) :
    thetaCocycle lam P Q * thetaCocycle lam (e2Add P Q) R =
      thetaCocycle lam P (e2Add Q R) * thetaCocycle lam Q R := by
  have hnl : (1 : k) - lam = -(lam - 1) := (neg_sub_eq lam 1).symm
  cases P <;> cases Q <;> cases R <;>
    simp only [thetaCocycle, e2Add, hnl, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
      div_eq_mul_inv, mul_left_comm, mul_comm]

private theorem thetaCocycle_comm {k : Type} [Field k] (lam : k) (P Q : E2) :
    thetaCocycle lam P Q = weilPairing P Q * thetaCocycle lam Q P := by
  have hnl : (1 : k) - lam = -(lam - 1) := (neg_sub_eq lam 1).symm
  cases P <;> cases Q <;>
    simp only [thetaCocycle, weilPairing, hnl, one_mul, neg_one_mul, neg_neg]

private theorem thetaMul_assoc {k : Type} [Field k] (lam : k)
    (g h r : ThetaElem k) :
    thetaMul lam (thetaMul lam g h) r = thetaMul lam g (thetaMul lam h r) := by
  unfold thetaMul
  congr 1
  · exact e2Add_assoc g.pt h.pt r.pt
  · calc
      g.scalar * h.scalar * thetaCocycle lam g.pt h.pt * r.scalar *
          thetaCocycle lam (e2Add g.pt h.pt) r.pt
        = g.scalar * h.scalar * r.scalar *
            (thetaCocycle lam g.pt h.pt * thetaCocycle lam (e2Add g.pt h.pt) r.pt) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = g.scalar * h.scalar * r.scalar *
            (thetaCocycle lam g.pt (e2Add h.pt r.pt) * thetaCocycle lam h.pt r.pt) := by
            rw [thetaCocycle_assoc lam g.pt h.pt r.pt]
      _ = g.scalar * (h.scalar * r.scalar * thetaCocycle lam h.pt r.pt) *
            thetaCocycle lam g.pt (e2Add h.pt r.pt) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem thetaMul_comm_weil {k : Type} [Field k] (lam : k) (g h : ThetaElem k) :
    thetaMul lam g h = thetaMul lam ⟨.inf, weilPairing g.pt h.pt⟩ (thetaMul lam h g) := by
  unfold thetaMul
  congr 1
  · exact e2Add_comm g.pt h.pt
  · change g.scalar * h.scalar * thetaCocycle lam g.pt h.pt =
      weilPairing g.pt h.pt * (h.scalar * g.scalar * thetaCocycle lam h.pt g.pt) * 1
    rw [mul_one, thetaCocycle_comm lam g.pt h.pt]
    simp only [mul_assoc, mul_comm]

private theorem theta_center_iff {k : Type} [Field k] (lam : k)
    (h2 : (2 : k) ≠ 0) (hlam0 : lam ≠ 0) (g : ThetaElem k) (hg : g.scalar ≠ 0) :
    (∀ (h : ThetaElem k), h.scalar ≠ 0 → thetaMul lam g h = thetaMul lam h g) ↔
      g.pt = .inf := by
  constructor
  · intro hcomm
    cases hp : g.pt with
    | inf => rfl
    | p0 =>
      have heq := hcomm ⟨.p1, 1⟩ one_ne_zero
      have hsc := congrArg ThetaElem.scalar heq
      simp only [thetaMul, hp, thetaCocycle, mul_one, one_mul, mul_neg] at hsc
      exact False.elim (hg (two_mul_eq_zero_imp h2 hsc.symm))
    | p1 =>
      have heq := hcomm ⟨.p0, 1⟩ one_ne_zero
      have hsc := congrArg ThetaElem.scalar heq
      simp only [thetaMul, hp, thetaCocycle, mul_one, one_mul, mul_neg] at hsc
      exact False.elim (hg (two_mul_eq_zero_imp h2 hsc))
    | plam =>
      have heq := hcomm ⟨.p0, 1⟩ one_ne_zero
      have hsc := congrArg ThetaElem.scalar heq
      simp only [thetaMul, hp, thetaCocycle, mul_one, one_mul, mul_neg] at hsc
      have h0 : g.scalar * (1 / lam) = 0 := two_mul_eq_zero_imp h2 hsc
      rcases mul_eq_zero.mp h0 with hg0 | hl0
      · exact False.elim (hg hg0)
      · exact False.elim (div_ne_zero one_ne_zero hlam0 hl0)
  · intro hp h _
    rw [thetaMul_comm_weil lam g h, hp]
    unfold thetaMul weilPairing thetaCocycle
    simp only [e2Add, one_mul, mul_one]

/-! ## Section 4: Mumford action on `H^0(E, D)` and irreducibility -/

private theorem evalSection_thetaAct {k : Type} [Field k] (lam : k) (hlam0 : lam ≠ 0)
    (g : ThetaElem k) (s : SectionH0 k) (x : k)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxlam : x ≠ lam) :
    evalSection (thetaAct lam g s) x =
      g.scalar * canonFn lam g.pt x * evalSection s (transX lam g.pt x) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hxl : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  cases hp : g.pt with
  | inf =>
    simp only [thetaAct, hp, evalSection, canonFn, transX, mul_one, mul_add, mul_div_assoc]
  | p0 =>
    simp only [thetaAct, hp, evalSection, canonFn, transX]
    have h1 : g.scalar * (1 / x) * s.c0 = g.scalar * (s.c0 / x) := by
      rw [one_div, div_eq_mul_inv]
      simp only [mul_left_comm, mul_comm]
    have h2 : g.scalar * (1 / x) * (s.c1 / (lam / x)) = g.scalar * (s.c1 / lam) := by
      rw [div_div_eq_mul_div, mul_assoc, div_mul_div_comm, one_mul,
        mul_comm x lam, mul_div_mul_right s.c1 lam hx0]
    rw [mul_add, h1, h2, add_comm, mul_div_assoc]
  | p1 =>
    simp only [thetaAct, hp, evalSection, canonFn, transX]
    have hterm1 : (x - lam) / x * s.c0 = s.c0 - lam * s.c0 / x := by
      rw [sub_div, div_self hx0, sub_mul, one_mul, div_mul_eq_mul_div]
    have hterm2 : (x - lam) / x * (s.c1 / ((x - lam) / (x - 1))) = s.c1 - s.c1 / x := by
      rw [div_div_eq_mul_div, div_mul_div_comm, mul_comm x (x - lam),
        mul_div_mul_left (s.c1 * (x - 1)) x hxl, mul_sub, mul_one, sub_div,
        mul_div_cancel_right₀ s.c1 hx0]
    rw [mul_assoc, mul_add ((x - lam) / x), hterm1, hterm2, mul_div_assoc, ← mul_add]
    congr 1
    rw [sub_div, neg_div, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    simp only [add_assoc, add_left_comm, add_comm]
  | plam =>
    simp only [thetaAct, hp, evalSection, canonFn, transX]
    have hterm1 : (x - 1) / x * s.c0 = s.c0 - s.c0 / x := by
      rw [sub_div, div_self hx0, sub_mul, one_mul, one_div_mul_eq_div]
    have hterm2 : (x - 1) / x * (s.c1 / (lam * (x - 1) / (x - lam))) =
        s.c1 / lam - s.c1 / x := by
      rw [div_div_eq_mul_div, div_mul_div_comm, mul_comm x (lam * (x - 1)),
        mul_comm lam (x - 1), mul_assoc (x - 1) lam x,
        mul_div_mul_left (s.c1 * (x - lam)) (lam * x) hx1', mul_sub, sub_div,
        mul_div_mul_right s.c1 lam hx0, mul_comm s.c1 lam, mul_div_mul_left s.c1 x hlam0]
    rw [mul_assoc, mul_add ((x - 1) / x), hterm1, hterm2, mul_div_assoc, ← mul_add]
    congr 1
    rw [sub_div, neg_div, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    simp only [add_assoc, add_left_comm]

private theorem smulSection_smul {k : Type} [Field k] (a b : k) (s : SectionH0 k) :
    smulSection a (smulSection b s) = smulSection (a * b) s := by
  unfold smulSection
  congr 1 <;> rw [mul_assoc]

private theorem thetaAct_smul_left {k : Type} [Field k] (lam : k) (P : E2) (c : k)
    (s : SectionH0 k) :
    thetaAct lam ⟨P, c⟩ s = smulSection c (thetaAct lam ⟨P, 1⟩ s) := by
  cases P <;> simp only [thetaAct, smulSection, one_mul]

private theorem thetaAct_smul_right {k : Type} [Field k] (lam : k) (g : ThetaElem k) (c : k)
    (s : SectionH0 k) :
    thetaAct lam g (smulSection c s) = smulSection c (thetaAct lam g s) := by
  cases hp : g.pt <;> simp only [thetaAct, hp, smulSection]
  · congr 1 <;> simp only [mul_left_comm]
  · congr 1
    · rw [mul_div_assoc]
      simp only [mul_left_comm]
    · simp only [mul_left_comm]
  · congr 1
    · rw [← mul_add]
      simp only [mul_left_comm]
    · rw [← mul_assoc lam c s.c0, mul_comm lam c, mul_assoc c lam s.c0,
        ← mul_neg, ← mul_sub]
      simp only [mul_left_comm]
  · congr 1
    · rw [mul_div_assoc, ← mul_add]
      simp only [mul_left_comm]
    · rw [← mul_neg, ← mul_sub]
      simp only [mul_left_comm]

private theorem thetaAct_unit_mul {k : Type} [Field k] (lam : k) (hlam0 : lam ≠ 0)
    (P Q : E2) (s : SectionH0 k) :
    thetaAct lam ⟨e2Add P Q, thetaCocycle lam P Q⟩ s =
      thetaAct lam ⟨P, 1⟩ (thetaAct lam ⟨Q, 1⟩ s) := by
  cases P <;> cases Q <;> simp only [thetaAct, e2Add, thetaCocycle, one_mul]
  · -- p0, p0
    congr 1 <;> rw [one_div_mul_eq_div]
  · -- p0, p1
    congr 1
    · rw [neg_one_mul, sub_div, neg_div, mul_div_cancel_left₀ s.c0 hlam0,
        neg_add, sub_eq_add_neg]
    · rw [neg_one_mul, sub_eq_add_neg, neg_add, neg_neg, neg_neg]
  · -- p0, plam
    congr 1
    · rw [neg_mul, one_div_mul_eq_div, sub_eq_add_neg, ← neg_div, neg_add]
    · rw [neg_mul, one_div_mul_eq_div, sub_eq_add_neg, ← neg_div, neg_add,
        neg_neg, neg_neg, add_div, mul_div_cancel_left₀ s.c0 hlam0]
  · -- p1, p0
    congr 1
    · rw [add_comm]
    · rw [mul_div_cancel₀ s.c1 hlam0, sub_eq_add_neg, sub_eq_add_neg, add_comm]
  · -- p1, p1
    congr 1
    · rw [sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg]
      calc
        s.c0 + -(lam * s.c0) = (s.c1 + -s.c1) + (s.c0 + -(lam * s.c0)) := by
          rw [add_neg_cancel, zero_add]
        _ = s.c0 + s.c1 + (-(lam * s.c0) + -s.c1) := by
          simp only [add_assoc, add_left_comm, add_comm]
    · rw [sub_mul, one_mul, mul_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_neg, neg_neg]
      calc
        s.c1 + -(lam * s.c1) = (-(lam * s.c0) + lam * s.c0) + (s.c1 + -(lam * s.c1)) := by
          rw [neg_add_cancel, zero_add]
        _ = -(lam * s.c0) + -(lam * s.c1) + (lam * s.c0 + s.c1) := by
          simp only [add_assoc, add_left_comm, add_comm]
  · -- p1, plam
    congr 1
    · rw [sub_mul, one_mul, mul_div_cancel₀ s.c1 hlam0, sub_eq_add_neg, sub_eq_add_neg]
      calc
        s.c1 / lam + -s.c1 = (s.c0 + -s.c0) + (s.c1 / lam + -s.c1) := by
          rw [add_neg_cancel, zero_add]
        _ = s.c0 + s.c1 / lam + (-s.c0 + -s.c1) := by
          simp only [add_assoc, add_left_comm]
    · rw [sub_mul, one_mul, mul_add, mul_div_cancel₀ s.c1 hlam0,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add,
        neg_neg, neg_neg]
      calc
        s.c0 + -(lam * s.c0) = (-s.c1 + s.c1) + (s.c0 + -(lam * s.c0)) := by
          rw [neg_add_cancel, zero_add]
        _ = -(lam * s.c0) + -s.c1 + (s.c0 + s.c1) := by
          simp only [add_assoc, add_left_comm, add_comm]
  · -- plam, p0
    congr 1
    · rw [one_div_mul_eq_div, add_div, add_comm]
    · rw [one_div_mul_eq_div, sub_div, neg_div, mul_div_cancel_left₀ s.c0 hlam0,
        sub_eq_add_neg, sub_eq_add_neg, add_comm]
  · -- plam, p1
    congr 1
    · rw [sub_mul, one_mul, mul_div_cancel₀ s.c1 hlam0, sub_div, neg_div,
        mul_div_cancel_left₀ s.c0 hlam0, sub_eq_add_neg, sub_eq_add_neg]
      calc
        s.c1 + -(s.c1 / lam) = (s.c0 + -s.c0) + (s.c1 + -(s.c1 / lam)) := by
          rw [add_neg_cancel, zero_add]
        _ = s.c0 + s.c1 + (-s.c0 + -(s.c1 / lam)) := by
          simp only [add_assoc, add_left_comm]
    · rw [sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_neg, neg_neg]
      calc
        lam * s.c0 + -s.c0 = (-s.c1 + s.c1) + (lam * s.c0 + -s.c0) := by
          rw [neg_add_cancel, zero_add]
        _ = -s.c0 + -s.c1 + (lam * s.c0 + s.c1) := by
          simp only [add_assoc, add_left_comm, add_comm]
  · -- plam, plam
    congr 1
    · rw [sub_div, div_self hlam0, sub_mul, one_mul, one_div_mul_eq_div,
        sub_div, neg_div, sub_eq_add_neg, sub_eq_add_neg]
      calc
        s.c0 + -(s.c0 / lam) = (s.c1 / lam + -(s.c1 / lam)) + (s.c0 + -(s.c0 / lam)) := by
          rw [add_neg_cancel, zero_add]
        _ = s.c0 + s.c1 / lam + (-(s.c0 / lam) + -(s.c1 / lam)) := by
          simp only [add_assoc, add_left_comm, add_comm]
    · rw [sub_div, div_self hlam0, sub_mul, one_mul, one_div_mul_eq_div,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add,
        neg_neg, neg_neg]
      calc
        s.c1 + -(s.c1 / lam) = (-s.c0 + s.c0) + (s.c1 + -(s.c1 / lam)) := by
          rw [neg_add_cancel, zero_add]
        _ = -s.c0 + -(s.c1 / lam) + (s.c0 + s.c1) := by
          simp only [add_assoc, add_left_comm, add_comm]

private theorem thetaAct_mul {k : Type} [Field k] (lam : k) (hlam0 : lam ≠ 0)
    (g h : ThetaElem k) (s : SectionH0 k) :
    thetaAct lam (thetaMul lam g h) s = thetaAct lam g (thetaAct lam h s) := by
  unfold thetaMul
  rw [thetaAct_smul_left lam (e2Add g.pt h.pt) (g.scalar * h.scalar * thetaCocycle lam g.pt h.pt) s]
  rw [← smulSection_smul (g.scalar * h.scalar) (thetaCocycle lam g.pt h.pt)]
  rw [← thetaAct_smul_left lam (e2Add g.pt h.pt) (thetaCocycle lam g.pt h.pt) s]
  rw [thetaAct_unit_mul lam hlam0 g.pt h.pt s]
  rw [← smulSection_smul g.scalar h.scalar]
  rw [← thetaAct_smul_right lam ⟨g.pt, 1⟩ h.scalar (thetaAct lam ⟨h.pt, 1⟩ s)]
  rw [← thetaAct_smul_left lam g.pt g.scalar]
  rw [← thetaAct_smul_left lam h.pt h.scalar]

private theorem thetaAct_irreducible {k : Type} [Field k] (lam : k)
    (h2 : (2 : k) ≠ 0) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ¬ ∃ (v : SectionH0 k),
      (v.c0 ≠ 0 ∨ v.c1 ≠ 0) ∧
      ∀ (g : ThetaElem k), g.scalar ≠ 0 →
        ∃ (a : k), thetaAct lam g v = smulSection a v := by
  rintro ⟨v, hvne, hinv⟩
  let g0 : ThetaElem k := ⟨.p0, 1⟩
  let g1 : ThetaElem k := ⟨.p1, 1⟩
  rcases hinv g0 one_ne_zero with ⟨a, ha⟩
  rcases hinv g1 one_ne_zero with ⟨b, hb⟩
  have h01 : thetaAct lam (thetaMul lam g0 g1) v = smulSection (a * b) v := by
    rw [thetaAct_mul lam hlam0 g0 g1 v, hb, thetaAct_smul_right, ha, smulSection_smul, mul_comm]
  have h10 : thetaAct lam (thetaMul lam g1 g0) v = smulSection (a * b) v := by
    rw [thetaAct_mul lam hlam0 g1 g0 v, ha, thetaAct_smul_right, hb, smulSection_smul]
  have hcomm : thetaMul lam g0 g1 = thetaMul lam ⟨.inf, -1⟩ (thetaMul lam g1 g0) :=
    thetaMul_comm_weil lam g0 g1
  have hneg : smulSection (a * b) v = smulSection (-(a * b)) v := by
    calc
      smulSection (a * b) v = thetaAct lam (thetaMul lam g0 g1) v := h01.symm
      _ = thetaAct lam (thetaMul lam ⟨.inf, -1⟩ (thetaMul lam g1 g0)) v := by rw [hcomm]
      _ = thetaAct lam ⟨.inf, -1⟩ (thetaAct lam (thetaMul lam g1 g0) v) :=
            thetaAct_mul lam hlam0 _ _ v
      _ = thetaAct lam ⟨.inf, -1⟩ (smulSection (a * b) v) := by rw [h10]
      _ = smulSection (-(a * b)) v := by
            unfold thetaAct smulSection
            simp only [neg_mul, one_mul]
  have hab : a * b = 0 := by
    rcases hvne with hv0 | hv1
    · have hc0 := congrArg SectionH0.c0 hneg
      simp only [smulSection, neg_mul] at hc0
      have h0 : a * b * v.c0 = 0 := two_mul_eq_zero_imp h2 hc0
      exact (mul_eq_zero.mp h0).resolve_right hv0
    · have hc1 := congrArg SectionH0.c1 hneg
      simp only [smulSection, neg_mul] at hc1
      have h0 : a * b * v.c1 = 0 := two_mul_eq_zero_imp h2 hc1
      exact (mul_eq_zero.mp h0).resolve_right hv1
  rcases mul_eq_zero.mp hab with ha0 | hb0
  · have hsq : thetaAct lam (thetaMul lam g0 g0) v = smulSection 0 v := by
      rw [thetaAct_mul lam hlam0 g0 g0 v, ha, ha0, thetaAct_smul_right, ha, ha0,
        smulSection_smul, mul_zero]
    have hl : thetaAct lam (thetaMul lam g0 g0) v = smulSection (1 / lam) v := by
      simp only [thetaMul, g0, e2Add, thetaCocycle, one_mul, thetaAct, smulSection]
    have heq : smulSection (1 / lam) v = smulSection 0 v := hl.symm.trans hsq
    have hlam_inv : (1 : k) / lam ≠ 0 := div_ne_zero one_ne_zero hlam0
    rcases hvne with hv0 | hv1
    · have hc0 := congrArg SectionH0.c0 heq
      simp only [smulSection, zero_mul] at hc0
      exact hv0 ((mul_eq_zero.mp hc0).resolve_left hlam_inv)
    · have hc1 := congrArg SectionH0.c1 heq
      simp only [smulSection, zero_mul] at hc1
      exact hv1 ((mul_eq_zero.mp hc1).resolve_left hlam_inv)
  · have hsq : thetaAct lam (thetaMul lam g1 g1) v = smulSection 0 v := by
      rw [thetaAct_mul lam hlam0 g1 g1 v, hb, hb0, thetaAct_smul_right, hb, hb0,
        smulSection_smul, mul_zero]
    have hl : thetaAct lam (thetaMul lam g1 g1) v = smulSection (1 - lam) v := by
      simp only [thetaMul, g1, e2Add, thetaCocycle, one_mul, thetaAct, smulSection]
    have heq : smulSection (1 - lam) v = smulSection 0 v := hl.symm.trans hsq
    have h1l : (1 : k) - lam ≠ 0 := one_sub_ne_zero hlam1
    rcases hvne with hv0 | hv1
    · have hc0 := congrArg SectionH0.c0 heq
      simp only [smulSection, zero_mul] at hc0
      exact hv0 ((mul_eq_zero.mp hc0).resolve_left h1l)
    · have hc1 := congrArg SectionH0.c1 heq
      simp only [smulSection, zero_mul] at hc1
      exact hv1 ((mul_eq_zero.mp hc1).resolve_left h1l)

/-! ## Section 5: Canonical algebraic theta-functions and Schrödinger representation -/

private theorem theta_basis_rep {k : Type} [Field k] (lam : k)
    (h2 : (2 : k) ≠ 0) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (mu nu : k) (hmu : mu * mu = lam) (hnu : nu * nu = 1 - lam) :
    let g0 : ThetaElem k := ⟨.p0, mu⟩
    let g1 : ThetaElem k := ⟨.p1, nu⁻¹⟩
    let t0 : SectionH0 k := theta0 mu
    let t1 : SectionH0 k := theta1 mu nu
    thetaMul lam g0 g0 = thetaOne ∧
    thetaMul lam g1 g1 = thetaOne ∧
    thetaMul lam g0 g1 = thetaMul lam ⟨.inf, -1⟩ (thetaMul lam g1 g0) ∧
    thetaAct lam g0 t0 = t0 ∧
    thetaAct lam g0 t1 = smulSection (-1) t1 ∧
    thetaAct lam g1 t0 = t1 ∧
    thetaAct lam g1 t1 = t0 ∧
    ∀ (s : SectionH0 k), ∃ (a b : k),
      s = addSection (smulSection a t0) (smulSection b t1) ∧
      ∀ (a' b' : k),
        s = addSection (smulSection a' t0) (smulSection b' t1) →
        a' = a ∧ b' = b := by
  intro g0 g1 t0 t1
  have hmu0 : mu ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmu
    exact hlam0 hmu.symm
  have hnu0 : nu ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnu
    exact one_sub_ne_zero hlam1 hnu.symm
  have h1mu : (1 : k) + mu ≠ 0 := by
    intro h0
    have hm : mu = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hm, neg_mul_neg, one_mul] at hmu
    exact hlam1 hmu.symm
  have hg0sq : thetaMul lam g0 g0 = thetaOne := by
    unfold thetaMul thetaOne
    simp only [g0, e2Add, thetaCocycle]
    congr 1
    rw [hmu, mul_one_div, div_self hlam0]
  have hg1sq : thetaMul lam g1 g1 = thetaOne := by
    unfold thetaMul thetaOne
    simp only [g1, e2Add, thetaCocycle]
    congr 1
    rw [← hnu, ← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero hnu0 hnu0)]
  have hcomm : thetaMul lam g0 g1 = thetaMul lam ⟨.inf, -1⟩ (thetaMul lam g1 g0) :=
    thetaMul_comm_weil lam g0 g1
  have hg0t0 : thetaAct lam g0 t0 = t0 := by
    simp only [g0, t0, thetaAct, theta0]
    congr 1
    · rw [← mul_div_assoc, hmu, div_self hlam0]
    · rw [mul_one]
  have hg1t0 : thetaAct lam g1 t0 = t1 := by
    simp only [g1, t0, t1, thetaAct, theta0, theta1]
    congr 1
    · rw [← div_eq_inv_mul]
    · rw [mul_one, ← hmu, sub_eq_add_neg, ← neg_add, mul_neg,
        ← div_eq_inv_mul, add_mul, one_mul, add_comm (mu * mu) mu]
  have hg1t1 : thetaAct lam g1 t1 = t0 := by
    calc
      thetaAct lam g1 t1 = thetaAct lam g1 (thetaAct lam g1 t0) := by rw [hg1t0]
      _ = thetaAct lam (thetaMul lam g1 g1) t0 := (thetaAct_mul lam hlam0 g1 g1 t0).symm
      _ = thetaAct lam thetaOne t0 := by rw [hg1sq]
      _ = t0 := by simp only [thetaAct, thetaOne, one_mul]
  have hg0t1 : thetaAct lam g0 t1 = smulSection (-1) t1 := by
    calc
      thetaAct lam g0 t1 = thetaAct lam g0 (thetaAct lam g1 t0) := by rw [hg1t0]
      _ = thetaAct lam (thetaMul lam g0 g1) t0 := (thetaAct_mul lam hlam0 g0 g1 t0).symm
      _ = thetaAct lam (thetaMul lam ⟨.inf, -1⟩ (thetaMul lam g1 g0)) t0 := by rw [hcomm]
      _ = thetaAct lam ⟨.inf, -1⟩ (thetaAct lam (thetaMul lam g1 g0) t0) :=
            thetaAct_mul lam hlam0 _ _ t0
      _ = thetaAct lam ⟨.inf, -1⟩ (thetaAct lam g1 (thetaAct lam g0 t0)) := by
            rw [thetaAct_mul lam hlam0 g1 g0 t0]
      _ = thetaAct lam ⟨.inf, -1⟩ t1 := by rw [hg0t0, hg1t0]
      _ = smulSection (-1) t1 := rfl
  refine ⟨hg0sq, hg1sq, hcomm, hg0t0, hg0t1, hg1t0, hg1t1, ?_⟩
  intro s
  let a : k := (s.c0 + s.c1 / mu) / 2
  let b : k := (s.c0 - s.c1 / mu) * nu / (2 * (1 + mu))
  have hrep : s = addSection (smulSection a t0) (smulSection b t1) := by
    have hb_coeff : b * ((1 + mu) / nu) = (s.c0 - s.c1 / mu) / 2 := by
      simp only [b]
      rw [div_mul_div_comm, mul_assoc (s.c0 - s.c1 / mu) nu (1 + mu),
        mul_comm nu (1 + mu), ← mul_assoc (s.c0 - s.c1 / mu) (1 + mu) nu,
        mul_div_mul_right ((s.c0 - s.c1 / mu) * (1 + mu)) (2 * (1 + mu)) hnu0,
        mul_div_mul_right (s.c0 - s.c1 / mu) 2 h1mu]
    have hb_coeff2 : b * -((1 + mu) * mu / nu) = -((s.c0 - s.c1 / mu) / 2 * mu) := by
      rw [mul_neg, ← div_mul_eq_mul_div (1 + mu) nu mu, ← mul_assoc b ((1 + mu) / nu) mu,
        hb_coeff]
    cases s with
    | mk s0 s1 =>
      simp only [addSection, smulSection, t0, t1, theta0, theta1, mul_one]
      congr 1
      · rw [hb_coeff]
        simp only [a]
        rw [← add_div]
        have hnum : s0 + s1 / mu + (s0 - s1 / mu) = 2 * s0 := by
          rw [sub_eq_add_neg]
          calc
            s0 + s1 / mu + (s0 + -(s1 / mu)) = (s1 / mu + -(s1 / mu)) + (s0 + s0) := by
              simp only [add_assoc, add_left_comm, add_comm]
            _ = 2 * s0 := by
              rw [add_neg_cancel, zero_add, ← one_add_one_eq_two, add_mul, one_mul]
        rw [hnum, mul_div_cancel_left₀ s0 h2]
      · rw [hb_coeff2]
        simp only [a]
        rw [← neg_mul, ← add_mul, ← neg_div, ← add_div, sub_eq_add_neg, neg_add, neg_neg]
        have hnum : s0 + s1 / mu + (-s0 + s1 / mu) = 2 * (s1 / mu) := by
          calc
            s0 + s1 / mu + (-s0 + s1 / mu) = (s0 + -s0) + (s1 / mu + s1 / mu) := by
              simp only [add_assoc, add_left_comm, add_comm]
            _ = 2 * (s1 / mu) := by
              rw [add_neg_cancel, zero_add, ← one_add_one_eq_two, add_mul, one_mul]
        rw [hnum, mul_div_cancel_left₀ (s1 / mu) h2, div_mul_cancel₀ s1 hmu0]
  refine ⟨a, b, hrep, ?_⟩
  intro a' b' hrep'
  have heq : addSection (smulSection a' t0) (smulSection b' t1) =
      addSection (smulSection a t0) (smulSection b t1) := hrep'.symm.trans hrep
  have hc0 := congrArg SectionH0.c0 heq
  have hc1 := congrArg SectionH0.c1 heq
  simp only [addSection, smulSection, t0, t1, theta0, theta1, mul_one] at hc0 hc1
  have hc1' : a' - b' * ((1 + mu) / nu) = a - b * ((1 + mu) / nu) := by
    have hmul : (a' - b' * ((1 + mu) / nu)) * mu = (a - b * ((1 + mu) / nu)) * mu := by
      rw [sub_mul, sub_mul, mul_assoc b' ((1 + mu) / nu) mu,
        mul_assoc b ((1 + mu) / nu) mu, div_mul_eq_mul_div (1 + mu) nu mu,
        sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg]
      exact hc1
    exact mul_right_cancel₀ hmu0 hmul
  have ha_eq : a' = a := by
    have hsum : (a' + b' * ((1 + mu) / nu)) + (a' - b' * ((1 + mu) / nu)) =
        (a + b * ((1 + mu) / nu)) + (a - b * ((1 + mu) / nu)) := by
      rw [hc0, hc1']
    have h2eq : (2 : k) * a' = (2 : k) * a := by
      have hsimp : ∀ x y : k, (x + y) + (x - y) = (2 : k) * x := by
        intro x y
        rw [sub_eq_add_neg]
        calc
          x + y + (x + -y) = (y + -y) + (x + x) := by
            simp only [add_assoc, add_left_comm, add_comm]
          _ = 2 * x := by
            rw [add_neg_cancel, zero_add, ← one_add_one_eq_two, add_mul, one_mul]
      rw [hsimp a' _, hsimp a _] at hsum
      exact hsum
    exact mul_left_cancel₀ h2 h2eq
  have hb_eq : b' = b := by
    rw [ha_eq] at hc0
    have hterm : b' * ((1 + mu) / nu) = b * ((1 + mu) / nu) := add_left_cancel hc0
    exact mul_right_cancel₀ (div_ne_zero h1mu hnu0) hterm
  exact ⟨ha_eq, hb_eq⟩

/-! ## Section 6: Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_318960.main := by
  intro k _ lam h2 hlam0 hlam1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q x y hE hx0 hx1 hxlam
    exact ⟨onLegendre_trans lam P x y hE hx0 hx1 hxlam,
      transX_comp lam hlam0 hlam1 P Q x hx0 hx1 hxlam,
      transY_comp lam hlam0 hlam1 P Q x y hx0 hx1 hxlam⟩
  · intro P Q x hx0 hx1 hxlam
    exact canonFn_cocycle lam hlam0 P Q x hx0 hx1 hxlam
  · intro g h r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hg hh
      exact mul_ne_zero (mul_ne_zero hg hh) (thetaCocycle_ne_zero lam hlam0 hlam1 g.pt h.pt)
    · intro hg
      exact inv_ne_zero (mul_ne_zero hg (thetaCocycle_ne_zero lam hlam0 hlam1 g.pt g.pt))
    · exact thetaMul_assoc lam g h r
    · cases g with
      | mk pt sc =>
        unfold thetaMul thetaOne
        simp only [e2Add, thetaCocycle, one_mul, mul_one]
    · cases g with
      | mk pt sc =>
        unfold thetaMul thetaOne
        cases pt <;> simp only [e2Add, thetaCocycle, mul_one]
    · intro hg
      unfold thetaMul thetaInv thetaOne
      congr 1
      · exact e2Add_self g.pt
      · have hcoc : thetaCocycle lam g.pt g.pt ≠ 0 :=
          thetaCocycle_ne_zero lam hlam0 hlam1 g.pt g.pt
        rw [mul_assoc g.scalar (g.scalar * thetaCocycle lam g.pt g.pt)⁻¹,
          mul_comm (g.scalar * thetaCocycle lam g.pt g.pt)⁻¹ (thetaCocycle lam g.pt g.pt),
          ← mul_assoc g.scalar (thetaCocycle lam g.pt g.pt),
          mul_inv_cancel₀ (mul_ne_zero hg hcoc)]
    · intro hg
      unfold thetaMul thetaInv thetaOne
      congr 1
      · exact e2Add_self g.pt
      · have hcoc : thetaCocycle lam g.pt g.pt ≠ 0 :=
          thetaCocycle_ne_zero lam hlam0 hlam1 g.pt g.pt
        rw [mul_assoc (g.scalar * thetaCocycle lam g.pt g.pt)⁻¹,
          inv_mul_cancel₀ (mul_ne_zero hg hcoc)]
    · exact thetaMul_comm_weil lam g h
  · intro g hg
    exact theta_center_iff lam h2 hlam0 g hg
  · intro g h s
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hx1 hxlam
      exact evalSection_thetaAct lam hlam0 g s x hx0 hx1 hxlam
    · simp only [thetaAct, thetaOne, one_mul]
    · exact thetaAct_mul lam hlam0 g h s
  · exact thetaAct_irreducible lam h2 hlam0 hlam1
  · intro mu nu hmu hnu
    exact theta_basis_rep lam h2 hlam0 hlam1 mu nu hmu hnu
