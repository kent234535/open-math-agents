import OMAStatements.S_mo_435255

namespace OMA.S_mo_435255

private lemma dot3_comm (x y : Fin 3 → ℝ) : dot3 x y = dot3 y x := by
  unfold dot3
  ring

private lemma dot3_nonneg (x : Fin 3 → ℝ) : 0 ≤ dot3 x x := by
  unfold dot3
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

private lemma norm3_nonneg (x : Fin 3 → ℝ) : 0 ≤ norm3 x := by
  unfold norm3
  exact Real.sqrt_nonneg _

private lemma norm3_sq (x : Fin 3 → ℝ) : (norm3 x) ^ 2 = dot3 x x := by
  unfold norm3
  exact Real.sq_sqrt (dot3_nonneg x)

private lemma norm3_pos_of_dot3_ne_zero (x y : Fin 3 → ℝ) (h : dot3 x y ≠ 0) : 0 < norm3 x := by
  have hxx : dot3 x x ≠ 0 := by
    intro h0
    have hx : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      unfold dot3 at h0
      exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)],
             by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)],
             by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]⟩
    apply h
    unfold dot3
    rw [hx.1, hx.2.1, hx.2.2]
    ring
  unfold norm3
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne (dot3_nonneg x) (Ne.symm hxx))

private lemma triArea_nonneg (a b c : Fin 3 → ℝ) : 0 ≤ triArea a b c := by
  unfold triArea
  have h := norm3_nonneg (cross3 (vecSub b a) (vecSub c a))
  linarith

private lemma tetraArea_nonneg (p : Fin 4 → (Fin 3 → ℝ)) : 0 ≤ tetraArea p := by
  unfold tetraArea
  have h1 := triArea_nonneg (p 1) (p 2) (p 3)
  have h2 := triArea_nonneg (p 0) (p 2) (p 3)
  have h3 := triArea_nonneg (p 0) (p 3) (p 1)
  have h4 := triArea_nonneg (p 0) (p 1) (p 2)
  linarith

private lemma tetraVol_nonneg (p : Fin 4 → (Fin 3 → ℝ)) : 0 ≤ tetraVol p := by
  unfold tetraVol
  have h : 0 ≤ |dot3 (vecSub (p 1) (p 0)) (cross3 (vecSub (p 2) (p 0)) (vecSub (p 3) (p 0)))| :=
    abs_nonneg _
  linarith

private def symDet (a b c d e f : ℝ) : ℝ :=
  a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2

private lemma symDet_rank1_add (a b c d e f w x0 x1 x2 : ℝ) :
    symDet (a + w * x0 * x0) (b + w * x1 * x1) (c + w * x2 * x2)
      (d + w * x0 * x1) (e + w * x0 * x2) (f + w * x1 * x2) =
    symDet a b c d e f +
      w * ((b * c - f ^ 2) * x0 ^ 2 + (a * c - e ^ 2) * x1 ^ 2 + (a * b - d ^ 2) * x2 ^ 2 +
        2 * (e * f - c * d) * x0 * x1 + 2 * (d * f - b * e) * x0 * x2 +
        2 * (d * e - a * f) * x1 * x2) := by
  unfold symDet
  ring

private lemma symDet_weighted_three (w1 w2 w3 : ℝ) (x1 x2 x3 : Fin 3 → ℝ) :
    symDet
      (w1 * x1 0 * x1 0 + w2 * x2 0 * x2 0 + w3 * x3 0 * x3 0)
      (w1 * x1 1 * x1 1 + w2 * x2 1 * x2 1 + w3 * x3 1 * x3 1)
      (w1 * x1 2 * x1 2 + w2 * x2 2 * x2 2 + w3 * x3 2 * x3 2)
      (w1 * x1 0 * x1 1 + w2 * x2 0 * x2 1 + w3 * x3 0 * x3 1)
      (w1 * x1 0 * x1 2 + w2 * x2 0 * x2 2 + w3 * x3 0 * x3 2)
      (w1 * x1 1 * x1 2 + w2 * x2 1 * x2 2 + w3 * x3 1 * x3 2) =
    w1 * w2 * w3 * (dot3 x1 (cross3 x2 x3)) ^ 2 := by
  unfold symDet dot3 cross3
  dsimp only
  ring

private lemma adjQuad_weighted_three (w1 w2 w3 : ℝ) (x0 x1 x2 x3 : Fin 3 → ℝ) :
    let a := w1 * x1 0 * x1 0 + w2 * x2 0 * x2 0 + w3 * x3 0 * x3 0
    let b := w1 * x1 1 * x1 1 + w2 * x2 1 * x2 1 + w3 * x3 1 * x3 1
    let c := w1 * x1 2 * x1 2 + w2 * x2 2 * x2 2 + w3 * x3 2 * x3 2
    let d := w1 * x1 0 * x1 1 + w2 * x2 0 * x2 1 + w3 * x3 0 * x3 1
    let e := w1 * x1 0 * x1 2 + w2 * x2 0 * x2 2 + w3 * x3 0 * x3 2
    let f := w1 * x1 1 * x1 2 + w2 * x2 1 * x2 2 + w3 * x3 1 * x3 2
    (b * c - f ^ 2) * (x0 0) ^ 2 + (a * c - e ^ 2) * (x0 1) ^ 2 + (a * b - d ^ 2) * (x0 2) ^ 2 +
      2 * (e * f - c * d) * x0 0 * x0 1 + 2 * (d * f - b * e) * x0 0 * x0 2 +
      2 * (d * e - a * f) * x0 1 * x0 2 =
    w2 * w3 * (dot3 x0 (cross3 x2 x3)) ^ 2 +
    w1 * w3 * (dot3 x0 (cross3 x1 x3)) ^ 2 +
    w1 * w2 * (dot3 x0 (cross3 x1 x2)) ^ 2 := by
  dsimp only
  unfold dot3 cross3
  dsimp only
  ring

private lemma symDet_weighted_four (w0 w1 w2 w3 : ℝ) (x0 x1 x2 x3 : Fin 3 → ℝ) :
    symDet
      (w0 * x0 0 * x0 0 + w1 * x1 0 * x1 0 + w2 * x2 0 * x2 0 + w3 * x3 0 * x3 0)
      (w0 * x0 1 * x0 1 + w1 * x1 1 * x1 1 + w2 * x2 1 * x2 1 + w3 * x3 1 * x3 1)
      (w0 * x0 2 * x0 2 + w1 * x1 2 * x1 2 + w2 * x2 2 * x2 2 + w3 * x3 2 * x3 2)
      (w0 * x0 0 * x0 1 + w1 * x1 0 * x1 1 + w2 * x2 0 * x2 1 + w3 * x3 0 * x3 1)
      (w0 * x0 0 * x0 2 + w1 * x1 0 * x1 2 + w2 * x2 0 * x2 2 + w3 * x3 0 * x3 2)
      (w0 * x0 1 * x0 2 + w1 * x1 1 * x1 2 + w2 * x2 1 * x2 2 + w3 * x3 1 * x3 2) =
    w1 * w2 * w3 * (dot3 x1 (cross3 x2 x3)) ^ 2 +
    w0 * w2 * w3 * (dot3 x0 (cross3 x2 x3)) ^ 2 +
    w0 * w1 * w3 * (dot3 x0 (cross3 x1 x3)) ^ 2 +
    w0 * w1 * w2 * (dot3 x0 (cross3 x1 x2)) ^ 2 := by
  have h1 := symDet_rank1_add
    (w1 * x1 0 * x1 0 + w2 * x2 0 * x2 0 + w3 * x3 0 * x3 0)
    (w1 * x1 1 * x1 1 + w2 * x2 1 * x2 1 + w3 * x3 1 * x3 1)
    (w1 * x1 2 * x1 2 + w2 * x2 2 * x2 2 + w3 * x3 2 * x3 2)
    (w1 * x1 0 * x1 1 + w2 * x2 0 * x2 1 + w3 * x3 0 * x3 1)
    (w1 * x1 0 * x1 2 + w2 * x2 0 * x2 2 + w3 * x3 0 * x3 2)
    (w1 * x1 1 * x1 2 + w2 * x2 1 * x2 2 + w3 * x3 1 * x3 2)
    w0 (x0 0) (x0 1) (x0 2)
  have h2 := symDet_weighted_three w1 w2 w3 x1 x2 x3
  have h3 := adjQuad_weighted_three w1 w2 w3 x0 x1 x2 x3
  dsimp only at h3
  have hrew :
      symDet
        (w0 * x0 0 * x0 0 + w1 * x1 0 * x1 0 + w2 * x2 0 * x2 0 + w3 * x3 0 * x3 0)
        (w0 * x0 1 * x0 1 + w1 * x1 1 * x1 1 + w2 * x2 1 * x2 1 + w3 * x3 1 * x3 1)
        (w0 * x0 2 * x0 2 + w1 * x1 2 * x1 2 + w2 * x2 2 * x2 2 + w3 * x3 2 * x3 2)
        (w0 * x0 0 * x0 1 + w1 * x1 0 * x1 1 + w2 * x2 0 * x2 1 + w3 * x3 0 * x3 1)
        (w0 * x0 0 * x0 2 + w1 * x1 0 * x1 2 + w2 * x2 0 * x2 2 + w3 * x3 0 * x3 2)
        (w0 * x0 1 * x0 2 + w1 * x1 1 * x1 2 + w2 * x2 1 * x2 2 + w3 * x3 1 * x3 2) =
      symDet
        ((w1 * x1 0 * x1 0 + w2 * x2 0 * x2 0 + w3 * x3 0 * x3 0) + w0 * x0 0 * x0 0)
        ((w1 * x1 1 * x1 1 + w2 * x2 1 * x2 1 + w3 * x3 1 * x3 1) + w0 * x0 1 * x0 1)
        ((w1 * x1 2 * x1 2 + w2 * x2 2 * x2 2 + w3 * x3 2 * x3 2) + w0 * x0 2 * x0 2)
        ((w1 * x1 0 * x1 1 + w2 * x2 0 * x2 1 + w3 * x3 0 * x3 1) + w0 * x0 0 * x0 1)
        ((w1 * x1 0 * x1 2 + w2 * x2 0 * x2 2 + w3 * x3 0 * x3 2) + w0 * x0 0 * x0 2)
        ((w1 * x1 1 * x1 2 + w2 * x2 1 * x2 2 + w3 * x3 1 * x3 2) + w0 * x0 1 * x0 2) := by
    congr 1 <;> ring
  rw [hrew, h1, h2, h3]
  ring

private lemma wsum_nonneg (w0 w1 w2 w3 u0 u1 u2 u3 : ℝ)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) :
    0 ≤ w0 * u0 * u0 + w1 * u1 * u1 + w2 * u2 * u2 + w3 * u3 * u3 := by
  have h0 : 0 ≤ w0 * (u0 * u0) := mul_nonneg hw0 (mul_self_nonneg u0)
  have h1 : 0 ≤ w1 * (u1 * u1) := mul_nonneg hw1 (mul_self_nonneg u1)
  have h2 : 0 ≤ w2 * (u2 * u2) := mul_nonneg hw2 (mul_self_nonneg u2)
  have h3 : 0 ≤ w3 * (u3 * u3) := mul_nonneg hw3 (mul_self_nonneg u3)
  linarith

private lemma cs_four (w0 w1 w2 w3 u0 u1 u2 u3 v0 v1 v2 v3 : ℝ)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) :
    0 ≤ (w0 * u0 * u0 + w1 * u1 * u1 + w2 * u2 * u2 + w3 * u3 * u3) *
        (w0 * v0 * v0 + w1 * v1 * v1 + w2 * v2 * v2 + w3 * v3 * v3) -
        (w0 * u0 * v0 + w1 * u1 * v1 + w2 * u2 * v2 + w3 * u3 * v3) ^ 2 := by
  have hid :
      (w0 * u0 * u0 + w1 * u1 * u1 + w2 * u2 * u2 + w3 * u3 * u3) *
      (w0 * v0 * v0 + w1 * v1 * v1 + w2 * v2 * v2 + w3 * v3 * v3) -
      (w0 * u0 * v0 + w1 * u1 * v1 + w2 * u2 * v2 + w3 * u3 * v3) ^ 2 =
      w0 * w1 * (u0 * v1 - u1 * v0) ^ 2 +
      w0 * w2 * (u0 * v2 - u2 * v0) ^ 2 +
      w0 * w3 * (u0 * v3 - u3 * v0) ^ 2 +
      w1 * w2 * (u1 * v2 - u2 * v1) ^ 2 +
      w1 * w3 * (u1 * v3 - u3 * v1) ^ 2 +
      w2 * w3 * (u2 * v3 - u3 * v2) ^ 2 := by
    ring
  rw [hid]
  positivity

private lemma amgm3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hid :
      (a + b + c) ^ 3 - 27 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) := by
    ring
  have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) := by
    positivity
  linarith

private lemma amgm3_eq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpos : 0 < a + b + c) (heq : 27 * (a * b * c) = (a + b + c) ^ 3) :
    a = b ∧ b = c := by
  have hid :
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) = 0 := by
    nlinarith
  have h1 : 0 ≤ 3 * (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) := by positivity
  have h2 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  have h3 : (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 0 := by linarith
  have h4 : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact h
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma amgm4 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have hid :
      (a + b + c + d) ^ 4 - 256 * (a * b * c * d) =
      (a + b - c - d) ^ 2 * ((a + b + c + d) ^ 2 + 4 * (a + b) * (c + d)) +
      16 * ((a - b) ^ 2 * (c - d) ^ 2 + 4 * a * b * (c - d) ^ 2 + 4 * c * d * (a - b) ^ 2) := by
    ring
  have hnn : 0 ≤ (a + b - c - d) ^ 2 * ((a + b + c + d) ^ 2 + 4 * (a + b) * (c + d)) +
      16 * ((a - b) ^ 2 * (c - d) ^ 2 + 4 * a * b * (c - d) ^ 2 + 4 * c * d * (a - b) ^ 2) := by
    positivity
  linarith

private lemma amgm4_eq (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (heq : 256 * (a * b * c * d) = (a + b + c + d) ^ 4) :
    a = b ∧ b = c ∧ c = d := by
  have hid :
      (a + b - c - d) ^ 2 * ((a + b + c + d) ^ 2 + 4 * (a + b) * (c + d)) +
      16 * ((a - b) ^ 2 * (c - d) ^ 2 + 4 * a * b * (c - d) ^ 2 + 4 * c * d * (a - b) ^ 2) = 0 := by
    nlinarith
  have ht1 : 0 ≤ (a + b - c - d) ^ 2 * ((a + b + c + d) ^ 2 + 4 * (a + b) * (c + d)) := by
    positivity
  have ht2 : 0 ≤ (a - b) ^ 2 * (c - d) ^ 2 := by positivity
  have ht3 : 0 ≤ 4 * a * b * (c - d) ^ 2 := by positivity
  have ht4 : 0 ≤ 4 * c * d * (a - b) ^ 2 := by positivity
  have hab : a = b := by
    have : 4 * c * d * (a - b) ^ 2 = 0 := by linarith
    have : (a - b) ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · have : 0 < 4 * c * d := by positivity
        linarith
      · exact h
    nlinarith
  have hcd : c = d := by
    have : 4 * a * b * (c - d) ^ 2 = 0 := by linarith
    have : (c - d) ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · have : 0 < 4 * a * b := by positivity
        linarith
      · exact h
    nlinarith
  have hsum : a + b = c + d := by
    have : (a + b - c - d) ^ 2 * ((a + b + c + d) ^ 2 + 4 * (a + b) * (c + d)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · nlinarith
    · have : 0 < (a + b + c + d) ^ 2 + 4 * (a + b) * (c + d) := by positivity
      linarith
  exact ⟨hab, by linarith, hcd⟩

private lemma symDet_le_of_psd (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 ≤ a * b - d ^ 2) (hac : 0 ≤ a * c - e ^ 2) :
    27 * symDet a b c d e f ≤ (a + b + c) ^ 3 := by
  by_cases ha0 : a = 0
  · have hd0 : d = 0 := by nlinarith [sq_nonneg d]
    have he0 : e = 0 := by nlinarith [sq_nonneg e]
    have hdet0 : symDet a b c d e f = 0 := by
      unfold symDet
      rw [ha0, hd0, he0]
      ring
    rw [hdet0]
    have hnn : 0 ≤ (a + b + c) ^ 3 := by positivity
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hschur : a * symDet a b c d e f = (a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2 := by
      unfold symDet
      ring
    have hprod : (a * b - d ^ 2) * (a * c - e ^ 2) ≤ (a * b) * (a * c) := by
      nlinarith [sq_nonneg d, sq_nonneg e]
    have hdet_le_abc : symDet a b c d e f ≤ a * b * c := by
      have : a * symDet a b c d e f ≤ a * (a * b * c) := by
        nlinarith [sq_nonneg (a * f - d * e)]
      nlinarith
    have ham := amgm3 a b c ha hb hc
    linarith

private lemma symDet_eq_of_psd (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 ≤ a * b - d ^ 2) (hac : 0 ≤ a * c - e ^ 2)
    (hpos : 0 < a + b + c) (heq : 27 * symDet a b c d e f = (a + b + c) ^ 3) :
    a = b ∧ b = c ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have ha_pos : 0 < a := by
    by_contra hle
    have ha0 : a = 0 := by linarith
    have hd0 : d = 0 := by nlinarith [sq_nonneg d]
    have he0 : e = 0 := by nlinarith [sq_nonneg e]
    have hdet0 : symDet a b c d e f = 0 := by
      unfold symDet
      rw [ha0, hd0, he0]
      ring
    have hcube : 0 < (a + b + c) ^ 3 := by positivity
    linarith
  have hschur : a * symDet a b c d e f = (a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2 := by
    unfold symDet
    ring
  have hprod : (a * b - d ^ 2) * (a * c - e ^ 2) ≤ (a * b) * (a * c) := by
    nlinarith [sq_nonneg d, sq_nonneg e]
  have hdet_le_abc : symDet a b c d e f ≤ a * b * c := by
    have : a * symDet a b c d e f ≤ a * (a * b * c) := by
      nlinarith [sq_nonneg (a * f - d * e)]
    nlinarith
  have ham := amgm3 a b c ha hb hc
  have habc_eq : 27 * (a * b * c) = (a + b + c) ^ 3 := by linarith
  have ⟨hab_eq, hbc_eq⟩ := amgm3_eq a b c ha hb hc hpos habc_eq
  have hdet_eq_abc : symDet a b c d e f = a * b * c := by linarith
  have hschur_eq : (a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2 = (a * b) * (a * c) := by
    nlinarith
  have hprod_eq : (a * b - d ^ 2) * (a * c - e ^ 2) = (a * b) * (a * c) := by
    nlinarith [sq_nonneg (a * f - d * e)]
  have hafde : a * f - d * e = 0 := by
    nlinarith [sq_nonneg (a * f - d * e)]
  have hb_pos : 0 < b := by linarith
  have hc_pos : 0 < c := by linarith
  have hde_sum : d ^ 2 * (a * c - e ^ 2) + e ^ 2 * (a * b) = 0 := by
    have hid : d ^ 2 * (a * c - e ^ 2) + e ^ 2 * (a * b) =
        (a * b) * (a * c) - (a * b - d ^ 2) * (a * c - e ^ 2) := by ring
    linarith only [hid, hprod_eq]
  have he0 : e = 0 := by
    have h1 : 0 ≤ d ^ 2 * (a * c - e ^ 2) := mul_nonneg (sq_nonneg d) hac
    have h2 : 0 ≤ e ^ 2 * (a * b) := mul_nonneg (sq_nonneg e) (mul_nonneg ha hb)
    have he_ab : e ^ 2 * (a * b) = 0 := by linarith only [hde_sum, h1, h2]
    rcases mul_eq_zero.mp he_ab with h | h
    · exact sq_eq_zero_iff.mp h
    · have : 0 < a * b := mul_pos ha_pos hb_pos
      linarith only [h, this]
  have hd0 : d = 0 := by
    rw [he0] at hde_sum
    have hd_ac : d ^ 2 * (a * c) = 0 := by
      have hid : d ^ 2 * (a * c - 0 ^ 2) + 0 ^ 2 * (a * b) = d ^ 2 * (a * c) := by ring
      linarith only [hde_sum, hid]
    rcases mul_eq_zero.mp hd_ac with h | h
    · exact sq_eq_zero_iff.mp h
    · have : 0 < a * c := mul_pos ha_pos hc_pos
      linarith only [h, this]
  have hf0 : f = 0 := by
    rw [hd0, he0] at hafde
    have haf : a * f = 0 := by linarith only [hafde]
    rcases mul_eq_zero.mp haf with h | h
    · linarith only [ha_pos, h]
    · exact h
  exact ⟨hab_eq, hbc_eq, hd0, he0, hf0⟩

private lemma n0_eq_sum (p : Fin 4 → (Fin 3 → ℝ)) (i : Fin 3) :
    cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) i =
    cross3 (vecSub (p 2) (p 0)) (vecSub (p 3) (p 0)) i +
    cross3 (vecSub (p 3) (p 0)) (vecSub (p 1) (p 0)) i +
    cross3 (vecSub (p 1) (p 0)) (vecSub (p 2) (p 0)) i := by
  match i with
  | 0 => unfold cross3 vecSub; dsimp only; ring
  | 1 => unfold cross3 vecSub; dsimp only; ring
  | 2 => unfold cross3 vecSub; dsimp only; ring

private lemma dot3_n1_n2_n3 (u v w : Fin 3 → ℝ) :
    dot3 (cross3 v w) (cross3 (cross3 w u) (cross3 u v)) = (dot3 u (cross3 v w)) ^ 2 := by
  unfold dot3 cross3
  dsimp only
  ring

private lemma dot3_sum_n2_n3 (n0 n1 n2 n3 : Fin 3 → ℝ)
    (h0 : ∀ i, n0 i = n1 i + n2 i + n3 i) :
    dot3 n0 (cross3 n2 n3) = dot3 n1 (cross3 n2 n3) ∧
    dot3 n0 (cross3 n1 n3) = - dot3 n1 (cross3 n2 n3) ∧
    dot3 n0 (cross3 n1 n2) = dot3 n1 (cross3 n2 n3) := by
  have h00 := h0 0
  have h01 := h0 1
  have h02 := h0 2
  refine ⟨?_, ?_, ?_⟩ <;> unfold dot3 cross3 <;> dsimp only <;> rw [h00, h01, h02] <;> ring

private lemma cross3_n2_n3 (u v w : Fin 3 → ℝ) (i : Fin 3) :
    cross3 (cross3 w u) (cross3 u v) i = dot3 u (cross3 v w) * u i := by
  match i with
  | 0 => unfold dot3 cross3; dsimp only; ring
  | 1 => unfold dot3 cross3; dsimp only; ring
  | 2 => unfold dot3 cross3; dsimp only; ring

private lemma cross3_n3_n1 (u v w : Fin 3 → ℝ) (i : Fin 3) :
    cross3 (cross3 u v) (cross3 v w) i = dot3 u (cross3 v w) * v i := by
  match i with
  | 0 => unfold dot3 cross3; dsimp only; ring
  | 1 => unfold dot3 cross3; dsimp only; ring
  | 2 => unfold dot3 cross3; dsimp only; ring

private lemma cross3_n1_n2 (u v w : Fin 3 → ℝ) (i : Fin 3) :
    cross3 (cross3 v w) (cross3 w u) i = dot3 u (cross3 v w) * w i := by
  match i with
  | 0 => unfold dot3 cross3; dsimp only; ring
  | 1 => unfold dot3 cross3; dsimp only; ring
  | 2 => unfold dot3 cross3; dsimp only; ring

private lemma dot3_cross3_cross3 (a b c d : Fin 3 → ℝ) :
    dot3 (cross3 a b) (cross3 c d) = dot3 a c * dot3 b d - dot3 a d * dot3 b c := by
  unfold dot3 cross3
  dsimp only
  ring

private lemma gram_det_eq_sq (u v w : Fin 3 → ℝ) :
    symDet (dot3 u u) (dot3 v v) (dot3 w w) (dot3 u v) (dot3 u w) (dot3 v w) =
    (dot3 u (cross3 v w)) ^ 2 := by
  unfold symDet dot3 cross3
  dsimp only
  ring

private lemma cyclic_dot3_1 (x y z : Fin 3 → ℝ) :
    dot3 y (cross3 z x) = dot3 x (cross3 y z) := by
  unfold dot3 cross3; dsimp only; ring

private lemma cyclic_dot3_2 (x y z : Fin 3 → ℝ) :
    dot3 z (cross3 x y) = dot3 x (cross3 y z) := by
  unfold dot3 cross3; dsimp only; ring

private lemma tetra_isoperimetric_sq (p : Fin 4 → (Fin 3 → ℝ)) :
    139968 * (tetraVol p) ^ 4 ≤ (tetraArea p) ^ 6 := by
  by_cases hV : tetraVol p = 0
  · rw [hV]
    have hA := tetraArea_nonneg p
    have hnn : 0 ≤ (tetraArea p) ^ 6 := by positivity
    linarith
  · set u := vecSub (p 1) (p 0)
    set v := vecSub (p 2) (p 0)
    set w := vecSub (p 3) (p 0)
    set n0 := cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1))
    set n1 := cross3 v w
    set n2 := cross3 w u
    set n3 := cross3 u v
    set D := dot3 u (cross3 v w)
    have hD_ne : D ≠ 0 := by
      intro h0
      apply hV
      unfold tetraVol
      change |D| / 6 = 0
      rw [h0, abs_zero]
      ring
    have hD2_ne : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    have h0sum : ∀ i, n0 i = n1 i + n2 i + n3 i := n0_eq_sum p
    have htriple : dot3 n1 (cross3 n2 n3) = D ^ 2 := dot3_n1_n2_n3 u v w
    have ⟨h023, h013, h012⟩ := dot3_sum_n2_n3 n0 n1 n2 n3 h0sum
    set a0 := norm3 n0
    set a1 := norm3 n1
    set a2 := norm3 n2
    set a3 := norm3 n3
    have ha0_nn : 0 ≤ a0 := norm3_nonneg n0
    have ha1_nn : 0 ≤ a1 := norm3_nonneg n1
    have ha2_nn : 0 ≤ a2 := norm3_nonneg n2
    have ha3_nn : 0 ≤ a3 := norm3_nonneg n3
    have ha0_pos : 0 < a0 := norm3_pos_of_dot3_ne_zero n0 (cross3 n2 n3) (by rw [h023, htriple]; exact hD2_ne)
    have ha1_pos : 0 < a1 := norm3_pos_of_dot3_ne_zero n1 (cross3 n2 n3) (by rw [htriple]; exact hD2_ne)
    have ha2_pos : 0 < a2 := norm3_pos_of_dot3_ne_zero n2 (cross3 n3 n1) (by rw [cyclic_dot3_1, htriple]; exact hD2_ne)
    have ha3_pos : 0 < a3 := norm3_pos_of_dot3_ne_zero n3 (cross3 n1 n2) (by rw [cyclic_dot3_2, htriple]; exact hD2_ne)
    set w0 := a0⁻¹
    set w1 := a1⁻¹
    set w2 := a2⁻¹
    set w3 := a3⁻¹
    have hw0 : 0 ≤ w0 := inv_nonneg.mpr ha0_nn
    have hw1 : 0 ≤ w1 := inv_nonneg.mpr ha1_nn
    have hw2 : 0 ≤ w2 := inv_nonneg.mpr ha2_nn
    have hw3 : 0 ≤ w3 := inv_nonneg.mpr ha3_nn
    have hpsd := symDet_le_of_psd
      (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0)
      (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1)
      (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2)
      (w0 * n0 0 * n0 1 + w1 * n1 0 * n1 1 + w2 * n2 0 * n2 1 + w3 * n3 0 * n3 1)
      (w0 * n0 0 * n0 2 + w1 * n1 0 * n1 2 + w2 * n2 0 * n2 2 + w3 * n3 0 * n3 2)
      (w0 * n0 1 * n0 2 + w1 * n1 1 * n1 2 + w2 * n2 1 * n2 2 + w3 * n3 1 * n3 2)
      (wsum_nonneg w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) hw0 hw1 hw2 hw3)
      (wsum_nonneg w0 w1 w2 w3 (n0 1) (n1 1) (n2 1) (n3 1) hw0 hw1 hw2 hw3)
      (wsum_nonneg w0 w1 w2 w3 (n0 2) (n1 2) (n2 2) (n3 2) hw0 hw1 hw2 hw3)
      (cs_four w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) (n0 1) (n1 1) (n2 1) (n3 1) hw0 hw1 hw2 hw3)
      (cs_four w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) (n0 2) (n1 2) (n2 2) (n3 2) hw0 hw1 hw2 hw3)
    have hdet := symDet_weighted_four w0 w1 w2 w3 n0 n1 n2 n3
    rw [hdet, h023, h013, h012, htriple] at hpsd
    have htrace :
        (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0) +
        (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1) +
        (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2) =
        a0 + a1 + a2 + a3 := by
      have hsq0 : dot3 n0 n0 = a0 ^ 2 := (norm3_sq n0).symm
      have hsq1 : dot3 n1 n1 = a1 ^ 2 := (norm3_sq n1).symm
      have hsq2 : dot3 n2 n2 = a2 ^ 2 := (norm3_sq n2).symm
      have hsq3 : dot3 n3 n3 = a3 ^ 2 := (norm3_sq n3).symm
      unfold dot3 at hsq0 hsq1 hsq2 hsq3
      have hlin :
          (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0) +
          (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1) +
          (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2) =
          w0 * (n0 0 * n0 0 + n0 1 * n0 1 + n0 2 * n0 2) +
          w1 * (n1 0 * n1 0 + n1 1 * n1 1 + n1 2 * n1 2) +
          w2 * (n2 0 * n2 0 + n2 1 * n2 1 + n2 2 * n2 2) +
          w3 * (n3 0 * n3 0 + n3 1 * n3 1 + n3 2 * n3 2) := by ring
      rw [hlin, hsq0, hsq1, hsq2, hsq3]
      have h0 : w0 * a0 ^ 2 = a0 := by dsimp only [w0]; field_simp
      have h1 : w1 * a1 ^ 2 = a1 := by dsimp only [w1]; field_simp
      have h2 : w2 * a2 ^ 2 = a2 := by dsimp only [w2]; field_simp
      have h3 : w3 * a3 ^ 2 = a3 := by dsimp only [w3]; field_simp
      linarith
    rw [htrace] at hpsd
    have hwsum :
        w1 * w2 * w3 * (D ^ 2) ^ 2 + w0 * w2 * w3 * (D ^ 2) ^ 2 +
        w0 * w1 * w3 * (-D ^ 2) ^ 2 + w0 * w1 * w2 * (D ^ 2) ^ 2 =
        (a0 + a1 + a2 + a3) * D ^ 4 / (a0 * a1 * a2 * a3) := by
      dsimp only [w0, w1, w2, w3]
      field_simp
    rw [hwsum] at hpsd
    have hprod_pos : 0 < a0 * a1 * a2 * a3 := by positivity
    have hpsd' : 27 * ((a0 + a1 + a2 + a3) * D ^ 4) ≤ (a0 + a1 + a2 + a3) ^ 3 * (a0 * a1 * a2 * a3) := by
      have h := mul_le_mul_of_nonneg_right hpsd (le_of_lt hprod_pos)
      have hcancel : 27 * ((a0 + a1 + a2 + a3) * D ^ 4 / (a0 * a1 * a2 * a3)) * (a0 * a1 * a2 * a3) =
          27 * ((a0 + a1 + a2 + a3) * D ^ 4) := by
        field_simp
      linarith
    have h4 := amgm4 a0 a1 a2 a3 ha0_nn ha1_nn ha2_nn ha3_nn
    have hsum_pos : 0 < a0 + a1 + a2 + a3 := by positivity
    have hcomb : 256 * 27 * D ^ 4 ≤ (a0 + a1 + a2 + a3) ^ 6 := by
      have h1 : 256 * (27 * ((a0 + a1 + a2 + a3) * D ^ 4)) ≤
          (a0 + a1 + a2 + a3) ^ 3 * (256 * (a0 * a1 * a2 * a3)) := by linarith
      have h2 : (a0 + a1 + a2 + a3) ^ 3 * (256 * (a0 * a1 * a2 * a3)) ≤
          (a0 + a1 + a2 + a3) ^ 3 * (a0 + a1 + a2 + a3) ^ 4 := by
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have h3 : (a0 + a1 + a2 + a3) * (256 * 27 * D ^ 4) ≤
          (a0 + a1 + a2 + a3) * (a0 + a1 + a2 + a3) ^ 6 := by linarith
      exact le_of_mul_le_mul_left h3 hsum_pos
    have hA_eq : a0 + a1 + a2 + a3 = 2 * tetraArea p := by
      unfold tetraArea triArea
      dsimp only [a0, a1, a2, a3, n0, n1, n2, n3, u, v, w]
      ring
    have hV_eq : (tetraVol p) ^ 4 = D ^ 4 / 1296 := by
      unfold tetraVol
      have habs : |D| ^ 2 = D ^ 2 := sq_abs D
      have h4abs : |D| ^ 4 = D ^ 4 := by
        calc |D| ^ 4 = (|D| ^ 2) ^ 2 := by ring
        _ = (D ^ 2) ^ 2 := by rw [habs]
        _ = D ^ 4 := by ring
      change (|D| / 6) ^ 4 = D ^ 4 / 1296
      rw [div_pow, h4abs]
      norm_num
    rw [hA_eq] at hcomb
    rw [hV_eq]
    linarith

private lemma tetra_isoperimetric (p : Fin 4 → (Fin 3 → ℝ)) :
    216 * Real.sqrt 3 * (tetraVol p) ^ 2 ≤ (tetraArea p) ^ 3 := by
  have hsq := tetra_isoperimetric_sq p
  have hL_nn : 0 ≤ 216 * Real.sqrt 3 * (tetraVol p) ^ 2 := by
    have hV := tetraVol_nonneg p
    positivity
  have hR_nn : 0 ≤ (tetraArea p) ^ 3 := by
    have hA := tetraArea_nonneg p
    positivity
  have hsq' : (216 * Real.sqrt 3 * (tetraVol p) ^ 2) ^ 2 ≤ ((tetraArea p) ^ 3) ^ 2 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (216 * Real.sqrt 3 * (tetraVol p) ^ 2) ^ 2
        = 46656 * (Real.sqrt 3) ^ 2 * (tetraVol p) ^ 4 := by ring
      _ = 139968 * (tetraVol p) ^ 4 := by rw [h3]; ring
      _ ≤ (tetraArea p) ^ 6 := hsq
      _ = ((tetraArea p) ^ 3) ^ 2 := by ring
  nlinarith

private lemma frame_imp_edge_dots (u v w n0 n1 n2 n3 : Fin 3 → ℝ) (D s : ℝ)
    (hD2_pos : 0 < D ^ 2)
    (h0sum : ∀ i, n0 i = n1 i + n2 i + n3 i)
    (htriple : dot3 n1 (cross3 n2 n3) = D ^ 2)
    (hcu : ∀ i, cross3 n2 n3 i = D * u i)
    (hcv : ∀ i, cross3 n3 n1 i = D * v i)
    (hcw : ∀ i, cross3 n1 n2 i = D * w i)
    (hdn11 : dot3 n1 n1 = s ^ 2)
    (hdn22 : dot3 n2 n2 = s ^ 2)
    (hdn33 : dot3 n3 n3 = s ^ 2)
    (hS00 : n0 0 * n0 0 + n1 0 * n1 0 + n2 0 * n2 0 + n3 0 * n3 0 = 4 * s ^ 2 / 3)
    (hS11 : n0 1 * n0 1 + n1 1 * n1 1 + n2 1 * n2 1 + n3 1 * n3 1 = 4 * s ^ 2 / 3)
    (hS22 : n0 2 * n0 2 + n1 2 * n1 2 + n2 2 * n2 2 + n3 2 * n3 2 = 4 * s ^ 2 / 3)
    (hS01 : n0 0 * n0 1 + n1 0 * n1 1 + n2 0 * n2 1 + n3 0 * n3 1 = 0)
    (hS02 : n0 0 * n0 2 + n1 0 * n1 2 + n2 0 * n2 2 + n3 0 * n3 2 = 0)
    (hS12 : n0 1 * n0 2 + n1 1 * n1 2 + n2 1 * n2 2 + n3 1 * n3 2 = 0) :
    D ^ 2 * dot3 u u = 8 / 9 * s ^ 4 ∧
    D ^ 2 * dot3 v v = 8 / 9 * s ^ 4 ∧
    D ^ 2 * dot3 w w = 8 / 9 * s ^ 4 ∧
    D ^ 2 * dot3 u v = 4 / 9 * s ^ 4 ∧
    D ^ 2 * dot3 v w = 4 / 9 * s ^ 4 ∧
    D ^ 2 * dot3 w u = 4 / 9 * s ^ 4 := by
  have ⟨h023, h013, h012⟩ := dot3_sum_n2_n3 n0 n1 n2 n3 h0sum
  have hframe : ∀ x y : Fin 3 → ℝ,
      dot3 x n0 * dot3 n0 y + dot3 x n1 * dot3 n1 y +
      dot3 x n2 * dot3 n2 y + dot3 x n3 * dot3 n3 y =
      (4 * s ^ 2 / 3) * dot3 x y := by
    intro x y
    unfold dot3
    have hlin :
        (x 0 * n0 0 + x 1 * n0 1 + x 2 * n0 2) * (n0 0 * y 0 + n0 1 * y 1 + n0 2 * y 2) +
        (x 0 * n1 0 + x 1 * n1 1 + x 2 * n1 2) * (n1 0 * y 0 + n1 1 * y 1 + n1 2 * y 2) +
        (x 0 * n2 0 + x 1 * n2 1 + x 2 * n2 2) * (n2 0 * y 0 + n2 1 * y 1 + n2 2 * y 2) +
        (x 0 * n3 0 + x 1 * n3 1 + x 2 * n3 2) * (n3 0 * y 0 + n3 1 * y 1 + n3 2 * y 2) =
        x 0 * y 0 * (n0 0 * n0 0 + n1 0 * n1 0 + n2 0 * n2 0 + n3 0 * n3 0) +
        x 1 * y 1 * (n0 1 * n0 1 + n1 1 * n1 1 + n2 1 * n2 1 + n3 1 * n3 1) +
        x 2 * y 2 * (n0 2 * n0 2 + n1 2 * n1 2 + n2 2 * n2 2 + n3 2 * n3 2) +
        (x 0 * y 1 + x 1 * y 0) * (n0 0 * n0 1 + n1 0 * n1 1 + n2 0 * n2 1 + n3 0 * n3 1) +
        (x 0 * y 2 + x 2 * y 0) * (n0 0 * n0 2 + n1 0 * n1 2 + n2 0 * n2 2 + n3 0 * n3 2) +
        (x 1 * y 2 + x 2 * y 1) * (n0 1 * n0 2 + n1 1 * n1 2 + n2 1 * n2 2 + n3 1 * n3 2) := by
      ring
    rw [hlin, hS00, hS11, hS22, hS01, hS02, hS12]
    ring
  have hperp23_2 : dot3 n2 (cross3 n2 n3) = 0 := by unfold dot3 cross3; dsimp only; ring
  have hperp23_3 : dot3 n3 (cross3 n2 n3) = 0 := by unfold dot3 cross3; dsimp only; ring
  have hperp31_1 : dot3 n1 (cross3 n3 n1) = 0 := by unfold dot3 cross3; dsimp only; ring
  have hperp31_3 : dot3 n3 (cross3 n3 n1) = 0 := by unfold dot3 cross3; dsimp only; ring
  have hperp12_1 : dot3 n1 (cross3 n1 n2) = 0 := by unfold dot3 cross3; dsimp only; ring
  have hperp12_2 : dot3 n2 (cross3 n1 n2) = 0 := by unfold dot3 cross3; dsimp only; ring
  have h2_31 : dot3 n2 (cross3 n3 n1) = D ^ 2 := by rw [cyclic_dot3_1, htriple]
  have h3_12 : dot3 n3 (cross3 n1 n2) = D ^ 2 := by rw [cyclic_dot3_2, htriple]
  have h0_31 : dot3 n0 (cross3 n3 n1) = D ^ 2 := by
    have : dot3 n0 (cross3 n3 n1) = - dot3 n0 (cross3 n1 n3) := by unfold dot3 cross3; dsimp only; ring
    linarith
  have h0_23 : dot3 n0 (cross3 n2 n3) = D ^ 2 := by linarith
  have h0_12 : dot3 n0 (cross3 n1 n2) = D ^ 2 := by linarith
  have hcancelD : ∀ r : ℝ, r * D ^ 2 = 0 → r = 0 := by
    intro r hr
    rcases mul_eq_zero.mp hr with h | h
    · exact h
    · linarith only [hD2_pos, h]
  have hdn10 : dot3 n1 n0 = s ^ 2 / 3 := by
    have hf := hframe n1 (cross3 n2 n3)
    rw [h0_23, htriple, hperp23_2, hperp23_3, hdn11] at hf
    have hz : (dot3 n1 n0 - s ^ 2 / 3) * D ^ 2 = 0 := by
      have hid : (dot3 n1 n0 - s ^ 2 / 3) * D ^ 2 =
          (dot3 n1 n0 * D ^ 2 + s ^ 2 * D ^ 2 + dot3 n1 n2 * 0 + dot3 n1 n3 * 0) -
          (4 * s ^ 2 / 3) * D ^ 2 := by ring
      linarith only [hf, hid]
    have := hcancelD _ hz
    linarith only [this]
  have hdn12 : dot3 n1 n2 = - s ^ 2 / 3 := by
    have hf := hframe n1 (cross3 n3 n1)
    rw [h0_31, hperp31_1, h2_31, hperp31_3, hdn10] at hf
    have hz : (dot3 n1 n2 + s ^ 2 / 3) * D ^ 2 = 0 := by
      have hid : (dot3 n1 n2 + s ^ 2 / 3) * D ^ 2 =
          (s ^ 2 / 3 * D ^ 2 + dot3 n1 n1 * 0 + dot3 n1 n2 * D ^ 2 + dot3 n1 n3 * 0) -
          (4 * s ^ 2 / 3) * 0 := by ring
      linarith only [hf, hid]
    have := hcancelD _ hz
    linarith only [this]
  have hdn13 : dot3 n1 n3 = - s ^ 2 / 3 := by
    have hf := hframe n1 (cross3 n1 n2)
    rw [h0_12, hperp12_1, hperp12_2, h3_12, hdn10] at hf
    have hz : (dot3 n1 n3 + s ^ 2 / 3) * D ^ 2 = 0 := by
      have hid : (dot3 n1 n3 + s ^ 2 / 3) * D ^ 2 =
          (s ^ 2 / 3 * D ^ 2 + dot3 n1 n1 * 0 + dot3 n1 n2 * 0 + dot3 n1 n3 * D ^ 2) -
          (4 * s ^ 2 / 3) * 0 := by ring
      linarith only [hf, hid]
    have := hcancelD _ hz
    linarith only [this]
  have hdn20 : dot3 n2 n0 = s ^ 2 / 3 := by
    have hf := hframe n2 (cross3 n3 n1)
    rw [h0_31, hperp31_1, h2_31, hperp31_3, hdn22] at hf
    have hz : (dot3 n2 n0 - s ^ 2 / 3) * D ^ 2 = 0 := by
      have hid : (dot3 n2 n0 - s ^ 2 / 3) * D ^ 2 =
          (dot3 n2 n0 * D ^ 2 + dot3 n2 n1 * 0 + s ^ 2 * D ^ 2 + dot3 n2 n3 * 0) -
          (4 * s ^ 2 / 3) * D ^ 2 := by ring
      linarith only [hf, hid]
    have := hcancelD _ hz
    linarith only [this]
  have hdn23 : dot3 n2 n3 = - s ^ 2 / 3 := by
    have hf := hframe n2 (cross3 n1 n2)
    rw [h0_12, hperp12_1, hperp12_2, h3_12, hdn20] at hf
    have hz : (dot3 n2 n3 + s ^ 2 / 3) * D ^ 2 = 0 := by
      have hid : (dot3 n2 n3 + s ^ 2 / 3) * D ^ 2 =
          (s ^ 2 / 3 * D ^ 2 + dot3 n2 n1 * 0 + dot3 n2 n2 * 0 + dot3 n2 n3 * D ^ 2) -
          (4 * s ^ 2 / 3) * 0 := by ring
      linarith only [hf, hid]
    have := hcancelD _ hz
    linarith only [this]
  have hdn21 : dot3 n2 n1 = - s ^ 2 / 3 := by rw [dot3_comm]; exact hdn12
  have hdn31 : dot3 n3 n1 = - s ^ 2 / 3 := by rw [dot3_comm]; exact hdn13
  have hdn32 : dot3 n3 n2 = - s ^ 2 / 3 := by rw [dot3_comm]; exact hdn23
  have hdot_scale : ∀ (x y : Fin 3 → ℝ) (hx hy : Fin 3 → ℝ),
      (∀ i, hx i = D * x i) → (∀ i, hy i = D * y i) → dot3 hx hy = D ^ 2 * dot3 x y := by
    intro x y hx hy h1 h2
    unfold dot3
    rw [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hdot_scale u u (cross3 n2 n3) (cross3 n2 n3) hcu hcu
    rw [dot3_cross3_cross3, hdn22, hdn33, hdn23, hdn32] at h1
    linarith
  · have h1 := hdot_scale v v (cross3 n3 n1) (cross3 n3 n1) hcv hcv
    rw [dot3_cross3_cross3, hdn33, hdn11, hdn31, hdn13] at h1
    linarith
  · have h1 := hdot_scale w w (cross3 n1 n2) (cross3 n1 n2) hcw hcw
    rw [dot3_cross3_cross3, hdn11, hdn22, hdn12, hdn21] at h1
    linarith
  · have h1 := hdot_scale u v (cross3 n2 n3) (cross3 n3 n1) hcu hcv
    rw [dot3_cross3_cross3, hdn23, hdn31, hdn21, hdn33] at h1
    linarith
  · have h1 := hdot_scale v w (cross3 n3 n1) (cross3 n1 n2) hcv hcw
    rw [dot3_cross3_cross3, hdn31, hdn12, hdn32, hdn11] at h1
    linarith
  · have h1 := hdot_scale w u (cross3 n1 n2) (cross3 n2 n3) hcw hcu
    rw [dot3_cross3_cross3, hdn12, hdn23, hdn13, hdn22] at h1
    linarith

private lemma eq_imp_regular (p : Fin 4 → (Fin 3 → ℝ)) (hV_pos : 0 < tetraVol p)
    (heq : (tetraArea p) ^ 3 = 216 * Real.sqrt 3 * (tetraVol p) ^ 2) :
    ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
      norm3 (vecSub (p (σ i)) (p (σ j))) = norm3 (vecSub (p i) (p j)) := by
  set u := vecSub (p 1) (p 0)
  set v := vecSub (p 2) (p 0)
  set w := vecSub (p 3) (p 0)
  set n0 := cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1))
  set n1 := cross3 v w
  set n2 := cross3 w u
  set n3 := cross3 u v
  set D := dot3 u (cross3 v w)
  have hD_ne : D ≠ 0 := by
    intro h0
    have : tetraVol p = 0 := by
      unfold tetraVol
      change |D| / 6 = 0
      rw [h0, abs_zero]
      ring
    linarith
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hD_ne
  have hD2_ne : D ^ 2 ≠ 0 := ne_of_gt hD2_pos
  have h0sum : ∀ i, n0 i = n1 i + n2 i + n3 i := n0_eq_sum p
  have htriple : dot3 n1 (cross3 n2 n3) = D ^ 2 := dot3_n1_n2_n3 u v w
  have ⟨h023, h013, h012⟩ := dot3_sum_n2_n3 n0 n1 n2 n3 h0sum
  set a0 := norm3 n0
  set a1 := norm3 n1
  set a2 := norm3 n2
  set a3 := norm3 n3
  have ha0_nn : 0 ≤ a0 := norm3_nonneg n0
  have ha1_nn : 0 ≤ a1 := norm3_nonneg n1
  have ha2_nn : 0 ≤ a2 := norm3_nonneg n2
  have ha3_nn : 0 ≤ a3 := norm3_nonneg n3
  have ha0_pos : 0 < a0 := norm3_pos_of_dot3_ne_zero n0 (cross3 n2 n3) (by rw [h023, htriple]; exact hD2_ne)
  have ha1_pos : 0 < a1 := norm3_pos_of_dot3_ne_zero n1 (cross3 n2 n3) (by rw [htriple]; exact hD2_ne)
  have ha2_pos : 0 < a2 := norm3_pos_of_dot3_ne_zero n2 (cross3 n3 n1) (by rw [cyclic_dot3_1, htriple]; exact hD2_ne)
  have ha3_pos : 0 < a3 := norm3_pos_of_dot3_ne_zero n3 (cross3 n1 n2) (by rw [cyclic_dot3_2, htriple]; exact hD2_ne)
  set w0 := a0⁻¹
  set w1 := a1⁻¹
  set w2 := a2⁻¹
  set w3 := a3⁻¹
  have hw0 : 0 ≤ w0 := inv_nonneg.mpr ha0_nn
  have hw1 : 0 ≤ w1 := inv_nonneg.mpr ha1_nn
  have hw2 : 0 ≤ w2 := inv_nonneg.mpr ha2_nn
  have hw3 : 0 ≤ w3 := inv_nonneg.mpr ha3_nn
  have htrace :
      (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0) +
      (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1) +
      (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2) =
      a0 + a1 + a2 + a3 := by
    have hsq0 : dot3 n0 n0 = a0 ^ 2 := (norm3_sq n0).symm
    have hsq1 : dot3 n1 n1 = a1 ^ 2 := (norm3_sq n1).symm
    have hsq2 : dot3 n2 n2 = a2 ^ 2 := (norm3_sq n2).symm
    have hsq3 : dot3 n3 n3 = a3 ^ 2 := (norm3_sq n3).symm
    unfold dot3 at hsq0 hsq1 hsq2 hsq3
    have hlin :
        (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0) +
        (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1) +
        (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2) =
        w0 * (n0 0 * n0 0 + n0 1 * n0 1 + n0 2 * n0 2) +
        w1 * (n1 0 * n1 0 + n1 1 * n1 1 + n1 2 * n1 2) +
        w2 * (n2 0 * n2 0 + n2 1 * n2 1 + n2 2 * n2 2) +
        w3 * (n3 0 * n3 0 + n3 1 * n3 1 + n3 2 * n3 2) := by ring
    rw [hlin, hsq0, hsq1, hsq2, hsq3]
    have h0 : w0 * a0 ^ 2 = a0 := by dsimp only [w0]; field_simp
    have h1 : w1 * a1 ^ 2 = a1 := by dsimp only [w1]; field_simp
    have h2 : w2 * a2 ^ 2 = a2 := by dsimp only [w2]; field_simp
    have h3 : w3 * a3 ^ 2 = a3 := by dsimp only [w3]; field_simp
    linarith
  have hdet_val :
      symDet
        (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0)
        (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1)
        (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2)
        (w0 * n0 0 * n0 1 + w1 * n1 0 * n1 1 + w2 * n2 0 * n2 1 + w3 * n3 0 * n3 1)
        (w0 * n0 0 * n0 2 + w1 * n1 0 * n1 2 + w2 * n2 0 * n2 2 + w3 * n3 0 * n3 2)
        (w0 * n0 1 * n0 2 + w1 * n1 1 * n1 2 + w2 * n2 1 * n2 2 + w3 * n3 1 * n3 2) =
      (a0 + a1 + a2 + a3) * D ^ 4 / (a0 * a1 * a2 * a3) := by
    rw [symDet_weighted_four, h023, h013, h012, htriple]
    dsimp only [w0, w1, w2, w3]
    field_simp
  have hpsd := symDet_le_of_psd
    (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0)
    (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1)
    (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2)
    (w0 * n0 0 * n0 1 + w1 * n1 0 * n1 1 + w2 * n2 0 * n2 1 + w3 * n3 0 * n3 1)
    (w0 * n0 0 * n0 2 + w1 * n1 0 * n1 2 + w2 * n2 0 * n2 2 + w3 * n3 0 * n3 2)
    (w0 * n0 1 * n0 2 + w1 * n1 1 * n1 2 + w2 * n2 1 * n2 2 + w3 * n3 1 * n3 2)
    (wsum_nonneg w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) hw0 hw1 hw2 hw3)
    (wsum_nonneg w0 w1 w2 w3 (n0 1) (n1 1) (n2 1) (n3 1) hw0 hw1 hw2 hw3)
    (wsum_nonneg w0 w1 w2 w3 (n0 2) (n1 2) (n2 2) (n3 2) hw0 hw1 hw2 hw3)
    (cs_four w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) (n0 1) (n1 1) (n2 1) (n3 1) hw0 hw1 hw2 hw3)
    (cs_four w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) (n0 2) (n1 2) (n2 2) (n3 2) hw0 hw1 hw2 hw3)
  rw [hdet_val, htrace] at hpsd
  have hprod_pos : 0 < a0 * a1 * a2 * a3 := by positivity
  have hsum_pos : 0 < a0 + a1 + a2 + a3 := by positivity
  have hpsd' : 27 * ((a0 + a1 + a2 + a3) * D ^ 4) ≤ (a0 + a1 + a2 + a3) ^ 3 * (a0 * a1 * a2 * a3) := by
    have h := mul_le_mul_of_nonneg_right hpsd (le_of_lt hprod_pos)
    have hcancel : 27 * ((a0 + a1 + a2 + a3) * D ^ 4 / (a0 * a1 * a2 * a3)) * (a0 * a1 * a2 * a3) =
        27 * ((a0 + a1 + a2 + a3) * D ^ 4) := by field_simp
    linarith
  have h4 := amgm4 a0 a1 a2 a3 ha0_nn ha1_nn ha2_nn ha3_nn
  have hA_eq : a0 + a1 + a2 + a3 = 2 * tetraArea p := by
    unfold tetraArea triArea
    dsimp only [a0, a1, a2, a3, n0, n1, n2, n3, u, v, w]
    ring
  have hV_eq : (tetraVol p) ^ 4 = D ^ 4 / 1296 := by
    unfold tetraVol
    have habs : |D| ^ 2 = D ^ 2 := sq_abs D
    have h4abs : |D| ^ 4 = D ^ 4 := by
      calc |D| ^ 4 = (|D| ^ 2) ^ 2 := by ring
      _ = (D ^ 2) ^ 2 := by rw [habs]
      _ = D ^ 4 := by ring
    change (|D| / 6) ^ 4 = D ^ 4 / 1296
    rw [div_pow, h4abs]
    norm_num
  have hcomb_eq : 256 * 27 * D ^ 4 = (a0 + a1 + a2 + a3) ^ 6 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : (tetraArea p) ^ 6 = 139968 * (tetraVol p) ^ 4 := by
      calc (tetraArea p) ^ 6 = ((tetraArea p) ^ 3) ^ 2 := by ring
      _ = (216 * Real.sqrt 3 * (tetraVol p) ^ 2) ^ 2 := by rw [heq]
      _ = 46656 * (Real.sqrt 3) ^ 2 * (tetraVol p) ^ 4 := by ring
      _ = 139968 * (tetraVol p) ^ 4 := by rw [h3]; ring
    calc 256 * 27 * D ^ 4
        = 64 * (139968 * (D ^ 4 / 1296)) := by ring
      _ = 64 * (139968 * (tetraVol p) ^ 4) := by rw [← hV_eq]
      _ = 64 * (tetraArea p) ^ 6 := by rw [← hsq]
      _ = (2 * tetraArea p) ^ 6 := by ring
      _ = (a0 + a1 + a2 + a3) ^ 6 := by rw [← hA_eq]
  have h4_eq : 256 * (a0 * a1 * a2 * a3) = (a0 + a1 + a2 + a3) ^ 4 := by
    have hle1 : 256 * 27 * ((a0 + a1 + a2 + a3) * D ^ 4) ≤
        (a0 + a1 + a2 + a3) ^ 3 * (256 * (a0 * a1 * a2 * a3)) := by linarith
    have hle2 : (a0 + a1 + a2 + a3) ^ 3 * (256 * (a0 * a1 * a2 * a3)) ≤
        (a0 + a1 + a2 + a3) ^ 3 * (a0 + a1 + a2 + a3) ^ 4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have hge : (a0 + a1 + a2 + a3) ^ 3 * (a0 + a1 + a2 + a3) ^ 4 =
        256 * 27 * ((a0 + a1 + a2 + a3) * D ^ 4) := by
      calc (a0 + a1 + a2 + a3) ^ 3 * (a0 + a1 + a2 + a3) ^ 4
          = (a0 + a1 + a2 + a3) * (a0 + a1 + a2 + a3) ^ 6 := by ring
        _ = (a0 + a1 + a2 + a3) * (256 * 27 * D ^ 4) := by rw [← hcomb_eq]
        _ = 256 * 27 * ((a0 + a1 + a2 + a3) * D ^ 4) := by ring
    have heq_mul : (a0 + a1 + a2 + a3) ^ 3 * (256 * (a0 * a1 * a2 * a3)) =
        (a0 + a1 + a2 + a3) ^ 3 * (a0 + a1 + a2 + a3) ^ 4 := by linarith
    exact mul_left_cancel₀ (by positivity) heq_mul
  have ⟨ha01, ha12, ha23⟩ := amgm4_eq a0 a1 a2 a3 ha0_pos ha1_pos ha2_pos ha3_pos h4_eq
  have hpsd_eq : 27 * ((a0 + a1 + a2 + a3) * D ^ 4 / (a0 * a1 * a2 * a3)) =
      (a0 + a1 + a2 + a3) ^ 3 := by
    have h1 : 256 * (27 * ((a0 + a1 + a2 + a3) * D ^ 4)) =
        (a0 + a1 + a2 + a3) ^ 3 * (256 * (a0 * a1 * a2 * a3)) := by
      rw [h4_eq]
      calc 256 * (27 * ((a0 + a1 + a2 + a3) * D ^ 4))
          = (a0 + a1 + a2 + a3) * (256 * 27 * D ^ 4) := by ring
        _ = (a0 + a1 + a2 + a3) * (a0 + a1 + a2 + a3) ^ 6 := by rw [hcomb_eq]
        _ = (a0 + a1 + a2 + a3) ^ 3 * (a0 + a1 + a2 + a3) ^ 4 := by ring
    have h2 : 27 * ((a0 + a1 + a2 + a3) * D ^ 4) =
        (a0 + a1 + a2 + a3) ^ 3 * (a0 * a1 * a2 * a3) := by linarith
    rw [mul_div_assoc', div_eq_iff (ne_of_gt hprod_pos)]
    exact h2
  have hpsd_eq' := symDet_eq_of_psd
    (w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0)
    (w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1)
    (w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2)
    (w0 * n0 0 * n0 1 + w1 * n1 0 * n1 1 + w2 * n2 0 * n2 1 + w3 * n3 0 * n3 1)
    (w0 * n0 0 * n0 2 + w1 * n1 0 * n1 2 + w2 * n2 0 * n2 2 + w3 * n3 0 * n3 2)
    (w0 * n0 1 * n0 2 + w1 * n1 1 * n1 2 + w2 * n2 1 * n2 2 + w3 * n3 1 * n3 2)
    (wsum_nonneg w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) hw0 hw1 hw2 hw3)
    (wsum_nonneg w0 w1 w2 w3 (n0 1) (n1 1) (n2 1) (n3 1) hw0 hw1 hw2 hw3)
    (wsum_nonneg w0 w1 w2 w3 (n0 2) (n1 2) (n2 2) (n3 2) hw0 hw1 hw2 hw3)
    (cs_four w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) (n0 1) (n1 1) (n2 1) (n3 1) hw0 hw1 hw2 hw3)
    (cs_four w0 w1 w2 w3 (n0 0) (n1 0) (n2 0) (n3 0) (n0 2) (n1 2) (n2 2) (n3 2) hw0 hw1 hw2 hw3)
    (by rw [htrace]; exact hsum_pos) (by rw [hdet_val, htrace]; exact hpsd_eq)
  rcases hpsd_eq' with ⟨hM01, hM12, hd0, he0, hf0⟩
  have ha1_s : a1 = a0 := ha01.symm
  have ha2_s : a2 = a0 := by linarith
  have ha3_s : a3 = a0 := by linarith
  have hM00 : w0 * n0 0 * n0 0 + w1 * n1 0 * n1 0 + w2 * n2 0 * n2 0 + w3 * n3 0 * n3 0 = 4 * a0 / 3 := by
    linarith
  have hM11 : w0 * n0 1 * n0 1 + w1 * n1 1 * n1 1 + w2 * n2 1 * n2 1 + w3 * n3 1 * n3 1 = 4 * a0 / 3 := by
    linarith
  have hM22 : w0 * n0 2 * n0 2 + w1 * n1 2 * n1 2 + w2 * n2 2 * n2 2 + w3 * n3 2 * n3 2 = 4 * a0 / 3 := by
    linarith
  have ha0_ne : a0 ≠ 0 := ne_of_gt ha0_pos
  have hscale : ∀ x0 x1 x2 x3 y0 y1 y2 y3 r : ℝ,
      w0 * x0 * y0 + w1 * x1 * y1 + w2 * x2 * y2 + w3 * x3 * y3 = r →
      x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = a0 * r := by
    intro x0 x1 x2 x3 y0 y1 y2 y3 r h
    have hmul := congrArg (fun q => a0 * q) h
    dsimp only [w0, w1, w2, w3] at hmul
    rw [ha1_s, ha2_s, ha3_s] at hmul
    have hlhs : a0 * (a0⁻¹ * x0 * y0 + a0⁻¹ * x1 * y1 + a0⁻¹ * x2 * y2 + a0⁻¹ * x3 * y3) =
        x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 := by
      field_simp
    linarith only [hmul, hlhs]
  have hS00 : n0 0 * n0 0 + n1 0 * n1 0 + n2 0 * n2 0 + n3 0 * n3 0 = 4 * a0 ^ 2 / 3 := by
    have h := hscale (n0 0) (n1 0) (n2 0) (n3 0) (n0 0) (n1 0) (n2 0) (n3 0) (4 * a0 / 3) hM00
    calc n0 0 * n0 0 + n1 0 * n1 0 + n2 0 * n2 0 + n3 0 * n3 0 = a0 * (4 * a0 / 3) := h
      _ = 4 * a0 ^ 2 / 3 := by ring
  have hS11 : n0 1 * n0 1 + n1 1 * n1 1 + n2 1 * n2 1 + n3 1 * n3 1 = 4 * a0 ^ 2 / 3 := by
    have h := hscale (n0 1) (n1 1) (n2 1) (n3 1) (n0 1) (n1 1) (n2 1) (n3 1) (4 * a0 / 3) hM11
    calc n0 1 * n0 1 + n1 1 * n1 1 + n2 1 * n2 1 + n3 1 * n3 1 = a0 * (4 * a0 / 3) := h
      _ = 4 * a0 ^ 2 / 3 := by ring
  have hS22 : n0 2 * n0 2 + n1 2 * n1 2 + n2 2 * n2 2 + n3 2 * n3 2 = 4 * a0 ^ 2 / 3 := by
    have h := hscale (n0 2) (n1 2) (n2 2) (n3 2) (n0 2) (n1 2) (n2 2) (n3 2) (4 * a0 / 3) hM22
    calc n0 2 * n0 2 + n1 2 * n1 2 + n2 2 * n2 2 + n3 2 * n3 2 = a0 * (4 * a0 / 3) := h
      _ = 4 * a0 ^ 2 / 3 := by ring
  have hS01 : n0 0 * n0 1 + n1 0 * n1 1 + n2 0 * n2 1 + n3 0 * n3 1 = 0 := by
    have h := hscale (n0 0) (n1 0) (n2 0) (n3 0) (n0 1) (n1 1) (n2 1) (n3 1) 0 hd0
    linarith only [h]
  have hS02 : n0 0 * n0 2 + n1 0 * n1 2 + n2 0 * n2 2 + n3 0 * n3 2 = 0 := by
    have h := hscale (n0 0) (n1 0) (n2 0) (n3 0) (n0 2) (n1 2) (n2 2) (n3 2) 0 he0
    linarith only [h]
  have hS12 : n0 1 * n0 2 + n1 1 * n1 2 + n2 1 * n2 2 + n3 1 * n3 2 = 0 := by
    have h := hscale (n0 1) (n1 1) (n2 1) (n3 1) (n0 2) (n1 2) (n2 2) (n3 2) 0 hf0
    linarith only [h]
  have hdn11 : dot3 n1 n1 = a0 ^ 2 := by rw [← norm3_sq n1]; change a1 ^ 2 = a0 ^ 2; rw [ha1_s]
  have hdn22 : dot3 n2 n2 = a0 ^ 2 := by rw [← norm3_sq n2]; change a2 ^ 2 = a0 ^ 2; rw [ha2_s]
  have hdn33 : dot3 n3 n3 = a0 ^ 2 := by rw [← norm3_sq n3]; change a3 ^ 2 = a0 ^ 2; rw [ha3_s]
  have ⟨huu, hvv, hww, huv, hvw, hwu⟩ :=
    frame_imp_edge_dots u v w n0 n1 n2 n3 D a0 hD2_pos h0sum htriple
      (cross3_n2_n3 u v w) (cross3_n3_n1 u v w) (cross3_n1_n2 u v w)
      hdn11 hdn22 hdn33 hS00 hS11 hS22 hS01 hS02 hS12
  have hsub_dot : ∀ x y : Fin 3 → ℝ,
      dot3 (vecSub x y) (vecSub x y) =
      dot3 (vecSub x (p 0)) (vecSub x (p 0)) + dot3 (vecSub y (p 0)) (vecSub y (p 0)) -
      2 * dot3 (vecSub x (p 0)) (vecSub y (p 0)) := by
    intro x y
    unfold dot3 vecSub
    ring
  have hedg : ∀ i j : Fin 4, i ≠ j →
      dot3 (vecSub (p i) (p j)) (vecSub (p i) (p j)) = 8 / 9 * a0 ^ 4 / D ^ 2 := by
    intro i j hij
    have hsym : ∀ a b : Fin 3 → ℝ, dot3 (vecSub a b) (vecSub a b) = dot3 (vecSub b a) (vecSub b a) := by
      intro a b; unfold dot3 vecSub; ring
    have hdiv : ∀ r : ℝ, D ^ 2 * r = 8 / 9 * a0 ^ 4 → r = 8 / 9 * a0 ^ 4 / D ^ 2 := by
      intro r hr
      rw [eq_div_iff hD2_ne]
      linarith only [hr]
    have h12 : D ^ 2 * (dot3 u u + dot3 v v - 2 * dot3 u v) = 8 / 9 * a0 ^ 4 := by
      linarith only [huu, hvv, huv]
    have h13 : D ^ 2 * (dot3 u u + dot3 w w - 2 * dot3 u w) = 8 / 9 * a0 ^ 4 := by
      have hcomm : dot3 u w = dot3 w u := dot3_comm u w
      rw [hcomm]; linarith only [huu, hww, hwu]
    have h23 : D ^ 2 * (dot3 v v + dot3 w w - 2 * dot3 v w) = 8 / 9 * a0 ^ 4 := by
      linarith only [hvv, hww, hvw]
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => rw [hsym]; exact hdiv _ huu
    | 0, 2 => rw [hsym]; exact hdiv _ hvv
    | 0, 3 => rw [hsym]; exact hdiv _ hww
    | 1, 0 => exact hdiv _ huu
    | 1, 1 => exact absurd rfl hij
    | 1, 2 => rw [hsub_dot]; exact hdiv _ h12
    | 1, 3 => rw [hsub_dot]; exact hdiv _ h13
    | 2, 0 => exact hdiv _ hvv
    | 2, 1 => rw [hsym, hsub_dot]; exact hdiv _ h12
    | 2, 2 => exact absurd rfl hij
    | 2, 3 => rw [hsub_dot]; exact hdiv _ h23
    | 3, 0 => exact hdiv _ hww
    | 3, 1 => rw [hsym, hsub_dot]; exact hdiv _ h13
    | 3, 2 => rw [hsym, hsub_dot]; exact hdiv _ h23
    | 3, 3 => exact absurd rfl hij
  intro σ i j
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ x : Fin 3 → ℝ, dot3 (vecSub x x) (vecSub x x) = 0 := by
      intro x; unfold dot3 vecSub; ring
    unfold norm3
    rw [h0, h0]
  · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    unfold norm3
    rw [hedg (σ i) (σ j) hσ, hedg i j hij]

private lemma regular_imp_eq (p : Fin 4 → (Fin 3 → ℝ))
    (hsym : ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
      norm3 (vecSub (p (σ i)) (p (σ j))) = norm3 (vecSub (p i) (p j))) :
    (tetraArea p) ^ 3 = 216 * Real.sqrt 3 * (tetraVol p) ^ 2 := by
  have h2trans : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
    intro i j hij
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
    let k : Fin 4 := σ1 1
    have hki : k ≠ i := by
      intro h
      have h10 : σ1 1 = σ1 0 := h.trans (Equiv.swap_apply_left 0 i).symm
      have : (1 : Fin 4) = 0 := σ1.injective h10
      omega
    let σ2 : Equiv.Perm (Fin 4) := Equiv.swap k j
    refine ⟨σ1.trans σ2, ?_, ?_⟩
    · show σ2 (σ1 0) = i
      rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hki.symm hij
    · show σ2 (σ1 1) = j
      exact Equiv.swap_apply_left k j
  set ℓ := norm3 (vecSub (p 1) (p 0))
  have hℓ_nn : 0 ≤ ℓ := norm3_nonneg _
  have hall_sq : ∀ i j : Fin 4, i ≠ j →
      dot3 (vecSub (p i) (p j)) (vecSub (p i) (p j)) = ℓ ^ 2 := by
    intro i j hij
    rcases h2trans i j hij with ⟨σ, h0, h1⟩
    have hnorm := hsym σ 0 1
    rw [h0, h1] at hnorm
    have h01 : norm3 (vecSub (p 0) (p 1)) = ℓ := by
      unfold norm3
      congr 1
      unfold dot3 vecSub
      ring
    rw [← norm3_sq, hnorm, h01]
  set u := vecSub (p 1) (p 0)
  set v := vecSub (p 2) (p 0)
  set w := vecSub (p 3) (p 0)
  have huu : dot3 u u = ℓ ^ 2 := hall_sq 1 0 (by decide)
  have hvv : dot3 v v = ℓ ^ 2 := hall_sq 2 0 (by decide)
  have hww : dot3 w w = ℓ ^ 2 := hall_sq 3 0 (by decide)
  have huv_sub : dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) = ℓ ^ 2 := hall_sq 2 1 (by decide)
  have hvw_sub : dot3 (vecSub (p 3) (p 2)) (vecSub (p 3) (p 2)) = ℓ ^ 2 := hall_sq 3 2 (by decide)
  have hwu_sub : dot3 (vecSub (p 3) (p 1)) (vecSub (p 3) (p 1)) = ℓ ^ 2 := hall_sq 3 1 (by decide)
  have hsub_id : ∀ x y : Fin 3 → ℝ,
      dot3 (vecSub x y) (vecSub x y) =
      dot3 (vecSub x (p 0)) (vecSub x (p 0)) + dot3 (vecSub y (p 0)) (vecSub y (p 0)) -
      2 * dot3 (vecSub x (p 0)) (vecSub y (p 0)) := by
    intro x y; unfold dot3 vecSub; ring
  have huv : dot3 u v = ℓ ^ 2 / 2 := by
    have h := hsub_id (p 2) (p 1)
    have hcomm : dot3 v u = dot3 u v := dot3_comm v u
    change dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) =
      dot3 v v + dot3 u u - 2 * dot3 v u at h
    linarith
  have hvw : dot3 v w = ℓ ^ 2 / 2 := by
    have h := hsub_id (p 3) (p 2)
    have hcomm : dot3 w v = dot3 v w := dot3_comm w v
    change dot3 (vecSub (p 3) (p 2)) (vecSub (p 3) (p 2)) =
      dot3 w w + dot3 v v - 2 * dot3 w v at h
    linarith
  have huw : dot3 u w = ℓ ^ 2 / 2 := by
    have h := hsub_id (p 3) (p 1)
    have hcomm : dot3 w u = dot3 u w := dot3_comm w u
    change dot3 (vecSub (p 3) (p 1)) (vecSub (p 3) (p 1)) =
      dot3 w w + dot3 u u - 2 * dot3 w u at h
    linarith
  have htri_eq : ∀ a b c : Fin 3 → ℝ,
      dot3 (vecSub b a) (vecSub b a) = ℓ ^ 2 →
      dot3 (vecSub c a) (vecSub c a) = ℓ ^ 2 →
      dot3 (vecSub c b) (vecSub c b) = ℓ ^ 2 →
      triArea a b c = Real.sqrt 3 * ℓ ^ 2 / 4 := by
    intro a b c hab hac hbc
    have hdot : dot3 (vecSub b a) (vecSub c a) = ℓ ^ 2 / 2 := by
      have hid : dot3 (vecSub c b) (vecSub c b) =
          dot3 (vecSub b a) (vecSub b a) + dot3 (vecSub c a) (vecSub c a) -
          2 * dot3 (vecSub b a) (vecSub c a) := by
        unfold dot3 vecSub; ring
      linarith
    have hcr : dot3 (cross3 (vecSub b a) (vecSub c a)) (cross3 (vecSub b a) (vecSub c a)) =
        3 * (ℓ ^ 2 / 2) ^ 2 := by
      rw [dot3_cross3_cross3, hab, hac, dot3_comm (vecSub c a) (vecSub b a), hdot]
      ring
    unfold triArea norm3
    rw [hcr, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  have hA : tetraArea p = Real.sqrt 3 * ℓ ^ 2 := by
    unfold tetraArea
    rw [htri_eq (p 1) (p 2) (p 3) (hall_sq 2 1 (by decide)) (hall_sq 3 1 (by decide)) (hall_sq 3 2 (by decide)),
        htri_eq (p 0) (p 2) (p 3) (hall_sq 2 0 (by decide)) (hall_sq 3 0 (by decide)) (hall_sq 3 2 (by decide)),
        htri_eq (p 0) (p 3) (p 1) (hall_sq 3 0 (by decide)) (hall_sq 1 0 (by decide)) (hall_sq 1 3 (by decide)),
        htri_eq (p 0) (p 1) (p 2) (hall_sq 1 0 (by decide)) (hall_sq 2 0 (by decide)) (hall_sq 2 1 (by decide))]
    ring
  have hV2 : (tetraVol p) ^ 2 = ℓ ^ 6 / 72 := by
    unfold tetraVol
    have hD2 : (dot3 u (cross3 v w)) ^ 2 = ℓ ^ 6 / 2 := by
      rw [← gram_det_eq_sq, huu, hvv, hww, huv, huw, hvw]
      unfold symDet
      ring
    change (|dot3 u (cross3 v w)| / 6) ^ 2 = ℓ ^ 6 / 72
    rw [div_pow, sq_abs, hD2]
    ring
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hA, hV2]
  calc (Real.sqrt 3 * ℓ ^ 2) ^ 3
      = (Real.sqrt 3) ^ 2 * Real.sqrt 3 * ℓ ^ 6 := by ring
    _ = 3 * Real.sqrt 3 * ℓ ^ 6 := by rw [h3]
    _ = 216 * Real.sqrt 3 * (ℓ ^ 6 / 72) := by ring

private def regTetra : Fin 4 → (Fin 3 → ℝ)
  | 0 => fun _ => 1
  | 1 => fun i => match i with | 0 => 1 | 1 => -1 | 2 => -1
  | 2 => fun i => match i with | 0 => -1 | 1 => 1 | 2 => -1
  | 3 => fun i => match i with | 0 => -1 | 1 => -1 | 2 => 1

private lemma regTetra_regular :
    ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
      norm3 (vecSub (regTetra (σ i)) (regTetra (σ j))) =
      norm3 (vecSub (regTetra i) (regTetra j)) := by
  have hedg : ∀ i j : Fin 4, i ≠ j →
      dot3 (vecSub (regTetra i) (regTetra j)) (vecSub (regTetra i) (regTetra j)) = 8 := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => unfold dot3 vecSub regTetra; norm_num
    | 0, 2 => unfold dot3 vecSub regTetra; norm_num
    | 0, 3 => unfold dot3 vecSub regTetra; norm_num
    | 1, 0 => unfold dot3 vecSub regTetra; norm_num
    | 1, 1 => exact absurd rfl hij
    | 1, 2 => unfold dot3 vecSub regTetra; norm_num
    | 1, 3 => unfold dot3 vecSub regTetra; norm_num
    | 2, 0 => unfold dot3 vecSub regTetra; norm_num
    | 2, 1 => unfold dot3 vecSub regTetra; norm_num
    | 2, 2 => exact absurd rfl hij
    | 2, 3 => unfold dot3 vecSub regTetra; norm_num
    | 3, 0 => unfold dot3 vecSub regTetra; norm_num
    | 3, 1 => unfold dot3 vecSub regTetra; norm_num
    | 3, 2 => unfold dot3 vecSub regTetra; norm_num
    | 3, 3 => exact absurd rfl hij
  intro σ i j
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ x : Fin 3 → ℝ, dot3 (vecSub x x) (vecSub x x) = 0 := by
      intro x; unfold dot3 vecSub; ring
    unfold norm3
    rw [h0, h0]
  · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    unfold norm3
    rw [hedg (σ i) (σ j) hσ, hedg i j hij]

private lemma regTetra_vol_pos : 0 < tetraVol regTetra := by
  unfold tetraVol dot3 cross3 vecSub regTetra
  norm_num

end OMA.S_mo_435255

theorem OMA.solution : type_of% @OMA.S_mo_435255.main := by
  refine ⟨OMA.S_mo_435255.tetra_isoperimetric, ?_, ?_⟩
  · intro p hV
    exact ⟨OMA.S_mo_435255.eq_imp_regular p hV, OMA.S_mo_435255.regular_imp_eq p⟩
  · exact ⟨OMA.S_mo_435255.regTetra, OMA.S_mo_435255.regTetra_vol_pos,
      OMA.S_mo_435255.regular_imp_eq OMA.S_mo_435255.regTetra OMA.S_mo_435255.regTetra_regular⟩
