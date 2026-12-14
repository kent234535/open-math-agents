import OMAStatements.S_mo_224521

namespace OMA.S_mo_224521

/-! ## Concrete Rational Arithmetic Helpers -/

private lemma rat_two_eq : (2 : ℚ) = 1 + 1 := by
  have h : ((2 : Nat) : ℚ) = ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) := Nat.cast_add 1 1
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

private lemma rat_three_eq : (3 : ℚ) = 1 + 1 + 1 := by
  have h : ((3 : Nat) : ℚ) = ((2 : Nat) : ℚ) + ((1 : Nat) : ℚ) := Nat.cast_add 2 1
  rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one] at h
  rw [h, rat_two_eq]

private lemma rat_four_eq : (4 : ℚ) = 2 * 2 := by
  have h : ((4 : Nat) : ℚ) = ((2 : Nat) : ℚ) * ((2 : Nat) : ℚ) := Nat.cast_mul 2 2
  simpa only [Nat.cast_ofNat] using h

private lemma rat_nine_eq : (9 : ℚ) = 3 * 3 := by
  have h : ((9 : Nat) : ℚ) = ((3 : Nat) : ℚ) * ((3 : Nat) : ℚ) := Nat.cast_mul 3 3
  simpa only [Nat.cast_ofNat] using h

private lemma rat_two_pos : (0 : ℚ) < 2 := by
  simpa only [Nat.cast_ofNat] using (Nat.cast_pos (α := ℚ)).mpr (by decide : 0 < 2)

private lemma rat_three_pos : (0 : ℚ) < 3 := by
  simpa only [Nat.cast_ofNat] using (Nat.cast_pos (α := ℚ)).mpr (by decide : 0 < 3)

private lemma rat_two_nonneg : (0 : ℚ) ≤ 2 := le_of_lt rat_two_pos

private lemma rat_three_nonneg : (0 : ℚ) ≤ 3 := le_of_lt rat_three_pos

private lemma rat_one_le_three : (1 : ℚ) ≤ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr (by decide : 1 ≤ 3)

private lemma rat_one_div_le {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha hab) ha, one_mul, one_mul]
  exact hab

/-! ## Elementary Rational Inequalities -/

private lemma rat_le_of_sq_le_sq {x y : ℚ} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  if hxy : x ≤ y then
    exact hxy
  else
    have hyx : y < x := lt_of_not_ge hxy
    have hxpos : 0 < x := lt_of_le_of_lt hy hyx
    have h1 : y * y ≤ y * x := mul_le_mul_of_nonneg_left (le_of_lt hyx) hy
    have h2 : y * x < x * x := mul_lt_mul_of_pos_right hyx hxpos
    exact False.elim (not_lt_of_ge h (lt_of_le_of_lt h1 h2))

private lemma rat_two_mul_le_sq_add_sq (a b : ℚ) : 2 * (a * b) ≤ a * a + b * b := by
  have h0 : 0 ≤ (a - b) * (a - b) := mul_self_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm b a, two_mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
  rw [hexp, sub_nonneg] at h0
  exact h0

private lemma rat_sq_add_le_two (a b : ℚ) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h2 := rat_two_mul_le_sq_add_sq a b
  have hexp : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
    rw [add_mul, mul_add, mul_add, mul_comm b a, two_mul]
    simp only [add_assoc, add_comm, add_left_comm]
  rw [hexp, two_mul (a * a + b * b)]
  exact add_le_add (le_refl _) h2

private lemma rat_sq_add3_le_three (a b c : ℚ) :
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  have h1 := rat_two_mul_le_sq_add_sq a b
  have h2 := rat_two_mul_le_sq_add_sq b c
  have h3 := rat_two_mul_le_sq_add_sq c a
  have hexp : (a + b + c) * (a + b + c) =
      (a * a + b * b + c * c) + (2 * (a * b) + 2 * (b * c) + 2 * (c * a)) := by
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
    rw [mul_comm b a, mul_comm c b, mul_comm a c]
    rw [two_mul, two_mul, two_mul]
    simp only [add_assoc, add_comm, add_left_comm]
  have hsum : 2 * (a * b) + 2 * (b * c) + 2 * (c * a) ≤
      (a * a + b * b) + (b * b + c * c) + (c * c + a * a) :=
    add_le_add (add_le_add h1 h2) h3
  have hrhs : (a * a + b * b + c * c) +
      ((a * a + b * b) + (b * b + c * c) + (c * c + a * a)) =
      3 * (a * a + b * b + c * c) := by
    have h3eq : (3 : ℚ) = 1 + 1 + 1 := rat_three_eq
    rw [h3eq, add_mul, add_mul, one_mul]
    simp only [add_assoc, add_comm, add_left_comm]
  rw [hexp, ← hrhs]
  exact add_le_add (le_refl _) hsum

private lemma rat_natCast_sq_le {m n : Nat} (h : m ≤ n) :
    ((m : ℚ) * (m : ℚ)) ≤ ((n : ℚ) * (n : ℚ)) :=
  mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr h) (Nat.cast_nonneg m) (Nat.cast_nonneg n)

private lemma rat_pow_nonneg {R : ℚ} (hR : 0 ≤ R) : ∀ n : Nat, 0 ≤ R ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    exact mul_nonneg (rat_pow_nonneg hR n) hR

/-! ## Elementary `QComplex` Identities & Norm Bounds -/

private lemma qcNormSq_nonneg (z : QComplex) : 0 ≤ qcNormSq z :=
  add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

private lemma qcNormSq_mul (z w : QComplex) :
    qcNormSq (qcMul z w) = qcNormSq z * qcNormSq w := by
  unfold qcNormSq qcMul
  simp only []
  rw [sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add]
  rw [mul_add, add_mul, add_mul]
  have h1 : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by
    simp only [mul_comm, mul_left_comm]
  have h2 : z.im * w.im * (z.re * w.re) = z.im * w.re * (z.re * w.im) := by
    simp only [mul_comm, mul_left_comm]
  have h3 : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by
    simp only [mul_comm, mul_left_comm]
  have h4 : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by
    simp only [mul_comm, mul_left_comm]
  have h5 : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by
    simp only [mul_comm, mul_left_comm]
  have h6 : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by
    simp only [mul_comm, mul_left_comm]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have hcancel : ∀ p q r s t u : ℚ,
      (p + -t + (-u + q)) + (r + t + (u + s)) = (p + s) + (r + q) := by
    intro p q r s t u
    calc (p + -t + (-u + q)) + (r + t + (u + s))
        = (p + s) + (r + q) + (-t + t) + (-u + u) := by
            simp only [add_assoc, add_comm, add_left_comm]
      _ = (p + s) + (r + q) := by simp
  exact hcancel _ _ _ _ _ _

private lemma qcNormSq_sub_comm (u v : QComplex) :
    qcNormSq (qcSub u v) = qcNormSq (qcSub v u) := by
  unfold qcNormSq qcSub
  simp only []
  have hsq : ∀ a b : ℚ, (a - b) * (a - b) = (b - a) * (b - a) := by
    intro a b
    have hneg : a - b = -(b - a) := (neg_sub b a).symm
    rw [hneg, neg_mul_neg]
  rw [hsq u.re v.re, hsq u.im v.im]

private lemma qcNormSq_add_le_two (u v : QComplex) :
    qcNormSq (qcAdd u v) ≤ 2 * (qcNormSq u + qcNormSq v) := by
  unfold qcNormSq qcAdd
  simp only []
  have hre := rat_sq_add_le_two u.re v.re
  have him := rat_sq_add_le_two u.im v.im
  have hsum := add_le_add hre him
  have hrhs : 2 * (u.re * u.re + v.re * v.re) + 2 * (u.im * u.im + v.im * v.im) =
      2 * ((u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im)) := by
    rw [mul_add, mul_add, mul_add, mul_add, mul_add]
    simp only [add_assoc, add_left_comm]
  rw [hrhs] at hsum
  exact hsum

private lemma qcNormSq_add3_le_three (u v w : QComplex) :
    qcNormSq (qcAdd (qcAdd u v) w) ≤ 3 * (qcNormSq u + qcNormSq v + qcNormSq w) := by
  unfold qcNormSq qcAdd
  simp only []
  have hre := rat_sq_add3_le_three u.re v.re w.re
  have him := rat_sq_add3_le_three u.im v.im w.im
  have hsum := add_le_add hre him
  have hrhs : 3 * (u.re * u.re + v.re * v.re + w.re * w.re) +
      3 * (u.im * u.im + v.im * v.im + w.im * w.im) =
      3 * ((u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im) +
           (w.re * w.re + w.im * w.im)) := by
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
    simp only [add_assoc, add_left_comm]
  rw [hrhs] at hsum
  exact hsum

private lemma qcNormSq_add_mul_le {u v : QComplex} {A B s : ℚ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hu : qcNormSq u ≤ A * A * s) (hv : qcNormSq v ≤ B * B * s) :
    qcNormSq (qcAdd u v) ≤ (A + B) * (A + B) * s := by
  let dot := u.re * v.re + u.im * v.im
  let cross := u.re * v.im - u.im * v.re
  have hbf : dot * dot + cross * cross = qcNormSq u * qcNormSq v := by
    have hmul := qcNormSq_mul u ⟨v.re, -v.im⟩
    have h1 : qcNormSq (qcMul u ⟨v.re, -v.im⟩) = dot * dot + cross * cross := by
      unfold qcNormSq qcMul
      simp only [dot, cross, mul_neg, sub_neg_eq_add]
      have hneg : -(u.re * v.im) + u.im * v.re = -(u.re * v.im - u.im * v.re) := by
        rw [neg_sub, sub_eq_add_neg, add_comm]
      rw [hneg, neg_mul_neg]
    have h2 : qcNormSq ⟨v.re, -v.im⟩ = qcNormSq v := by
      unfold qcNormSq
      simp only [neg_mul_neg]
    rw [h1, h2] at hmul
    exact hmul
  have hdotsq : dot * dot ≤ (A * B * s) * (A * B * s) := by
    have hcross : 0 ≤ cross * cross := mul_self_nonneg cross
    have hle1 : dot * dot ≤ qcNormSq u * qcNormSq v := by
      rw [← hbf]
      exact le_add_of_nonneg_right hcross
    have hle2 : qcNormSq u * qcNormSq v ≤ (A * A * s) * (B * B * s) :=
      mul_le_mul hu hv (qcNormSq_nonneg v) (mul_nonneg (mul_nonneg hA hA) hs)
    have heq : (A * A * s) * (B * B * s) = (A * B * s) * (A * B * s) := by
      simp only [mul_comm, mul_left_comm]
    exact le_trans hle1 (heq ▸ hle2)
  have hdot : dot ≤ A * B * s :=
    rat_le_of_sq_le_sq (mul_nonneg (mul_nonneg hA hB) hs) hdotsq
  have hexp : qcNormSq (qcAdd u v) = qcNormSq u + qcNormSq v + 2 * dot := by
    unfold qcNormSq qcAdd
    simp only [dot]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, two_mul]
    rw [mul_comm v.re u.re, mul_comm v.im u.im]
    simp only [add_assoc, add_comm, add_left_comm]
  have h2dot : 2 * dot ≤ 2 * (A * B * s) :=
    mul_le_mul_of_nonneg_left hdot rat_two_nonneg
  have hrhs : A * A * s + B * B * s + 2 * (A * B * s) = (A + B) * (A + B) * s := by
    rw [add_mul, mul_add, mul_add, add_mul, add_mul, add_mul, two_mul, mul_comm B A]
    simp only [mul_assoc, add_assoc, add_comm, add_left_comm]
  rw [hexp, ← hrhs]
  exact add_le_add (add_le_add hu hv) h2dot

private lemma qcSub_add (a b c d : QComplex) :
    qcSub (qcAdd a b) (qcAdd c d) = qcAdd (qcSub a c) (qcSub b d) := by
  unfold qcSub qcAdd
  dsimp only
  congr 1 <;>
  · simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]

private lemma qcSub_mul_left (c u v : QComplex) :
    qcSub (qcMul c u) (qcMul c v) = qcMul c (qcSub u v) := by
  unfold qcSub qcMul
  dsimp only
  congr 1
  · rw [mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm]
  · rw [mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]

private lemma qcSub_mul (a b c d : QComplex) :
    qcSub (qcMul a b) (qcMul c d) =
      qcAdd (qcMul a (qcSub b d)) (qcMul (qcSub a c) d) := by
  unfold qcSub qcMul qcAdd
  dsimp only
  congr 1
  · rw [mul_sub, mul_sub, sub_mul, sub_mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcancel : ∀ p q r s t u : ℚ,
        (p + -t + (-q + u)) + (t + -r + (-u + s)) = p + -q + (-r + s) := by
      intro p q r s t u
      calc (p + -t + (-q + u)) + (t + -r + (-u + s))
          = p + -q + (-r + s) + (-t + t) + (u + -u) := by
              simp only [add_assoc, add_comm, add_left_comm]
        _ = p + -q + (-r + s) := by simp
    exact (hcancel _ _ _ _ _ _).symm
  · rw [mul_sub, mul_sub, sub_mul, sub_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    have hcancel : ∀ p q r s t u : ℚ,
        (p + -t + (q + -u)) + (t + -r + (u + -s)) = p + q + (-r + -s) := by
      intro p q r s t u
      calc (p + -t + (q + -u)) + (t + -r + (u + -s))
          = p + q + (-r + -s) + (-t + t) + (-u + u) := by
              simp only [add_assoc, add_comm, add_left_comm]
        _ = p + q + (-r + -s) := by simp
    exact (hcancel _ _ _ _ _ _).symm

private lemma qcSub_split3 (a b c d : QComplex) :
    qcSub a d = qcAdd (qcAdd (qcSub a b) (qcSub b c)) (qcSub c d) := by
  unfold qcSub qcAdd
  dsimp only
  congr 1 <;>
  · rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    have hcancel : ∀ x y z w : ℚ, x + -w = x + -y + (y + -z) + (z + -w) := by
      intro x y z w
      symm
      calc x + -y + (y + -z) + (z + -w)
          = x + -w + (-y + y) + (-z + z) := by simp only [add_assoc, add_comm, add_left_comm]
        _ = x + -w := by simp
    exact hcancel _ _ _ _

private lemma isLipschitzOn_mono {D : QComplex → Prop} {f : QComplex → QComplex} {L1 L2 : ℚ}
    (hf : IsLipschitzOn D f L1) (hL : L1 ≤ L2) : IsLipschitzOn D f L2 := by
  refine ⟨le_trans hf.1 hL, fun z w hz hw => ?_⟩
  have hsq : L1 * L1 ≤ L2 * L2 := mul_le_mul hL hL hf.1 (le_trans hf.1 hL)
  exact le_trans (hf.2 z w hz hw) (mul_le_mul_of_nonneg_right hsq (qcNormSq_nonneg _))

/-! ## Part 1: RCA_0 Closure Algebra for Moduli of Uniform Continuity -/

private lemma lip_implies_modulus (D : QComplex → Prop) (f : QComplex → QComplex) (L : Nat)
    (hL : IsLipschitzOn D f (L : ℚ)) : HasUniformModulus D f (lipModulus L) := by
  intro k z w hz hw hdist
  have hlip := hL.2 z w hz hw
  have hmul : qcNormSq (qcSub (f z) (f w)) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) ≤
      qcNormSq (qcSub z w) * (((L * (k + 1) : Nat) : ℚ) * ((L * (k + 1) : Nat) : ℚ)) := by
    have h1 := mul_le_mul_of_nonneg_right hlip
      (mul_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg (k + 1)))
    have hrhs : (L : ℚ) * (L : ℚ) * qcNormSq (qcSub z w) *
        (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) =
        qcNormSq (qcSub z w) * (((L * (k + 1) : Nat) : ℚ) * ((L * (k + 1) : Nat) : ℚ)) := by
      rw [Nat.cast_mul]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [hrhs] at h1
    exact h1
  have hle : L * (k + 1) ≤ lipModulus L k + 1 := by
    unfold lipModulus; omega
  have h2 : qcNormSq (qcSub z w) * (((L * (k + 1) : Nat) : ℚ) * ((L * (k + 1) : Nat) : ℚ)) ≤
      qcNormSq (qcSub z w) * (((lipModulus L k + 1 : Nat) : ℚ) * ((lipModulus L k + 1 : Nat) : ℚ)) :=
    mul_le_mul_of_nonneg_left (rat_natCast_sq_le hle) (qcNormSq_nonneg _)
  exact le_trans (le_trans hmul h2) hdist

private lemma sum_modulus (D : QComplex → Prop) (f g : QComplex → QComplex) (hf hg : Nat → Nat)
    (huf : HasUniformModulus D f hf) (hug : HasUniformModulus D g hg) :
    HasUniformModulus D (fun z => qcAdd (f z) (g z)) (sumModulus hf hg) := by
  intro k z w hz hw hdist
  have hle1 : hf (2 * k + 1) + 1 ≤ sumModulus hf hg k + 1 := by
    unfold sumModulus; exact Nat.succ_le_succ (Nat.le_max_left _ _)
  have hle2 : hg (2 * k + 1) + 1 ≤ sumModulus hf hg k + 1 := by
    unfold sumModulus; exact Nat.succ_le_succ (Nat.le_max_right _ _)
  have hd1 : qcNormSq (qcSub z w) *
      (((hf (2 * k + 1) + 1 : Nat) : ℚ) * ((hf (2 * k + 1) + 1 : Nat) : ℚ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (rat_natCast_sq_le hle1) (qcNormSq_nonneg _)) hdist
  have hd2 : qcNormSq (qcSub z w) *
      (((hg (2 * k + 1) + 1 : Nat) : ℚ) * ((hg (2 * k + 1) + 1 : Nat) : ℚ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (rat_natCast_sq_le hle2) (qcNormSq_nonneg _)) hdist
  have h1 := huf (2 * k + 1) z w hz hw hd1
  have h2 := hug (2 * k + 1) z w hz hw hd2
  have hscale : (((2 * k + 1 + 1 : Nat) : ℚ) * ((2 * k + 1 + 1 : Nat) : ℚ)) =
      4 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
    have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [heq, Nat.cast_mul, Nat.cast_ofNat]
    have h4 : (2 : ℚ) * 2 = 4 := rat_four_eq.symm
    calc 2 * ((k + 1 : Nat) : ℚ) * (2 * ((k + 1 : Nat) : ℚ))
        = (2 * 2) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = 4 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by rw [h4]
  rw [hscale] at h1 h2
  have htri : qcNormSq (qcSub (qcAdd (f z) (g z)) (qcAdd (f w) (g w))) ≤
      2 * (qcNormSq (qcSub (f z) (f w)) + qcNormSq (qcSub (g z) (g w))) := by
    rw [qcSub_add]
    exact qcNormSq_add_le_two _ _
  have hsum : (qcNormSq (qcSub (f z) (f w)) + qcNormSq (qcSub (g z) (g w))) *
      (4 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) ≤ 2 := by
    rw [add_mul]
    have h2eq : (1 : ℚ) + 1 = 2 := rat_two_eq.symm
    rw [← h2eq]
    exact add_le_add h1 h2
  have hmul2 : 2 * (qcNormSq (qcSub (f z) (f w)) + qcNormSq (qcSub (g z) (g w))) *
      (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) ≤ 1 := by
    have h4eq : (4 : ℚ) = 2 * 2 := rat_four_eq
    have hrew : (qcNormSq (qcSub (f z) (f w)) + qcNormSq (qcSub (g z) (g w))) *
        (4 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) =
        2 * (2 * (qcNormSq (qcSub (f z) (f w)) + qcNormSq (qcSub (g z) (g w))) *
             (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) := by
      rw [h4eq]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [hrew] at hsum
    have hsum' : 2 * (2 * (qcNormSq (qcSub (f z) (f w)) + qcNormSq (qcSub (g z) (g w))) *
        (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) ≤ 2 * 1 := by
      rw [mul_one]
      exact hsum
    exact le_of_mul_le_mul_left hsum' rat_two_pos
  exact le_trans (mul_le_mul_of_nonneg_right htri
    (mul_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg (k + 1)))) hmul2

private lemma comp_modulus (D1 D2 : QComplex → Prop) (f g : QComplex → QComplex) (hf hg : Nat → Nat)
    (hmaps : ∀ z, D1 z → D2 (f z))
    (huf : HasUniformModulus D1 f hf) (hug : HasUniformModulus D2 g hg) :
    HasUniformModulus D1 (fun z => g (f z)) (compModulus hf hg) := by
  intro k z w hz hw hdist
  have h1 := huf (hg k) z w hz hw hdist
  exact hug k (f z) (f w) (hmaps z hz) (hmaps w hw) h1

private lemma mul_modulus (D : QComplex → Prop) (f g : QComplex → QComplex) (M : Nat)
    (hf hg : Nat → Nat)
    (hbf : ∀ z, D z → qcNormSq (f z) ≤ (M : ℚ) * (M : ℚ))
    (hbg : ∀ z, D z → qcNormSq (g z) ≤ (M : ℚ) * (M : ℚ))
    (huf : HasUniformModulus D f hf) (hug : HasUniformModulus D g hg) :
    HasUniformModulus D (fun z => qcMul (f z) (g z)) (mulModulus M hf hg) := by
  intro k z w hz hw hdist
  have hle1 : hf (2 * M * (k + 1)) + 1 ≤ mulModulus M hf hg k + 1 := by
    unfold mulModulus; exact Nat.succ_le_succ (Nat.le_max_left _ _)
  have hle2 : hg (2 * M * (k + 1)) + 1 ≤ mulModulus M hf hg k + 1 := by
    unfold mulModulus; exact Nat.succ_le_succ (Nat.le_max_right _ _)
  have hd1 : qcNormSq (qcSub z w) *
      (((hf (2 * M * (k + 1)) + 1 : Nat) : ℚ) * ((hf (2 * M * (k + 1)) + 1 : Nat) : ℚ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (rat_natCast_sq_le hle1) (qcNormSq_nonneg _)) hdist
  have hd2 : qcNormSq (qcSub z w) *
      (((hg (2 * M * (k + 1)) + 1 : Nat) : ℚ) * ((hg (2 * M * (k + 1)) + 1 : Nat) : ℚ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (rat_natCast_sq_le hle2) (qcNormSq_nonneg _)) hdist
  have h1 := huf (2 * M * (k + 1)) z w hz hw hd1
  have h2 := hug (2 * M * (k + 1)) z w hz hw hd2
  have hstep : 2 * M * (k + 1) ≤ 2 * M * (k + 1) + 1 := Nat.le_succ _
  have h1' : qcNormSq (qcSub (f z) (f w)) *
      (((2 * M * (k + 1) : Nat) : ℚ) * ((2 * M * (k + 1) : Nat) : ℚ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (rat_natCast_sq_le hstep) (qcNormSq_nonneg _)) h1
  have h2' : qcNormSq (qcSub (g z) (g w)) *
      (((2 * M * (k + 1) : Nat) : ℚ) * ((2 * M * (k + 1) : Nat) : ℚ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (rat_natCast_sq_le hstep) (qcNormSq_nonneg _)) h2
  have htri : qcNormSq (qcSub (qcMul (f z) (g z)) (qcMul (f w) (g w))) ≤
      2 * ((M : ℚ) * (M : ℚ) * qcNormSq (qcSub (g z) (g w)) +
           (M : ℚ) * (M : ℚ) * qcNormSq (qcSub (f z) (f w))) := by
    rw [qcSub_mul]
    have hle := qcNormSq_add_le_two (qcMul (f z) (qcSub (g z) (g w)))
      (qcMul (qcSub (f z) (f w)) (g w))
    rw [qcNormSq_mul, qcNormSq_mul] at hle
    have ha := mul_le_mul_of_nonneg_right (hbf z hz) (qcNormSq_nonneg (qcSub (g z) (g w)))
    have hb : qcNormSq (qcSub (f z) (f w)) * qcNormSq (g w) ≤
        (M : ℚ) * (M : ℚ) * qcNormSq (qcSub (f z) (f w)) := by
      rw [mul_comm (qcNormSq (qcSub (f z) (f w)))]
      exact mul_le_mul_of_nonneg_right (hbg w hw) (qcNormSq_nonneg _)
    exact le_trans hle (mul_le_mul_of_nonneg_left (add_le_add ha hb) rat_two_nonneg)
  have hscale : (((2 * M * (k + 1) : Nat) : ℚ) * ((2 * M * (k + 1) : Nat) : ℚ)) =
      4 * ((M : ℚ) * (M : ℚ)) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h4 : (2 : ℚ) * 2 = 4 := rat_four_eq.symm
    calc 2 * (M : ℚ) * ((k + 1 : Nat) : ℚ) * (2 * (M : ℚ) * ((k + 1 : Nat) : ℚ))
        = (2 * 2) * ((M : ℚ) * (M : ℚ)) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = 4 * ((M : ℚ) * (M : ℚ)) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by rw [h4]
  rw [hscale] at h1' h2'
  have hsum : 2 * (2 * ((M : ℚ) * (M : ℚ) * qcNormSq (qcSub (g z) (g w)) +
      (M : ℚ) * (M : ℚ) * qcNormSq (qcSub (f z) (f w))) *
      (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) ≤ 2 * 1 := by
    have h4eq : (4 : ℚ) = 2 * 2 := rat_four_eq
    have hrew : 2 * (2 * ((M : ℚ) * (M : ℚ) * qcNormSq (qcSub (g z) (g w)) +
        (M : ℚ) * (M : ℚ) * qcNormSq (qcSub (f z) (f w))) *
        (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) =
        qcNormSq (qcSub (g z) (g w)) * (4 * ((M : ℚ) * (M : ℚ)) *
          (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) +
        qcNormSq (qcSub (f z) (f w)) * (4 * ((M : ℚ) * (M : ℚ)) *
          (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) := by
      rw [h4eq, mul_add, add_mul, mul_add]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [hrew]
    have h21 : (2 : ℚ) * 1 = 1 + 1 := by rw [mul_one, rat_two_eq]
    rw [h21]
    exact add_le_add h2' h1'
  have hmul2 := le_of_mul_le_mul_left hsum rat_two_pos
  exact le_trans (mul_le_mul_of_nonneg_right htri
    (mul_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg (k + 1)))) hmul2

/-! ## Part 2: Complex Polynomials & Truncated Power Series on Closed Disks -/

private lemma qcNormSq_pow_le {z : QComplex} {R : ℚ} (hR : 0 ≤ R) (hz : closedDisk R z) :
    ∀ n : Nat, qcNormSq (qcPow z n) ≤ (R ^ n) * (R ^ n)
  | 0 => by
    simp [qcPow, qcNormSq, qcOne]
  | n + 1 => by
    unfold qcPow
    rw [qcNormSq_mul, pow_succ]
    have ih := qcNormSq_pow_le hR hz n
    have h1 := mul_le_mul ih hz (qcNormSq_nonneg z) (mul_nonneg (rat_pow_nonneg hR n) (rat_pow_nonneg hR n))
    have heq : R ^ n * R ^ n * (R * R) = R ^ n * R * (R ^ n * R) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    exact heq ▸ h1

private lemma qcPow_lip (R : ℚ) (hR : 0 ≤ R) :
    ∀ n : Nat, IsLipschitzOn (closedDisk R) (fun z => qcPow z n) ((n : ℚ) * R ^ (n - 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, fun z w _ _ => ?_⟩
    unfold qcPow qcSub qcNormSq qcOne
    simp
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨by simp, fun z w _ _ => ?_⟩
      have h1 : ∀ u : QComplex, qcPow u 1 = u := by
        intro u
        cases u
        simp [qcPow, qcMul, qcOne]
      change qcNormSq (qcSub (qcPow z 1) (qcPow w 1)) ≤ _
      rw [h1 z, h1 w]
      simp
    | succ m =>
      have hLnonneg : 0 ≤ ((m + 2 : Nat) : ℚ) * R ^ (m + 1) :=
        mul_nonneg (Nat.cast_nonneg _) (rat_pow_nonneg hR _)
      refine ⟨hLnonneg, fun z w hz hw => ?_⟩
      have hsplit : qcSub (qcPow z (m + 2)) (qcPow w (m + 2)) =
          qcAdd (qcMul (qcPow z (m + 1)) (qcSub z w))
                (qcMul (qcSub (qcPow z (m + 1)) (qcPow w (m + 1))) w) :=
        qcSub_mul (qcPow z (m + 1)) z (qcPow w (m + 1)) w
      rw [hsplit]
      have hA : 0 ≤ R ^ (m + 1) := rat_pow_nonneg hR (m + 1)
      have hB : 0 ≤ ((m + 1 : Nat) : ℚ) * R ^ (m + 1) :=
        mul_nonneg (Nat.cast_nonneg _) hA
      have hu : qcNormSq (qcMul (qcPow z (m + 1)) (qcSub z w)) ≤
          (R ^ (m + 1)) * (R ^ (m + 1)) * qcNormSq (qcSub z w) := by
        rw [qcNormSq_mul]
        exact mul_le_mul_of_nonneg_right (qcNormSq_pow_le hR hz (m + 1)) (qcNormSq_nonneg _)
      have hv : qcNormSq (qcMul (qcSub (qcPow z (m + 1)) (qcPow w (m + 1))) w) ≤
          (((m + 1 : Nat) : ℚ) * R ^ (m + 1)) * (((m + 1 : Nat) : ℚ) * R ^ (m + 1)) *
            qcNormSq (qcSub z w) := by
        rw [qcNormSq_mul]
        have hih := ih.2 z w hz hw
        have hmul := mul_le_mul hih hw (qcNormSq_nonneg w)
          (mul_nonneg (mul_nonneg ih.1 ih.1) (qcNormSq_nonneg _))
        have heq : ((m + 1 : Nat) : ℚ) * R ^ m * (((m + 1 : Nat) : ℚ) * R ^ m) *
            qcNormSq (qcSub z w) * (R * R) =
            (((m + 1 : Nat) : ℚ) * R ^ (m + 1)) * (((m + 1 : Nat) : ℚ) * R ^ (m + 1)) *
              qcNormSq (qcSub z w) := by
          rw [pow_succ]
          simp only [mul_assoc, mul_comm, mul_left_comm]
        exact heq ▸ hmul
      have htri := qcNormSq_add_mul_le hA hB (qcNormSq_nonneg (qcSub z w)) hu hv
      have hAB : R ^ (m + 1) + ((m + 1 : Nat) : ℚ) * R ^ (m + 1) =
          ((m + 2 : Nat) : ℚ) * R ^ (m + 1) := by
        have hcast : ((m + 2 : Nat) : ℚ) = 1 + ((m + 1 : Nat) : ℚ) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          have h21 : (2 : ℚ) = 1 + 1 := rat_two_eq
          rw [h21]
          simp only [add_left_comm]
        rw [hcast, add_mul, one_mul]
      rw [hAB] at htri
      exact htri

private lemma evalPoly_lip (a : Nat → QComplex) (B : Nat → ℚ) (R : ℚ) (N : Nat)
    (hR : 0 ≤ R) (hB : ∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) :
    IsLipschitzOn (closedDisk R) (evalPoly a N) (polyLipBound B R N) := by
  induction N with
  | zero =>
    refine ⟨le_refl 0, fun _ _ _ _ => ?_⟩
    unfold evalPoly qcSub qcNormSq qcZero polyLipBound
    simp
  | succ N ih =>
    have hih := ih (fun n hn => hB n (Nat.lt_succ_of_lt hn))
    have hBN := hB N (Nat.lt_succ_self N)
    have hpow := qcPow_lip R hR N
    have hterm_nonneg : 0 ≤ (N : ℚ) * B N * R ^ (N - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hBN.1) (rat_pow_nonneg hR (N - 1))
    refine ⟨add_nonneg hih.1 hterm_nonneg, fun z w hz hw => ?_⟩
    unfold evalPoly polyLipBound
    rw [qcSub_add, qcSub_mul_left]
    have hv : qcNormSq (qcMul (a N) (qcSub (qcPow z N) (qcPow w N))) ≤
        ((N : ℚ) * B N * R ^ (N - 1)) * ((N : ℚ) * B N * R ^ (N - 1)) *
          qcNormSq (qcSub z w) := by
      rw [qcNormSq_mul]
      have hmul := mul_le_mul hBN.2 (hpow.2 z w hz hw) (qcNormSq_nonneg _)
        (mul_nonneg hBN.1 hBN.1)
      have heq : B N * B N * ((N : ℚ) * R ^ (N - 1) * ((N : ℚ) * R ^ (N - 1)) *
          qcNormSq (qcSub z w)) =
          ((N : ℚ) * B N * R ^ (N - 1)) * ((N : ℚ) * B N * R ^ (N - 1)) *
            qcNormSq (qcSub z w) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      exact heq ▸ hmul
    exact qcNormSq_add_mul_le hih.1 hterm_nonneg (qcNormSq_nonneg _) (hih.2 z w hz hw) hv

/-! ## Part 3: Uniform-Limit Modulus Transfer Theorem in RCA_0 -/

private lemma unifLimit_modulus (D : QComplex → Prop) (f : QComplex → QComplex)
    (seq : Nat → QComplex → QComplex) (r : Nat → Nat) (h : Nat → Nat → Nat)
    (happrox : ∀ k z, D z →
      qcNormSq (qcSub (f z) (seq (r k) z)) *
        (((3 * k + 3 : Nat) : ℚ) * ((3 * k + 3 : Nat) : ℚ)) ≤ 1)
    (hmod : ∀ n, HasUniformModulus D (seq n) (h n)) :
    HasUniformModulus D f (unifLimitModulus r h) := by
  intro k z w hz hw hdist
  have h1 := happrox k z hz
  have h3 := happrox k w hw
  have h2 := hmod (r k) (3 * k + 2) z w hz hw hdist
  have h3k : 3 * k + 2 + 1 = 3 * k + 3 := by omega
  rw [h3k] at h2
  have hscale : (((3 * k + 3 : Nat) : ℚ) * ((3 * k + 3 : Nat) : ℚ)) =
      9 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
    have heq : 3 * k + 3 = 3 * (k + 1) := by omega
    rw [heq, Nat.cast_mul, Nat.cast_ofNat]
    have h9 : (3 : ℚ) * 3 = 9 := rat_nine_eq.symm
    calc 3 * ((k + 1 : Nat) : ℚ) * (3 * ((k + 1 : Nat) : ℚ))
        = (3 * 3) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = 9 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by rw [h9]
  rw [hscale] at h1 h2 h3
  have htri : qcNormSq (qcSub (f z) (f w)) ≤
      3 * (qcNormSq (qcSub (f z) (seq (r k) z)) +
           qcNormSq (qcSub (seq (r k) z) (seq (r k) w)) +
           qcNormSq (qcSub (f w) (seq (r k) w))) := by
    rw [qcSub_split3 (f z) (seq (r k) z) (seq (r k) w) (f w)]
    have hle := qcNormSq_add3_le_three
      (qcSub (f z) (seq (r k) z))
      (qcSub (seq (r k) z) (seq (r k) w))
      (qcSub (seq (r k) w) (f w))
    rw [qcNormSq_sub_comm (seq (r k) w) (f w)] at hle
    exact hle
  have hsum : 3 * (3 * (qcNormSq (qcSub (f z) (seq (r k) z)) +
      qcNormSq (qcSub (seq (r k) z) (seq (r k) w)) +
      qcNormSq (qcSub (f w) (seq (r k) w))) *
      (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) ≤ 3 * 1 := by
    have h9eq : (9 : ℚ) = 3 * 3 := rat_nine_eq
    have hrew : 3 * (3 * (qcNormSq (qcSub (f z) (seq (r k) z)) +
        qcNormSq (qcSub (seq (r k) z) (seq (r k) w)) +
        qcNormSq (qcSub (f w) (seq (r k) w))) *
        (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) =
        qcNormSq (qcSub (f z) (seq (r k) z)) *
          (9 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) +
        qcNormSq (qcSub (seq (r k) z) (seq (r k) w)) *
          (9 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) +
        qcNormSq (qcSub (f w) (seq (r k) w)) *
          (9 * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ))) := by
      rw [h9eq, mul_add, mul_add, add_mul, add_mul, mul_add, mul_add]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [hrew]
    have h31 : (3 : ℚ) * 1 = 1 + 1 + 1 := by rw [mul_one, rat_three_eq]
    rw [h31]
    exact add_le_add (add_le_add h1 h2) h3
  have hmul3 := le_of_mul_le_mul_left hsum rat_three_pos
  exact le_trans (mul_le_mul_of_nonneg_right htri
    (mul_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg (k + 1)))) hmul3

/-! ## Part 4: Analytic Number Theory Examples (Exponential & Dirichlet Series) -/

private lemma two_pow_le_fact_succ : ∀ k : Nat, 2 ^ k ≤ natFact (k + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_le_fact_succ k
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : natFact (k + 2) = (k + 2) * natFact (k + 1) := rfl
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) ih

private def sumInvFact : Nat → ℚ
  | 0 => 0
  | n + 1 => sumInvFact n + 1 / (natFact n : ℚ)

private lemma exp_polyLipBound_eq_sumInvFact :
    ∀ N : Nat, polyLipBound (fun n => 1 / (natFact n : ℚ)) 1 (N + 1) = sumInvFact N
  | 0 => by
    simp [polyLipBound, sumInvFact]
  | N + 1 => by
    unfold polyLipBound sumInvFact
    rw [exp_polyLipBound_eq_sumInvFact N]
    have h1pow : (1 : ℚ) ^ N = 1 := one_pow N
    have hsucc : natFact (N + 1) = (N + 1) * natFact N := rfl
    have hne : ((N + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    rw [Nat.add_sub_cancel, h1pow, mul_one, hsucc, Nat.cast_mul]
    have hsimp : ((N + 1 : Nat) : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * (natFact N : ℚ))) =
        1 / (natFact N : ℚ) := by
      rw [mul_one_div, div_mul_eq_div_div, div_self hne]
    rw [hsimp]

private lemma sumInvFact_add_invPow_le_three :
    ∀ k : Nat, sumInvFact (k + 2) + 1 / ((2 ^ k : Nat) : ℚ) ≤ 3
  | 0 => by
    change ((0 : ℚ) + 1 / 1 + 1 / 1) + 1 / 1 ≤ 3
    rw [zero_add, div_one, ← rat_three_eq]
  | k + 1 => by
    have ih := sumInvFact_add_invPow_le_three k
    unfold sumInvFact
    have hpow : 1 / (natFact (k + 2) : ℚ) ≤ 1 / ((2 ^ (k + 1) : Nat) : ℚ) := by
      have hle : ((2 ^ (k + 1) : Nat) : ℚ) ≤ (natFact (k + 2) : ℚ) :=
        Nat.cast_le.mpr (two_pow_le_fact_succ (k + 1))
      have hpos : (0 : ℚ) < ((2 ^ (k + 1) : Nat) : ℚ) :=
        Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      exact rat_one_div_le hpos hle
    have hhalf : 1 / ((2 ^ (k + 1) : Nat) : ℚ) + 1 / ((2 ^ (k + 1) : Nat) : ℚ) =
        1 / ((2 ^ k : Nat) : ℚ) := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2, Nat.cast_mul, Nat.cast_ofNat]
      have hne : ((2 ^ k : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
      rw [← add_div, ← mul_div_mul_left 1 ((2 ^ k : Nat) : ℚ) (ne_of_gt rat_two_pos)]
      have h11 : (1 : ℚ) + 1 = 2 * 1 := by rw [mul_one, rat_two_eq]
      rw [h11]
    have hstep : sumInvFact (k + 2) + 1 / (natFact (k + 2) : ℚ) + 1 / ((2 ^ (k + 1) : Nat) : ℚ) ≤
        sumInvFact (k + 2) + 1 / ((2 ^ k : Nat) : ℚ) := by
      rw [add_assoc, ← hhalf]
      exact add_le_add (le_refl _) (add_le_add hpow (le_refl _))
    exact le_trans hstep ih

private lemma exp_lip_bound_le_three (N : Nat) :
    polyLipBound (fun n => 1 / (natFact n : ℚ)) 1 N ≤ 3 := by
  cases N with
  | zero =>
    unfold polyLipBound; exact rat_three_nonneg
  | succ m =>
    rw [exp_polyLipBound_eq_sumInvFact m]
    cases m with
    | zero =>
      unfold sumInvFact; exact rat_three_nonneg
    | succ m' =>
      cases m' with
      | zero =>
        change (0 : ℚ) + 1 / 1 ≤ 3
        rw [zero_add, div_one]
        exact rat_one_le_three
      | succ k =>
        have h := sumInvFact_add_invPow_le_three k
        have hpos : (0 : ℚ) ≤ 1 / ((2 ^ k : Nat) : ℚ) :=
          div_nonneg zero_le_one (Nat.cast_nonneg _)
        exact le_trans (le_add_of_nonneg_right hpos) h

private lemma expPartial_lip_and_mod (N : Nat) :
    IsLipschitzOn (closedDisk 1) (expPartial N) 3 ∧
    HasUniformModulus (closedDisk 1) (expPartial N) (lipModulus 3) := by
  have hpoly : IsLipschitzOn (closedDisk 1) (expPartial N)
      (polyLipBound (fun n => 1 / (natFact n : ℚ)) 1 N) := by
    unfold expPartial
    refine evalPoly_lip _ (fun n => 1 / (natFact n : ℚ)) 1 N zero_le_one ?_
    intro n _
    refine ⟨div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
    unfold qcNormSq qcOfRat
    simp
  have hlip : IsLipschitzOn (closedDisk 1) (expPartial N) 3 :=
    isLipschitzOn_mono hpoly (exp_lip_bound_le_three N)
  exact ⟨hlip, lip_implies_modulus (closedDisk 1) (expPartial N) 3 hlip⟩

private def invSqSum : Nat → ℚ
  | 0 => 0
  | n + 1 => invSqSum n + 1 / (((n + 1 : Nat) : ℚ) * ((n + 1 : Nat) : ℚ))

private lemma invSqSum_add_inv_le_two :
    ∀ n : Nat, invSqSum (n + 1) + 1 / ((n + 1 : Nat) : ℚ) ≤ 2
  | 0 => by
    change ((0 : ℚ) + 1 / (1 * 1)) + 1 / 1 ≤ 2
    rw [zero_add, one_mul, div_one, ← rat_two_eq]
  | n + 1 => by
    have ih := invSqSum_add_inv_le_two n
    unfold invSqSum
    have hstep : 1 / (((n + 2 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ)) + 1 / ((n + 2 : Nat) : ℚ) ≤
        1 / ((n + 1 : Nat) : ℚ) := by
      have hp1 : (0 : ℚ) < ((n + 1 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hp2 : (0 : ℚ) < ((n + 2 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
      have hp2sq : (0 : ℚ) < ((n + 2 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ) := mul_pos hp2 hp2
      have hcomb : 1 / (((n + 2 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ)) + 1 / ((n + 2 : Nat) : ℚ) =
          (((n + 2 : Nat) : ℚ) + 1) / (((n + 2 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ)) := by
        have h1 : 1 / ((n + 2 : Nat) : ℚ) =
            ((n + 2 : Nat) : ℚ) / (((n + 2 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ)) :=
          (div_eq_div_iff (ne_of_gt hp2) (ne_of_gt hp2sq)).mpr (by rw [one_mul, mul_comm])
        rw [h1, ← add_div, add_comm]
      rw [hcomb, div_le_div_iff₀ hp2sq hp1]
      have hcast : ((n + 2 : Nat) : ℚ) = ((n + 1 : Nat) : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        have h21 : (2 : ℚ) = 1 + 1 := rat_two_eq
        rw [h21, add_assoc]
      rw [hcast, one_mul]
      set x : ℚ := ((n + 1 : Nat) : ℚ)
      have hlhs : (x + 1 + 1) * x = x * x + 2 * x := by
        rw [add_mul, add_mul, one_mul, two_mul, add_assoc]
      have hrhs : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, two_mul]
        simp only [add_assoc, add_comm, add_left_comm]
      rw [hlhs, hrhs]
      exact le_add_of_nonneg_right zero_le_one
    have htotal : invSqSum (n + 1) + 1 / (((n + 2 : Nat) : ℚ) * ((n + 2 : Nat) : ℚ)) +
        1 / ((n + 2 : Nat) : ℚ) ≤ invSqSum (n + 1) + 1 / ((n + 1 : Nat) : ℚ) := by
      rw [add_assoc]
      exact add_le_add (le_refl _) hstep
    exact le_trans htotal ih

private lemma invSqSum_le_two (N : Nat) : invSqSum N ≤ 2 := by
  cases N with
  | zero =>
    unfold invSqSum; exact rat_two_nonneg
  | succ n =>
    have h := invSqSum_add_inv_le_two n
    have hpos : (0 : ℚ) ≤ 1 / ((n + 1 : Nat) : ℚ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact le_trans (le_add_of_nonneg_right hpos) h

private lemma dirichletPartial_lip_aux (D : QComplex → Prop) (a : Nat → QComplex)
    (phi : Nat → QComplex → QComplex) (B : Nat) :
    ∀ N : Nat,
      (∀ n, 1 ≤ n → n ≤ N → qcNormSq (a n) ≤ (B : ℚ) * (B : ℚ)) →
      (∀ n, 1 ≤ n → n ≤ N → IsLipschitzOn D (phi n) (1 / ((n : ℚ) * (n : ℚ)))) →
      IsLipschitzOn D (dirichletPartial a phi N) ((B : ℚ) * invSqSum N) := by
  intro N
  induction N with
  | zero =>
    intro _ _
    refine ⟨by simp [invSqSum], fun _ _ _ _ => ?_⟩
    unfold dirichletPartial qcSub qcNormSq qcZero invSqSum
    simp
  | succ N ih =>
    intro ha hphi
    have hih := ih
      (fun n h1 h2 => ha n h1 (Nat.le_succ_of_le h2))
      (fun n h1 h2 => hphi n h1 (Nat.le_succ_of_le h2))
    have haN := ha (N + 1) (Nat.succ_pos N) (Nat.le_refl _)
    have hphiN := hphi (N + 1) (Nat.succ_pos N) (Nat.le_refl _)
    have hterm_nonneg : 0 ≤ (B : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ))) :=
      mul_nonneg (Nat.cast_nonneg B)
        (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hsum_eq : (B : ℚ) * invSqSum (N + 1) =
        (B : ℚ) * invSqSum N + (B : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ))) := by
      change (B : ℚ) * (invSqSum N + 1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ))) = _
      rw [mul_add]
    rw [hsum_eq]
    refine ⟨add_nonneg hih.1 hterm_nonneg, fun z w hz hw => ?_⟩
    unfold dirichletPartial
    rw [qcSub_add, qcSub_mul_left]
    have hv : qcNormSq (qcMul (a (N + 1)) (qcSub (phi (N + 1) z) (phi (N + 1) w))) ≤
        ((B : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ)))) *
        ((B : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ)))) *
        qcNormSq (qcSub z w) := by
      rw [qcNormSq_mul]
      have hmul := mul_le_mul haN (hphiN.2 z w hz hw) (qcNormSq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg B))
      have heq : (B : ℚ) * (B : ℚ) *
          (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ)) *
           (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ))) * qcNormSq (qcSub z w)) =
          ((B : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ)))) *
          ((B : ℚ) * (1 / (((N + 1 : Nat) : ℚ) * ((N + 1 : Nat) : ℚ)))) *
          qcNormSq (qcSub z w) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      exact heq ▸ hmul
    exact qcNormSq_add_mul_le hih.1 hterm_nonneg (qcNormSq_nonneg _) (hih.2 z w hz hw) hv

private lemma dirichletPartial_lip_and_mod (D : QComplex → Prop) (a : Nat → QComplex)
    (phi : Nat → QComplex → QComplex) (B N : Nat)
    (ha : ∀ n, 1 ≤ n → n ≤ N → qcNormSq (a n) ≤ (B : ℚ) * (B : ℚ))
    (hphi : ∀ n, 1 ≤ n → n ≤ N → IsLipschitzOn D (phi n) (1 / ((n : ℚ) * (n : ℚ)))) :
    IsLipschitzOn D (dirichletPartial a phi N) ((2 * B : Nat) : ℚ) ∧
    HasUniformModulus D (dirichletPartial a phi N) (lipModulus (2 * B)) := by
  have h1 := dirichletPartial_lip_aux D a phi B N ha hphi
  have hle : (B : ℚ) * invSqSum N ≤ ((2 * B : Nat) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℚ)]
    exact mul_le_mul_of_nonneg_left (invSqSum_le_two N) (Nat.cast_nonneg B)
  have hlip := isLipschitzOn_mono h1 hle
  exact ⟨hlip, lip_implies_modulus D (dirichletPartial a phi N) (2 * B) hlip⟩

/-! ## Part 5: Simpson's RCA_0 Effective Grid Supremum Approximation on `[0, 1]` -/

private lemma gridMax_achieved (f : ℚ → ℚ) (m : Nat) (hm : 0 < m) :
    ∀ j : Nat, j ≤ m → ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ f x = gridMax f m j := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨0, le_refl 0, zero_le_one, rfl⟩
  | succ j ih =>
    intro hj
    unfold gridMax
    if hcmp : f (((j + 1 : Nat) : ℚ) / ((m : Nat) : ℚ)) ≤ gridMax f m j then
      rw [max_eq_left hcmp]
      exact ih (Nat.le_of_succ_le hj)
    else
      rw [max_eq_right (le_of_lt (lt_of_not_ge hcmp))]
      have hmpos : (0 : ℚ) < ((m : Nat) : ℚ) := Nat.cast_pos.mpr hm
      refine ⟨((j + 1 : Nat) : ℚ) / ((m : Nat) : ℚ),
              div_nonneg (Nat.cast_nonneg _) (le_of_lt hmpos), ?_, rfl⟩
      rw [div_le_iff₀ hmpos, one_mul]
      exact Nat.cast_le.mpr hj

private lemma le_gridMax (f : ℚ → ℚ) (m : Nat) :
    ∀ j i : Nat, i ≤ j → f ((i : ℚ) / (m : ℚ)) ≤ gridMax f m j := by
  intro j
  induction j with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [hi0]
    unfold gridMax
    simp
  | succ j ih =>
    intro i hi
    unfold gridMax
    if h : i ≤ j then
      exact le_trans (ih i h) (le_max_left _ _)
    else
      have heq : i = j + 1 := by omega
      rw [heq]
      exact le_max_right _ _

private lemma exists_grid_index :
    ∀ (n : Nat) (q : ℚ), 0 ≤ q → q ≤ (n : ℚ) →
      ∃ j : Nat, j ≤ n ∧ (j : ℚ) ≤ q ∧ q ≤ (j : ℚ) + 1 := by
  intro n
  induction n with
  | zero =>
    intro q hq0 hqn
    refine ⟨0, Nat.le_refl 0, by simpa using hq0, ?_⟩
    simp only [Nat.cast_zero, zero_add] at hqn ⊢
    exact le_trans hqn zero_le_one
  | succ n ih =>
    intro q hq0 hqn
    if h : q ≤ (n : ℚ) then
      obtain ⟨j, hjn, hj1, hj2⟩ := ih q hq0 h
      exact ⟨j, Nat.le_succ_of_le hjn, hj1, hj2⟩
    else
      have hgt : (n : ℚ) < q := lt_of_not_ge h
      refine ⟨n, Nat.le_succ n, le_of_lt hgt, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hqn

private lemma rca0_grid_sup_approx (f : ℚ → ℚ) (h : Nat → Nat)
    (hmod : HasRealUniformModulus f h) :
    (∀ k : Nat, ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ f x = approxSup f h k) ∧
    (∀ (k : Nat) (x : ℚ), 0 ≤ x → x ≤ 1 →
      f x ≤ approxSup f h k + 1 / ((k + 1 : Nat) : ℚ)) := by
  constructor
  · intro k
    exact gridMax_achieved f (h k + 1) (Nat.succ_pos _) (h k + 1) (Nat.le_refl _)
  · intro k x hx0 hx1
    let m := h k + 1
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hq0 : 0 ≤ x * (m : ℚ) := mul_nonneg hx0 (le_of_lt hmpos)
    have hqm : x * (m : ℚ) ≤ (m : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right hx1 (le_of_lt hmpos)
      simpa only [one_mul] using h1
    obtain ⟨j, hjm, hj1, hj2⟩ := exists_grid_index m (x * (m : ℚ)) hq0 hqm
    let y : ℚ := (j : ℚ) / (m : ℚ)
    have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg j) (le_of_lt hmpos)
    have hy1 : y ≤ 1 := by
      unfold y
      rw [div_le_iff₀ hmpos, one_mul]
      exact Nat.cast_le.mpr hjm
    have hdiff : (x - y) * (m : ℚ) = x * (m : ℚ) - (j : ℚ) := by
      unfold y
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hmpos)]
    have hdist : (x - y) * (x - y) * (((h k + 1 : Nat) : ℚ) * ((h k + 1 : Nat) : ℚ)) ≤ 1 := by
      have hrew : (x - y) * (x - y) * (((h k + 1 : Nat) : ℚ) * ((h k + 1 : Nat) : ℚ)) =
          ((x - y) * (m : ℚ)) * ((x - y) * (m : ℚ)) := by
        simp only [m, mul_assoc, mul_comm, mul_left_comm]
      rw [hrew, hdiff]
      have hd0 : 0 ≤ x * (m : ℚ) - (j : ℚ) := sub_nonneg.mpr hj1
      have hd1 : x * (m : ℚ) - (j : ℚ) ≤ 1 := sub_le_iff_le_add'.mpr hj2
      have hsq := mul_le_mul hd1 hd1 hd0 zero_le_one
      simpa only [one_mul] using hsq
    have hfdist := hmod k x y hx0 hx1 hy0 hy1 hdist
    have hfsq : ((f x - f y) * ((k + 1 : Nat) : ℚ)) * ((f x - f y) * ((k + 1 : Nat) : ℚ)) ≤
        1 * 1 := by
      have hrew : ((f x - f y) * ((k + 1 : Nat) : ℚ)) * ((f x - f y) * ((k + 1 : Nat) : ℚ)) =
          (f x - f y) * (f x - f y) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      rw [hrew, one_mul]
      exact hfdist
    have hf1 : (f x - f y) * ((k + 1 : Nat) : ℚ) ≤ 1 :=
      rat_le_of_sq_le_sq zero_le_one hfsq
    have hkpos : (0 : ℚ) < ((k + 1 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hf2 : f x - f y ≤ 1 / ((k + 1 : Nat) : ℚ) :=
      (le_div_iff₀ hkpos).mpr hf1
    have hf3 : f x ≤ f y + 1 / ((k + 1 : Nat) : ℚ) := sub_le_iff_le_add'.mp hf2
    have hfy : f y ≤ approxSup f h k := by
      unfold approxSup
      exact le_gridMax f m m j hjm
    exact le_trans hf3 (add_le_add hfy (le_refl _))

/-! ## Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_224521.main :=
  ⟨⟨lip_implies_modulus, sum_modulus, comp_modulus, mul_modulus⟩,
   evalPoly_lip,
   unifLimit_modulus,
   ⟨expPartial_lip_and_mod, dirichletPartial_lip_and_mod⟩,
   rca0_grid_sup_approx⟩

end OMA.S_mo_224521

theorem OMA.solution : type_of% @OMA.S_mo_224521.main :=
  OMA.S_mo_224521.main_proof
