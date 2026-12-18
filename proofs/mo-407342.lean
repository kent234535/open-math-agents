import OMAStatements.S_mo_407342

open OMA.S_mo_407342
open scoped BigOperators

namespace OMA.P_mo_407342

/-! ## Section 1: Exact Complete Hartogs Domain Reduction for Two Balls -/

private lemma normSqVec_nonneg {m : ℕ} (z' : Fin m → ℂ) : 0 ≤ normSqVec z' := by
  unfold normSqVec
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z' i)

private lemma distSqCn_zero_fiber {m : ℕ} (z : ℂ × (Fin m → ℂ)) (a : ℂ) :
    distSqCn z (a, fun _ => 0) = Complex.normSq (z.1 - a) + normSqVec z.2 := by
  unfold distSqCn normSqVec
  simp

private lemma exp_neg_two_ballPotential {a z₁ : ℂ} {r : ℝ}
    (h : Complex.normSq (z₁ - a) < r ^ 2) :
    Real.exp (-2 * ballPotential a r z₁) = r ^ 2 - Complex.normSq (z₁ - a) := by
  unfold ballPotential
  have hpos : 0 < r ^ 2 - Complex.normSq (z₁ - a) := sub_pos.mpr h
  have hmul : -2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2 - Complex.normSq (z₁ - a))) =
      Real.log (r ^ 2 - Complex.normSq (z₁ - a)) := by ring
  rw [hmul, Real.exp_log hpos]

private lemma exp_neg_two_min (u v : ℝ) :
    Real.exp (-2 * min u v) = max (Real.exp (-2 * u)) (Real.exp (-2 * v)) := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]
    have hle : Real.exp (-2 * v) ≤ Real.exp (-2 * u) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [max_eq_left hle]
  · rw [min_eq_right hvu]
    have hle : Real.exp (-2 * u) ≤ Real.exp (-2 * v) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [max_eq_right hle]

private theorem part1_twoBalls_eq_hartogsDomain
    (m : ℕ) (a₁ a₂ : ℂ) (r₁ r₂ : ℝ) :
    twoBallsUnion m a₁ r₁ a₂ r₂ =
      hartogsDomain m (openDisc a₁ r₁ ∪ openDisc a₂ r₂) (twoBallsPotential a₁ r₁ a₂ r₂) := by
  ext z
  simp only [twoBallsUnion, openBallCn, hartogsDomain, openDisc, Set.mem_union,
    Set.mem_ofPred_eq, distSqCn_zero_fiber]
  have hz2 : 0 ≤ normSqVec z.2 := normSqVec_nonneg z.2
  by_cases h1 : Complex.normSq (z.1 - a₁) < r₁ ^ 2
  · by_cases h2 : Complex.normSq (z.1 - a₂) < r₂ ^ 2
    · simp only [twoBallsPotential, h1, h2, ↓reduceIte, true_or, true_and,
        exp_neg_two_min, exp_neg_two_ballPotential h1, exp_neg_two_ballPotential h2,
        lt_max_iff]
      constructor
      · rintro (hb1 | hb2)
        · left; linarith
        · right; linarith
      · rintro (hb1 | hb2)
        · left; linarith
        · right; linarith
    · simp only [twoBallsPotential, h1, h2, ↓reduceIte, true_or, true_and,
        exp_neg_two_ballPotential h1]
      constructor
      · rintro (hb1 | hb2)
        · linarith
        · exfalso; exact h2 (by linarith)
      · intro hb1
        left; linarith
  · by_cases h2 : Complex.normSq (z.1 - a₂) < r₂ ^ 2
    · simp only [twoBallsPotential, h1, h2, ↓reduceIte, or_true, true_and,
        exp_neg_two_ballPotential h2]
      constructor
      · rintro (hb1 | hb2)
        · exfalso; exact h1 (by linarith)
        · linarith
      · intro hb2
        right; linarith
    · constructor
      · rintro (hb1 | hb2)
        · exfalso; exact h1 (by linarith)
        · exfalso; exact h2 (by linarith)
      · rintro ⟨h1' | h2', _⟩
        · exact absurd h1' h1
        · exact absurd h2' h2

/-! ## Section 2: Roots-of-Unity Averaging and Analytic-Disc Closure for Convex Sets -/

private lemma normSq_exp_ofReal_mul_I (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add]
  have h := Real.cos_sq_add_sin_sq θ
  linarith [sq (Real.cos θ), sq (Real.sin θ)]

private lemma evalPoly_zero {d : ℕ} (c : Fin (d + 1) → ℂ) :
    evalPoly c 0 = c 0 := by
  unfold evalPoly
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro k _ hk
    have hkn : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    rw [zero_pow hkn, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin (d + 1))) h

private lemma root_of_unity_pow_normSq (d j : ℕ) :
    Complex.normSq ((Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))) ^ j) = 1 := by
  rw [← Complex.exp_nat_mul]
  have harg :
      (j : ℂ) * (2 * ↑Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ)) =
        (((2 * Real.pi * (j : ℝ) / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact normSq_exp_ofReal_mul_I _

private lemma cos_lt_one_of_pos_of_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  by_cases hle : θ ≤ Real.pi
  · have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hle⟩ h0
    simpa [Real.cos_zero] using h
  · have hgt : Real.pi < θ := not_le.mp hle
    have h0' : 0 < 2 * Real.pi - θ := by linarith
    have hle' : 2 * Real.pi - θ ≤ Real.pi := by linarith
    have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h0'.le, hle'⟩ h0'
    rw [Real.cos_two_pi_sub] at h
    simpa [Real.cos_zero] using h

private lemma root_of_unity_pow_ne_one {d : ℕ} (k : Fin (d + 1)) (hk : (k : ℕ) ≠ 0) :
    (Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))) ^ (k : ℕ) ≠ 1 := by
  rw [← Complex.exp_nat_mul]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / ((d + 1 : ℕ) : ℝ)
  have harg :
      (k : ℕ) * (2 * ↑Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ)) =
        (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [harg]
  intro heq
  have hre := congrArg Complex.re heq
  rw [Complex.exp_mul_I] at hre
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.one_re] at hre
  have hNpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hklt : (k : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
  have hθ0 : 0 < θ := by simp only [θ]; positivity
  have hθ2pi : θ < 2 * Real.pi := by
    simp only [θ]
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  exact (cos_lt_one_of_pos_of_lt_two_pi hθ0 hθ2pi).ne hre

private lemma sum_root_of_unity_pow {d : ℕ} (k : Fin (d + 1)) :
    ∑ j : Fin (d + 1),
      ((Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))) ^ (j : ℕ)) ^ (k : ℕ) =
    if (k : ℕ) = 0 then ((d + 1 : ℕ) : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))
  by_cases hk : (k : ℕ) = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    set ζ : ℂ := ω ^ (k : ℕ)
    have hrew : (∑ j : Fin (d + 1), (ω ^ (j : ℕ)) ^ (k : ℕ)) =
        ∑ j ∈ Finset.range (d + 1), ζ ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ζ, ← pow_mul, mul_comm]
    rw [hrew]
    have hζne : ζ ≠ 1 := root_of_unity_pow_ne_one k hk
    have hωN : ω ^ (d + 1) = 1 := by
      simp only [ω, ← Complex.exp_nat_mul]
      have hNne : (((d + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hcancel : ((d + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ)) =
          2 * ↑Real.pi * Complex.I := mul_div_cancel₀ _ hNne
      rw [hcancel, Complex.exp_two_pi_mul_I]
    have hζpow : ζ ^ (d + 1) = 1 := by
      change (ω ^ (k : ℕ)) ^ (d + 1) = 1
      rw [← pow_mul, mul_comm (k : ℕ) (d + 1), pow_mul, hωN, one_pow]
    have hmul : (∑ j ∈ Finset.range (d + 1), ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζne)

private lemma sum_evalPoly_roots {d : ℕ} (c : Fin (d + 1) → ℂ) :
    ∑ j : Fin (d + 1),
      evalPoly c ((Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))) ^ (j : ℕ)) =
    ((d + 1 : ℕ) : ℂ) * evalPoly c 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))
  rw [evalPoly_zero]
  unfold evalPoly
  rw [Finset.sum_comm]
  have hstep :
      (∑ k : Fin (d + 1), ∑ j : Fin (d + 1), c k * (ω ^ (j : ℕ)) ^ (k : ℕ)) =
      ∑ k : Fin (d + 1), c k * (if (k : ℕ) = 0 then ((d + 1 : ℕ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_root_of_unity_pow k]
  rw [hstep, Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp [mul_comm]
  · intro k _ hk
    have hkn : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [hkn]
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin (d + 1))) h

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (f j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ j : Fin n, ∑ l : Fin n, (f j - f l) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hexpand :
      (∑ j : Fin n, ∑ l : Fin n, (f j - f l) ^ 2) =
      2 * ((n : ℝ) * (∑ j : Fin n, (f j) ^ 2) - (∑ j : Fin n, f j) ^ 2) := by
    have h1 : ∀ j l : Fin n, (f j - f l) ^ 2 = (f j) ^ 2 - 2 * (f j * f l) + (f l) ^ 2 := by
      intro j l; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma normSq_avg_le {n : ℕ} (hn : 0 < n) (w : Fin n → ℂ) (w₀ : ℂ)
    (havg : (∑ j : Fin n, w j) = (n : ℂ) * w₀) :
    (n : ℝ) * Complex.normSq w₀ ≤ ∑ j : Fin n, Complex.normSq (w j) := by
  have hre : (∑ j : Fin n, (w j).re) = (n : ℝ) * w₀.re := by
    have h := congrArg Complex.re havg
    simpa [Complex.re_sum] using h
  have him : (∑ j : Fin n, (w j).im) = (n : ℝ) * w₀.im := by
    have h := congrArg Complex.im havg
    simpa [Complex.im_sum] using h
  have hcre := sq_sum_le_card_mul_sum_sq_fin (fun j => (w j).re)
  have hcim := sq_sum_le_card_mul_sum_sq_fin (fun j => (w j).im)
  rw [hre] at hcre
  rw [him] at hcim
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum :
      ((n : ℝ) * w₀.re) ^ 2 + ((n : ℝ) * w₀.im) ^ 2 ≤
      (n : ℝ) * (∑ j : Fin n, (w j).re ^ 2) + (n : ℝ) * (∑ j : Fin n, (w j).im ^ 2) :=
    add_le_add hcre hcim
  have hnorm : ∀ z : ℂ, Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.normSq_apply]; ring
  simp_rw [hnorm, Finset.sum_add_distrib]
  have hfac :
      (n : ℝ) * ((n : ℝ) * (w₀.re ^ 2 + w₀.im ^ 2)) ≤
      (n : ℝ) * ((∑ j : Fin n, (w j).re ^ 2) + ∑ j : Fin n, (w j).im ^ 2) := by
    linarith [show ((n : ℝ) * w₀.re) ^ 2 + ((n : ℝ) * w₀.im) ^ 2 =
      (n : ℝ) * ((n : ℝ) * (w₀.re ^ 2 + w₀.im ^ 2)) by ring]
  exact le_of_mul_le_mul_left hfac hnpos

private theorem part2_singleBall_polyDiscClosed
    (m : ℕ) (c : ℂ × (Fin m → ℂ)) (R : ℝ) :
    PolyDiscClosed (openBallCn c R) := by
  intro d c₁ c' hbdry
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))
  have hNpos : 0 < d + 1 := Nat.succ_pos d
  have h1 :
      ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly c₁ 0 - c.1) ≤
      ∑ j : Fin (d + 1), Complex.normSq (evalPoly c₁ (ω ^ (j : ℕ)) - c.1) := by
    apply normSq_avg_le hNpos
    rw [Finset.sum_sub_distrib, sum_evalPoly_roots c₁, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ∀ i : Fin m,
      ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly (c' i) 0 - c.2 i) ≤
      ∑ j : Fin (d + 1), Complex.normSq (evalPoly (c' i) (ω ^ (j : ℕ)) - c.2 i) := by
    intro i
    apply normSq_avg_le hNpos
    rw [Finset.sum_sub_distrib, sum_evalPoly_roots (c' i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2sum :
      ((d + 1 : ℕ) : ℝ) * normSqVec (fun i => evalPoly (c' i) 0 - c.2 i) ≤
      ∑ j : Fin (d + 1), normSqVec (fun i => evalPoly (c' i) (ω ^ (j : ℕ)) - c.2 i) := by
    unfold normSqVec
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => h2 i
  have htot :
      ((d + 1 : ℕ) : ℝ) * distSqCn (evalPolyDisc c₁ c' 0) c ≤
      ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (ω ^ (j : ℕ))) c := by
    unfold distSqCn evalPolyDisc
    simp only
    rw [mul_add, Finset.sum_add_distrib]
    exact add_le_add h1 h2sum
  have hstrict :
      (∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (ω ^ (j : ℕ))) c) <
      ∑ _j : Fin (d + 1), R ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
    exact hbdry (ω ^ (j : ℕ)) (root_of_unity_pow_normSq d j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
  have hNreal : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hNpos
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt htot hstrict) hNreal.le

/-! ## Section 3: Strict Enlargement via Kontinuitatssatz Polynomial Analytic Discs -/

private lemma normSq_quad_on_unit_circle (ρ₀ μ : ℝ) (ζ : ℂ) (hζ : Complex.normSq ζ = 1) :
    Complex.normSq ((ρ₀ : ℂ) + (μ : ℂ) * ζ ^ 2) =
      (ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2 := by
  have hxy : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hζ
    linarith [sq ζ.re, sq ζ.im]
  have hsq_re : (ζ ^ 2).re = 2 * ζ.re ^ 2 - 1 := by
    rw [sq, Complex.mul_re]
    linarith [sq ζ.re, sq ζ.im, hxy]
  have hsq_im : (ζ ^ 2).im = 2 * ζ.re * ζ.im := by
    rw [sq, Complex.mul_im]
    ring
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, zero_add, add_zero, hsq_re, hsq_im]
  have hid :
      (ρ₀ + μ * (2 * ζ.re ^ 2 - 1)) * (ρ₀ + μ * (2 * ζ.re ^ 2 - 1)) +
        (μ * (2 * ζ.re * ζ.im)) * (μ * (2 * ζ.re * ζ.im)) =
      (ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2 +
        4 * μ ^ 2 * ζ.re ^ 2 * (ζ.re ^ 2 + ζ.im ^ 2 - 1) := by ring
  rw [hid, hxy]
  ring

private lemma evalPoly_deg2 (a₀ a₁ a₂ ζ : ℂ) :
    evalPoly (![a₀, a₁, a₂] : Fin 3 → ℂ) ζ = a₀ + a₁ * ζ + a₂ * ζ ^ 2 := by
  unfold evalPoly
  rw [Fin.sum_univ_three]
  simp [add_assoc]

private lemma normSq_r_mul_sub_a (r a : ℝ) (ζ : ℂ) :
    Complex.normSq ((r : ℂ) * ζ - (a : ℂ)) =
      r ^ 2 * Complex.normSq ζ - 2 * a * r * ζ.re + a ^ 2 := by
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.mul_im]
  ring

private lemma normSq_r_mul_add_a (r a : ℝ) (ζ : ℂ) :
    Complex.normSq ((r : ℂ) * ζ - -(a : ℂ)) =
      r ^ 2 * Complex.normSq ζ + 2 * a * r * ζ.re + a ^ 2 := by
  rw [sub_neg_eq_add, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im]
  ring

private theorem part3_twoBalls_kontinuitaetssatz_enlargement
    (m : ℕ) (hm : 0 < m) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (d : ℕ) (c₁ : Fin (d + 1) → ℂ) (c' : ℝ → Fin m → Fin (d + 1) → ℂ),
      (∀ ζ : ℂ, Complex.normSq ζ ≤ 1 →
        evalPolyDisc c₁ (c' 0) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, Complex.normSq ζ = 1 →
        evalPolyDisc c₁ (c' t) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
      evalPolyDisc c₁ (c' 1) 0 ∉ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R := by
  have hS2pos : 0 < R ^ 2 - a ^ 2 := by nlinarith
  set S : ℝ := Real.sqrt (R ^ 2 - a ^ 2)
  have hSpos : 0 < S := Real.sqrt_pos.mpr hS2pos
  have hSsq : S ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt hS2pos.le
  set ε : ℝ := min (S / 2) (a ^ 2 / (64 * S))
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεS : ε ≤ S / 2 := min_le_left _ _
  have hεa : ε ≤ a ^ 2 / (64 * S) := min_le_right _ _
  set ρ₀ : ℝ := S + ε
  set μ : ℝ := 2 * ε
  set r : ℝ := 4 * ε * (S + ε) / a
  have hrpos : 0 < r := by positivity
  have h2ar : 2 * a * r = 8 * ε * (S + ε) := by
    simp only [r]
    field_simp [ha.ne']
    ring
  have hrle : r ≤ 6 * S * ε / a := by
    simp only [r]
    have hnum : 4 * ε * (S + ε) ≤ 6 * S * ε := by nlinarith [hεpos, hεS]
    exact div_le_div_of_nonneg_right hnum ha.le
  have hr2lt : r ^ 2 < 2 * S * ε - ε ^ 2 := by
    have hr2le1 : r ^ 2 ≤ (6 * S * ε / a) ^ 2 := by
      have h0 : 0 ≤ r := hrpos.le
      nlinarith only [hrle, h0]
    have hεa' : 64 * S * ε ≤ a ^ 2 := by
      have h64 : (0 : ℝ) < 64 * S := by positivity
      have := (le_div_iff₀ h64).mp hεa
      linarith
    have hr2le2 : (6 * S * ε / a) ^ 2 ≤ (36 / 64 : ℝ) * S * ε := by
      have ha2pos : 0 < a ^ 2 := sq_pos_of_pos ha
      rw [div_pow, div_le_iff₀ ha2pos]
      have hfac : (6 * S * ε) ^ 2 = (36 / 64 : ℝ) * S * ε * (64 * S * ε) := by ring
      rw [hfac]
      have hnn : 0 ≤ (36 / 64 : ℝ) * S * ε := by positivity
      exact mul_le_mul_of_nonneg_left hεa' hnn
    have hεsq : ε ^ 2 ≤ (1 / 2 : ℝ) * S * ε := by nlinarith only [hεpos, hεS]
    linarith only [hr2le1, hr2le2, hεsq, mul_pos hSpos hεpos]
  have hr2ltS2 : r ^ 2 < S ^ 2 := by nlinarith only [hr2lt, hεpos, hεS]
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨2, ![0, (r : ℂ), 0],
    fun t i => if i = i₀ then ![((t * ρ₀ : ℝ) : ℂ), 0, ((t * μ : ℝ) : ℂ)] else 0,
    ?_, ?_, ?_⟩
  · -- Retracted disc at t = 0 lies entirely in B₁ ∪ B₂
    intro ζ hζ
    have hfib : normSqVec (fun i =>
        evalPoly (if i = i₀ then ![((0 * ρ₀ : ℝ) : ℂ), 0, ((0 * μ : ℝ) : ℂ)] else 0) ζ) = 0 := by
      unfold normSqVec
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = i₀
      · simp [hi, evalPoly_deg2]
      · simp [hi, evalPoly]
    simp only [twoBallsUnion, openBallCn, Set.mem_union, Set.mem_ofPred_eq,
      distSqCn_zero_fiber, evalPolyDisc]
    rw [hfib, add_zero, evalPoly_deg2]
    simp only [zero_add, zero_mul, add_zero]
    have hns_le : r ^ 2 * Complex.normSq ζ ≤ r ^ 2 := by
      nlinarith only [hζ, sq_nonneg r]
    by_cases hre : 0 ≤ ζ.re
    · right
      rw [normSq_r_mul_sub_a]
      have har_nn : 0 ≤ 2 * a * r * ζ.re := by positivity
      linarith only [hns_le, har_nn, hr2ltS2, hSsq]
    · left
      have hre' : ζ.re < 0 := not_le.mp hre
      rw [normSq_r_mul_add_a]
      have har_neg : 2 * a * r * ζ.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * a * r) hre'.le
      linarith only [hns_le, har_neg, hr2ltS2, hSsq]
  · -- Deformed boundary circles for t ∈ [0, 1] lie in B₁ ∪ B₂
    intro t ht0 ht1 ζ hζ
    have hfib : normSqVec (fun i =>
        evalPoly (if i = i₀ then ![((t * ρ₀ : ℝ) : ℂ), 0, ((t * μ : ℝ) : ℂ)] else 0) ζ) =
        t ^ 2 * ((ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2) := by
      unfold normSqVec
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, evalPoly_deg2, zero_mul, add_zero]
        have hfac : ((t * ρ₀ : ℝ) : ℂ) + ((t * μ : ℝ) : ℂ) * ζ ^ 2 =
            (t : ℂ) * ((ρ₀ : ℂ) + (μ : ℂ) * ζ ^ 2) := by push_cast; ring
        rw [hfac, Complex.normSq_mul, Complex.normSq_ofReal,
          normSq_quad_on_unit_circle ρ₀ μ ζ hζ]
        ring
      · intro i _ hi
        simp only [hi, ↓reduceIte]
        unfold evalPoly
        simp
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    have hfib_le : t ^ 2 * ((ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2) ≤
        (ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      have hnn : 0 ≤ (ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2 := by positivity
      nlinarith only [ht2, hnn]
    have hre_sq_le : ζ.re ^ 2 ≤ 1 := by
      rw [Complex.normSq_apply] at hζ
      linarith only [hζ, sq_nonneg ζ.im, sq ζ.re, sq ζ.im]
    have habs_le : |ζ.re| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith only [hre_sq_le], by nlinarith only [hre_sq_le]⟩
    have hre_sq_le_abs : ζ.re ^ 2 ≤ |ζ.re| := by
      rw [← sq_abs]
      nlinarith only [habs_le, abs_nonneg ζ.re]
    simp only [twoBallsUnion, openBallCn, Set.mem_union, Set.mem_ofPred_eq,
      distSqCn_zero_fiber, evalPolyDisc, evalPoly_deg2, zero_add, zero_mul, add_zero]
    rw [hfib]
    have hcore :
        r ^ 2 - 2 * a * r * |ζ.re| + a ^ 2 + ((ρ₀ - μ) ^ 2 + 4 * ρ₀ * μ * ζ.re ^ 2) < R ^ 2 := by
      have h4 : 4 * ρ₀ * μ = 8 * ε * (S + ε) := by simp only [ρ₀, μ]; ring
      have hdiff : (ρ₀ - μ) ^ 2 = S ^ 2 - 2 * S * ε + ε ^ 2 := by simp only [ρ₀, μ]; ring
      have hterm : 8 * ε * (S + ε) * ζ.re ^ 2 ≤ 2 * a * r * |ζ.re| := by
        rw [h2ar]
        have hnn : 0 ≤ 8 * ε * (S + ε) := by positivity
        exact mul_le_mul_of_nonneg_left hre_sq_le_abs hnn
      rw [h4, hdiff]
      linarith only [hSsq, hr2lt, hterm]
    by_cases hre : 0 ≤ ζ.re
    · right
      rw [normSq_r_mul_sub_a, hζ, mul_one]
      have hpos_eq : 2 * a * r * ζ.re = 2 * a * r * |ζ.re| := by rw [abs_of_nonneg hre]
      linarith only [hfib_le, hcore, hpos_eq]
    · left
      have hre' : ζ.re < 0 := not_le.mp hre
      rw [normSq_r_mul_add_a, hζ, mul_one]
      have hneg : 2 * a * r * ζ.re = -(2 * a * r * |ζ.re|) := by
        rw [abs_of_neg hre']; ring
      rw [hneg]
      linarith only [hfib_le, hcore]
  · -- Center at t = 1 lies strictly outside B₁ ∪ B₂
    have hfib : normSqVec (fun i =>
        evalPoly (if i = i₀ then ![((1 * ρ₀ : ℝ) : ℂ), 0, ((1 * μ : ℝ) : ℂ)] else 0) 0) =
        ρ₀ ^ 2 := by
      unfold normSqVec
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, evalPoly_deg2, one_mul, mul_zero, add_zero, zero_pow two_ne_zero]
        rw [Complex.normSq_ofReal]; ring
      · intro i _ hi
        simp only [hi, ↓reduceIte]
        unfold evalPoly
        simp
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    simp only [twoBallsUnion, openBallCn, Set.mem_union, Set.mem_ofPred_eq,
      distSqCn_zero_fiber, evalPolyDisc, evalPoly_deg2, mul_zero, add_zero,
      zero_pow two_ne_zero, zero_sub, neg_neg, Complex.normSq_neg, Complex.normSq_ofReal]
    rw [hfib]
    have hρ₀sq : ρ₀ ^ 2 = S ^ 2 + 2 * S * ε + ε ^ 2 := by simp only [ρ₀]; ring
    have haa : a * a = a ^ 2 := by ring
    rintro (h | h) <;> linarith only [h, hρ₀sq, hSsq, haa, mul_pos hSpos hεpos, sq_nonneg ε]

/-! ## Section 4: Failure of Subharmonicity of the Hartogs Potential on the Seam -/

private lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy12 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h1my : 0 < 1 - y := by linarith only [hy12]
  have hexp_neg : 1 - y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
  have hmul_eq : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : Real.exp y * (1 - y) ≤ 1 := by
    calc Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos y).le
      _ = 1 := hmul_eq
  have h2 : 1 ≤ (1 + 2 * y) * (1 - y) := by nlinarith only [hy0, hy12]
  have h3 : Real.exp y * (1 - y) ≤ (1 + 2 * y) * (1 - y) := le_trans h1 h2
  exact le_of_mul_le_mul_right h3 h1my

private lemma exp_shift_bound {u c : ℝ} (hu0 : 0 < u) (hu14 : u ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.exp (u * (2 * c ^ 2 - 1)) ≤ Real.exp (-u) + 4 * u * c := by
  have harg : u * (2 * c ^ 2 - 1) = -u + 2 * u * c ^ 2 := by ring
  rw [harg, Real.exp_add]
  have hy0 : 0 ≤ 2 * u * c ^ 2 := by positivity
  have hc21 : c ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
  have hy12 : 2 * u * c ^ 2 ≤ 1 / 2 := by nlinarith only [hu0, hu14, hc21]
  have hexp1 : Real.exp (2 * u * c ^ 2) ≤ 1 + 2 * (2 * u * c ^ 2) :=
    exp_le_one_add_two_mul hy0 hy12
  have hexp_neg_le : Real.exp (-u) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [hu0])
  have hc2c : c ^ 2 ≤ c := by nlinarith only [hc0, hc1]
  have hstep1 : Real.exp (-u) * Real.exp (2 * u * c ^ 2) ≤
      Real.exp (-u) * (1 + 4 * u * c ^ 2) := by
    have hnn := (Real.exp_pos (-u)).le
    nlinarith only [hexp1, hnn]
  have hstep2 : Real.exp (-u) * (4 * u * c ^ 2) ≤ 4 * u * c := by
    have h4u : 0 ≤ 4 * u * c ^ 2 := by positivity
    have ha : Real.exp (-u) * (4 * u * c ^ 2) ≤ 1 * (4 * u * c ^ 2) :=
      mul_le_mul_of_nonneg_right hexp_neg_le h4u
    have hb : 4 * u * c ^ 2 ≤ 4 * u * c := mul_le_mul_of_nonneg_left hc2c (by positivity)
    linarith only [ha, hb]
  linarith only [hstep1, hstep2]

private theorem part4_potential_violates_harmonic_majorant
    (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (r C lam : ℝ), 0 < r ∧ 0 < lam ∧
      (∀ z₁ : ℂ, Complex.normSq z₁ = r ^ 2 →
        z₁ ∈ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
        twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ < C - lam * (z₁ ^ 2).re) ∧
      C < twoBallsPotential (-(a : ℂ)) R (a : ℂ) R 0 := by
  have hS2pos : 0 < R ^ 2 - a ^ 2 := by nlinarith
  set S2 : ℝ := R ^ 2 - a ^ 2
  set S : ℝ := Real.sqrt S2
  have hSpos : 0 < S := Real.sqrt_pos.mpr hS2pos
  have hSsq : S ^ 2 = S2 := Real.sq_sqrt hS2pos.le
  set r : ℝ := min (a / 32) (min (S / 4) (S2 / a))
  have hrpos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hra : r ≤ a / 32 := min_le_left _ _
  have hrS : r ≤ S / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrS2a : r ≤ S2 / a := le_trans (min_le_right _ _) (min_le_right _ _)
  set u : ℝ := a * r / (4 * S2)
  have hupos : 0 < u := by positivity
  have hu14 : u ≤ 1 / 4 := by
    simp only [u]
    have har : a * r ≤ S2 := by
      have := (le_div_iff₀ ha).mp hrS2a
      linarith only [this]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * S2)]
    linarith only [har]
  set lam : ℝ := u / (2 * r ^ 2)
  have hlampos : 0 < lam := by positivity
  set δ : ℝ := (u / 2) * S2
  have hδpos : 0 < δ := by positivity
  set C : ℝ := -(1 / 2 : ℝ) * Real.log (S2 + δ)
  have h1 : (S2 + δ) * Real.exp (-u) < S2 - r ^ 2 := by
    have hexp_u : 1 + u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    have hexp_neg : Real.exp (-u) ≤ 1 / (1 + u) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_u
    have hS2d : S2 + δ = S2 * (1 + u / 2) := by simp only [δ]; ring
    have hmul1 : (1 + u / 2) * Real.exp (-u) ≤ (1 + u / 2) / (1 + u) := by
      have h := mul_le_mul_of_nonneg_left hexp_neg (by positivity : (0 : ℝ) ≤ 1 + u / 2)
      rwa [mul_one_div] at h
    have hstep1 : (S2 + δ) * Real.exp (-u) ≤ S2 * ((1 + u / 2) / (1 + u)) := by
      rw [hS2d, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul1 hS2pos.le
    have hfrac : (1 + u / 2) / (1 + u) ≤ 1 - u / 3 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + u)]
      nlinarith only [hupos, hu14]
    have hstep2 : S2 * ((1 + u / 2) / (1 + u)) ≤ S2 - (u / 3) * S2 := by
      have h := mul_le_mul_of_nonneg_left hfrac hS2pos.le
      linarith only [h]
    have huS2 : (u / 3) * S2 = a * r / 12 := by
      simp only [u]
      field_simp [hS2pos.ne']
      ring
    have hr2_lt : r ^ 2 < a * r / 12 := by nlinarith only [hrpos, hra]
    linarith only [hstep1, hstep2, huS2, hr2_lt]
  have h2 : (S2 + δ) * (4 * u) ≤ 2 * a * r := by
    have hS2d_le : S2 + δ ≤ (9 / 8 : ℝ) * S2 := by
      simp only [δ]
      nlinarith only [hS2pos, hu14]
    have h4uS2 : 4 * S2 * u = a * r := by
      simp only [u]
      field_simp [hS2pos.ne']
    have hstep : (S2 + δ) * (4 * u) ≤ (9 / 8 : ℝ) * (4 * S2 * u) := by
      have h := mul_le_mul_of_nonneg_right hS2d_le (by positivity : (0 : ℝ) ≤ 4 * u)
      linarith only [h]
    rw [h4uS2] at hstep
    linarith only [hstep, mul_pos ha hrpos]
  have hS2r2 : 0 < S2 - r ^ 2 := by nlinarith only [hSpos, hSsq, hrpos, hrS]
  refine ⟨r, C, lam, hrpos, hlampos, ?_, ?_⟩
  · intro z₁ hz₁
    have hxy : z₁.re ^ 2 + z₁.im ^ 2 = r ^ 2 := by
      rw [Complex.normSq_apply] at hz₁
      linarith only [hz₁, sq z₁.re, sq z₁.im]
    set c : ℝ := |z₁.re| / r
    have hc0 : 0 ≤ c := div_nonneg (abs_nonneg _) hrpos.le
    have hc1 : c ≤ 1 := by
      simp only [c]
      rw [div_le_one hrpos, ← sq_le_sq₀ (abs_nonneg _) hrpos.le, sq_abs]
      linarith only [hxy, sq_nonneg z₁.im]
    have hre2 : (z₁ ^ 2).re = r ^ 2 * (2 * c ^ 2 - 1) := by
      have hsq : (z₁ ^ 2).re = z₁.re ^ 2 - z₁.im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      have hc2 : c ^ 2 * r ^ 2 = z₁.re ^ 2 := by
        simp only [c]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hrpos.ne'), sq_abs]
      linarith only [hsq, hxy, hc2]
    have h2lam : 2 * lam * (z₁ ^ 2).re = u * (2 * c ^ 2 - 1) := by
      rw [hre2]
      simp only [lam]
      field_simp [hrpos.ne']
    have hexp_rhs :
        Real.exp (-2 * (C - lam * (z₁ ^ 2).re)) = (S2 + δ) * Real.exp (u * (2 * c ^ 2 - 1)) := by
      have harg : -2 * (C - lam * (z₁ ^ 2).re) =
          Real.log (S2 + δ) + u * (2 * c ^ 2 - 1) := by
        simp only [C]
        linarith only [h2lam]
      rw [harg, Real.exp_add, Real.exp_log (by linarith only [hS2pos, hδpos])]
    have hbound : Real.exp (-2 * (C - lam * (z₁ ^ 2).re)) < S2 - r ^ 2 + 2 * a * r * c := by
      rw [hexp_rhs]
      have hsh := exp_shift_bound hupos hu14 hc0 hc1
      have hstep := mul_le_mul_of_nonneg_left hsh (by linarith only [hS2pos, hδpos] : 0 ≤ S2 + δ)
      rw [mul_add] at hstep
      have hassoc : (S2 + δ) * (4 * u * c) = ((S2 + δ) * (4 * u)) * c := by ring
      rw [hassoc] at hstep
      have hc2ar : ((S2 + δ) * (4 * u)) * c ≤ (2 * a * r) * c :=
        mul_le_mul_of_nonneg_right h2 hc0
      linarith only [hstep, h1, hc2ar]
    have hdist_r : Complex.normSq (z₁ - (a : ℂ)) = r ^ 2 - 2 * a * z₁.re + a ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      linarith only [hxy, sq z₁.re, sq z₁.im]
    have hdist_l : Complex.normSq (z₁ - -(a : ℂ)) = r ^ 2 + 2 * a * z₁.re + a ^ 2 := by
      rw [sub_neg_eq_add, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      linarith only [hxy, sq z₁.re, sq z₁.im]
    have hrc : r * c = |z₁.re| := by
      simp only [c]
      exact mul_div_cancel₀ _ hrpos.ne'
    have hmin_eq : S2 - r ^ 2 + 2 * a * r * c =
        max (R ^ 2 - Complex.normSq (z₁ - -(a : ℂ))) (R ^ 2 - Complex.normSq (z₁ - (a : ℂ))) := by
      rw [hdist_l, hdist_r]
      have harc : 2 * a * r * c = 2 * a * |z₁.re| := by rw [mul_assoc, hrc]
      rw [harc]
      by_cases hre : 0 ≤ z₁.re
      · rw [abs_of_nonneg hre, max_eq_right (by nlinarith only [ha, hre])]
        simp only [S2]; ring
      · have hre' : z₁.re < 0 := not_le.mp hre
        rw [abs_of_neg hre', max_eq_left (by nlinarith only [ha, hre'])]
        simp only [S2]; ring
    have hmem : z₁ ∈ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R := by
      simp only [openDisc, Set.mem_union, Set.mem_ofPred_eq, hdist_l, hdist_r]
      by_cases hre : 0 ≤ z₁.re
      · right
        have hnn : 0 ≤ 2 * a * z₁.re := mul_nonneg (by positivity) hre
        have hS2def : S2 = R ^ 2 - a ^ 2 := rfl
        linarith only [hS2r2, hnn, hS2def]
      · left
        have hre' : z₁.re < 0 := not_le.mp hre
        have hneg : 2 * a * z₁.re ≤ 0 := by nlinarith only [ha, hre']
        have hS2def : S2 = R ^ 2 - a ^ 2 := rfl
        linarith only [hS2r2, hneg, hS2def]
    refine ⟨hmem, ?_⟩
    have hexp_lt : Real.exp (-2 * (C - lam * (z₁ ^ 2).re)) <
        Real.exp (-2 * twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁) := by
      by_cases h1d : Complex.normSq (z₁ - -(a : ℂ)) < R ^ 2
      · by_cases h2d : Complex.normSq (z₁ - (a : ℂ)) < R ^ 2
        · simp only [twoBallsPotential, h1d, h2d, ↓reduceIte, exp_neg_two_min,
            exp_neg_two_ballPotential h1d, exp_neg_two_ballPotential h2d]
          linarith only [hbound, hmin_eq]
        · simp only [twoBallsPotential, h1d, h2d, ↓reduceIte, exp_neg_two_ballPotential h1d]
          have h2d' : R ^ 2 ≤ Complex.normSq (z₁ - (a : ℂ)) := not_lt.mp h2d
          have hmax : max (R ^ 2 - Complex.normSq (z₁ - -(a : ℂ)))
              (R ^ 2 - Complex.normSq (z₁ - (a : ℂ))) =
              R ^ 2 - Complex.normSq (z₁ - -(a : ℂ)) :=
            max_eq_left (by linarith only [h1d, h2d'])
          linarith only [hbound, hmin_eq, hmax]
      · have h2d : Complex.normSq (z₁ - (a : ℂ)) < R ^ 2 := by
          rcases hmem with h | h
          · exact absurd h h1d
          · exact h
        simp only [twoBallsPotential, h1d, ↓reduceIte, exp_neg_two_ballPotential h2d]
        have h1d' : R ^ 2 ≤ Complex.normSq (z₁ - -(a : ℂ)) := not_lt.mp h1d
        have hmax : max (R ^ 2 - Complex.normSq (z₁ - -(a : ℂ)))
            (R ^ 2 - Complex.normSq (z₁ - (a : ℂ))) =
            R ^ 2 - Complex.normSq (z₁ - (a : ℂ)) :=
          max_eq_right (by linarith only [h1d', h2d])
        linarith only [hbound, hmin_eq, hmax]
    have hlt_neg : -2 * (C - lam * (z₁ ^ 2).re) <
        -2 * twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ :=
      Real.exp_lt_exp.mp hexp_lt
    linarith only [hlt_neg]
  · -- At z₁ = 0: C < twoBallsPotential (-a) R a R 0
    have h0l : Complex.normSq ((0 : ℂ) - -(a : ℂ)) < R ^ 2 := by
      simp [Complex.normSq_ofReal]; nlinarith only [ha, haR]
    have h0r : Complex.normSq ((0 : ℂ) - (a : ℂ)) < R ^ 2 := by
      simp [Complex.normSq_ofReal]; nlinarith only [ha, haR]
    have hpot0 : twoBallsPotential (-(a : ℂ)) R (a : ℂ) R 0 = -(1 / 2 : ℝ) * Real.log S2 := by
      unfold twoBallsPotential
      rw [if_pos h0l, if_pos h0r]
      simp only [ballPotential, zero_sub, neg_neg, Complex.normSq_neg, Complex.normSq_ofReal,
        min_self]
      have : R ^ 2 - a * a = S2 := by simp only [S2]; ring
      rw [this]
    rw [hpot0]
    simp only [C]
    have hlog : Real.log S2 < Real.log (S2 + δ) := Real.log_lt_log hS2pos (by linarith only [hδpos])
    linarith only [hlog]

/-! ## Section 5: Strict Containment Inside the Convex Hull -/

private theorem part5_convexHull_separation
    (m : ℕ) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ⊆ symmetricCapsule m a R ∧
    PolyDiscClosed (symmetricCapsule m a R) ∧
    ∃ q : ℂ,
      (q, fun _ : Fin m => (0 : ℂ)) ∈ symmetricCapsule m a R ∧
      q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
      (∀ z ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R, z.1 - q ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- B₁ ∪ B₂ ⊆ symmetricCapsule
    intro z hz
    rcases hz with h1 | h2
    · refine ⟨-a, le_rfl, by linarith only [ha], ?_⟩
      change distSqCn z (-(a : ℂ), fun _ => 0) < R ^ 2 at h1
      simpa using h1
    · refine ⟨a, by linarith only [ha], le_rfl, h2⟩
  · -- PolyDiscClosed (symmetricCapsule m a R)
    intro d c₁ c' hbdry
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ))
    have hNpos : 0 < d + 1 := Nat.succ_pos d
    have hNreal : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hNpos
    have hmem : ∀ j : Fin (d + 1),
        ∃ t : ℝ, -a ≤ t ∧ t ≤ a ∧
          distSqCn (evalPolyDisc c₁ c' (ω ^ (j : ℕ))) ((t : ℂ), fun _ => 0) < R ^ 2 :=
      fun j => hbdry (ω ^ (j : ℕ)) (root_of_unity_pow_normSq d j)
    choose t ht_lo ht_hi ht_dist using hmem
    set t₀ : ℝ := (∑ j : Fin (d + 1), t j) / ((d + 1 : ℕ) : ℝ)
    have ht₀_lo : -a ≤ t₀ := by
      simp only [t₀]
      rw [le_div_iff₀ hNreal]
      calc (-a) * ((d + 1 : ℕ) : ℝ) = ∑ _j : Fin (d + 1), (-a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin (d + 1), t j := Finset.sum_le_sum fun j _ => ht_lo j
    have ht₀_hi : t₀ ≤ a := by
      simp only [t₀]
      rw [div_le_iff₀ hNreal]
      calc ∑ j : Fin (d + 1), t j ≤ ∑ _j : Fin (d + 1), a := Finset.sum_le_sum fun j _ => ht_hi j
        _ = a * ((d + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    refine ⟨t₀, ht₀_lo, ht₀_hi, ?_⟩
    have h1 :
        ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly c₁ 0 - (t₀ : ℂ)) ≤
        ∑ j : Fin (d + 1), Complex.normSq (evalPoly c₁ (ω ^ (j : ℕ)) - (t j : ℂ)) := by
      apply normSq_avg_le hNpos
      rw [Finset.sum_sub_distrib, sum_evalPoly_roots c₁]
      have htsum : (∑ j : Fin (d + 1), (t j : ℂ)) = ((d + 1 : ℕ) : ℂ) * (t₀ : ℂ) := by
        simp only [t₀]
        have hNne : ((d + 1 : ℕ) : ℝ) ≠ 0 := hNreal.ne'
        have hreal : (∑ j : Fin (d + 1), t j) =
            ((d + 1 : ℕ) : ℝ) * ((∑ j : Fin (d + 1), t j) / ((d + 1 : ℕ) : ℝ)) := by
          field_simp [hNne]
        exact_mod_cast hreal
      rw [htsum]
      ring
    have h2 : ∀ i : Fin m,
        ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly (c' i) 0 - 0) ≤
        ∑ j : Fin (d + 1), Complex.normSq (evalPoly (c' i) (ω ^ (j : ℕ)) - 0) := by
      intro i
      apply normSq_avg_le hNpos
      simp only [sub_zero]
      exact sum_evalPoly_roots (c' i)
    have h2sum :
        ((d + 1 : ℕ) : ℝ) * normSqVec (fun i => evalPoly (c' i) 0 - 0) ≤
        ∑ j : Fin (d + 1), normSqVec (fun i => evalPoly (c' i) (ω ^ (j : ℕ)) - 0) := by
      unfold normSqVec
      rw [Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => h2 i
    have htot :
        ((d + 1 : ℕ) : ℝ) * distSqCn (evalPolyDisc c₁ c' 0) ((t₀ : ℂ), fun _ => 0) ≤
        ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (ω ^ (j : ℕ))) ((t j : ℂ), fun _ => 0) := by
      unfold distSqCn evalPolyDisc
      simp only
      rw [mul_add, Finset.sum_add_distrib]
      exact add_le_add h1 h2sum
    have hstrict :
        (∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (ω ^ (j : ℕ))) ((t j : ℂ), fun _ => 0)) <
        ∑ _j : Fin (d + 1), R ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ht_dist j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt htot hstrict) hNreal.le
  · -- Explicit holomorphic barrier point q = i * R' ∈ conv \ (D₁ ∪ D₂)
    have hS2pos : 0 < R ^ 2 - a ^ 2 := by nlinarith only [ha, haR]
    set S : ℝ := Real.sqrt (R ^ 2 - a ^ 2)
    have hSpos : 0 < S := Real.sqrt_pos.mpr hS2pos
    have hSsq : S ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt hS2pos.le
    have hSltR : S < R := by nlinarith only [hSpos, hSsq, ha, haR]
    set R' : ℝ := (S + R) / 2
    have hR'def : R' = (S + R) / 2 := rfl
    have hSltR' : S < R' := by linarith only [hSltR, hR'def]
    have hR'ltR : R' < R := by linarith only [hSltR, hR'def]
    have hR'pos : 0 < R' := by linarith only [hSpos, hSltR']
    have hL : Complex.normSq ((R' : ℂ) * Complex.I - -(a : ℂ)) = a ^ 2 + R' ^ 2 := by
      rw [sub_neg_eq_add, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add, Complex.add_im,
        Complex.mul_im, add_zero]
      ring
    have hR : Complex.normSq ((R' : ℂ) * Complex.I - (a : ℂ)) = a ^ 2 + R' ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_sub, Complex.sub_im,
        Complex.mul_im, add_zero, sub_zero]
      ring
    have hR2lt : R ^ 2 < a ^ 2 + R' ^ 2 := by nlinarith only [hSpos, hSsq, hSltR']
    refine ⟨(R' : ℂ) * Complex.I, ?_, ?_, ?_⟩
    · refine ⟨0, by linarith only [ha], by linarith only [ha], ?_⟩
      rw [distSqCn_zero_fiber]
      have hfib0 : normSqVec (fun _ : Fin m => (0 : ℂ)) = 0 := by
        unfold normSqVec; simp
      rw [hfib0, add_zero]
      simp only [Complex.ofReal_zero, sub_zero, Complex.normSq_mul, Complex.normSq_ofReal,
        Complex.normSq_I, mul_one]
      nlinarith only [hR'pos, hR'ltR]
    · simp only [openDisc, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, hL, hR]
      exact ⟨hR2lt.le, hR2lt.le⟩
    · intro z hz hzero
      have hzq : z.1 = (R' : ℂ) * Complex.I := sub_eq_zero.mp hzero
      have hz2 : 0 ≤ normSqVec z.2 := normSqVec_nonneg z.2
      simp only [twoBallsUnion, openBallCn, Set.mem_union, Set.mem_ofPred_eq,
        distSqCn_zero_fiber, hzq, hL, hR] at hz
      rcases hz with h1 | h2
      · linarith only [h1, hz2, hR2lt]
      · linarith only [h2, hz2, hR2lt]

/-! ## Section 6: Bros-Glaser Exact Log-Convex Hull for Two Overlapping Bidiscs -/

private lemma normSq_pos_of_ne_zero {w : ℂ} (hw : w ≠ 0) : 0 < Complex.normSq w :=
  lt_of_le_of_ne (Complex.normSq_nonneg w) (Ne.symm (mt Complex.normSq_eq_zero.mp hw))

private theorem part6_brosGlaser_bidiscs
    (r₁ s₁ r₂ s₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₂ : 0 < s₂) (hs : s₂ < s₁) :
    (∀ z : ℂ × ℂ, z.1 ≠ 0 → z.2 ≠ 0 →
      (brosGlaserClosedLogHull r₁ s₁ r₂ s₂ z ↔ bidiscMonomialHull r₁ s₁ r₂ s₂ z)) ∧
    openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ ⊆ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
    ∃ z : ℂ × ℂ, z ∈ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
      z ∉ openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hs₁ : 0 < s₁ := lt_trans hs₂ hs
  set A : ℝ := Real.log (r₂ / r₁)
  set B : ℝ := Real.log (s₁ / s₂)
  have hApos : 0 < A := Real.log_pos (by rw [one_lt_div hr₁]; exact hr)
  have hBpos : 0 < B := Real.log_pos (by rw [one_lt_div hs₂]; exact hs)
  have hAeq : A = Real.log r₂ - Real.log r₁ := Real.log_div hr₂.ne' hr₁.ne'
  have hBeq : B = Real.log s₁ - Real.log s₂ := Real.log_div hs₁.ne' hs₂.ne'
  have hAB : A * B = A * Real.log s₁ - A * Real.log s₂ := by rw [hBeq]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Equivalence between closed log-convex hull and monomial hull on (ℂˣ)²
    intro z hz1 hz2
    set x : ℝ := Real.sqrt (Complex.normSq z.1)
    set y : ℝ := Real.sqrt (Complex.normSq z.2)
    have hxpos : 0 < x := Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hz1)
    have hypos : 0 < y := Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hz2)
    have hxsq : x ^ 2 = Complex.normSq z.1 := Real.sq_sqrt (Complex.normSq_nonneg z.1)
    have hysq : y ^ 2 = Complex.normSq z.2 := Real.sq_sqrt (Complex.normSq_nonneg z.2)
    constructor
    · -- (→) Log-convex hull implies monomial hull
      rintro ⟨hxle2, hyle2, hlogsum⟩ p q
      have hxr₂ : x ≤ r₂ := by nlinarith only [hxpos, hr₂, hxsq, hxle2]
      have hys₁ : y ≤ s₁ := by nlinarith only [hypos, hs₁, hysq, hyle2]
      have hlogx : Real.log x ≤ Real.log r₂ := Real.log_le_log hxpos hxr₂
      have hlogy : Real.log y ≤ Real.log s₁ := Real.log_le_log hypos hys₁
      have hlin : B * Real.log x + A * Real.log y ≤ B * Real.log r₁ + A * Real.log s₁ := by
        have h1 : Real.log (x / r₁) / A + Real.log (y / s₂) / B ≤ 1 := hlogsum
        rw [Real.log_div hxpos.ne' hr₁.ne', Real.log_div hypos.ne' hs₂.ne'] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hApos hBpos).le
        have hrew : A * B * ((Real.log x - Real.log r₁) / A + (Real.log y - Real.log s₂) / B) =
            B * (Real.log x - Real.log r₁) + A * (Real.log y - Real.log s₂) := by
          field_simp [hApos.ne', hBpos.ne']
        rw [hrew, mul_one] at hmul
        linarith only [hmul, hAB]
      have hlin2 : B * Real.log x + A * Real.log y ≤ B * Real.log r₂ + A * Real.log s₂ := by
        have hcorner : B * Real.log r₁ + A * Real.log s₁ = B * Real.log r₂ + A * Real.log s₂ := by
          rw [hAeq, hBeq]; ring
        linarith only [hlin, hcorner]
      have hmono_log :
          (p : ℝ) * Real.log x + (q : ℝ) * Real.log y ≤
            max ((p : ℝ) * Real.log r₁ + (q : ℝ) * Real.log s₁)
                ((p : ℝ) * Real.log r₂ + (q : ℝ) * Real.log s₂) := by
        rw [le_max_iff]
        by_cases hcase : (q : ℝ) * B ≤ (p : ℝ) * A
        · right
          have h1 : A * ((p : ℝ) * Real.log x + (q : ℝ) * Real.log y) ≤
              A * ((p : ℝ) * Real.log r₂ + (q : ℝ) * Real.log s₂) := by
            have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            have hstep1 : (q : ℝ) * (B * Real.log x + A * Real.log y) ≤
                (q : ℝ) * (B * Real.log r₂ + A * Real.log s₂) :=
              mul_le_mul_of_nonneg_left hlin2 hq0
            have hstep2 : ((p : ℝ) * A - (q : ℝ) * B) * Real.log x ≤
                ((p : ℝ) * A - (q : ℝ) * B) * Real.log r₂ :=
              mul_le_mul_of_nonneg_left hlogx (sub_nonneg.mpr hcase)
            linarith only [hstep1, hstep2]
          exact le_of_mul_le_mul_left h1 hApos
        · left
          have hcase' : (p : ℝ) * A ≤ (q : ℝ) * B := le_of_not_ge hcase
          have h1 : B * ((p : ℝ) * Real.log x + (q : ℝ) * Real.log y) ≤
              B * ((p : ℝ) * Real.log r₁ + (q : ℝ) * Real.log s₁) := by
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            have hstep1 : (p : ℝ) * (B * Real.log x + A * Real.log y) ≤
                (p : ℝ) * (B * Real.log r₁ + A * Real.log s₁) :=
              mul_le_mul_of_nonneg_left hlin hp0
            have hstep2 : ((q : ℝ) * B - (p : ℝ) * A) * Real.log y ≤
                ((q : ℝ) * B - (p : ℝ) * A) * Real.log s₁ :=
              mul_le_mul_of_nonneg_left hlogy (sub_nonneg.mpr hcase')
            linarith only [hstep1, hstep2]
          exact le_of_mul_le_mul_left h1 hBpos
      rw [le_max_iff]
      rcases le_max_iff.mp hmono_log with hle1 | hle2
      · left
        have hexp := Real.exp_le_exp.mpr hle1
        rw [Real.exp_add, Real.exp_add,
          show (p : ℝ) * Real.log x = Real.log (x ^ p) by rw [Real.log_pow],
          show (q : ℝ) * Real.log y = Real.log (y ^ q) by rw [Real.log_pow],
          show (p : ℝ) * Real.log r₁ = Real.log (r₁ ^ p) by rw [Real.log_pow],
          show (q : ℝ) * Real.log s₁ = Real.log (s₁ ^ q) by rw [Real.log_pow],
          Real.exp_log (pow_pos hxpos p), Real.exp_log (pow_pos hypos q),
          Real.exp_log (pow_pos hr₁ p), Real.exp_log (pow_pos hs₁ q)] at hexp
        exact hexp
      · right
        have hexp := Real.exp_le_exp.mpr hle2
        rw [Real.exp_add, Real.exp_add,
          show (p : ℝ) * Real.log x = Real.log (x ^ p) by rw [Real.log_pow],
          show (q : ℝ) * Real.log y = Real.log (y ^ q) by rw [Real.log_pow],
          show (p : ℝ) * Real.log r₂ = Real.log (r₂ ^ p) by rw [Real.log_pow],
          show (q : ℝ) * Real.log s₂ = Real.log (s₂ ^ q) by rw [Real.log_pow],
          Real.exp_log (pow_pos hxpos p), Real.exp_log (pow_pos hypos q),
          Real.exp_log (pow_pos hr₂ p), Real.exp_log (pow_pos hs₂ q)] at hexp
        exact hexp
    · -- (←) Monomial hull implies closed log-convex hull
      intro hmon
      have hxr₂ : x ≤ r₂ := by
        have h := hmon 1 0
        simp only [pow_one, pow_zero, mul_one, max_eq_right hr.le] at h
        exact h
      have hys₁ : y ≤ s₁ := by
        have h := hmon 0 1
        simp only [pow_zero, pow_one, one_mul, max_eq_left hs.le] at h
        exact h
      refine ⟨by nlinarith only [hxpos, hxsq, hxr₂], by nlinarith only [hypos, hysq, hys₁], ?_⟩
      by_contra hnot
      push Not at hnot
      have hmul := mul_lt_mul_of_pos_left hnot (mul_pos hApos hBpos)
      rw [Real.log_div hxpos.ne' hr₁.ne', Real.log_div hypos.ne' hs₂.ne'] at hmul
      have hrew : A * B * ((Real.log x - Real.log r₁) / A + (Real.log y - Real.log s₂) / B) =
          B * (Real.log x - Real.log r₁) + A * (Real.log y - Real.log s₂) := by
        field_simp [hApos.ne', hBpos.ne']
      rw [hrew, mul_one] at hmul
      set δ : ℝ := (B * Real.log x + A * Real.log y) - (B * Real.log r₁ + A * Real.log s₁)
      have hδpos : 0 < δ := by
        have hδdef : δ = (B * Real.log x + A * Real.log y) - (B * Real.log r₁ + A * Real.log s₁) := rfl
        linarith only [hmul, hAB, hδdef]
      have hδ2 : δ = (B * Real.log x + A * Real.log y) - (B * Real.log r₂ + A * Real.log s₂) := by
        simp only [δ]; rw [hAeq, hBeq]; ring
      set M : ℝ := |Real.log x - Real.log r₁| + |Real.log x - Real.log r₂| + 1
      have hMpos : 0 < M := by positivity
      obtain ⟨q, hq⟩ := exists_nat_gt (A * M / δ)
      have hqδ : A * M < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
      set p : ℕ := Nat.floor ((q : ℝ) * B / A)
      have hp_le : (p : ℝ) ≤ (q : ℝ) * B / A := Nat.floor_le (by positivity)
      have hp_lt : (q : ℝ) * B / A < (p : ℝ) + 1 := Nat.lt_floor_add_one _
      have herr_lo : 0 ≤ (q : ℝ) * B - (p : ℝ) * A := by
        have := (le_div_iff₀ hApos).mp hp_le
        linarith only [this]
      have herr_hi : (q : ℝ) * B - (p : ℝ) * A < A := by
        have := (div_lt_iff₀ hApos).mp hp_lt
        linarith only [this]
      have hgt1 : (p : ℝ) * Real.log r₁ + (q : ℝ) * Real.log s₁ <
          (p : ℝ) * Real.log x + (q : ℝ) * Real.log y := by
        have hstep : A * ((p : ℝ) * (Real.log x - Real.log r₁) + (q : ℝ) * (Real.log y - Real.log s₁)) =
            (q : ℝ) * δ - ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₁) := by
          simp only [δ]; ring
        have hbound : ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₁) ≤ A * M := by
          have hle1 : (Real.log x - Real.log r₁) ≤ |Real.log x - Real.log r₁| := le_abs_self _
          have hle2 : ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₁) ≤
              A * |Real.log x - Real.log r₁| := by
            calc ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₁)
                ≤ ((q : ℝ) * B - (p : ℝ) * A) * |Real.log x - Real.log r₁| :=
                  mul_le_mul_of_nonneg_left hle1 herr_lo
              _ ≤ A * |Real.log x - Real.log r₁| :=
                  mul_le_mul_of_nonneg_right herr_hi.le (abs_nonneg _)
          have hle3 : |Real.log x - Real.log r₁| ≤ M := by
            have hMdef : M = |Real.log x - Real.log r₁| + |Real.log x - Real.log r₂| + 1 := rfl
            linarith only [hMdef, abs_nonneg (Real.log x - Real.log r₂)]
          exact le_trans hle2 (mul_le_mul_of_nonneg_left hle3 hApos.le)
        have hposA : 0 < A * ((p : ℝ) * (Real.log x - Real.log r₁) + (q : ℝ) * (Real.log y - Real.log s₁)) := by
          linarith only [hstep, hbound, hqδ]
        have hpos' : 0 < (p : ℝ) * (Real.log x - Real.log r₁) + (q : ℝ) * (Real.log y - Real.log s₁) :=
          pos_of_mul_pos_right hposA hApos.le
        linarith only [hpos']
      have hgt2 : (p : ℝ) * Real.log r₂ + (q : ℝ) * Real.log s₂ <
          (p : ℝ) * Real.log x + (q : ℝ) * Real.log y := by
        have hstep : A * ((p : ℝ) * (Real.log x - Real.log r₂) + (q : ℝ) * (Real.log y - Real.log s₂)) =
            (q : ℝ) * δ - ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₂) := by
          rw [hδ2]; ring
        have hbound : ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₂) ≤ A * M := by
          have hle1 : (Real.log x - Real.log r₂) ≤ |Real.log x - Real.log r₂| := le_abs_self _
          have hle2 : ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₂) ≤
              A * |Real.log x - Real.log r₂| := by
            calc ((q : ℝ) * B - (p : ℝ) * A) * (Real.log x - Real.log r₂)
                ≤ ((q : ℝ) * B - (p : ℝ) * A) * |Real.log x - Real.log r₂| :=
                  mul_le_mul_of_nonneg_left hle1 herr_lo
              _ ≤ A * |Real.log x - Real.log r₂| :=
                  mul_le_mul_of_nonneg_right herr_hi.le (abs_nonneg _)
          have hle3 : |Real.log x - Real.log r₂| ≤ M := by
            have hMdef : M = |Real.log x - Real.log r₁| + |Real.log x - Real.log r₂| + 1 := rfl
            linarith only [hMdef, abs_nonneg (Real.log x - Real.log r₁)]
          exact le_trans hle2 (mul_le_mul_of_nonneg_left hle3 hApos.le)
        have hposA : 0 < A * ((p : ℝ) * (Real.log x - Real.log r₂) + (q : ℝ) * (Real.log y - Real.log s₂)) := by
          linarith only [hstep, hbound, hqδ]
        have hpos' : 0 < (p : ℝ) * (Real.log x - Real.log r₂) + (q : ℝ) * (Real.log y - Real.log s₂) :=
          pos_of_mul_pos_right hposA hApos.le
        linarith only [hpos']
      have hcontra := hmon p q
      rcases le_max_iff.mp hcontra with hle1 | hle2
      · have hlog := Real.log_le_log (mul_pos (pow_pos hxpos p) (pow_pos hypos q)) hle1
        rw [Real.log_mul (pow_pos hxpos p).ne' (pow_pos hypos q).ne',
          Real.log_mul (pow_pos hr₁ p).ne' (pow_pos hs₁ q).ne',
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        linarith only [hlog, hgt1]
      · have hlog := Real.log_le_log (mul_pos (pow_pos hxpos p) (pow_pos hypos q)) hle2
        rw [Real.log_mul (pow_pos hxpos p).ne' (pow_pos hypos q).ne',
          Real.log_mul (pow_pos hr₂ p).ne' (pow_pos hs₂ q).ne',
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        linarith only [hlog, hgt2]
  · -- P₁ ∪ P₂ ⊆ brosGlaserOpenLogHull
    intro z hz
    simp only [openBidisc, brosGlaserOpenLogHull, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by nlinarith only [hr₁, hr, h1], h2, ?_⟩
      by_cases hz1 : z.1 = 0
      · left; exact hz1
      · by_cases hz2 : z.2 = 0
        · right; left; exact hz2
        · right; right
          have hxpos : 0 < Real.sqrt (Complex.normSq z.1) :=
            Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hz1)
          have hypos : 0 < Real.sqrt (Complex.normSq z.2) :=
            Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hz2)
          have hxr₁ : Real.sqrt (Complex.normSq z.1) < r₁ := by
            rw [← Real.sqrt_sq hr₁.le]
            exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) h1
          have hys₁ : Real.sqrt (Complex.normSq z.2) < s₁ := by
            rw [← Real.sqrt_sq hs₁.le]
            exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) h2
          have ht1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / A < 0 :=
            div_neg_of_neg_of_pos (Real.log_neg (div_pos hxpos hr₁) ((div_lt_one hr₁).mpr hxr₁)) hApos
          have ht2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / B < 1 := by
            rw [div_lt_one hBpos]
            exact Real.log_lt_log (div_pos hypos hs₂) (div_lt_div_of_pos_right hys₁ hs₂)
          linarith only [ht1, ht2]
    · refine ⟨h1, by nlinarith only [hs₂, hs, h2], ?_⟩
      by_cases hz1 : z.1 = 0
      · left; exact hz1
      · by_cases hz2 : z.2 = 0
        · right; left; exact hz2
        · right; right
          have hxpos : 0 < Real.sqrt (Complex.normSq z.1) :=
            Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hz1)
          have hypos : 0 < Real.sqrt (Complex.normSq z.2) :=
            Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hz2)
          have hxr₂ : Real.sqrt (Complex.normSq z.1) < r₂ := by
            rw [← Real.sqrt_sq hr₂.le]
            exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) h1
          have hys₂ : Real.sqrt (Complex.normSq z.2) < s₂ := by
            rw [← Real.sqrt_sq hs₂.le]
            exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) h2
          have ht1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / A < 1 := by
            rw [div_lt_one hApos]
            exact Real.log_lt_log (div_pos hxpos hr₁) (div_lt_div_of_pos_right hxr₂ hr₁)
          have ht2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / B < 0 :=
            div_neg_of_neg_of_pos (Real.log_neg (div_pos hypos hs₂) ((div_lt_one hs₂).mpr hys₂)) hBpos
          linarith only [ht1, ht2]
  · -- Strict enlargement witness: x = √(r₁ √(r₁ r₂)), y = √(s₂ √(s₁ s₂))
    set gx : ℝ := Real.sqrt (r₁ * r₂)
    set gy : ℝ := Real.sqrt (s₁ * s₂)
    set x₀ : ℝ := Real.sqrt (r₁ * gx)
    set y₀ : ℝ := Real.sqrt (s₂ * gy)
    have hgxpos : 0 < gx := Real.sqrt_pos.mpr (mul_pos hr₁ hr₂)
    have hgypos : 0 < gy := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
    have hx₀pos : 0 < x₀ := Real.sqrt_pos.mpr (mul_pos hr₁ hgxpos)
    have hy₀pos : 0 < y₀ := Real.sqrt_pos.mpr (mul_pos hs₂ hgypos)
    have hr₁gx : r₁ < gx := by
      rw [← Real.sqrt_sq hr₁.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg r₁) (by nlinarith only [hr₁, hr])
    have hgx_r₂ : gx < r₂ := by
      rw [← Real.sqrt_sq hr₂.le]
      exact Real.sqrt_lt_sqrt (mul_nonneg hr₁.le hr₂.le) (by nlinarith only [hr₂, hr])
    have hs₂gy : s₂ < gy := by
      rw [← Real.sqrt_sq hs₂.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg s₂) (by nlinarith only [hs₂, hs])
    have hgy_s₁ : gy < s₁ := by
      rw [← Real.sqrt_sq hs₁.le]
      exact Real.sqrt_lt_sqrt (mul_nonneg hs₁.le hs₂.le) (by nlinarith only [hs₁, hs])
    have hr₁x₀ : r₁ < x₀ := by
      rw [← Real.sqrt_sq hr₁.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg r₁) (by nlinarith only [hr₁, hr₁gx])
    have hx₀r₂ : x₀ < r₂ := by
      rw [← Real.sqrt_sq hr₂.le]
      exact Real.sqrt_lt_sqrt (mul_nonneg hr₁.le hgxpos.le) (by nlinarith only [hr₁, hr, hgx_r₂])
    have hs₂y₀ : s₂ < y₀ := by
      rw [← Real.sqrt_sq hs₂.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg s₂) (by nlinarith only [hs₂, hs₂gy])
    have hy₀s₁ : y₀ < s₁ := by
      rw [← Real.sqrt_sq hs₁.le]
      exact Real.sqrt_lt_sqrt (mul_nonneg hs₂.le hgypos.le) (by nlinarith only [hs₂, hs, hgy_s₁])
    refine ⟨((x₀ : ℂ), (y₀ : ℂ)), ?_, ?_⟩
    · simp only [brosGlaserOpenLogHull, Set.mem_ofPred_eq, Complex.normSq_ofReal]
      have hsqx : Real.sqrt (x₀ * x₀) = x₀ := by rw [← sq, Real.sqrt_sq hx₀pos.le]
      have hsqy : Real.sqrt (y₀ * y₀) = y₀ := by rw [← sq, Real.sqrt_sq hy₀pos.le]
      refine ⟨by nlinarith only [hx₀pos, hx₀r₂], by nlinarith only [hy₀pos, hy₀s₁], Or.inr (Or.inr ?_)⟩
      rw [hsqx, hsqy]
      have hlogx₀ : Real.log (x₀ / r₁) = A / 4 := by
        rw [Real.log_div hx₀pos.ne' hr₁.ne']
        simp only [x₀, gx]
        rw [Real.log_sqrt (mul_nonneg hr₁.le (Real.sqrt_nonneg _)),
          Real.log_mul hr₁.ne' (Real.sqrt_pos.mpr (mul_pos hr₁ hr₂)).ne',
          Real.log_sqrt (mul_nonneg hr₁.le hr₂.le),
          Real.log_mul hr₁.ne' hr₂.ne', hAeq]
        ring
      have hlogy₀ : Real.log (y₀ / s₂) = B / 4 := by
        rw [Real.log_div hy₀pos.ne' hs₂.ne']
        simp only [y₀, gy]
        rw [Real.log_sqrt (mul_nonneg hs₂.le (Real.sqrt_nonneg _)),
          Real.log_mul hs₂.ne' (Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)).ne',
          Real.log_sqrt (mul_nonneg hs₁.le hs₂.le),
          Real.log_mul hs₁.ne' hs₂.ne', hBeq]
        ring
      rw [hlogx₀, hlogy₀]
      have h1 : A / 4 / A = 1 / 4 := by field_simp [hApos.ne']
      have h2 : B / 4 / B = 1 / 4 := by field_simp [hBpos.ne']
      rw [h1, h2]
      norm_num
    · simp only [openBidisc, Set.mem_union, Set.mem_ofPred_eq, Complex.normSq_ofReal, not_or]
      constructor
      · intro h; nlinarith only [hr₁, hr₁x₀, h.1]
      · intro h; nlinarith only [hs₂, hs₂y₀, h.2]

end OMA.P_mo_407342

theorem OMA.solution : type_of% @OMA.S_mo_407342.main :=
  ⟨OMA.P_mo_407342.part1_twoBalls_eq_hartogsDomain,
   OMA.P_mo_407342.part2_singleBall_polyDiscClosed,
   OMA.P_mo_407342.part3_twoBalls_kontinuitaetssatz_enlargement,
   OMA.P_mo_407342.part4_potential_violates_harmonic_majorant,
   OMA.P_mo_407342.part5_convexHull_separation,
   OMA.P_mo_407342.part6_brosGlaser_bidiscs⟩
