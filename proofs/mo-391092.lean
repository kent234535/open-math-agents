import OMAStatements.S_mo_391092

namespace OMA.P_mo_391092

open OMA.S_mo_391092

/-! ### Section 1: Character Sign Dichotomy for Conductors N = p · m² -/

private theorem char_sign_dichotomy (p m : Nat) (χ : ℤ → ℤ)
    (hmul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hneg1 : χ (-1) = -1)
    (hm : χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) :
    χ (-((p * m * m : Nat) : ℤ)) = -χ (p : ℤ) := by
  have hcast : -((p * m * m : Nat) : ℤ) = (-1) * ((p : ℤ) * ((m : ℤ) * (m : ℤ))) := by
    rw [Int.natCast_mul, Int.natCast_mul, neg_one_mul, mul_assoc]
  rw [hcast, hmul, hmul, hmul, hneg1]
  have hm2 : χ (m : ℤ) * χ (m : ℤ) = 1 := by
    rcases hm with h | h <;> rw [h] <;> rfl
  rw [hm2, mul_one, neg_one_mul]

/-! ### Section 2: Splitting Prime Norm Bound (μ = 2 Resolution) -/

private theorem splitting_norm_bound (p h D : Nat) (a b : ℤ)
    (hp : Nat.Prime p) (hh : 1 ≤ h) (hD : 1 ≤ D)
    (hnorm : a * a + (D : ℤ) * (b * b) = 4 * ((p ^ h : Nat) : ℤ))
    (hprim : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    b ≠ 0 ∧ D ≤ 4 * p ^ h ∧
      (4 < D → Real.log ((D : ℝ) / 4) / Real.log (p : ℝ) ≤ (h : ℝ)) := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero, mul_zero, add_zero] at hnorm
    have habs : a.natAbs * a.natAbs = 4 * p ^ h := by
      have h1 := congrArg Int.natAbs hnorm
      rw [Int.natAbs_mul, Int.natAbs_mul] at h1
      rw [Int.natAbs_natCast] at h1
      exact h1
    have hp_pow : p ∣ p ^ h := dvd_pow_self p (by omega)
    have hp_prod : p ∣ a.natAbs * a.natAbs := by
      rw [habs]
      exact dvd_mul_of_dvd_right hp_pow 4
    have hp_a_nat : p ∣ a.natAbs := by
      rcases hp.dvd_mul.mp hp_prod with h1 | h1 <;> exact h1
    have hp_a : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hp_a_nat
    have hp_b : (p : ℤ) ∣ b := by rw [hb0]; exact dvd_zero _
    exact hprim ⟨hp_a, hp_b⟩
  have hD_le : D ≤ 4 * p ^ h := by
    have hb2_pos : (0 : ℤ) < b * b := mul_self_pos.mpr hb
    have hb2_ge : (1 : ℤ) ≤ b * b := hb2_pos
    have ha2_nn : (0 : ℤ) ≤ a * a := mul_self_nonneg a
    have hD_nn : (0 : ℤ) ≤ (D : ℤ) := Int.natCast_nonneg D
    have h1 : (D : ℤ) ≤ (D : ℤ) * (b * b) := by
      calc
        (D : ℤ) = (D : ℤ) * 1 := (mul_one _).symm
        _ ≤ (D : ℤ) * (b * b) := mul_le_mul_of_nonneg_left hb2_ge hD_nn
    have h2 : (D : ℤ) ≤ ((4 * p ^ h : Nat) : ℤ) := by
      calc
        (D : ℤ) ≤ (D : ℤ) * (b * b) := h1
        _ ≤ a * a + (D : ℤ) * (b * b) := le_add_of_nonneg_left ha2_nn
        _ = 4 * ((p ^ h : Nat) : ℤ) := hnorm
        _ = ((4 * p ^ h : Nat) : ℤ) := by rw [Int.natCast_mul]; rfl
    exact Int.ofNat_le.mp h2
  refine ⟨hb, hD_le, ?_⟩
  intro _
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    have h2 : (2 : Nat) ≤ p := hp.two_le
    have h2r : ((2 : Nat) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr h2
    have h12 : (1 : ℝ) < ((2 : Nat) : ℝ) := by norm_num
    exact lt_of_lt_of_le h12 h2r
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hD4_pos : 0 < (D : ℝ) / 4 := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
    exact div_pos hD_pos (by norm_num)
  have hD_real : (D : ℝ) ≤ 4 * (p : ℝ) ^ h := by
    have hcast : (D : ℝ) ≤ ((4 * p ^ h : Nat) : ℝ) := Nat.cast_le.mpr hD_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hdiv_le : (D : ℝ) / 4 ≤ (p : ℝ) ^ h := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    rw [mul_comm]
    exact hD_real
  have hlog_le : Real.log ((D : ℝ) / 4) ≤ (h : ℝ) * Real.log (p : ℝ) := by
    calc
      Real.log ((D : ℝ) / 4) ≤ Real.log ((p : ℝ) ^ h) := Real.log_le_log hD4_pos hdiv_le
      _ = (h : ℝ) * Real.log (p : ℝ) := Real.log_pow (p : ℝ) h
  exact (div_le_iff₀ hlogp_pos).mpr hlog_le

/-! ### Section 3: Decay at g = 3, μ = 2 vs. Divergence at g = 3, μ = 1 -/

private theorem goldfeld_mu2_decay (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ D₁ : ℝ, Real.exp 1 < D₁ ∧ ∀ D : ℝ, D₁ ≤ D → goldfeldBound c 3 2 D < ε := by
  let K : ℝ := max 1 (Real.log (c / ε) + 1)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_gt : Real.log (c / ε) < K :=
    lt_of_lt_of_le (lt_add_one (Real.log (c / ε))) (le_max_right 1 _)
  let u0 : ℝ := K * K
  have hu0_pos : 0 < u0 := mul_pos hK_pos hK_pos
  have hexp_u0_gt1 : 1 < Real.exp u0 := Real.one_lt_exp_iff.mpr hu0_pos
  refine ⟨Real.exp (Real.exp u0), Real.exp_lt_exp.mpr hexp_u0_gt1, ?_⟩
  intro D hD
  have hlogD_ge : Real.exp u0 ≤ Real.log D := by
    have hpos : 0 < Real.exp (Real.exp u0) := Real.exp_pos _
    calc
      Real.exp u0 = Real.log (Real.exp (Real.exp u0)) := (Real.log_exp _).symm
      _ ≤ Real.log D := Real.log_le_log hpos hD
  have hloglogD_ge : u0 ≤ Real.log (Real.log D) := by
    have hpos : 0 < Real.exp u0 := Real.exp_pos _
    calc
      u0 = Real.log (Real.exp u0) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log D) := Real.log_le_log hpos hlogD_ge
  have h3u : K * K ≤ (3 : ℝ) * Real.log (Real.log D) := by
    have h13 : (1 : ℝ) ≤ (3 : ℝ) := by norm_num
    calc
      K * K = 1 * u0 := (one_mul u0).symm
      _ ≤ 3 * u0 := mul_le_mul_of_nonneg_right h13 (le_of_lt hu0_pos)
      _ ≤ 3 * Real.log (Real.log D) := mul_le_mul_of_nonneg_left hloglogD_ge (by norm_num)
  have hsqrt_ge : K ≤ Real.sqrt ((3 : ℝ) * Real.log (Real.log D)) := by
    calc
      K = Real.sqrt (K * K) := (Real.sqrt_mul_self (le_of_lt hK_pos)).symm
      _ ≤ Real.sqrt ((3 : ℝ) * Real.log (Real.log D)) := Real.sqrt_le_sqrt h3u
  have h21_gt : Real.log (c / ε) < 21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D)) := by
    have hK_le : K ≤ 21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D)) := by
      calc
        K = 1 * K := (one_mul K).symm
        _ ≤ 21 * K := mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hK_pos)
        _ ≤ 21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D)) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)
    exact lt_of_lt_of_le hK_gt hK_le
  have hexp_lt : Real.exp (-21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D))) < ε / c := by
    have hneg : -21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D)) < Real.log (ε / c) := by
      rw [Real.log_div (ne_of_gt hε) (ne_of_gt hc)]
      have hdiv : Real.log (c / ε) = Real.log c - Real.log ε :=
        Real.log_div (ne_of_gt hc) (ne_of_gt hε)
      rw [hdiv] at h21_gt
      have hneg' : -(21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D))) < -(Real.log c - Real.log ε) :=
        neg_lt_neg h21_gt
      rw [neg_sub, ← neg_mul] at hneg'
      exact hneg'
    calc
      Real.exp (-21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D)))
          < Real.exp (Real.log (ε / c)) := Real.exp_lt_exp.mpr hneg
      _ = ε / c := Real.exp_log (div_pos hε hc)
  unfold goldfeldBound
  change c * (Real.log D) ^ 0 * Real.exp (-21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D))) < ε
  rw [pow_zero, mul_one]
  calc
    c * Real.exp (-21 * Real.sqrt ((3 : ℝ) * Real.log (Real.log D)))
        < c * (ε / c) := mul_lt_mul_of_pos_left hexp_lt hc
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hc)

private theorem goldfeld_mu1_diverge (c M : ℝ) (hc : 0 < c) :
    ∃ D₂ : ℝ, Real.exp 1 < D₂ ∧ ∀ D : ℝ, D₂ ≤ D → M < goldfeldBound c 3 1 D := by
  let M1 : ℝ := max M 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ M1 := le_max_left M 1
  let B : ℝ := max 1 (Real.log (M1 / c) + 1)
  have hB_gt : Real.log (M1 / c) < B :=
    lt_of_lt_of_le (lt_add_one (Real.log (M1 / c))) (le_max_right 1 _)
  let u0 : ℝ := max 5292 (2 * B)
  have hu0_5292 : 5292 ≤ u0 := le_max_left 5292 (2 * B)
  have hu0_2B : 2 * B ≤ u0 := le_max_right 5292 (2 * B)
  have hu0_pos : 0 < u0 := lt_of_lt_of_le (by norm_num) hu0_5292
  have hexp_u0_gt1 : 1 < Real.exp u0 := Real.one_lt_exp_iff.mpr hu0_pos
  refine ⟨Real.exp (Real.exp u0), Real.exp_lt_exp.mpr hexp_u0_gt1, ?_⟩
  intro D hD
  have hlogD_ge : Real.exp u0 ≤ Real.log D := by
    have hpos : 0 < Real.exp (Real.exp u0) := Real.exp_pos _
    calc
      Real.exp u0 = Real.log (Real.exp (Real.exp u0)) := (Real.log_exp _).symm
      _ ≤ Real.log D := Real.log_le_log hpos hD
  have hlogD_pos : 0 < Real.log D := lt_of_lt_of_le (Real.exp_pos u0) hlogD_ge
  let u : ℝ := Real.log (Real.log D)
  have hu_ge : u0 ≤ u := by
    calc
      u0 = Real.log (Real.exp u0) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log D) := Real.log_le_log (Real.exp_pos u0) hlogD_ge
  have hu_5292 : 5292 ≤ u := le_trans hu0_5292 hu_ge
  have hu_nn : 0 ≤ u := le_trans (by norm_num) hu_5292
  have hsqrt_le : 21 * Real.sqrt ((3 : ℝ) * u) ≤ u / 2 := by
    have hsq : (3 : ℝ) * u ≤ (u / 42) * (u / 42) := by
      have hmul : 5292 * u ≤ u * u := mul_le_mul_of_nonneg_right hu_5292 hu_nn
      have h42 : (0 : ℝ) < 1764 := by norm_num
      have hdiv : (3 : ℝ) * u = (5292 * u) / 1764 := by
        have h3 : (5292 : ℝ) = 3 * 1764 := by norm_num
        rw [h3, mul_assoc, mul_comm (1764 : ℝ) u, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt h42)]
      have hrhs : (u / 42) * (u / 42) = (u * u) / 1764 := by
        rw [div_mul_div_comm]
        norm_num
      rw [hdiv, hrhs]
      exact div_le_div_of_nonneg_right hmul (le_of_lt h42)
    have hsqrt_u42 : Real.sqrt ((3 : ℝ) * u) ≤ u / 42 := by
      have hu42_nn : 0 ≤ u / 42 := div_nonneg hu_nn (by norm_num)
      calc
        Real.sqrt ((3 : ℝ) * u) ≤ Real.sqrt ((u / 42) * (u / 42)) := Real.sqrt_le_sqrt hsq
        _ = u / 42 := Real.sqrt_mul_self hu42_nn
    calc
      21 * Real.sqrt ((3 : ℝ) * u) ≤ 21 * (u / 42) :=
        mul_le_mul_of_nonneg_left hsqrt_u42 (by norm_num)
      _ = u / 2 := by
        have h42 : (42 : ℝ) = 21 * 2 := by norm_num
        rw [← mul_div_assoc, h42, mul_div_mul_left u 2 (by norm_num : (21 : ℝ) ≠ 0)]
  have hdiff_gt : Real.log (M1 / c) < u + -21 * Real.sqrt ((3 : ℝ) * u) := by
    have hB_le : B ≤ u / 2 := by
      have h2B : 2 * B ≤ u := le_trans hu0_2B hu_ge
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact h2B
    have hhalf : u / 2 ≤ u - 21 * Real.sqrt ((3 : ℝ) * u) := by
      have hadd : u / 2 + 21 * Real.sqrt ((3 : ℝ) * u) ≤ u := by
        have hsum : u / 2 + u / 2 = u := add_halves u
        calc
          u / 2 + 21 * Real.sqrt ((3 : ℝ) * u) ≤ u / 2 + u / 2 :=
            add_le_add (le_refl (u / 2)) hsqrt_le
          _ = u := hsum
      exact le_sub_iff_add_le.mpr hadd
    rw [neg_mul, ← sub_eq_add_neg]
    exact lt_of_lt_of_le (lt_of_lt_of_le hB_gt hB_le) hhalf
  unfold goldfeldBound
  change M < c * (Real.log D) ^ 1 * Real.exp (-21 * Real.sqrt ((3 : ℝ) * u))
  rw [pow_one, ← Real.exp_log hlogD_pos, mul_assoc, ← Real.exp_add]
  have hexp_gt : M1 / c < Real.exp (u + -21 * Real.sqrt ((3 : ℝ) * u)) := by
    calc
      M1 / c = Real.exp (Real.log (M1 / c)) := (Real.exp_log (div_pos hM1_pos hc)).symm
      _ < Real.exp (u + -21 * Real.sqrt ((3 : ℝ) * u)) := Real.exp_lt_exp.mpr hdiff_gt
  have hM1_lt : M1 < c * Real.exp (u + -21 * Real.sqrt ((3 : ℝ) * u)) := by
    calc
      M1 = c * (M1 / c) := (mul_div_cancel₀ M1 (ne_of_gt hc)).symm
      _ < c * Real.exp (u + -21 * Real.sqrt ((3 : ℝ) * u)) := mul_lt_mul_of_pos_left hexp_gt hc
  exact lt_of_le_of_lt hM_le hM1_lt

/-! ### Section 4: Combined Effective Upper Bound Across μ = 1 and μ = 2 -/

private theorem combined_effective_bound (p m n : Nat) (c D_min : ℝ)
    (hp : Nat.Prime p) (hn : 1 ≤ n) (hc : 0 < c) :
    ∃ D_max : Nat, ∀ (D : Nat) (χ : ℤ → ℤ),
      1 ≤ D →
      (∀ x y : ℤ, χ (x * y) = χ x * χ y) →
      χ (-1) = -1 →
      (χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) →
      (χ (p : ℤ) = 1 ∨ χ (p : ℤ) = -1) →
      (χ (-((p * m * m : Nat) : ℤ)) = 1 → D_min ≤ (D : ℝ) →
        goldfeldBound c 3 1 (D : ℝ) < (n : ℝ)) →
      (χ (p : ℤ) = 1 →
        ∃ a b : ℤ, a * a + (D : ℤ) * (b * b) = 4 * ((p ^ n : Nat) : ℤ) ∧
          ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) →
      D ≤ D_max := by
  rcases goldfeld_mu1_diverge c (n : ℝ) hc with ⟨D₂, _, hD₂⟩
  rcases exists_nat_ge (max D₂ D_min) with ⟨K_nat, hK_nat⟩
  refine ⟨max K_nat (4 * p ^ n), ?_⟩
  intro D χ hD hmul hneg1 hm hp_sign hgold hsplit
  rcases hp_sign with hp1 | hp_neg1
  · rcases hsplit hp1 with ⟨a, b, hnorm, hprim⟩
    have hle := (splitting_norm_bound p n D a b hp hn hD hnorm hprim).2.1
    exact le_trans hle (le_max_right K_nat (4 * p ^ n))
  · have hchiN : χ (-((p * m * m : Nat) : ℤ)) = 1 := by
      rw [char_sign_dichotomy p m χ hmul hneg1 hm, hp_neg1]
      rfl
    by_cases hDK : D ≤ K_nat
    · exact le_trans hDK (le_max_left K_nat (4 * p ^ n))
    · have hKD : K_nat ≤ D := Nat.le_of_lt (Nat.lt_of_not_ge hDK)
      have hKD_real : (K_nat : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hKD
      have hmax_le : max D₂ D_min ≤ (D : ℝ) := le_trans hK_nat hKD_real
      have hlt1 : (n : ℝ) < goldfeldBound c 3 1 (D : ℝ) :=
        hD₂ (D : ℝ) (le_trans (le_max_left D₂ D_min) hmax_le)
      have hlt2 : goldfeldBound c 3 1 (D : ℝ) < (n : ℝ) :=
        hgold hchiN (le_trans (le_max_right D₂ D_min) hmax_le)
      exact False.elim (lt_asymm hlt1 hlt2)

/-! ### Section 5: Main Theorem Proof -/

private theorem main_proof :
    (∀ (p m : Nat) (χ : ℤ → ℤ),
      (∀ x y : ℤ, χ (x * y) = χ x * χ y) →
      χ (-1) = -1 →
      (χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) →
      χ (-((p * m * m : Nat) : ℤ)) = -χ (p : ℤ)) ∧
    (∀ (p h D : Nat) (a b : ℤ),
      Nat.Prime p → 1 ≤ h → 1 ≤ D →
      a * a + (D : ℤ) * (b * b) = 4 * ((p ^ h : Nat) : ℤ) →
      ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) →
      b ≠ 0 ∧ D ≤ 4 * p ^ h ∧
        (4 < D → Real.log ((D : ℝ) / 4) / Real.log (p : ℝ) ≤ (h : ℝ))) ∧
    (∀ (c ε : ℝ), 0 < c → 0 < ε →
      ∃ D₁ : ℝ, Real.exp 1 < D₁ ∧ ∀ D : ℝ, D₁ ≤ D → goldfeldBound c 3 2 D < ε) ∧
    (∀ (c M : ℝ), 0 < c →
      ∃ D₂ : ℝ, Real.exp 1 < D₂ ∧ ∀ D : ℝ, D₂ ≤ D → M < goldfeldBound c 3 1 D) ∧
    (∀ (p m n : Nat) (c D_min : ℝ),
      Nat.Prime p → 1 ≤ n → 0 < c →
      ∃ D_max : Nat, ∀ (D : Nat) (χ : ℤ → ℤ),
        1 ≤ D →
        (∀ x y : ℤ, χ (x * y) = χ x * χ y) →
        χ (-1) = -1 →
        (χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) →
        (χ (p : ℤ) = 1 ∨ χ (p : ℤ) = -1) →
        (χ (-((p * m * m : Nat) : ℤ)) = 1 → D_min ≤ (D : ℝ) →
          goldfeldBound c 3 1 (D : ℝ) < (n : ℝ)) →
        (χ (p : ℤ) = 1 →
          ∃ a b : ℤ, a * a + (D : ℤ) * (b * b) = 4 * ((p ^ n : Nat) : ℤ) ∧
            ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) →
        D ≤ D_max) :=
  ⟨char_sign_dichotomy, splitting_norm_bound, goldfeld_mu2_decay,
   goldfeld_mu1_diverge, combined_effective_bound⟩

end OMA.P_mo_391092

theorem OMA.solution : type_of% @OMA.S_mo_391092.main :=
  OMA.P_mo_391092.main_proof
