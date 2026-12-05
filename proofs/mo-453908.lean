import OMAStatements.S_mo_453908

/-!
# Proof of MathOverflow 453908

For `0 < s.re` and `k : ℕ`:
1. Expanding `(1 - x)^k` by the binomial theorem and pulling the finite sum out of the integral
   yields `transform s a k = ∑ j ∈ range (k + 1), (-1)^j * k.choose j * scaledLower (s + j) a`.
2. Rewriting `exp(I * a * x) = exp(I * a) * exp((-I * a) * (1 - x))`, expanding the exponential
   series around `x = 1`, swapping summation and integration over `[0, 1]`, and evaluating the
   Beta integrals `∫₀¹ x^{s - 1} (1 - x)^N dx = N! / ∏_{j=0}^N (s + j)` bounds `‖transform s a k‖`
   by `(k! / ∏_{j=0}^k ‖s + j‖) * ∑' m, C(k + m, k) * (|a| / ‖s + k + 1‖)^m`, giving the claimed
   negative-binomial upper bound when `|a| < ‖s + k + 1‖`.
-/

namespace OMA.P453908

open Complex Finset MeasureTheory Filter
open scoped Topology

lemma cpow_integrable {z : ℂ} (hz : 0 < z.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z - 1)) volume 0 1 := by
  have hr : -1 < z.re - 1 := by linarith
  have hreal : IntervalIntegrable (fun x : ℝ => x ^ (z.re - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hreal ⊢
  refine hreal.mono' ?_ ?_
  · exact (Measurable.pow_const (Continuous.measurable continuous_ofReal) _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    simp

lemma integrable_cpow_mul_cont {z : ℂ} (hz : 0 < z.re) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z - 1) * g x) volume 0 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g x‖ ≤ M' := fun x hx => le_trans (hM x hx) (le_max_left M 0)
  have hz' := cpow_integrable hz
  have hbound : IntervalIntegrable (fun x : ℝ => M' * ‖(x : ℂ) ^ (z - 1)‖) volume 0 1 :=
    hz'.norm.const_mul M'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hz' hbound ⊢
  refine hbound.mono' ?_ ?_
  · refine AEStronglyMeasurable.mul hz'.aestronglyMeasurable ?_
    exact (hg.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul]
    calc ‖(x : ℂ) ^ (z - 1)‖ * ‖g x‖
        ≤ ‖(x : ℂ) ^ (z - 1)‖ * M' :=
          mul_le_mul_of_nonneg_left (hM' x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
      _ = M' * ‖(x : ℂ) ^ (z - 1)‖ := mul_comm _ _

lemma integral_cpow_unit {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in 0..1, (x : ℂ) ^ (z - 1) = 1 / z := by
  have hz0 : z ≠ 0 := by
    intro h0
    have hre : z.re = 0 := by rw [h0]; simp
    linarith
  let eps : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_le : ∀ n, eps n ≤ 1 := fun n => by
    dsimp [eps]
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ n + 2)
  have hsub_int : ∀ n : ℕ, ∫ x : ℝ in (eps n)..1, (x : ℂ) ^ (z - 1) =
      (1 - (eps n : ℂ) ^ z) / z := by
    intro n
    have hderiv : ∀ x ∈ Set.uIcc (eps n) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ z / z) ((x : ℂ) ^ (z - 1)) x := by
      intro x hx
      have hx_pos : 0 < x := by
        rw [Set.uIcc_of_le (heps_le n)] at hx
        exact lt_of_lt_of_le (heps_pos n) hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hcpC : HasDerivAt (fun w : ℂ => w ^ z) (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).cpow_const hslit
      have hcp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x :=
        hcpC.comp_ofReal
      have hdiv := hcp.div_const z
      rw [mul_div_cancel_left₀ _ hz0] at hdiv
      exact hdiv
    have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (z - 1)) (Set.uIcc (eps n) 1) := by
      rw [Set.uIcc_of_le (heps_le n)]
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (heps_pos n) hx.1
      have hc : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (z - 1)) x :=
        (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const (Or.inl (by simpa using hx_pos))
      exact hc.continuousWithinAt
    have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z - 1)) volume (eps n) 1 :=
      hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Complex.ofReal_one, Complex.one_cpow]
    ring
  have heps_tendsto : Tendsto eps atTop (𝓝 0) := by
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa [eps] using hdiv
  have hrpow_tendsto : Tendsto (fun n => (eps n) ^ z.re) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ z.re) 0 :=
      (Real.continuous_rpow_const (by linarith)).continuousAt
    have ht := hcont.tendsto.comp heps_tendsto
    simpa [Function.comp_def, Real.zero_rpow hz.ne'] using ht
  have hcpow_tendsto : Tendsto (fun n => (eps n : ℂ) ^ z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Complex.norm_cpow_eq_rpow_re_of_pos (heps_pos _)] using hrpow_tendsto
  have hrhs_tendsto : Tendsto (fun n => (1 - (eps n : ℂ) ^ z) / z) atTop (𝓝 (1 / z)) := by
    have hsub := ((tendsto_const_nhds (x := (1 : ℂ))).sub hcpow_tendsto).div_const z
    simpa [sub_zero, one_div] using hsub
  have hlhs_tendsto : Tendsto (fun n => ∫ x : ℝ in (eps n)..1, (x : ℂ) ^ (z - 1)) atTop
      (𝓝 (∫ x : ℝ in 0..1, (x : ℂ) ^ (z - 1))) := by
    let F : ℕ → ℝ → ℂ := fun n => (Set.Ioc (eps n) 1).indicator (fun x : ℝ => (x : ℂ) ^ (z - 1))
    have hF_eq : ∀ n, ∫ x : ℝ in (eps n)..1, (x : ℂ) ^ (z - 1) =
        ∫ x in Set.Ioc (0 : ℝ) 1, F n x := fun n => by
      rw [intervalIntegral.integral_of_le (heps_le n)]
      dsimp [F]
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (heps_pos n).le)]
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      intro n
      have hc := (cpow_integrable hz).1
      exact hc.aestronglyMeasurable.indicator measurableSet_Ioc
    have hbound : Integrable (fun x : ℝ => ‖(x : ℂ) ^ (z - 1)‖) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ((cpow_integrable hz).1).norm
    have hF_le : ∀ n, ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖F n x‖ ≤ ‖(x : ℂ) ^ (z - 1)‖ := fun n => by
      filter_upwards with x
      exact norm_indicator_le_norm_self _ _
    have hF_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        Tendsto (fun n => F n x) atTop (𝓝 ((x : ℂ) ^ (z - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have heps_lt : eps n < x := by
        dsimp [eps]
        have hNx : 1 / x < ((n + 2 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 2)
          linarith
        exact (div_lt_iff₀ (by positivity)).mpr (by
          have h1 : 1 < ((n + 2 : ℕ) : ℝ) * x := (div_lt_iff₀ hx.1).mp hNx
          linarith)
      dsimp [F]
      rw [Set.indicator_apply, if_pos ⟨heps_lt, hx.2⟩]
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x : ℝ => ‖(x : ℂ) ^ (z - 1)‖) hF_meas hbound hF_le hF_lim
    simp_rw [← hF_eq] at hdom
    simpa [intervalIntegral.integral_of_le zero_le_one] using hdom
  have hlhs_eq : (fun n => ∫ x : ℝ in (eps n)..1, (x : ℂ) ^ (z - 1)) =
      fun n => (1 - (eps n : ℂ) ^ z) / z := funext hsub_int
  rw [hlhs_eq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

lemma beta_integral (N : ℕ) :
    ∀ z : ℂ, 0 < z.re →
      ∫ x : ℝ in 0..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ N =
        (N.factorial : ℂ) / ∏ j ∈ range (N + 1), (z + (j : ℂ)) := by
  induction N with
  | zero =>
    intro z hz
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have h1 : ∏ j ∈ range (0 + 1), (z + (j : ℂ)) = z := by simp
    rw [h1]
    exact integral_cpow_unit hz
  | succ N ih =>
    intro z hz
    have hz1 : 0 < (z + 1).re := by simp; linarith
    have hintN := integrable_cpow_mul_cont hz (fun x : ℝ => (1 - (x : ℂ)) ^ N)
      (Continuous.continuousOn (by continuity))
    have hintN1 := integrable_cpow_mul_cont hz1 (fun x : ℝ => (1 - (x : ℂ)) ^ N)
      (Continuous.continuousOn (by continuity))
    have heq : Set.EqOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (N + 1))
        (fun x : ℝ => (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ N -
          (x : ℂ) ^ ((z + 1) - 1) * (1 - (x : ℂ)) ^ N) (Set.Ioc 0 1) := by
      intro x hx
      have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have hxpow : (x : ℂ) ^ ((z + 1) - 1) = (x : ℂ) ^ (z - 1) * (x : ℂ) := by
        have : (z + 1 : ℂ) - 1 = (z - 1) + 1 := by ring
        rw [this, Complex.cpow_add _ _ hne, Complex.cpow_one]
      dsimp only
      rw [hxpow, pow_succ]
      ring
    have hint_sub : ∫ x : ℝ in 0..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (N + 1) =
        (∫ x : ℝ in 0..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ N) -
        (∫ x : ℝ in 0..1, (x : ℂ) ^ ((z + 1) - 1) * (1 - (x : ℂ)) ^ N) := by
      rw [← intervalIntegral.integral_sub hintN hintN1]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      have hxI : x ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hx
      exact heq hxI
    rw [hint_sub, ih z hz, ih (z + 1) hz1]
    have hprod_shift : ∏ j ∈ range (N + 1), (z + 1 + (j : ℂ)) =
        ∏ j ∈ range (N + 1), (z + ((j + 1 : ℕ) : ℂ)) := by
      refine prod_congr rfl fun j _ => ?_
      push_cast
      ring
    have hne : ∀ j ∈ range (N + 2), z + (j : ℂ) ≠ 0 := by
      intro j _ h0
      have hre : (z + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp at hre
      linarith
    have hnz : z ≠ 0 := by
      intro h0
      have hre : z.re = 0 := by rw [h0]; simp
      linarith
    have hn_last : z + ((N + 1 : ℕ) : ℂ) ≠ 0 := hne (N + 1) (mem_range.mpr (by omega))
    have hmid0 : ∏ j ∈ range N, (z + ((j + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjN := mem_range.mp hj
      exact hne (j + 1) (mem_range.mpr (by omega))
    have h1 : ∏ j ∈ range (N + 1), (z + (j : ℂ)) =
        z * (∏ j ∈ range N, (z + ((j + 1 : ℕ) : ℂ))) := by
      rw [prod_range_succ']
      simp [mul_comm]
    have h2 : ∏ j ∈ range (N + 1), (z + ((j + 1 : ℕ) : ℂ)) =
        (∏ j ∈ range N, (z + ((j + 1 : ℕ) : ℂ))) * (z + ((N + 1 : ℕ) : ℂ)) := by
      rw [prod_range_succ]
    have h3 : ∏ j ∈ range (N + 2), (z + (j : ℂ)) =
        z * (∏ j ∈ range N, (z + ((j + 1 : ℕ) : ℂ))) * (z + ((N + 1 : ℕ) : ℂ)) := by
      rw [prod_range_succ, h1]
    have hfac : (((N + 1).factorial : ℕ) : ℂ) = ((N + 1 : ℕ) : ℂ) * (N.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hprod_shift, h1, h2, h3, hfac]
    field_simp [hnz, hmid0, hn_last]
    ring

lemma hockey_stick (k N : ℕ) :
    ∑ m ∈ range (N + 1), Nat.choose (k + m) k = Nat.choose (k + 1 + N) (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, show k + 1 + (N + 1) = (k + 1 + N) + 1 by omega]
    rw [Nat.choose_succ_succ]
    simp only [show k + (N + 1) = k + 1 + N by omega]
    ring

lemma neg_binom_tsum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : ℕ) :
    Summable (fun m : ℕ => ((k + m).choose k : ℝ) * u ^ m) ∧
      ∑' m : ℕ, ((k + m).choose k : ℝ) * u ^ m = (1 - u)⁻¹ ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    exact ⟨summable_geometric_of_lt_one hu0 hu1, tsum_geometric_of_lt_one hu0 hu1⟩
  | succ k ih =>
    obtain ⟨hs_k, hval_k⟩ := ih
    have hs_g : Summable (fun n : ℕ => u ^ n) := summable_geometric_of_lt_one hu0 hu1
    have hprod_s := hs_k.mul_of_nonneg hs_g
      (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _))
      (fun n => pow_nonneg hu0 _)
    have hsum_s : Summable (fun N : ℕ => ((k + 1 + N).choose (k + 1) : ℝ) * u ^ N) := by
      by_cases hu : u = 0
      · subst hu
        refine summable_of_ne_finset_zero (s := {0}) fun N hN => ?_
        have hN0 : N ≠ 0 := by simpa using hN
        simp [zero_pow hN0]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        let r : ℝ := (1 + u) / 2
        have hr0 : 0 ≤ r := by dsimp [r]; linarith
        have hr1 : r < 1 := by dsimp [r]; linarith
        obtain ⟨M, hM⟩ := exists_nat_gt ((2 * ((k : ℝ) + 1) * u) / (1 - u))
        let f : ℕ → ℝ := fun N => ((k + 1 + N).choose (k + 1) : ℝ) * u ^ N
        have hstep : ∀ n : ℕ, f (M + n) ≤ f M * r ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            have hrec : f (M + n + 1) =
                (((k + 1 + (M + n) + 1 : ℕ) : ℝ) / (((M + n) + 1 : ℕ) : ℝ) * u) * f (M + n) := by
              dsimp [f]
              have hch : (k + 1 + (M + n) + 1).choose (k + 1) * (M + n + 1) =
                  (k + 1 + (M + n) + 1) * (k + 1 + (M + n)).choose (k + 1) := by
                have hf1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ k + 1 + (M + n) + 1 by omega)
                have hf2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ k + 1 + (M + n) by omega)
                rw [show k + 1 + (M + n) + 1 - (k + 1) = M + n + 1 by omega] at hf1
                rw [show k + 1 + (M + n) - (k + 1) = M + n by omega] at hf2
                have hfac : (M + n + 1).factorial = (M + n + 1) * (M + n).factorial :=
                  Nat.factorial_succ _
                have hfac2 : (k + 1 + (M + n) + 1).factorial =
                    (k + 1 + (M + n) + 1) * (k + 1 + (M + n)).factorial :=
                  Nat.factorial_succ _
                have hpos : 0 < (k + 1).factorial * (M + n).factorial :=
                  mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
                refine Nat.eq_of_mul_eq_mul_right hpos ?_
                calc (k + 1 + (M + n) + 1).choose (k + 1) * (M + n + 1) *
                      ((k + 1).factorial * (M + n).factorial)
                    = (k + 1 + (M + n) + 1).choose (k + 1) * (k + 1).factorial *
                        ((M + n + 1) * (M + n).factorial) := by ring
                  _ = (k + 1 + (M + n) + 1).choose (k + 1) * (k + 1).factorial *
                        (M + n + 1).factorial := by rw [← hfac]
                  _ = (k + 1 + (M + n) + 1).factorial := hf1
                  _ = (k + 1 + (M + n) + 1) * (k + 1 + (M + n)).factorial := hfac2
                  _ = (k + 1 + (M + n) + 1) * ((k + 1 + (M + n)).choose (k + 1) *
                        (k + 1).factorial * (M + n).factorial) := by rw [hf2]
                  _ = (k + 1 + (M + n) + 1) * (k + 1 + (M + n)).choose (k + 1) *
                        ((k + 1).factorial * (M + n).factorial) := by ring
              have hchR : ((k + 1 + (M + n) + 1).choose (k + 1) : ℝ) * (((M + n + 1 : ℕ) : ℝ)) =
                  ((k + 1 + (M + n) + 1 : ℕ) : ℝ) * ((k + 1 + (M + n)).choose (k + 1) : ℝ) := by
                exact_mod_cast hch
              have hm0 : ((M + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [show M + n + 1 = (M + n) + 1 by omega, pow_succ]
              have hchR' : ((k + 1 + (M + n) + 1).choose (k + 1) : ℝ) =
                  ((k + 1 + (M + n) + 1 : ℕ) : ℝ) * ((k + 1 + (M + n)).choose (k + 1) : ℝ) /
                    ((M + n + 1 : ℕ) : ℝ) := by
                field_simp [hm0]
                exact hchR
              rw [show k + 1 + (M + n + 1) = k + 1 + (M + n) + 1 by omega, hchR']
              push_cast
              ring
            have hratio : ((k + 1 + (M + n) + 1 : ℕ) : ℝ) / (((M + n) + 1 : ℕ) : ℝ) * u ≤ r := by
              have hden_pos : (0 : ℝ) < ((M + n + 1 : ℕ) : ℝ) := by positivity
              rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
              have hMn : (M : ℝ) ≤ ((M + n + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : M ≤ M + n + 1)
              have h1u : 0 < 1 - u := by linarith
              have hM_mul : 2 * ((k : ℝ) + 1) * u < (1 - u) * M := by
                rw [mul_comm (1 - u) M]
                exact (div_lt_iff₀ h1u).mp hM
              dsimp [r]
              push_cast
              nlinarith
            have hf_nn : 0 ≤ f (M + n) := by
              dsimp [f]; positivity
            calc f (M + (n + 1)) = f (M + n + 1) := by ring_nf
              _ = (((k + 1 + (M + n) + 1 : ℕ) : ℝ) / (((M + n) + 1 : ℕ) : ℝ) * u) * f (M + n) := hrec
              _ ≤ r * f (M + n) := mul_le_mul_of_nonneg_right hratio hf_nn
              _ ≤ r * (f M * r ^ n) := mul_le_mul_of_nonneg_left ihn hr0
              _ = f M * r ^ (n + 1) := by rw [pow_succ]; ring
        have hmaj : Summable (fun n : ℕ => f M * r ^ n) :=
          (summable_geometric_of_lt_one hr0 hr1).mul_left (f M)
        have hshift : Summable (fun n : ℕ => f (M + n)) :=
          Summable.of_nonneg_of_le (fun n => by dsimp [f]; positivity) hstep hmaj
        have hshift' : Summable (fun n : ℕ => f (n + M)) := by
          simpa [add_comm] using hshift
        exact (summable_nat_add_iff M).mp hshift'
    have hcauchy : ∑' N : ℕ, ∑ m ∈ range (N + 1),
        (((k + m).choose k : ℝ) * u ^ m) * u ^ (N - m) =
        (∑' m : ℕ, ((k + m).choose k : ℝ) * u ^ m) * (∑' n : ℕ, u ^ n) :=
      (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_k.norm hs_g.norm).symm
    have heq_term : ∀ N : ℕ,
        (∑ m ∈ range (N + 1), (((k + m).choose k : ℝ) * u ^ m) * u ^ (N - m)) =
          ((k + 1 + N).choose (k + 1) : ℝ) * u ^ N := by
      intro N
      have h1 : ∀ m ∈ range (N + 1), (((k + m).choose k : ℝ) * u ^ m) * u ^ (N - m) =
          ((k + m).choose k : ℝ) * u ^ N := by
        intro m hm
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN]
      rw [sum_congr rfl h1, ← sum_mul, ← Nat.cast_sum, hockey_stick]
    simp_rw [heq_term] at hcauchy
    refine ⟨hsum_s, ?_⟩
    rw [hcauchy, hval_k, tsum_geometric_of_lt_one hu0 hu1]
    ring

lemma part1 (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    OMA.S_mo_453908.transform s a k =
      ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * k.choose j * OMA.S_mo_453908.scaledLower (s + j) a := by
  have hint : ∀ j ∈ range (k + 1),
      IntervalIntegrable (fun x : ℝ => (-1 : ℂ) ^ j * k.choose j *
        ((x : ℂ) ^ (s + (j : ℂ) - 1) * Complex.exp (I * a * x))) volume 0 1 := by
    intro j _
    have hsj : 0 < (s + (j : ℂ)).re := by simp; linarith
    exact (integrable_cpow_mul_cont hsj (fun x : ℝ => Complex.exp (I * a * x))
      (Continuous.continuousOn (by continuity))).const_mul _
  have hsum_int :
      ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * k.choose j * OMA.S_mo_453908.scaledLower (s + j) a =
        ∫ x : ℝ in 0..1, ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * k.choose j *
          ((x : ℂ) ^ (s + (j : ℂ) - 1) * Complex.exp (I * a * x)) := by
    rw [intervalIntegral.integral_finsetSum hint]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hsum_int]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  have hxI : x ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hx
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxI.1.ne'
  have hpow : (1 - (x : ℂ)) ^ k =
      ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * k.choose j * (x : ℂ) ^ j := by
    rw [show (1 - (x : ℂ)) = (-(x : ℂ)) + 1 by ring, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hpow, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hcp : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ j = (x : ℂ) ^ (s + (j : ℂ) - 1) := by
    have : s + (j : ℂ) - 1 = (s - 1) + (j : ℂ) := by ring
    rw [this, Complex.cpow_add _ _ hne, Complex.cpow_natCast]
  calc (x : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ j * (k.choose j : ℂ) * (x : ℂ) ^ j) *
        Complex.exp (I * a * x)
      = (-1 : ℂ) ^ j * (k.choose j : ℂ) *
          (((x : ℂ) ^ (s - 1) * (x : ℂ) ^ j) * Complex.exp (I * a * x)) := by ring
    _ = (-1 : ℂ) ^ j * (k.choose j : ℂ) *
          ((x : ℂ) ^ (s + (j : ℂ) - 1) * Complex.exp (I * a * x)) := by rw [hcp]

end OMA.P453908

section Solution
open Complex Finset MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  refine ⟨OMA.P453908.part1 s a k hs, ?_⟩
  intro ha
  let term : ℕ → ℝ → ℂ := fun m x =>
    ((-I * a) ^ m / (m.factorial : ℂ)) * ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (k + m))
  have hterm_int : ∀ m : ℕ, IntervalIntegrable (term m) volume 0 1 := fun m =>
    (OMA.P453908.integrable_cpow_mul_cont hs (fun x : ℝ => (1 - (x : ℂ)) ^ (k + m))
      (Continuous.continuousOn (by continuity))).const_mul _
  have hterm_val : ∀ m : ℕ, ∫ x : ℝ in 0..1, term m x =
      ((-I * a) ^ m / (m.factorial : ℂ)) *
        (((k + m).factorial : ℂ) / ∏ j ∈ range (k + m + 1), (s + (j : ℂ))) := fun m => by
    dsimp [term]
    rw [intervalIntegral.integral_const_mul, OMA.P453908.beta_integral (k + m) s hs]
  have hnorm_bound : ∀ m : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, ‖term m x‖ ≤
      (|a| ^ m / (m.factorial : ℝ)) * (1 / s.re) := by
    intro m
    have hr_int : IntegrableOn (fun x : ℝ => (|a| ^ m / (m.factorial : ℝ)) * x ^ (s.re - 1))
        (Set.Ioc 0 1) := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (show -1 < s.re - 1 by linarith)
        (a := 0) (b := 1)).const_mul (|a| ^ m / (m.factorial : ℝ))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
    have htm_int : IntegrableOn (fun x => ‖term m x‖) (Set.Ioc 0 1) :=
      ((hterm_int m).norm.1)
    have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖term m x‖ ≤ (|a| ^ m / (m.factorial : ℝ)) * x ^ (s.re - 1) := by
      intro x hx
      dsimp [term]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hx.1, norm_pow]
      have h1x : ‖1 - (x : ℂ)‖ ≤ 1 := by
        have hsub : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
        rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2])]
        linarith [hx.1]
      have hpow1 : ‖1 - (x : ℂ)‖ ^ (k + m) ≤ 1 := pow_le_one₀ (norm_nonneg _) h1x
      have hsub_re : (s - 1).re = s.re - 1 := by simp
      rw [hsub_re]
      calc (|a| ^ m / (m.factorial : ℝ)) * (x ^ (s.re - 1) * ‖1 - (x : ℂ)‖ ^ (k + m))
          ≤ (|a| ^ m / (m.factorial : ℝ)) * (x ^ (s.re - 1) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hx.1.le _)) (by positivity)
        _ = (|a| ^ m / (m.factorial : ℝ)) * x ^ (s.re - 1) := by ring
    have hint_le : ∫ x in Set.Ioc (0 : ℝ) 1, ‖term m x‖ ≤
        ∫ x in Set.Ioc (0 : ℝ) 1, (|a| ^ m / (m.factorial : ℝ)) * x ^ (s.re - 1) :=
      setIntegral_mono_on htm_int hr_int measurableSet_Ioc hpt
    have hr_val : ∫ x in Set.Ioc (0 : ℝ) 1, (|a| ^ m / (m.factorial : ℝ)) * x ^ (s.re - 1) =
        (|a| ^ m / (m.factorial : ℝ)) * (1 / s.re) := by
      have hcre : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (s.re - 1) = 1 / s.re := by
        have hc := congrArg Complex.reCLM (OMA.P453908.integral_cpow_unit (z := (s.re : ℂ)) (by simp [hs]))
        rw [intervalIntegral.integral_of_le zero_le_one,
          ← Complex.reCLM.integral_comp_comm ((OMA.P453908.cpow_integrable (z := (s.re : ℂ)) (by simp [hs])).1)] at hc
        have hre_eq : ∫ x in Set.Ioc (0 : ℝ) 1, Complex.reCLM ((x : ℂ) ^ ((s.re : ℂ) - 1)) =
            ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (s.re - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
          have hcast : ((s.re : ℂ) - 1) = ((s.re - 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, ← Complex.ofReal_cpow hx.1.le]
          simp
        rw [hre_eq] at hc
        simpa using hc
      rw [MeasureTheory.integral_const_mul, hcre, mul_comm]
    linarith
  have hsum_norm : Summable (fun m : ℕ => ∫ x in Set.uIoc (0 : ℝ) 1, ‖term m x‖) := by
    rw [Set.uIoc_of_le zero_le_one]
    have hmaj : Summable (fun m : ℕ => (|a| ^ m / (m.factorial : ℝ)) * (1 / s.re)) :=
      (Real.summable_pow_div_factorial |a|).mul_right (1 / s.re)
    exact Summable.of_nonneg_of_le
      (fun m => setIntegral_nonneg measurableSet_Ioc fun x _ => norm_nonneg _)
      hnorm_bound hmaj
  have htrans_eq : OMA.S_mo_453908.transform s a k =
      Complex.exp (I * a) * ∑' m : ℕ, ∫ x : ℝ in 0..1, term m x := by
    dsimp [OMA.S_mo_453908.transform]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hswap : ∫ x in Set.Ioc (0 : ℝ) 1, ∑' m : ℕ, term m x =
        ∑' m : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, term m x := by
      refine MeasureTheory.integral_tsum (fun m => (hterm_int m).1.aestronglyMeasurable) ?_
      have hle_enn : ∀ m : ℕ,
          ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖term m x‖ₑ ≤
            ENNReal.ofReal ((|a| ^ m / (m.factorial : ℝ)) * (1 / s.re)) := fun m => by
        rw [← ofReal_integral_norm_eq_lintegral_enorm ((hterm_int m).1)]
        exact ENNReal.ofReal_le_ofReal (hnorm_bound m)
      have hmaj : Summable (fun m : ℕ => (|a| ^ m / (m.factorial : ℝ)) * (1 / s.re)) :=
        (Real.summable_pow_div_factorial |a|).mul_right (1 / s.re)
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_enn) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hmaj]
      exact ENNReal.ofReal_lt_top
    have hswap01 : ∫ x in Set.Ioc (0 : ℝ) 1, ∑' m : ℕ, term m x =
        ∑' m : ℕ, ∫ x : ℝ in 0..1, term m x := by
      rw [hswap]
      refine tsum_congr fun m => (intervalIntegral.integral_of_le zero_le_one).symm
    rw [← hswap01, ← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    have hexp : Complex.exp (I * a * x) =
        Complex.exp (I * a) * Complex.exp ((-I * a) * (1 - (x : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hts : Complex.exp ((-I * a) * (1 - (x : ℂ))) =
        ∑' m : ℕ, ((-I * a) * (1 - (x : ℂ))) ^ m / (m.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      refine tsum_congr fun m => ?_
      ring
    calc (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k * Complex.exp (I * a * x)
        = Complex.exp (I * a) * ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
            ∑' m : ℕ, ((-I * a) * (1 - (x : ℂ))) ^ m / (m.factorial : ℂ)) := by
          rw [hexp, hts]; ring
      _ = Complex.exp (I * a) * ∑' m : ℕ, ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k) *
            (((-I * a) * (1 - (x : ℂ))) ^ m / (m.factorial : ℂ)) := by
          rw [← tsum_mul_left]
      _ = Complex.exp (I * a) * ∑' m : ℕ, term m x := by
          refine congrArg (Complex.exp (I * a) * ·) (tsum_congr fun m => ?_)
          dsimp [term]
          rw [mul_pow, pow_add]
          ring
  rw [htrans_eq, norm_mul, show ‖Complex.exp (I * a)‖ = 1 by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a, one_mul]
  have htsum_norms : ‖∑' m : ℕ, ∫ x : ℝ in 0..1, term m x‖ ≤
      ∑' m : ℕ, (|a| ^ m / (m.factorial : ℝ)) *
        (((k + m).factorial : ℝ) / ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖) := by
    have hs_int : Summable (fun m : ℕ => ‖∫ x : ℝ in 0..1, term m x‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsum_norm
      rw [intervalIntegral.integral_of_le zero_le_one, Set.uIoc_of_le zero_le_one]
      exact norm_integral_le_integral_norm _
    refine le_trans (norm_tsum_le_tsum_norm hs_int) ?_
    apply le_of_eq
    refine tsum_congr fun m => ?_
    rw [hterm_val m, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_div, Complex.norm_natCast,
      Complex.norm_prod]
  let u : ℝ := |a| / ‖s + (k : ℂ) + 1‖
  have hden_pos : 0 < ‖s + (k : ℂ) + 1‖ := by
    rw [norm_pos_iff]
    intro h0
    have hre : (s + (k : ℂ) + 1).re = 0 := by rw [h0]; simp
    simp at hre
    linarith
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg a) hden_pos.le
  have hu1 : u < 1 := (div_lt_one hden_pos).mpr ha
  obtain ⟨hnb_sum, hnb_val⟩ := OMA.P453908.neg_binom_tsum hu0 hu1 k
  let C : ℝ := (k.factorial : ℝ) / ∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖
  have hC_nn : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
  have hterm_le : ∀ m : ℕ,
      (|a| ^ m / (m.factorial : ℝ)) *
          (((k + m).factorial : ℝ) / ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖) ≤
        C * (((k + m).choose k : ℝ) * u ^ m) := by
    intro m
    have hprod_split : ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖ =
        (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) *
          (∏ r ∈ range m, ‖s + ((k + 1 + r : ℕ) : ℂ)‖) := by
      have h1 : k + m + 1 = (k + 1) + m := by omega
      rw [h1, prod_range_add]
    have hprod_ge : ‖s + (k : ℂ) + 1‖ ^ m ≤ ∏ r ∈ range m, ‖s + ((k + 1 + r : ℕ) : ℂ)‖ := by
      have h1 : ‖s + (k : ℂ) + 1‖ ^ m = ∏ _r ∈ range m, ‖s + (k : ℂ) + 1‖ := by
        rw [prod_const, card_range]
      rw [h1]
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => ?_
      have hsq : ‖s + (k : ℂ) + 1‖ ^ 2 ≤ ‖s + ((k + 1 + r : ℕ) : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.natCast_re, Complex.one_re,
          Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero]
        have hre_le : s.re + (k : ℝ) + 1 ≤ s.re + ((k + 1 + r : ℕ) : ℝ) := by
          push_cast; linarith [show (0 : ℝ) ≤ r by positivity]
        have hre_nn : 0 ≤ s.re + (k : ℝ) + 1 := by positivity
        nlinarith
      nlinarith [norm_nonneg (s + (k : ℂ) + 1), norm_nonneg (s + ((k + 1 + r : ℕ) : ℂ))]
    have hprod_pos0 : 0 < ∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖ := by
      refine prod_pos fun j _ => ?_
      rw [norm_pos_iff]
      intro h0
      have hre : (s + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp at hre
      linarith
    have hchoose : ((k + m).factorial : ℝ) / (m.factorial : ℝ) =
        (k.factorial : ℝ) * ((k + m).choose k : ℝ) := by
      have hmul : (k + m).choose k * k.factorial * m.factorial = (k + m).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + m by omega)
        simpa [Nat.add_sub_cancel_left, mul_assoc] using h
      have hmulR : ((k + m).choose k : ℝ) * k.factorial * m.factorial = (k + m).factorial := by
        exact_mod_cast hmul
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm0]
      linarith
    have hden_le : (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ m ≤
        ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖ := by
      rw [hprod_split]
      exact mul_le_mul_of_nonneg_left hprod_ge hprod_pos0.le
    calc (|a| ^ m / (m.factorial : ℝ)) *
          (((k + m).factorial : ℝ) / ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖)
        = (|a| ^ m * (((k + m).factorial : ℝ) / (m.factorial : ℝ))) /
            ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖ := by ring
      _ = (|a| ^ m * (k.factorial : ℝ) * ((k + m).choose k : ℝ)) /
            ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖ := by rw [hchoose]; ring
      _ ≤ (|a| ^ m * (k.factorial : ℝ) * ((k + m).choose k : ℝ)) /
            ((∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ m) :=
          div_le_div_of_nonneg_left (by positivity)
            (mul_pos hprod_pos0 (pow_pos hden_pos m)) hden_le
      _ = C * (((k + m).choose k : ℝ) * u ^ m) := by
            dsimp [C, u]
            rw [div_pow]
            have hpow0 : ‖s + (k : ℂ) + 1‖ ^ m ≠ 0 := (pow_pos hden_pos m).ne'
            have hpp0 : ∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖ ≠ 0 := hprod_pos0.ne'
            field_simp [hpow0, hpp0]
  have hsum_maj : Summable (fun m : ℕ => C * (((k + m).choose k : ℝ) * u ^ m)) :=
    hnb_sum.mul_left C
  have hsum_lhs : Summable (fun m : ℕ => (|a| ^ m / (m.factorial : ℝ)) *
      (((k + m).factorial : ℝ) / ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hsum_maj
  have hle_sum :
      ∑' m : ℕ, (|a| ^ m / (m.factorial : ℝ)) *
          (((k + m).factorial : ℝ) / ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖) ≤
        ∑' m : ℕ, C * (((k + m).choose k : ℝ) * u ^ m) :=
    Summable.tsum_le_tsum hterm_le hsum_lhs hsum_maj
  calc ‖∑' m : ℕ, ∫ x : ℝ in 0..1, term m x‖
      ≤ ∑' m : ℕ, (|a| ^ m / (m.factorial : ℝ)) *
          (((k + m).factorial : ℝ) / ∏ j ∈ range (k + m + 1), ‖s + (j : ℂ)‖) := htsum_norms
    _ ≤ ∑' m : ℕ, C * (((k + m).choose k : ℝ) * u ^ m) := hle_sum
    _ = C * ∑' m : ℕ, ((k + m).choose k : ℝ) * u ^ m := tsum_mul_left
    _ = C * (1 - u)⁻¹ ^ (k + 1) := by rw [hnb_val]
    _ = C / (1 - u) ^ (k + 1) := by
          rw [inv_pow]
          exact (div_eq_mul_inv C ((1 - u) ^ (k + 1))).symm

end Solution
