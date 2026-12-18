import OMAStatements.S_mo_489303
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open OMA.S_mo_489303 Complex Filter MeasureTheory Topology

/-!
### Section 1: Explicit Counterexample Phase Function and Critical Points
-/

private def fCounter (z : ℂ) : ℂ :=
  I * (z - I) ^ 4 + 2 * I * (z - I) ^ 2

private lemma fCounter_differentiable : Differentiable ℂ fCounter := by
  unfold fCounter
  fun_prop

private lemma hasDerivAt_fCounter (z : ℂ) :
    HasDerivAt fCounter (4 * I * (z - I) ^ 3 + 4 * I * (z - I)) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - I) 1 z :=
    (hasDerivAt_id z).sub_const I
  have h4 : HasDerivAt (fun w : ℂ => (w - I) ^ 4) (4 * (z - I) ^ 3) z := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_pow 4 (z - I)).comp z h1
  have h2 : HasDerivAt (fun w : ℂ => (w - I) ^ 2) (2 * (z - I) ^ 1) z := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_pow 2 (z - I)).comp z h1
  have hcomb : HasDerivAt (fun w : ℂ => I * (w - I) ^ 4 + 2 * I * (w - I) ^ 2)
      (I * (4 * (z - I) ^ 3) + 2 * I * (2 * (z - I) ^ 1)) z :=
    (h4.const_mul I).add (h2.const_mul (2 * I))
  have hval : I * (4 * (z - I) ^ 3) + 2 * I * (2 * (z - I) ^ 1) =
      4 * I * (z - I) ^ 3 + 4 * I * (z - I) := by ring
  rw [← hval]
  exact hcomb

private lemma deriv_fCounter (z : ℂ) :
    deriv fCounter z = 4 * I * (z - I) ^ 3 + 4 * I * (z - I) :=
  (hasDerivAt_fCounter z).deriv

private lemma deriv_deriv_fCounter (z : ℂ) :
    deriv (deriv fCounter) z = 12 * I * (z - I) ^ 2 + 4 * I := by
  have hfn : deriv fCounter = fun w : ℂ => 4 * I * (w - I) ^ 3 + 4 * I * (w - I) :=
    funext deriv_fCounter
  rw [hfn]
  have h1 : HasDerivAt (fun w : ℂ => w - I) 1 z :=
    (hasDerivAt_id z).sub_const I
  have h3 : HasDerivAt (fun w : ℂ => (w - I) ^ 3) (3 * (z - I) ^ 2) z := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_pow 3 (z - I)).comp z h1
  have hcomb : HasDerivAt (fun w : ℂ => 4 * I * (w - I) ^ 3 + 4 * I * (w - I))
      (4 * I * (3 * (z - I) ^ 2) + 4 * I * 1) z :=
    (h3.const_mul (4 * I)).add (h1.const_mul (4 * I))
  rw [hcomb.deriv]
  ring

private lemma deriv_fCounter_real_eq_zero (x : ℝ) (hx : deriv fCounter (x : ℂ) = 0) : x = 0 := by
  rw [deriv_fCounter] at hx
  have hfac : 4 * I * ((x : ℂ) - I) ^ 3 + 4 * I * ((x : ℂ) - I) =
      4 * I * ((x : ℂ) - I) * (x : ℂ) * ((x : ℂ) - 2 * I) := by
    ring_nf
    simp [I_sq]
    ring
  rw [hfac] at hx
  rcases mul_eq_zero.mp hx with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hI : (4 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
        exact absurd h1 hI
      · have him := congrArg Complex.im h2
        simp at him
    · exact_mod_cast h3
  · have him := congrArg Complex.im h4
    simp at him

private lemma mul_I_fCounter (z : ℂ) :
    I * fCounter z = -((z - I) ^ 4) - 2 * (z - I) ^ 2 := by
  unfold fCounter
  calc
    I * (I * (z - I) ^ 4 + 2 * I * (z - I) ^ 2)
        = (I * I) * (z - I) ^ 4 + 2 * (I * I) * (z - I) ^ 2 := by ring
    _ = -((z - I) ^ 4) - 2 * (z - I) ^ 2 := by rw [I_mul_I]; ring

private lemma mul_I_fCounter_shift (x : ℝ) :
    I * fCounter ((x : ℂ) + (1 : ℝ) * I) = ((-(x ^ 4) - 2 * x ^ 2 : ℝ) : ℂ) := by
  rw [mul_I_fCounter]
  have hsub : (x : ℂ) + (1 : ℝ) * I - I = (x : ℂ) := by simp
  rw [hsub]
  push_cast
  ring

private lemma mul_I_fCounter_zero : I * fCounter (0 : ℂ) = 1 := by
  rw [mul_I_fCounter]
  have hsq : (-I : ℂ) ^ 2 = -1 := by simp [I_sq]
  have h4 : (-I : ℂ) ^ 4 = 1 := by
    calc
      (-I : ℂ) ^ 4 = ((-I : ℂ) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [hsq]
      _ = 1 := by ring
  simp [hsq, h4]
  ring

private lemma isSteepestDescentLine_fCounter : IsSteepestDescentLine fCounter 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_fCounter]
    simp
  · intro x
    rw [mul_I_fCounter_shift, mul_I_fCounter_shift]
    simp only [ofReal_im]
  · intro x hx
    rw [mul_I_fCounter_shift, mul_I_fCounter_shift]
    simp only [ofReal_re]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hx4 : 0 ≤ x ^ 4 := by positivity
    linarith

/-!
### Section 2: Strip Decay Estimate and Integrability
-/

private lemma re_mul_I_fCounter_le (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (I * fCounter ((x : ℂ) + (y : ℂ) * I)).re ≤ 10 - x ^ 2 := by
  rw [mul_I_fCounter]
  set t : ℝ := y - 1
  have hsub : (x : ℂ) + (y : ℂ) * I - I = (x : ℂ) + (t : ℂ) * I := by
    simp [t]
    ring
  rw [hsub]
  have hre :
      (-(((x : ℂ) + (t : ℂ) * I) ^ 4) - 2 * ((x : ℂ) + (t : ℂ) * I) ^ 2).re =
        -x ^ 4 + 6 * x ^ 2 * t ^ 2 - t ^ 4 - 2 * x ^ 2 + 2 * t ^ 2 := by
    have hpow2 : ((x : ℂ) + (t : ℂ) * I) ^ 2 =
        ((x ^ 2 - t ^ 2 : ℝ) : ℂ) + ((2 * x * t : ℝ) : ℂ) * I := by
      push_cast
      linear_combination t ^ 2 * I_sq
    have hpow4 : ((x : ℂ) + (t : ℂ) * I) ^ 4 =
        ((x ^ 4 - 6 * x ^ 2 * t ^ 2 + t ^ 4 : ℝ) : ℂ) +
          ((4 * x ^ 3 * t - 4 * x * t ^ 3 : ℝ) : ℂ) * I := by
      calc
        ((x : ℂ) + (t : ℂ) * I) ^ 4 = (((x : ℂ) + (t : ℂ) * I) ^ 2) ^ 2 := by ring
        _ = (((x ^ 2 - t ^ 2 : ℝ) : ℂ) + ((2 * x * t : ℝ) : ℂ) * I) ^ 2 := by rw [hpow2]
        _ = ((x ^ 4 - 6 * x ^ 2 * t ^ 2 + t ^ 4 : ℝ) : ℂ) +
              ((4 * x ^ 3 * t - 4 * x * t ^ 3 : ℝ) : ℂ) * I := by
          push_cast
          linear_combination (4 * x ^ 2 * t ^ 2) * I_sq
    rw [hpow4, hpow2]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre]
  have ht2 : t ^ 2 ≤ 1 := by
    have ht_lo : -1 ≤ t := by linarith
    have ht_hi : t ≤ 0 := by linarith
    nlinarith
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hpoly : 0 ≤ (x ^ 2 - 5 / 2) ^ 2 := sq_nonneg _
  nlinarith

private lemma norm_exp_fCounter_le (n x y : ℝ) (hn : 0 < n) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖Complex.exp (I * (n : ℂ) * fCounter ((x : ℂ) + (y : ℂ) * I))‖ ≤
      Real.exp (10 * n) * Real.exp (-n * x ^ 2) := by
  rw [Complex.norm_exp]
  have harg : (I * (n : ℂ) * fCounter ((x : ℂ) + (y : ℂ) * I)).re =
      n * (I * fCounter ((x : ℂ) + (y : ℂ) * I)).re := by
    have heq : I * (n : ℂ) * fCounter ((x : ℂ) + (y : ℂ) * I) =
        (n : ℂ) * (I * fCounter ((x : ℂ) + (y : ℂ) * I)) := by ring
    rw [heq]
    simp
  rw [harg, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle := re_mul_I_fCounter_le x y hy0 hy1
  nlinarith

private lemma integrable_exp_fCounter (n : ℝ) (hn : 0 < n) :
    Integrable (fun x : ℝ => Complex.exp (I * (n : ℂ) * fCounter (x : ℂ))) := by
  have hdom : Integrable (fun x : ℝ => Real.exp (10 * n) * Real.exp (-n * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hn).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (Complex.continuous_exp.comp
      ((continuous_const.mul (fCounter_differentiable.continuous.comp Complex.continuous_ofReal)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have h0 := norm_exp_fCounter_le n x 0 hn le_rfl zero_le_one
    simpa using h0

private lemma integrable_exp_fCounter_shift (n : ℝ) (hn : 0 < n) :
    Integrable (fun x : ℝ => Complex.exp (I * (n : ℂ) * fCounter ((x : ℂ) + (1 : ℝ) * I))) := by
  have hdom : Integrable (fun x : ℝ => Real.exp (10 * n) * Real.exp (-n * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hn).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul
        (fCounter_differentiable.continuous.comp
          (Complex.continuous_ofReal.add continuous_const)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    exact norm_exp_fCounter_le n x 1 hn zero_le_one le_rfl

/-!
### Section 3: Exact Cauchy Contour Deformation
-/

private lemma integral_fCounter_eq_shift (n : ℝ) (hn : 0 < n) :
    (∫ x : ℝ, Complex.exp (I * (n : ℂ) * fCounter (x : ℂ))) =
      ∫ x : ℝ, Complex.exp (I * (n : ℂ) * fCounter ((x : ℂ) + (1 : ℝ) * I)) := by
  let g : ℂ → ℂ := fun z => Complex.exp (I * (n : ℂ) * fCounter z)
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.comp (fCounter_differentiable.const_mul (I * (n : ℂ)))
  have hrect : ∀ R : ℝ,
      (∫ x : ℝ in (-R)..R, g (x : ℂ)) -
        (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (1 : ℝ) * I)) +
        I • (∫ y : ℝ in (0 : ℝ)..1, g ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..1, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
    intro R
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (-R : ℂ) ((R : ℂ) + I)
      hg_diff.differentiableOn
    simpa [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_neg] using hc
  have hbot : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, g (x : ℂ)) atTop
      (nhds (∫ x : ℝ, g (x : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (integrable_exp_fCounter n hn)
      tendsto_neg_atTop_atBot tendsto_id
  have htop : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, g ((x : ℂ) + (1 : ℝ) * I)) atTop
      (nhds (∫ x : ℝ, g ((x : ℂ) + (1 : ℝ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (integrable_exp_fCounter_shift n hn)
      tendsto_neg_atTop_atBot tendsto_id
  have hdecay : Tendsto (fun R : ℝ => Real.exp (10 * n) * Real.exp (-n * R ^ 2)) atTop (nhds 0) := by
    have hsq : Tendsto (fun R : ℝ => -n * R ^ 2) atTop atBot := by
      have hR2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg : Tendsto (fun t : ℝ => -n * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact hneg.comp hR2
    have hexp : Tendsto (fun R : ℝ => Real.exp (-n * R ^ 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa using hexp.const_mul (Real.exp (10 * n))
  have hright : Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..1, g ((R : ℂ) + (y : ℂ) * I))
      atTop (nhds 0) := by
    refine squeeze_zero_norm (fun R => ?_) hdecay
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => g ((R : ℂ) + (y : ℂ) * I)) (a := (0 : ℝ)) (b := (1 : ℝ))
      (C := Real.exp (10 * n) * Real.exp (-n * R ^ 2))
      (fun y hy => by
        rw [Set.uIoc_of_le zero_le_one] at hy
        exact norm_exp_fCounter_le n R y hn (le_of_lt hy.1) hy.2)
    simpa using hle
  have hleft : Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..1, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (nhds 0) := by
    refine squeeze_zero_norm (fun R => ?_) hdecay
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => g (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (a := (0 : ℝ)) (b := (1 : ℝ))
      (C := Real.exp (10 * n) * Real.exp (-n * R ^ 2))
      (fun y hy => by
        rw [Set.uIoc_of_le zero_le_one] at hy
        have hb := norm_exp_fCounter_le n (-R) y hn (le_of_lt hy.1) hy.2
        simpa [neg_sq] using hb)
    simpa using hle
  have hlim : Tendsto
      (fun R : ℝ =>
        (∫ x : ℝ in (-R)..R, g (x : ℂ)) -
          (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (1 : ℝ) * I)) +
          I • (∫ y : ℝ in (0 : ℝ)..1, g ((R : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (0 : ℝ)..1, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop
      (nhds ((∫ x : ℝ, g (x : ℂ)) - (∫ x : ℝ, g ((x : ℂ) + (1 : ℝ) * I)) +
        I • (0 : ℂ) - I • (0 : ℂ))) :=
    ((hbot.sub htop).add (hright.const_smul I)).sub (hleft.const_smul I)
  have hzero : Tendsto
      (fun R : ℝ =>
        (∫ x : ℝ in (-R)..R, g (x : ℂ)) -
          (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (1 : ℝ) * I)) +
          I • (∫ y : ℝ in (0 : ℝ)..1, g ((R : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (0 : ℝ)..1, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (nhds 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  simp only [smul_zero, add_zero, sub_zero] at heq
  exact sub_eq_zero.mp heq

/-!
### Section 4: Exact Off-Contour Saddle Asymptotics and On-Contour Non-Dominance
-/

private lemma integral_fCounter_shift_eq_real (n : ℝ) :
    (∫ x : ℝ, Complex.exp (I * (n : ℂ) * fCounter ((x : ℂ) + (1 : ℝ) * I))) =
      ((∫ x : ℝ, Real.exp (-n * x ^ 4 - 2 * n * x ^ 2) : ℝ) : ℂ) := by
  have hpt : ∀ x : ℝ,
      Complex.exp (I * (n : ℂ) * fCounter ((x : ℂ) + (1 : ℝ) * I)) =
        ((Real.exp (-n * x ^ 4 - 2 * n * x ^ 2) : ℝ) : ℂ) := by
    intro x
    have hmul : I * (n : ℂ) * fCounter ((x : ℂ) + (1 : ℝ) * I) =
        (n : ℂ) * (I * fCounter ((x : ℂ) + (1 : ℝ) * I)) := by ring
    rw [hmul, mul_I_fCounter_shift, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2
    ring
  simp_rw [hpt]
  exact integral_ofReal

private lemma rescaled_real_integral_eq (n : ℝ) (hn : 0 < n) :
    Real.sqrt n * (∫ x : ℝ, Real.exp (-n * x ^ 4 - 2 * n * x ^ 2)) =
      ∫ u : ℝ, Real.exp (-(u ^ 4 / n) - 2 * u ^ 2) := by
  set s : ℝ := Real.sqrt n
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn
  have hs_sq : s ^ 2 = n := Real.sq_sqrt (le_of_lt hn)
  have hcomp := Measure.integral_comp_div
    (fun x : ℝ => Real.exp (-n * x ^ 4 - 2 * n * x ^ 2)) s
  have habs : |s| = s := abs_of_pos hs_pos
  rw [habs, smul_eq_mul] at hcomp
  rw [← hcomp]
  congr 1
  ext u
  congr 1
  have h4 : n * (u / s) ^ 4 = u ^ 4 / n := by
    rw [div_pow]
    have hs4 : s ^ 4 = n ^ 2 := by
      calc
        s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = n ^ 2 := by rw [hs_sq]
    rw [hs4]
    field_simp [ne_of_gt hn]
  have h2 : 2 * n * (u / s) ^ 2 = 2 * u ^ 2 := by
    rw [div_pow, hs_sq]
    field_simp [ne_of_gt hn]
  linarith

private lemma tendsto_rescaled_fCounter :
    Tendsto
      (fun n : ℝ =>
        ((Real.sqrt n : ℝ) : ℂ) *
          Complex.exp (-(n : ℂ) * (I * fCounter ((0 : ℝ) + (1 : ℝ) * I))) *
          (∫ x : ℝ, Complex.exp (I * (n : ℂ) * fCounter (x : ℂ))))
      atTop (nhds ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ)) := by
  have hdom_int : Integrable (fun u : ℝ => Real.exp (-2 * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hdct : Tendsto (fun n : ℝ => ∫ u : ℝ, Real.exp (-(u ^ 4 / n) - 2 * u ^ 2))
      atTop (nhds (∫ u : ℝ, Real.exp (-2 * u ^ 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => Real.exp (-2 * u ^ 2)) ?_ ?_ hdom_int ?_
    · exact Filter.Eventually.of_forall fun n =>
        (Real.continuous_exp.comp
          (((continuous_pow 4).div_const n).neg.sub
            (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with n hn
      refine Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hpos : 0 ≤ u ^ 4 / n := div_nonneg (by positivity) (le_of_lt hn)
      linarith
    · refine Filter.Eventually.of_forall fun u => ?_
      have hdiv : Tendsto (fun n : ℝ => u ^ 4 / n) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub : Tendsto (fun n : ℝ => -(u ^ 4 / n) - 2 * u ^ 2) atTop
          (nhds (-2 * u ^ 2)) := by
        simpa using hdiv.neg.sub (tendsto_const_nhds (x := 2 * u ^ 2))
      exact (Real.continuous_exp.tendsto (-2 * u ^ 2)).comp hsub
  have hgauss : (∫ u : ℝ, Real.exp (-2 * u ^ 2)) = Real.sqrt (Real.pi / 2) :=
    integral_gaussian 2
  rw [hgauss] at hdct
  have hcomplex : Tendsto
      (fun n : ℝ => ((∫ u : ℝ, Real.exp (-(u ^ 4 / n) - 2 * u ^ 2) : ℝ) : ℂ))
      atTop (nhds ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hdct
  refine hcomplex.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with n hn
  have hval0 : I * fCounter ((0 : ℝ) + (1 : ℝ) * I) = 0 := by
    rw [mul_I_fCounter_shift]
    simp
  rw [hval0, mul_zero, Complex.exp_zero, mul_one,
    integral_fCounter_eq_shift n hn, integral_fCounter_shift_eq_real n,
    ← Complex.ofReal_mul, rescaled_real_integral_eq n hn]

private lemma tendsto_on_contour_saddle_zero :
    Tendsto
      (fun n : ℝ =>
        Complex.exp (-(n : ℂ) * (I * fCounter (0 : ℂ))) *
          (∫ x : ℝ, Complex.exp (I * (n : ℂ) * fCounter (x : ℂ))))
      atTop (nhds 0) := by
  have hbound : Tendsto (fun n : ℝ => Real.exp (-n) * Real.sqrt (Real.pi / 2)) atTop (nhds 0) := by
    have hexp : Tendsto (fun n : ℝ => Real.exp (-n)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using hexp.mul_const (Real.sqrt (Real.pi / 2))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  rw [mul_I_fCounter_zero, mul_one, integral_fCounter_eq_shift n hn_pos,
    integral_fCounter_shift_eq_real n, norm_mul, Complex.norm_exp, Complex.norm_real]
  have hre : (-(n : ℂ)).re = -n := by simp
  rw [hre, Real.norm_eq_abs]
  have hint_nonneg : 0 ≤ ∫ x : ℝ, Real.exp (-n * x ^ 4 - 2 * n * x ^ 2) :=
    MeasureTheory.integral_nonneg fun x => le_of_lt (Real.exp_pos _)
  rw [abs_of_nonneg hint_nonneg]
  have hint_le : (∫ x : ℝ, Real.exp (-n * x ^ 4 - 2 * n * x ^ 2)) ≤
      ∫ x : ℝ, Real.exp (-(2 * n) * x ^ 2) := by
    refine MeasureTheory.integral_mono ?_ ?_ fun x => ?_
    · have hdom : Integrable (fun x : ℝ => Real.exp (-(2 * n) * x ^ 2)) :=
        integrable_exp_neg_mul_sq (by linarith)
      refine hdom.mono' ?_ ?_
      · exact (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_pow 4)).sub
            (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have h4 : 0 ≤ n * x ^ 4 := by positivity
        linarith
    · exact integrable_exp_neg_mul_sq (by linarith)
    · apply Real.exp_le_exp.mpr
      have h4 : 0 ≤ n * x ^ 4 := by positivity
      linarith
  have hgauss_le : (∫ x : ℝ, Real.exp (-(2 * n) * x ^ 2)) ≤ Real.sqrt (Real.pi / 2) := by
    rw [integral_gaussian (2 * n)]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left (le_trans hint_le hgauss_le) (le_of_lt (Real.exp_pos _))

/-!
### Section 5: Laplace Baseline (`f₀(z) = i * z ^ 2`)
-/

private lemma laplace_baseline :
    IsSteepestDescentLine (fun z : ℂ => I * z ^ 2) 0 0 ∧
      ∀ n : ℝ, 0 < n →
        (∫ x : ℝ, Complex.exp (I * (n : ℂ) * (I * (x : ℂ) ^ 2))) =
          ((Real.sqrt (Real.pi / n) : ℝ) : ℂ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hd : HasDerivAt (fun z : ℂ => I * z ^ 2) (I * (2 * (0 : ℂ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).const_mul I
    rw [show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 0 by simp, hd.deriv]
    simp
  · intro x
    have hmul : I * (I * ((x : ℂ) + (0 : ℝ) * I) ^ 2) = ((-(x ^ 2) : ℝ) : ℂ) := by
      simp only [ofReal_zero, zero_mul, add_zero]
      calc
        I * (I * (x : ℂ) ^ 2) = (I * I) * (x : ℂ) ^ 2 := by ring
        _ = ((-(x ^ 2) : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
    rw [hmul]
    simp only [ofReal_im, ofReal_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_im]
  · intro x hx
    have hmul : I * (I * ((x : ℂ) + (0 : ℝ) * I) ^ 2) = ((-(x ^ 2) : ℝ) : ℂ) := by
      simp only [ofReal_zero, zero_mul, add_zero]
      calc
        I * (I * (x : ℂ) ^ 2) = (I * I) * (x : ℂ) ^ 2 := by ring
        _ = ((-(x ^ 2) : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
    rw [hmul]
    simp only [ofReal_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_re, ofReal_re]
    linarith [sq_pos_of_ne_zero hx]
  · intro n _
    have hpt : ∀ x : ℝ,
        Complex.exp (I * (n : ℂ) * (I * (x : ℂ) ^ 2)) =
          ((Real.exp (-n * x ^ 2) : ℝ) : ℂ) := by
      intro x
      have harg : I * (n : ℂ) * (I * (x : ℂ) ^ 2) = (((-n * x ^ 2) : ℝ) : ℂ) := by
        calc
          I * (n : ℂ) * (I * (x : ℂ) ^ 2) = (I * I) * (n : ℂ) * (x : ℂ) ^ 2 := by ring
          _ = (((-n * x ^ 2) : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
      rw [harg, Complex.ofReal_exp]
    simp_rw [hpt]
    have hint : (∫ x : ℝ, ((Real.exp (-n * x ^ 2) : ℝ) : ℂ)) =
        ((∫ x : ℝ, Real.exp (-n * x ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [hint, integral_gaussian n]

/-!
### Section 6: Assembly of `OMA.solution`
-/

theorem OMA.solution : type_of% @OMA.S_mo_489303.main := by
  refine ⟨⟨fCounter, fCounter_differentiable, ?_, ?_⟩, laplace_baseline⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [deriv_fCounter]
      simp only [ofReal_zero]
      have hsq : (-I : ℂ) ^ 2 = -1 := by simp [I_sq]
      calc
        4 * I * ((0 : ℂ) - I) ^ 3 + 4 * I * ((0 : ℂ) - I)
            = 4 * I * (-I) * ((-I) ^ 2 + 1) := by ring
        _ = 0 := by rw [hsq]; ring
    · rw [deriv_deriv_fCounter]
      simp only [ofReal_zero]
      have hval : 12 * I * ((0 : ℂ) - I) ^ 2 + 4 * I = -8 * I := by
        have hsq : (-I : ℂ) ^ 2 = -1 := by simp [I_sq]
        calc
          12 * I * ((0 : ℂ) - I) ^ 2 + 4 * I = 12 * I * (-I) ^ 2 + 4 * I := by ring
          _ = -8 * I := by rw [hsq]; ring
      rw [hval]
      exact mul_ne_zero (by norm_num) I_ne_zero
  · refine ⟨0, 1, one_ne_zero, ?_, isSteepestDescentLine_fCounter, ?_,
      tendsto_rescaled_fCounter, ?_⟩
    · rw [deriv_deriv_fCounter]
      have hval : 12 * I * (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I - I) ^ 2 + 4 * I = 4 * I := by
        simp
      rw [hval]
      exact mul_ne_zero (by norm_num) I_ne_zero
    · intro n hn
      exact ⟨integrable_exp_fCounter n hn, integral_fCounter_eq_shift n hn⟩
    · intro x₀ hx₀
      have hx0 : x₀ = 0 := deriv_fCounter_real_eq_zero x₀ hx₀
      subst hx0
      refine ⟨?_, ?_⟩
      · rw [mul_I_fCounter_shift]
        simp only [ofReal_zero]
        rw [mul_I_fCounter_zero]
        simp
      · simpa using tendsto_on_contour_saddle_zero
