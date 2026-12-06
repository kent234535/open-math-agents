import OMAStatements.S_mo_483191
import Mathlib

/-!
# Proof of mo-483191

For an even continuous integrable function `f : ℝ → ℝ` with integrable Fourier transform
`F = 𝓕 (fun y => (f y : ℂ))`:

1. Conjugate symmetry of the Fourier kernel together with evenness of `f` gives `star (F t) = F t`
   and `F (-t) = F t`, so `(F t).im = 0` everywhere and `Fr t := (F t).re` is even and integrable.
2. By Fourier inversion at `0`, `∫ t, Fr t = f 0`. Evenness of `Fr` yields
   `∫ t in Iic 0, Fr t = f 0 / 2`.
3. Splitting `Iic x` at `0` (and reflecting `(-x)..0` to `0..x` for `x < 0`) expresses
   `∫ t in Iic x, Fr t` for `±x` (`x ≥ 0`) as `f 0 / 2 ± ∫ t in 0..x, Fr t`. Thus global
   nonnegativity of all cumulative integrals holds iff `|∫ t in 0..x, Fr t| ≤ f 0 / 2` for all
   `x ≥ 0`.
4. By Fubini's theorem on `Ioc 0 x × ℝ` and the fundamental theorem of calculus,
   `∫ t in 0..x, Fr t = ∫ y, f y * sineKernel x y` for every `x ≥ 0`.
-/

open MeasureTheory Set
open scoped FourierTransform

namespace OMA_mo_483191

private lemma integrable_exp_mul (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_int : Integrable f)
    (t : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)) := by
  refine hf_int.norm.mono' ?_ (.of_forall fun y => ?_)
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp hf_cont)).aestronglyMeasurable
  · exact le_of_eq (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])

private lemma fourier_im_zero_and_even (f : ℝ → ℝ) (hf_even : Function.Even f)
    (hf_cont : Continuous f) (hf_int : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).im = 0 ∧
      𝓕 (fun y => (f y : ℂ)) (-t) = 𝓕 (fun y => (f y : ℂ)) t := by
  have hint := integrable_exp_mul f hf_cont hf_int t
  have hconj : star (𝓕 (fun y => (f y : ℂ)) t) = 𝓕 (fun y => (f y : ℂ)) t := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    change star (∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)) = _
    have hstar : star (∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)) =
        ∫ y : ℝ, star (Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)) := by
      simpa using hcomm.symm
    rw [hstar]
    have hsimp :
        (fun y : ℝ => star (Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ))) =
          fun y : ℝ => Complex.exp (↑(-2 * Real.pi * (-y) * t) * Complex.I) * (f (-y) : ℂ) := by
      ext y
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, hf_even y]
      congr 1
      congr 1
      push_cast
      ring
    rw [hsimp]
    simpa [smul_eq_mul] using
      integral_neg_eq_self
        (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)) volume
  have him : (𝓕 (fun y => (f y : ℂ)) t).im = 0 := by
    have := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  have hev : 𝓕 (fun y => (f y : ℂ)) (-t) = 𝓕 (fun y => (f y : ℂ)) t := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    have hneg :
        (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * (-t)) * Complex.I) • (f y : ℂ)) =
          fun y : ℝ => Complex.exp (↑(-2 * Real.pi * (-y) * t) * Complex.I) • (f (-y) : ℂ) := by
      ext y
      rw [hf_even y]
      ring_nf
    rw [hneg]
    exact integral_neg_eq_self
      (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) • (f y : ℂ)) volume
  exact ⟨him, hev⟩

private lemma integral_Iic_zero_eq_half (f : ℝ → ℝ) (hf_even : Function.Even f)
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hF_int : Integrable (𝓕 (fun y => (f y : ℂ)))) :
    ∫ t in Iic (0 : ℝ), (𝓕 (fun y => (f y : ℂ)) t).re = f 0 / 2 := by
  let F := 𝓕 (fun y => (f y : ℂ))
  let Fr : ℝ → ℝ := fun t => (F t).re
  have hFr_int : Integrable Fr := Complex.reCLM.integrable_comp hF_int
  have hFr_even : ∀ t : ℝ, Fr (-t) = Fr t := fun t => by
    have hev := (fourier_im_zero_and_even f hf_even hf_cont hf_int t).2
    simp [Fr, F, hev]
  have hfℂ_int : Integrable (fun y => (f y : ℂ)) := Complex.ofRealCLM.integrable_comp hf_int
  have hinv : 𝓕⁻ F 0 = (f 0 : ℂ) :=
    hfℂ_int.fourierInv_fourier_eq hF_int (Complex.continuous_ofReal.comp hf_cont).continuousAt
  rw [Real.fourierInv_eq] at hinv
  have hinv_univ : ∫ t : ℝ, F t = (f 0 : ℂ) := by
    simpa using hinv
  have hre_univ : ∫ t : ℝ, Fr t = f 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm hF_int
    change ∫ t : ℝ, (F t).re = (∫ t : ℝ, F t).re at hcomm
    rw [hcomm, hinv_univ, Complex.ofReal_re]
  have hsplit : ∫ t : ℝ, Fr t = (∫ t in Iic (0 : ℝ), Fr t) + ∫ t in Ioi (0 : ℝ), Fr t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hFr_int.integrableOn hFr_int.integrableOn
  have hsymm : ∫ t in Ioi (0 : ℝ), Fr t = ∫ t in Iic (0 : ℝ), Fr t := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self ((Ioi (0 : ℝ)).indicator Fr) volume]
    have hind : (fun t : ℝ => (Ioi (0 : ℝ)).indicator Fr (-t)) =
        (Iio (0 : ℝ)).indicator Fr := by
      ext t
      by_cases ht : t < 0
      · have ht' : 0 < -t := by linarith
        simp [Set.indicator_of_mem, ht, ht', hFr_even t]
      · have ht' : ¬ (0 < -t) := by linarith
        simp [Set.indicator_of_notMem, ht, ht']
    rw [hind, integral_indicator measurableSet_Iio]
    exact setIntegral_congr_set Iio_ae_eq_Iic
  linarith

private lemma intervalIntegral_cos_eq_sineKernel (x y : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.cos (2 * Real.pi * y * t) = OMA.S_mo_483191.sineKernel x y := by
  by_cases hy : y = 0
  · simp [hy, OMA.S_mo_483191.sineKernel]
  · let c : ℝ := 2 * Real.pi * y
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
    let G : ℝ → ℝ := fun t => Real.sin (c * t) / c
    have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt G (Real.cos (2 * Real.pi * y * t)) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      have hd2 : HasDerivAt (fun s : ℝ => Real.sin (c * s)) (Real.cos (c * t) * c) t :=
        (Real.hasDerivAt_sin (c * t)).comp t hd1
      have hd3 := hd2.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at hd3
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * y * t)) volume 0 x :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [G, c, hy, OMA.S_mo_483191.sineKernel, mul_comm]

private lemma intervalIntegral_fourier_eq_sineKernel (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_int : Integrable f) (hF_int : Integrable (𝓕 (fun y => (f y : ℂ))))
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (𝓕 (fun y => (f y : ℂ)) t).re =
      ∫ y : ℝ, f y * OMA.S_mo_483191.sineKernel x y := by
  let F := 𝓕 (fun y => (f y : ℂ))
  have hre : ∫ t in (0 : ℝ)..x, (F t).re = (∫ t in (0 : ℝ)..x, F t).re := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hF_int.intervalIntegrable (a := 0) (b := x))
    change ∫ t in (0 : ℝ)..x, (F t).re = (∫ t in (0 : ℝ)..x, F t).re at hcomm
    exact hcomm
  rw [hre, intervalIntegral.integral_of_le hx]
  let φ : ℝ → ℝ → ℂ :=
    fun t y => Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)
  have hFourier : (∫ t in Ioc 0 x, F t) = ∫ t in Ioc 0 x, ∫ y : ℝ, φ t y := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp [F, φ, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [hFourier]
  let μx : Measure ℝ := volume.restrict (Ioc 0 x)
  have : IsFiniteMeasure μx := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hprod_int : Integrable (Function.uncurry φ) (μx.prod volume) := by
    rw [integrable_prod_iff]
    · constructor
      · exact .of_forall fun t => integrable_exp_mul f hf_cont hf_int t
      · have hconst_fn :
            (fun t : ℝ => ∫ y : ℝ, ‖Function.uncurry φ (t, y)‖) =
              fun _ : ℝ => ∫ y : ℝ, ‖f y‖ := by
          ext t
          congr 1
          ext y
          change ‖Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)‖ = ‖f y‖
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
        rw [hconst_fn]
        exact integrable_const _
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_snd).mul continuous_fst)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp (hf_cont.comp continuous_snd))).aestronglyMeasurable
  rw [integral_integral_swap hprod_int]
  have hinner :
      (fun y : ℝ => ∫ t in Ioc 0 x, φ t y) =
        fun y : ℝ =>
          (∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) * (f y : ℂ) := by
    ext y
    simp only [φ]
    rw [integral_mul_const, intervalIntegral.integral_of_le hx]
  rw [hinner]
  have houter_int :
      Integrable (fun y : ℝ =>
        (∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) * (f y : ℂ)) := by
    refine (hf_int.norm.const_mul x).mono' ?_ (.of_forall fun y => ?_)
    · have hcont_un : Continuous (Function.uncurry fun y t : ℝ =>
          Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_fst).mul continuous_snd)).mul continuous_const)
      have hcont : Continuous (fun y : ℝ =>
          ∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_un 0 x
      exact (hcont.mul (Complex.continuous_ofReal.comp hf_cont)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f y))
      calc
        ‖∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)‖
          ≤ ∫ t in (0 : ℝ)..x, ‖Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
        _ = ∫ _t in (0 : ℝ)..x, (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [Complex.norm_exp_ofReal_mul_I]
        _ = x := by simp
  have hre_outer := Complex.reCLM.integral_comp_comm houter_int
  change ∫ y : ℝ,
      ((∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) * (f y : ℂ)).re =
    (∫ y : ℝ,
      (∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) * (f y : ℂ)).re
    at hre_outer
  rw [← hre_outer]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change ((∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) * (f y : ℂ)).re =
    f y * OMA.S_mo_483191.sineKernel x y
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  congr 1
  have hint_exp : IntervalIntegrable
      (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)) volume 0 x :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).intervalIntegrable 0 x
  have hre_exp := Complex.reCLM.intervalIntegral_comp_comm hint_exp
  change ∫ t in (0 : ℝ)..x, (Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)).re =
    (∫ t in (0 : ℝ)..x, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)).re at hre_exp
  rw [← hre_exp]
  have hcos : (fun t : ℝ => (Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I)).re) =
      fun t : ℝ => Real.cos (2 * Real.pi * y * t) := by
    ext t
    rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
    congr 1
    ring
  rw [hcos, intervalIntegral_cos_eq_sineKernel]

end OMA_mo_483191

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f hf_even hf_cont hf_int hF_int
  let F := 𝓕 (fun y => (f y : ℂ))
  let Fr : ℝ → ℝ := fun t => (F t).re
  have hImEven : ∀ t : ℝ, (F t).im = 0 ∧ F (-t) = F t :=
    fun t => OMA_mo_483191.fourier_im_zero_and_even f hf_even hf_cont hf_int t
  refine ⟨fun t => (hImEven t).1, ?_⟩
  have hFr_int : Integrable Fr := Complex.reCLM.integrable_comp hF_int
  have hFr_even : ∀ t : ℝ, Fr (-t) = Fr t := fun t => by simp [Fr, (hImEven t).2]
  have hIic0 : ∫ t in Iic (0 : ℝ), Fr t = f 0 / 2 :=
    OMA_mo_483191.integral_Iic_zero_eq_half f hf_even hf_cont hf_int hF_int
  have hpos_split : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic x, Fr t = f 0 / 2 + ∫ y : ℝ, f y * OMA.S_mo_483191.sineKernel x y := by
    intro x hx
    have hU : Iic (0 : ℝ) ∪ Ioc 0 x = Iic x := by
      ext t
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (ht | ⟨_, ht⟩) <;> linarith
      · intro ht
        by_cases h0 : t ≤ 0
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_not_ge h0, ht⟩
    rw [← hU, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hFr_int.integrableOn hFr_int.integrableOn, hIic0, ← intervalIntegral.integral_of_le hx,
      OMA_mo_483191.intervalIntegral_fourier_eq_sineKernel f hf_cont hf_int hF_int hx]
  have hneg_split : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic (-x), Fr t = f 0 / 2 - ∫ y : ℝ, f y * OMA.S_mo_483191.sineKernel x y := by
    intro x hx
    have hU : Iic (-x) ∪ Ioc (-x) 0 = Iic (0 : ℝ) := by
      ext t
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (ht | ⟨_, ht⟩) <;> linarith
      · intro ht
        by_cases hnx : t ≤ -x
        · exact Or.inl hnx
        · exact Or.inr ⟨lt_of_not_ge hnx, ht⟩
    have hsum : (∫ t in Iic (-x), Fr t) + ∫ t in Ioc (-x) 0, Fr t = f 0 / 2 := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hFr_int.integrableOn hFr_int.integrableOn, hU, hIic0]
    have hIoc : ∫ t in Ioc (-x) 0, Fr t = ∫ t in (0 : ℝ)..x, Fr t := by
      rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hx)]
      have hneg : ∫ t in (-x)..0, Fr t = ∫ t in (-x)..0, Fr (-t) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        exact (hFr_even t).symm
      rw [hneg, intervalIntegral.integral_comp_neg]
      simp
    rw [hIoc, OMA_mo_483191.intervalIntegral_fourier_eq_sineKernel f hf_cont hf_int hF_int hx]
      at hsum
    linarith
  constructor
  · intro h x hx
    rw [abs_le]
    have h1 := h x
    have h2 := h (-x)
    rw [hpos_split x hx] at h1
    rw [hneg_split x hx] at h2
    exact ⟨by linarith, by linarith⟩
  · intro h x
    by_cases hx : 0 ≤ x
    · rw [hpos_split x hx]
      have hbd := abs_le.mp (h x hx)
      linarith
    · have hnx : 0 ≤ -x := by linarith
      have hx' : x = -(-x) := by ring
      rw [hx', hneg_split (-x) hnx]
      have hbd := abs_le.mp (h (-x) hnx)
      linarith
