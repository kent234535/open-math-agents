import OMAStatements.S_mo_403788

namespace OMA.S_mo_403788

open MeasureTheory
open scoped FourierTransform

private noncomputable def gaussian (t : ℝ) (x : Space) : ℝ :=
  Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)

private theorem space_finrank : Module.finrank ℝ Space = 10 := by simp [Space]

private theorem fourier_gaussian (t : ℝ) (ht : 0 < t) (ξ : Space) :
    𝓕 (fun x ↦ (gaussian t x : ℂ)) ξ =
      (((1 / t) ^ 5 * Real.exp (-(Real.pi / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hf : (fun x ↦ (gaussian t x : ℂ)) =
      fun x ↦ Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    simp only [gaussian, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow]
  rw [hf, fourier_gaussian_innerProductSpace (by simpa using mul_pos Real.pi_pos ht), space_finrank]
  rw [show ((↑(10 : ℕ) : ℂ) / 2) = (5 : ℕ) by norm_num, Complex.cpow_natCast]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

private theorem gaussian_integrable (t : ℝ) (ht : 0 < t) : Integrable (gaussian t) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((Real.pi * t : ℝ) : ℂ)) (by simpa using mul_pos Real.pi_pos ht) 0 (0 : Space)
  change Integrable (fun x : Space ↦ Real.exp (-(Real.pi * t) * ‖x‖ ^ 2))
  simpa [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, Complex.norm_real, abs_of_pos (Real.exp_pos _), neg_mul] using h.norm

private theorem gaussian_integral (t : ℝ) (ht : 0 < t) :
    (∫ x : Space, gaussian t x) = (1 / t) ^ 5 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := Space) (mul_pos Real.pi_pos ht)
  rw [space_finrank] at h
  rw [show ((↑(10 : ℕ) : ℝ) / 2) = (5 : ℕ) by norm_num, Real.rpow_natCast] at h
  rw [show Real.pi / (Real.pi * t) = 1 / t by field_simp [Real.pi_ne_zero, ht.ne']] at h
  exact h

private theorem gaussian_smooth (t : ℝ) : ContDiff ℝ ⊤ (gaussian t) := by
  have h : ContDiff ℝ ⊤ (fun _ : Space ↦ -(Real.pi * t)) := contDiff_const
  exact Real.contDiff_exp.comp (h.mul (contDiff_norm_sq ℝ))

private theorem gaussian_memLp (t : ℝ) (ht : 0 < t) : MemLp (gaussian t) 2 := by
  rw [memLp_two_iff_integrable_sq_norm
    (gaussian_smooth t).continuous.aestronglyMeasurable]
  have hs : (fun x ↦ ‖gaussian t x‖ ^ 2) = gaussian (2 * t) := by
    funext x
    rw [Real.norm_eq_abs, abs_of_pos (by unfold gaussian; positivity)]
    unfold gaussian
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hs]
  exact gaussian_integrable _ (by positivity)

private theorem power_gaussian (t : ℝ) : powerMap ∘ gaussian t = gaussian (3 * t / 2) := by
  funext x
  simp only [Function.comp_apply, gaussian, powerMap, abs_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

private theorem powerMap_neg (x : ℝ) : powerMap (-x) = -powerMap x := by
  simp [powerMap]

private theorem density_gaussian (t : ℝ) (ht : 0 < t) (ξ : Space) :
    energyDensity (gaussian t) ξ =
      (1 / t) ^ 10 * (Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * gaussian (2 / t) ξ) := by
  rw [energyDensity, fourier_gaussian t ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow ((1 / t) ^ 5) _ 2, ← pow_mul, ← Real.exp_nat_mul]
  unfold gaussian
  rw [show (↑(2 : ℕ) : ℝ) * (-(Real.pi / t) * ‖ξ‖ ^ 2) =
    -(Real.pi * (2 / t)) * ‖ξ‖ ^ 2 by push_cast; ring]
  ring

private noncomputable def weightBound : ℝ := 1 + (2 * Real.pi) ^ 2

private theorem weighted_gaussian_bounds (t : ℝ) (ht : 1 ≤ t) (ξ : Space) :
    gaussian (2 / t) ξ ≤ Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * gaussian (2 / t) ξ ∧
      Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * gaussian (2 / t) ξ ≤
        (weightBound * t) * gaussian (1 / t) ξ := by
  have ht0 : 0 < t := by linarith
  let q := ‖ξ‖ ^ 2
  let k := (2 * Real.pi) ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have hk : 0 ≤ k := sq_nonneg _
  have hw1 : 1 ≤ 1 + k * q := by linarith [mul_nonneg hk hq]
  have hs1 : 1 ≤ Real.sqrt (1 + k * q) := by
    simpa using Real.sqrt_le_sqrt hw1
  have hs2 : Real.sqrt (1 + k * q) ≤ 1 + k * q := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + k * q)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (Real.sqrt_nonneg (1 + k * q))]
  have hgauss : 0 ≤ gaussian (2 / t) ξ := by unfold gaussian; positivity
  constructor
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hgauss
  · have hweight : Real.sqrt (1 + k * q) ≤ weightBound * (t * Real.exp (q / t)) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q / t)) ht0.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ ht0.ne'] at he
      calc
        _ ≤ (1 + k) * (1 + q) := hs2.trans (by nlinarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      _ ≤ (weightBound * (t * Real.exp (q / t))) * gaussian (2 / t) ξ :=
        mul_le_mul_of_nonneg_right hweight hgauss
      _ = (weightBound * t) * Real.exp (q / t + -(Real.pi * (2 / t)) * q) := by
        rw [gaussian, ← mul_assoc weightBound t, mul_assoc (weightBound * t), ← Real.exp_add]
      _ ≤ (weightBound * t) * gaussian (1 / t) ξ := by
        apply mul_le_mul_of_nonneg_left _ (by unfold weightBound; positivity)
        rw [gaussian, Real.exp_le_exp]
        have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h := mul_nonneg (sub_nonneg.mpr hp) (div_nonneg hq ht0.le)
        change q / t + -(Real.pi * (2 / t)) * q ≤ -(Real.pi * (1 / t)) * q
        linarith only [h, show (Real.pi - 1) * (q / t) =
          -(Real.pi * (1 / t)) * q - (q / t + -(Real.pi * (2 / t)) * q) by ring]

private theorem energy_bounds (t : ℝ) (ht : 1 ≤ t) :
    HasBesselNorm (gaussian t) ∧
      1 / (32 * t ^ 5) ≤ (∫ ξ, energyDensity (gaussian t) ξ) ∧
      (∫ ξ, energyDensity (gaussian t) ξ) ≤ weightBound / t ^ 4 := by
  have ht0 : 0 < t := by linarith
  let w : Space → ℝ := fun ξ ↦ Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * gaussian (2 / t) ξ
  have hl := gaussian_integrable (2 / t) (by positivity)
  have hu := (gaussian_integrable (1 / t) (by positivity)).const_mul (weightBound * t)
  have hw : Integrable w := hu.mono' (by unfold w gaussian; fun_prop) (Filter.Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold w gaussian; positivity)]
    exact (weighted_gaussian_bounds t ht ξ).2)
  have heq : energyDensity (gaussian t) = fun ξ ↦ (1 / t) ^ 10 * w ξ :=
    funext (density_gaussian t ht0)
  refine ⟨⟨gaussian_integrable t ht0, gaussian_memLp t ht0, heq ▸ hw.const_mul _⟩, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left
      (integral_mono hl hw fun ξ ↦ (weighted_gaussian_bounds t ht ξ).1)
      (show 0 ≤ (1 / t) ^ 10 by positivity)
    rw [gaussian_integral (2 / t) (by positivity)] at h
    have hmass : (1 / t) ^ 10 * (1 / (2 / t)) ^ 5 = 1 / (32 * t ^ 5) := by
      field_simp [ht0.ne'] <;> ring
    rw [heq, integral_const_mul, ← hmass]
    exact h
  · have h := mul_le_mul_of_nonneg_left
      (integral_mono hw hu fun ξ ↦ (weighted_gaussian_bounds t ht ξ).2)
      (show 0 ≤ (1 / t) ^ 10 by positivity)
    rw [integral_const_mul, gaussian_integral (1 / t) (by positivity)] at h
    have hmass : (1 / t) ^ 10 * ((weightBound * t) * (1 / (1 / t)) ^ 5) =
        weightBound / t ^ 4 := by
      field_simp [ht0.ne'] <;> ring
    rw [heq, integral_const_mul, ← hmass]
    exact h

private theorem density_scale (c : ℝ) (u : Space → ℝ) :
    energyDensity (fun x ↦ c * u x) = fun ξ ↦ c ^ 2 * energyDensity u ξ := by
  funext ξ
  have hF : 𝓕 (fun x ↦ ((c * u x : ℝ) : ℂ)) ξ = (c : ℂ) * 𝓕 (fun x ↦ (u x : ℂ)) ξ := by
    simp only [Real.fourier_eq', Complex.ofReal_mul, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by ring
  unfold energyDensity
  rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |c| _ 2, sq_abs]
  ring

private theorem hasBesselNorm_scale (c : ℝ) {u : Space → ℝ} (hu : HasBesselNorm u) :
    HasBesselNorm (fun x ↦ c * u x) := by
  refine ⟨hu.1.const_mul c, hu.2.1.const_smul c, ?_⟩
  rw [density_scale]
  exact hu.2.2.const_mul _

private theorem besselNorm_scale (c : ℝ) (u : Space → ℝ) :
    besselNorm (fun x ↦ c * u x) = |c| * besselNorm u := by
  rw [besselNorm, density_scale, integral_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, besselNorm]

private theorem gaussian_counterexample (D : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧
      D * (besselNorm (gaussian t)) ^ (1 / 2 : ℝ) * besselNorm (gaussian t) <
        besselNorm (gaussian (3 * t / 2)) := by
  let t : ℝ := 59049 * D ^ 4 * weightBound ^ 3 + 1
  have ht : 1 ≤ t := le_add_of_nonneg_left (by unfold weightBound; positivity)
  have ht0 : 0 < t := by linarith
  have ht' : 1 ≤ 3 * t / 2 := by linarith
  have eu := energy_bounds t ht
  have ew := energy_bounds (3 * t / 2) ht'
  let E : ℝ := ∫ ξ, energyDensity (gaussian t) ξ
  let J : ℝ := ∫ ξ, energyDensity (gaussian (3 * t / 2)) ξ
  have eupos : 0 ≤ E := le_trans (by positivity) eu.2.1
  have ewpos : 0 ≤ J := le_trans (by positivity) ew.2.1
  refine ⟨t, ht, ?_⟩
  change D * (Real.sqrt E) ^ (1 / 2 : ℝ) * Real.sqrt E < Real.sqrt J
  by_contra! hc
  rw [← Real.sqrt_eq_rpow] at hc
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg J) hc 4
  have sqrt_fourth (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x) ^ 4 = x ^ 2 := by
    rw [show (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 by ring, Real.sq_sqrt hx]
  have hsmall : J ^ 2 ≤ D ^ 4 * E ^ 3 := by
    simp only [mul_pow] at hpow
    rw [sqrt_fourth J ewpos, sqrt_fourth _ (Real.sqrt_nonneg E),
      sqrt_fourth E eupos, Real.sq_sqrt eupos] at hpow
    rw [show D ^ 4 * E ^ 3 = D ^ 4 * E * E ^ 2 by ring]
    exact hpow
  have hJ : 1 / (243 * t ^ 5) ≤ J := by
    dsimp [J]
    convert ew.2.1 using 1 <;> ring
  have he := pow_le_pow_left₀ eupos eu.2.2 3
  have hj := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (243 * t ^ 5)) hJ 2
  have hh := hj.trans (hsmall.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  have hres : t ^ 2 ≤ 59049 * D ^ 4 * weightBound ^ 3 := by
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ 59049 * t ^ 12 by positivity)
    have hleft : (1 / (243 * t ^ 5)) ^ 2 * (59049 * t ^ 12) = t ^ 2 := by
      field_simp [ht0.ne'] <;> ring
    have hright : D ^ 4 * (weightBound / t ^ 4) ^ 3 * (59049 * t ^ 12) =
        59049 * D ^ 4 * weightBound ^ 3 := by
      field_simp [ht0.ne'] <;> ring
    rwa [hleft, hright] at hm
  have hsq : t ≤ t ^ 2 := by nlinarith
  have : t ≤ 59049 * D ^ 4 * weightBound ^ 3 := hsq.trans hres
  dsimp [t] at this
  linarith

end OMA.S_mo_403788

open OMA.S_mo_403788

theorem OMA.solution : type_of% @OMA.S_mo_403788.main := by
  intro C hC
  obtain ⟨t, ht, hstrict⟩ := gaussian_counterexample (2 * C)
  have ht' : 1 ≤ 3 * t / 2 := by linarith
  let u := gaussian t
  let v : Space → ℝ := fun x ↦ -1 * u x
  have hFu : powerMap ∘ u = gaussian (3 * t / 2) := power_gaussian t
  have hFv : powerMap ∘ v = fun x ↦ -1 * (powerMap ∘ u) x := by
    funext x
    simp [v, powerMap_neg]
  have huv : (fun x ↦ u x - v x) = fun x ↦ 2 * u x := by
    funext x
    dsimp [v]
    ring
  have hFuv : (fun x ↦ powerMap (u x) - powerMap (v x)) = fun x ↦ 2 * (powerMap ∘ u) x := by
    funext x
    change (powerMap ∘ u) x - (powerMap ∘ v) x = _
    rw [hFv]
    ring
  have hu := (energy_bounds t ht).1
  have hpu : HasBesselNorm (powerMap ∘ u) := by
    rw [hFu]
    exact (energy_bounds (3 * t / 2) ht').1
  refine ⟨u, v, gaussian_smooth t, contDiff_const.mul (gaussian_smooth t), ?_, ?_,
    hu, hasBesselNorm_scale (-1) hu, hpu, hFv.symm ▸ hasBesselNorm_scale (-1) hpu,
    huv.symm ▸ hasBesselNorm_scale 2 hu, hFuv.symm ▸ hasBesselNorm_scale 2 hpu, ?_⟩
  · simp [u, gaussian]
  · simp [u, v, gaussian]
  · simp only [huv, hFuv, v, besselNorm_scale, hFu, abs_neg, abs_one, one_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have hu0 : 0 ≤ besselNorm u := Real.sqrt_nonneg _
    have hroot : (besselNorm u + besselNorm u) ^ (1 / 2 : ℝ) ≤
        2 * (besselNorm u) ^ (1 / 2 : ℝ) := by
      simp only [← Real.sqrt_eq_rpow]
      calc
        _ ≤ Real.sqrt (4 * besselNorm u) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    calc
      _ ≤ C * (2 * (besselNorm u) ^ (1 / 2 : ℝ)) * (2 * besselNorm u) := by
        gcongr
      _ = 2 * ((2 * C) * (besselNorm u) ^ (1 / 2 : ℝ) * besselNorm u) := by ring
      _ < _ := mul_lt_mul_of_pos_left hstrict (by norm_num)
