import OMAStatements.S_mo_438999

open MeasureTheory Set

namespace OMA.S_mo_438999.Proof

private lemma abs_mul_log_le {s K : ℝ} (hK : 0 ≤ K) (hs : |s| ≤ K) :
    |s * Real.log s| ≤ K * Real.log (K + 1) + 1 := by
  have hlogK : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ K * Real.log (K + 1) := mul_nonneg hK hlogK
  rw [abs_mul, ← Real.log_abs]
  set x := |s| with hx_def
  have hx0 : 0 ≤ x := abs_nonneg s
  rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
  · rw [← hx_eq, zero_mul]
    linarith
  · by_cases hx1 : x ≤ 1
    · have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
      rw [abs_of_nonpos hlog_le]
      have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      rw [Real.log_inv] at hinv
      have hmul : x * (-Real.log x) ≤ x * (x⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hinv hx0
      have hxinv : x * (x⁻¹ - 1) = 1 - x := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hx_pos), mul_one]
      linarith
    · push Not at hx1
      have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx1)
      rw [abs_of_nonneg hlog_pos]
      have hlog_le : Real.log x ≤ Real.log (K + 1) :=
        Real.log_le_log hx_pos (by linarith)
      have hmul : x * Real.log x ≤ K * Real.log (K + 1) :=
        mul_le_mul hs hlog_le hlog_pos hK
      linarith

private lemma abs_le_two_mul_sub {x y B : ℝ} (hB : 0 ≤ B) (hxy : x ≤ y) (hyB : y ≤ B) :
    |y| ≤ 2 * B - x := by
  rw [abs_le]
  constructor <;> linarith

private lemma integrableOn_log_sub {R c : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => Real.log (t - c)) (Icc (-R) R) volume := by
  have hle : -R ≤ R := by linarith
  have hint : IntervalIntegrable (fun t : ℝ => Real.log (t - c)) volume (-R) R := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := -R - c) (b := R - c)).comp_sub_right c
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint

private lemma abs_integral_log_sub_le {R M c : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hc : |c| ≤ M) :
    |∫ t in Icc (-R) R, Real.log (t - c)| ≤
      2 * ((R + M) * Real.log (R + M + 1) + 1) + 2 * R := by
  have hle : -R ≤ R := by linarith
  have hIcc_eq : ∫ t in Icc (-R) R, Real.log (t - c) = ∫ t in (-R)..R, Real.log (t - c) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  rw [hIcc_eq, intervalIntegral.integral_comp_sub_right (fun s => Real.log s) c, integral_log]
  have hK : 0 ≤ R + M := by linarith
  have h1 : |R - c| ≤ R + M := by
    calc |R - c| ≤ |R| + |c| := abs_sub R c
      _ = R + |c| := by rw [abs_of_pos hR]
      _ ≤ R + M := by linarith
  have h2 : |-R - c| ≤ R + M := by
    calc |-R - c| = |-(R + c)| := by ring_nf
      _ = |R + c| := abs_neg _
      _ ≤ |R| + |c| := abs_add_le R c
      _ = R + |c| := by rw [abs_of_pos hR]
      _ ≤ R + M := by linarith
  have hb1 := abs_mul_log_le hK h1
  have hb2 := abs_mul_log_le hK h2
  have hsimp :
      (R - c) * Real.log (R - c) - (-R - c) * Real.log (-R - c) - (R - c) + (-R - c) =
      (R - c) * Real.log (R - c) - (-R - c) * Real.log (-R - c) - 2 * R := by ring
  rw [hsimp]
  have htri :
      |(R - c) * Real.log (R - c) - (-R - c) * Real.log (-R - c) - 2 * R| ≤
      |(R - c) * Real.log (R - c)| + |(-R - c) * Real.log (-R - c)| + |2 * R| := by
    calc |(R - c) * Real.log (R - c) - (-R - c) * Real.log (-R - c) - 2 * R|
        ≤ |(R - c) * Real.log (R - c) - (-R - c) * Real.log (-R - c)| + |2 * R| := abs_sub _ _
      _ ≤ |(R - c) * Real.log (R - c)| + |(-R - c) * Real.log (-R - c)| + |2 * R| := by
            linarith [abs_sub ((R - c) * Real.log (R - c)) ((-R - c) * Real.log (-R - c))]
  rw [abs_of_pos (by linarith : 0 < 2 * R)] at htri
  linarith

private lemma single_factor_integrable_and_bound {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ M) :
    IntegrableOn (fun t : ℝ => Real.log ‖(t : ℂ) - z‖) (Icc (-R) R) volume ∧
    ∫ t in Icc (-R) R, |Real.log ‖(t : ℂ) - z‖| ≤
      4 * R * Real.log (R + M + 1) + 2 * ((R + M) * Real.log (R + M + 1) + 1) + 2 * R := by
  set B := Real.log (R + M + 1) with hB_def
  have hB : 0 ≤ B := Real.log_nonneg (by linarith)
  set c := z.re with hc_def
  have hc : |c| ≤ M := le_trans (Complex.abs_re_le_norm z) hz
  set h : ℝ → ℝ := fun t => 2 * B - Real.log (t - c)
  have hIcc_ne : volume (Icc (-R) R) ≠ ⊤ := measure_Icc_lt_top.ne
  have hh_int : IntegrableOn h (Icc (-R) R) volume :=
    (integrableOn_const (C := 2 * B) hIcc_ne).sub (integrableOn_log_sub hR)
  have hg_meas : Measurable (fun t : ℝ => Real.log ‖(t : ℂ) - z‖) :=
    Real.measurable_log.comp ((Complex.continuous_ofReal.sub continuous_const).norm.measurable)
  have hdom : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc (-R) R)),
      ‖Real.log ‖(t : ℂ) - z‖‖ ≤ h t := by
    have hmem : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc (-R) R)), t ∈ Icc (-R) R :=
      ae_restrict_mem measurableSet_Icc
    have hne : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc (-R) R)), t ≠ c := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    filter_upwards [hmem, hne] with t ht htc
    rw [Real.norm_eq_abs]
    have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
    have hnorm_le : ‖(t : ℂ) - z‖ ≤ R + M := by
      calc ‖(t : ℂ) - z‖ ≤ ‖(t : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = |t| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R + M := by linarith
    have hlog_le : Real.log ‖(t : ℂ) - z‖ ≤ B := by
      rcases eq_or_lt_of_le (norm_nonneg ((t : ℂ) - z)) with h0 | hpos
      · rw [← h0, Real.log_zero]; exact hB
      · exact Real.log_le_log hpos (by linarith)
    have hre_pos : 0 < |t - c| := abs_pos.mpr (sub_ne_zero.mpr htc)
    have hre_le : |t - c| ≤ ‖(t : ℂ) - z‖ := by
      have hre_eq : ((t : ℂ) - z).re = t - c := by simp [hc_def]
      rw [← hre_eq]
      exact Complex.abs_re_le_norm _
    have hlog_ge : Real.log (t - c) ≤ Real.log ‖(t : ℂ) - z‖ := by
      rw [← Real.log_abs]
      exact Real.log_le_log hre_pos hre_le
    exact abs_le_two_mul_sub hB hlog_ge hlog_le
  have hg_int : IntegrableOn (fun t : ℝ => Real.log ‖(t : ℂ) - z‖) (Icc (-R) R) volume :=
    hh_int.mono' hg_meas.aestronglyMeasurable hdom
  refine ⟨hg_int, ?_⟩
  have hle_int : ∫ t in Icc (-R) R, |Real.log ‖(t : ℂ) - z‖| ≤ ∫ t in Icc (-R) R, h t :=
    integral_mono_ae hg_int.abs hh_int (hdom.mono fun t ht => by simpa [Real.norm_eq_abs] using ht)
  have hh_eval : ∫ t in Icc (-R) R, h t =
      4 * R * B - ∫ t in Icc (-R) R, Real.log (t - c) := by
    change ∫ t in Icc (-R) R, (2 * B - Real.log (t - c)) = _
    rw [integral_sub (integrableOn_const (C := 2 * B) hIcc_ne) (integrableOn_log_sub hR)]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -R ≤ R)]
    ring
  have habs := abs_integral_log_sub_le hR hM hc
  have hneg : -(∫ t in Icc (-R) R, Real.log (t - c)) ≤
      2 * ((R + M) * B + 1) + 2 * R := (neg_le_abs _).trans habs
  linarith

end OMA.S_mo_438999.Proof

theorem OMA.solution : type_of% @OMA.S_mo_438999.main := by
  intro m d V R M c₁ c₂ f u α hV_meas hV_fin hR hM hc₁ hu_meas hα_meas hu_bnd hα_bnd hf_eq
  set U := max |Real.log c₁| |Real.log c₂| with hU_def
  set C₁ := 4 * R * Real.log (R + M + 1) + 2 * ((R + M) * Real.log (R + M + 1) + 1) + 2 * R
  set C := 2 * R * U + (d : ℝ) * C₁
  have hIcc_ne : volume (Icc (-R) R) ≠ ⊤ := measure_Icc_lt_top.ne
  have hU_nonneg : 0 ≤ U := le_trans (abs_nonneg _) (le_max_left _ _)
  have hC₁_nonneg : 0 ≤ C₁ := by
    have hB : 0 ≤ Real.log (R + M + 1) := Real.log_nonneg (by linarith)
    nlinarith
  have hC_nonneg : 0 ≤ C := by positivity
  have hu_log_bnd : ∀ p ∈ V ×ˢ Icc (-R) R, |Real.log ‖u p‖| ≤ U := by
    intro p hp
    rcases hu_bnd p hp with ⟨h1, h2⟩
    have hpos : 0 < ‖u p‖ := lt_of_lt_of_le hc₁ h1
    have hl1 : Real.log c₁ ≤ Real.log ‖u p‖ := Real.log_le_log hc₁ h1
    have hl2 : Real.log ‖u p‖ ≤ Real.log c₂ := Real.log_le_log hpos h2
    rw [abs_le]
    constructor
    · calc -U ≤ -|Real.log c₁| := neg_le_neg (le_max_left _ _)
        _ ≤ Real.log c₁ := neg_abs_le _
        _ ≤ Real.log ‖u p‖ := hl1
    · calc Real.log ‖u p‖ ≤ Real.log c₂ := hl2
        _ ≤ |Real.log c₂| := le_abs_self _
        _ ≤ U := le_max_right _ _
  have hslice : ∀ x' ∈ V,
      IntegrableOn (fun t : ℝ => Real.log ‖f (x', t)‖) (Icc (-R) R) volume ∧
      ∫ t in Icc (-R) R, |Real.log ‖f (x', t)‖| ≤ C := by
    intro x' hx'
    have hu_slice_meas : Measurable (fun t : ℝ => Real.log ‖u (x', t)‖) :=
      Real.measurable_log.comp ((hu_meas.comp (measurable_const.prodMk measurable_id)).norm)
    have hu_slice_int : IntegrableOn (fun t : ℝ => Real.log ‖u (x', t)‖) (Icc (-R) R) volume := by
      refine (integrableOn_const (C := U) hIcc_ne).mono'
        hu_slice_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact hu_log_bnd (x', t) ⟨hx', ht⟩
    have hu_slice_bnd : ∫ t in Icc (-R) R, |Real.log ‖u (x', t)‖| ≤ 2 * R * U := by
      have hle : ∫ t in Icc (-R) R, |Real.log ‖u (x', t)‖| ≤ ∫ _ in Icc (-R) R, U := by
        refine integral_mono_ae hu_slice_int.abs (integrableOn_const (C := U) hIcc_ne) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hu_log_bnd (x', t) ⟨hx', ht⟩
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -R ≤ R)] at hle
      linarith
    have hfac : ∀ j : Fin d,
        IntegrableOn (fun t : ℝ => Real.log ‖(t : ℂ) - α j x'‖) (Icc (-R) R) volume ∧
        ∫ t in Icc (-R) R, |Real.log ‖(t : ℂ) - α j x'‖| ≤ C₁ :=
      fun j => OMA.S_mo_438999.Proof.single_factor_integrable_and_bound hR hM (α j x') (hα_bnd j x' hx')
    set g_sum : ℝ → ℝ := fun t => Real.log ‖u (x', t)‖ + ∑ j : Fin d, Real.log ‖(t : ℂ) - α j x'‖
    have hg_sum_int : IntegrableOn g_sum (Icc (-R) R) volume :=
      hu_slice_int.add (integrable_finsetSum Finset.univ (fun j _ => (hfac j).1))
    have hae_eq : (fun t : ℝ => Real.log ‖f (x', t)‖) =ᵐ[volume.restrict (Icc (-R) R)] g_sum := by
      have hmem : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc (-R) R)), t ∈ Icc (-R) R :=
        ae_restrict_mem measurableSet_Icc
      have hne_all : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc (-R) R)), ∀ j : Fin d, t ≠ (α j x').re := by
        rw [ae_all_iff]
        intro j
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        simp
      filter_upwards [hmem, hne_all] with t ht hne
      rw [hf_eq (x', t) ⟨hx', ht⟩, norm_mul, norm_prod]
      have hu_ne : ‖u (x', t)‖ ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le hc₁ (hu_bnd (x', t) ⟨hx', ht⟩).1)
      have hfac_ne : ∀ j ∈ (Finset.univ : Finset (Fin d)), ‖(t : ℂ) - α j x'‖ ≠ 0 := by
        intro j _ h0
        have hsub0 : (t : ℂ) - α j x' = 0 := norm_eq_zero.mp h0
        have hre0 : t - (α j x').re = 0 := by
          have := congr_arg Complex.re hsub0
          simpa using this
        exact hne j (sub_eq_zero.mp hre0)
      have hprod_ne : (∏ j : Fin d, ‖(t : ℂ) - α j x'‖) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hfac_ne
      rw [Real.log_mul hu_ne hprod_ne, Real.log_prod hfac_ne]
    have hf_slice_int : IntegrableOn (fun t : ℝ => Real.log ‖f (x', t)‖) (Icc (-R) R) volume :=
      hg_sum_int.congr hae_eq.symm
    refine ⟨hf_slice_int, ?_⟩
    have habs_ae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc (-R) R)),
        |Real.log ‖f (x', t)‖| ≤ |Real.log ‖u (x', t)‖| + ∑ j : Fin d, |Real.log ‖(t : ℂ) - α j x'‖| := by
      filter_upwards [hae_eq] with t ht
      rw [ht]
      calc |Real.log ‖u (x', t)‖ + ∑ j : Fin d, Real.log ‖(t : ℂ) - α j x'‖|
          ≤ |Real.log ‖u (x', t)‖| + |∑ j : Fin d, Real.log ‖(t : ℂ) - α j x'‖| := abs_add_le _ _
        _ ≤ |Real.log ‖u (x', t)‖| + ∑ j : Fin d, |Real.log ‖(t : ℂ) - α j x'‖| := by
              linarith [Finset.abs_sum_le_sum_abs (fun j : Fin d => Real.log ‖(t : ℂ) - α j x'‖) Finset.univ]
    have hsum_abs_int : IntegrableOn
        (fun t : ℝ => |Real.log ‖u (x', t)‖| + ∑ j : Fin d, |Real.log ‖(t : ℂ) - α j x'‖|)
        (Icc (-R) R) volume :=
      hu_slice_int.abs.add (integrable_finsetSum Finset.univ (fun j _ => (hfac j).1.abs))
    have hstep1 := integral_mono_ae hf_slice_int.abs hsum_abs_int habs_ae
    rw [integral_add hu_slice_int.abs
      (integrable_finsetSum Finset.univ (fun j _ => (hfac j).1.abs))] at hstep1
    rw [integral_finsetSum Finset.univ (fun j _ => (hfac j).1.abs)] at hstep1
    have hsum_le : ∑ j : Fin d, ∫ t in Icc (-R) R, |Real.log ‖(t : ℂ) - α j x'‖| ≤ (d : ℝ) * C₁ := by
      calc ∑ j : Fin d, ∫ t in Icc (-R) R, |Real.log ‖(t : ℂ) - α j x'‖|
          ≤ ∑ _j : Fin d, C₁ := Finset.sum_le_sum (fun j _ => (hfac j).2)
        _ = (d : ℝ) * C₁ := by simp
    linarith
  refine ⟨⟨C, hC_nonneg, hslice⟩, ?_⟩
  set F : (Fin m → ℝ) × ℝ → ℝ :=
    fun p => Real.log ‖u p * ∏ j : Fin d, ((p.2 : ℂ) - α j p.1)‖
  have hF_meas : Measurable F := by
    have hprod_meas : Measurable (fun p : (Fin m → ℝ) × ℝ => ∏ j : Fin d, ((p.2 : ℂ) - α j p.1)) :=
      Finset.measurable_prod Finset.univ (fun j _ =>
        (Complex.continuous_ofReal.measurable.comp measurable_snd).sub
          ((hα_meas j).comp measurable_fst))
    exact Real.measurable_log.comp ((hu_meas.mul hprod_meas).norm)
  have hcongr : IntegrableOn (fun p : (Fin m → ℝ) × ℝ => Real.log ‖f p‖) (V ×ˢ Icc (-R) R) volume ↔
      IntegrableOn F (V ×ˢ Icc (-R) R) volume := by
    refine integrableOn_congr_fun (fun p hp => ?_) (hV_meas.prod measurableSet_Icc)
    simp [F, hf_eq p hp]
  rw [hcongr]
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem hV_meas] with x' hx'
    refine (hslice x' hx').1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [F, hf_eq (x', t) ⟨hx', ht⟩]
  · have houter_meas : AEStronglyMeasurable
        (fun x' => ∫ t, ‖F (x', t)‖ ∂(volume.restrict (Icc (-R) R))) (volume.restrict V) :=
      hF_meas.norm.aestronglyMeasurable.integral_prod_right'
    refine (integrableOn_const (C := C) hV_fin.ne).mono' houter_meas ?_
    filter_upwards [ae_restrict_mem hV_meas] with x' hx'
    have hint_eq : ∫ t in Icc (-R) R, ‖F (x', t)‖ = ∫ t in Icc (-R) R, |Real.log ‖f (x', t)‖| := by
      refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      simp [F, hf_eq (x', t) ⟨hx', ht⟩, Real.norm_eq_abs]
    have hnonneg : 0 ≤ ∫ t in Icc (-R) R, ‖F (x', t)‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hint_eq]
    exact (hslice x' hx').2
