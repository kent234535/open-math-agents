import OMAStatements.S_mo_497026

/-!
# MathOverflow 497026 — Periods of Elliptic Curves

Complete proof of `OMA.S_mo_497026.main`.
-/

namespace OMA.P_mo_497026

open Filter Topology Complex MeasureTheory ModularGroup SummationFilter OMA.S_mo_497026

private lemma half_tau_add_real_notMem_lattice (τ : UpperHalfPlane) (t : ℝ) :
    (τ : ℂ) / 2 + (t : ℂ) ∉ (tauPeriodPair τ).lattice := by
  intro hmem
  rw [PeriodPair.mem_lattice] at hmem
  rcases hmem with ⟨a, b, hab⟩
  have him : (b : ℝ) * τ.im = τ.im / 2 := by
    have h := congrArg Complex.im hab
    simpa [tauPeriodPair] using h
  have hb : (b : ℝ) = 1 / 2 := by
    have hne : τ.im ≠ 0 := ne_of_gt τ.im_pos
    field_simp [hne] at him ⊢
    linarith
  have h2b : ((2 * b : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have h2b' : (2 * b : ℤ) = 1 := by exact_mod_cast h2b
  omega

private lemma mem_tauPeriodPair_lattice (τ : UpperHalfPlane) (m n : ℤ) :
    (m : ℂ) * (τ : ℂ) + (n : ℂ) ∈ (tauPeriodPair τ).lattice := by
  rw [PeriodPair.mem_lattice]
  exact ⟨n, m, by simp [tauPeriodPair, add_comm]⟩

private noncomputable def latticeEquivIntProd (τ : UpperHalfPlane) :
    ℤ × ℤ ≃ (tauPeriodPair τ).lattice where
  toFun p := ⟨(p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ), mem_tauPeriodPair_lattice τ p.1 p.2⟩
  invFun l := ((tauPeriodPair τ).latticeEquivProd l).swap
  left_inv p := by
    have h := (tauPeriodPair τ).latticeEquiv_symm_apply (p.2, p.1)
    have h' : (tauPeriodPair τ).latticeEquivProd
        ⟨(p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ), mem_tauPeriodPair_lattice τ p.1 p.2⟩ = (p.2, p.1) := by
      apply (tauPeriodPair τ).latticeEquivProd.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      simpa [tauPeriodPair, add_comm] using h.symm
    ext
    · simpa using congrArg Prod.snd h'
    · simpa using congrArg Prod.fst h'
  right_inv l := by
    apply Subtype.ext
    have h := (tauPeriodPair τ).latticeEquiv_symm_apply ((tauPeriodPair τ).latticeEquivProd l)
    rw [LinearEquiv.symm_apply_apply] at h
    simpa [tauPeriodPair, add_comm] using h.symm

private lemma hasSum_integral_of_tendstoUniformlyOn {ι : Type*} (f : ι → ℝ → ℂ) (g : ℝ → ℂ)
    (hunif : TendstoUniformlyOn (fun F : Finset ι => fun t : ℝ => ∑ l ∈ F, f l t) g
      atTop (Set.uIcc (0 : ℝ) 1))
    (hcont_term : ∀ l : ι, ContinuousOn (f l) (Set.uIcc (0 : ℝ) 1))
    (hcont_lim : ContinuousOn g (Set.uIcc (0 : ℝ) 1)) :
    HasSum (fun l : ι => ∫ t in (0 : ℝ)..1, f l t) (∫ t in (0 : ℝ)..1, g t) := by
  change Tendsto (fun F : Finset ι => ∑ l ∈ F, ∫ t in (0 : ℝ)..1, f l t) atTop (𝓝 (∫ t in (0 : ℝ)..1, g t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with F hF
  rw [dist_eq_norm]
  have hsum_int :
      ∑ l ∈ F, ∫ t in (0 : ℝ)..1, f l t = ∫ t in (0 : ℝ)..1, ∑ l ∈ F, f l t :=
    (intervalIntegral.integral_finsetSum fun l _ => (hcont_term l).intervalIntegrable).symm
  rw [hsum_int]
  have hF_int : IntervalIntegrable (fun t : ℝ => ∑ l ∈ F, f l t) MeasureTheory.volume (0 : ℝ) 1 :=
    (continuousOn_finsetSum F fun l _ => hcont_term l).intervalIntegrable
  rw [← intervalIntegral.integral_sub hF_int hcont_lim.intervalIntegrable]
  have hle : ‖∫ t in (0 : ℝ)..1, ((∑ l ∈ F, f l t) - g t)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have hlt := hF t (Set.uIoc_subset_uIcc ht)
    rw [dist_comm, dist_eq_norm] at hlt
    exact le_of_lt hlt
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h1, mul_one] at hle
  linarith

private lemma hasSum_integral_weierstrassP_aux (L : PeriodPair) (γ : ℝ → ℂ)
    (hγ_cont : Continuous γ) (hγ_maps : Set.MapsTo γ (Set.uIcc (0 : ℝ) 1) L.latticeᶜ) :
    HasSum
      (fun l : L.lattice =>
        ∫ t in (0 : ℝ)..1,
          (1 / ((γ t - (l : ℂ)) ^ 2) - 1 / ((l : ℂ) ^ 2)))
      (∫ t in (0 : ℝ)..1, L.weierstrassP (γ t)) := by
  have hK_compact : IsCompact (γ '' Set.uIcc (0 : ℝ) 1) := isCompact_uIcc.image hγ_cont
  have hunifK := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_compact).mp
    L.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn
  have hunif := (hunifK.comp γ).mono (Set.subset_preimage_image γ (Set.uIcc (0 : ℝ) 1))
  refine hasSum_integral_of_tendstoUniformlyOn _ _ hunif ?_ ?_
  · intro l
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.div continuousOn_const ((hγ_cont.sub continuous_const).continuousOn.pow 2) ?_
    intro t ht
    have hne : γ t - (l : ℂ) ≠ 0 := by
      intro h0
      exact hγ_maps ht ((sub_eq_zero.mp h0) ▸ l.2)
    exact pow_ne_zero 2 hne
  · exact L.differentiableOn_weierstrassP.continuousOn.comp hγ_cont.continuousOn hγ_maps

private lemma hasSum_integral_weierstrassP (τ : UpperHalfPlane) :
    HasSum
      (fun l : (tauPeriodPair τ).lattice =>
        ∫ t in (0 : ℝ)..1,
          (1 / (((τ : ℂ) / 2 + (t : ℂ) - (l : ℂ)) ^ 2) - 1 / ((l : ℂ) ^ 2)))
      (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) :=
  hasSum_integral_weierstrassP_aux (tauPeriodPair τ) (fun t => (τ : ℂ) / 2 + (t : ℂ))
    (continuous_const.add Complex.continuous_ofReal)
    (fun t _ => half_tau_add_real_notMem_lattice τ t)

private lemma integral_weierstrassP_summand (τ : UpperHalfPlane) (m n : ℤ) :
    (∫ t in (0 : ℝ)..1,
      (1 / (((τ : ℂ) / 2 + (t : ℂ) - ((m : ℂ) * (τ : ℂ) + (n : ℂ))) ^ 2) -
        1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2))) =
      (1 / ((τ : ℂ) / 2 - ((m : ℂ) * (τ : ℂ) + (n : ℂ))) -
        1 / ((τ : ℂ) / 2 - ((m : ℂ) * (τ : ℂ) + ((n - 1 : ℤ) : ℂ)))) -
        1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2) := by
  let l : ℂ := (m : ℂ) * (τ : ℂ) + (n : ℂ)
  have hne : ∀ t : ℝ, (τ : ℂ) / 2 + (t : ℂ) - l ≠ 0 := by
    intro t h0
    have heq : (τ : ℂ) / 2 + (t : ℂ) = l := sub_eq_zero.mp h0
    exact half_tau_add_real_notMem_lattice τ t (heq ▸ mem_tauPeriodPair_lattice τ m n)
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / (((τ : ℂ) / 2 + (t : ℂ) - l) ^ 2))
      (Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun t _ => pow_ne_zero 2 (hne t))
    exact ((continuous_const.add Complex.continuous_ofReal).sub continuous_const).continuousOn.pow 2
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable intervalIntegrable_const]
  rw [intervalIntegral.integral_const, sub_zero, one_smul]
  congr 1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -(1 / ((τ : ℂ) / 2 + (x : ℂ) - l)))
        (1 / (((τ : ℂ) / 2 + (t : ℂ) - l) ^ 2)) t := by
    intro t _
    have hinner : HasDerivAt (fun x : ℝ => (τ : ℂ) / 2 + (x : ℂ) - l) (1 : ℂ) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_add ((τ : ℂ) / 2)).sub_const l
    have hinv : HasDerivAt (fun x : ℝ => -(((τ : ℂ) / 2 + (x : ℂ) - l)⁻¹))
        (-(-(1 : ℂ) / (((τ : ℂ) / 2 + (t : ℂ) - l) ^ 2))) t := (hinner.inv (hne t)).neg
    simpa [neg_div, one_div, neg_neg] using hinv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable]
  have hshift : (τ : ℂ) / 2 + ((1 : ℝ) : ℂ) - l =
      (τ : ℂ) / 2 - ((m : ℂ) * (τ : ℂ) + ((n - 1 : ℤ) : ℂ)) := by
    simp only [l, Int.cast_sub, Int.cast_one, Complex.ofReal_one]
    ring
  rw [hshift]
  simp only [Complex.ofReal_zero, add_zero]
  ring

private lemma tendsto_symmetricIcc_finset :
    Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop (atTop : Filter (Finset ℤ)) := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun k => k.natAbs), fun N hN k hk => ?_⟩
  rw [Finset.mem_Icc]
  have hle : k.natAbs ≤ N := le_trans (Finset.le_sup hk) hN
  constructor <;> omega

private lemma sum_Icc_sub_pred {G : Type*} [AddCommGroup G] (g : ℤ → G) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g n - g (n - 1)) = g N - g (-(N : ℤ) - 1) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
    have hpred1 : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by omega
    have hpred2 : -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) := by omega
    rw [hpred1, hpred2]
    abel

private lemma tendsto_inv_sub_nat_zero (c : ℂ) :
    Tendsto (fun N : ℕ => 1 / (c - (N : ℂ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (‖c‖ + ε⁻¹)
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_zero_right, norm_div, norm_one]
  have hN_ge : ‖c‖ + ε⁻¹ < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hN)
  have hnorm : ε⁻¹ < ‖c - (N : ℂ)‖ := by
    have h1 : (N : ℝ) - ‖c‖ ≤ ‖c - (N : ℂ)‖ := by
      have := norm_sub_norm_le (N : ℂ) c
      rw [norm_sub_rev, Complex.norm_natCast] at this
      exact this
    linarith
  have hpos : 0 < ‖c - (N : ℂ)‖ := lt_trans (inv_pos.mpr hε) hnorm
  rw [div_lt_iff₀ hpos]
  calc
    (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ (ne_of_gt hε)).symm
    _ < ε * ‖c - (N : ℂ)‖ := mul_lt_mul_of_pos_left hnorm hε

private lemma tendsto_inv_add_nat_zero (c : ℂ) :
    Tendsto (fun N : ℕ => 1 / (c - (-(N : ℤ) - 1 : ℤ))) atTop (𝓝 0) := by
  have h := tendsto_inv_sub_nat_zero (-c - 1)
  have hneg := h.neg
  simp only [neg_zero] at hneg
  refine hneg.congr fun N => ?_
  push_cast
  have hden : c - (-(N : ℂ) - 1) = -(-c - 1 - (N : ℂ)) := by ring
  rw [hden, div_neg]

private lemma summable_telescoping_inv (c : ℂ) (hc : c.im ≠ 0) :
    Summable (fun n : ℤ => 1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))) := by
  have hne : ∀ n : ℤ, c - (n : ℂ) ≠ 0 := by
    intro n h0
    have him := congrArg Complex.im h0
    simp at him
    exact hc him
  have heq : (fun n : ℤ => 1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))) =
      (fun n : ℤ => 1 / ((c - (n : ℂ)) * (c - (n : ℂ) + 1))) := by
    funext n
    have h1 : c - ((n - 1 : ℤ) : ℂ) = c - (n : ℂ) + 1 := by
      push_cast
      ring
    rw [h1]
    have hne1 : c - (n : ℂ) ≠ 0 := hne n
    have hne2 : c - (n : ℂ) + 1 ≠ 0 := by
      rw [← h1]
      exact hne (n - 1)
    field_simp [hne1, hne2]
    ring
  rw [heq]
  have hdom : Summable (fun n : ℤ => (4 : ℝ) / ((n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : (1 : ℕ) < 2)).mul_left 4 |>.congr
      (fun n => by ring)
  apply Summable.of_norm_bounded_eventually (g := fun n : ℤ => (4 : ℝ) / ((n : ℝ) ^ 2)) hdom
  rw [Filter.eventually_cofinite]
  let B : ℕ := Nat.ceil (2 * ‖c‖ + 2) + 1
  refine (Set.Finite.subset (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet ?_)
  intro n hn
  simp only [Set.mem_ofPred_eq, not_le] at hn
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_Icc] at hnot
  have hbig : (B : ℝ) < |(n : ℝ)| := by
    have : B < n.natAbs := by omega
    have hcast : (B : ℝ) < (n.natAbs : ℝ) := Nat.cast_lt.mpr this
    simpa [Int.cast_abs] using hcast
  have hB : 2 * ‖c‖ + 2 < (B : ℝ) := by
    have hceil : 2 * ‖c‖ + 2 ≤ (Nat.ceil (2 * ‖c‖ + 2) : ℝ) := Nat.le_ceil _
    have : (B : ℝ) = (Nat.ceil (2 * ‖c‖ + 2) : ℝ) + 1 := by
      simp [B]
    linarith
  have hna : 2 * ‖c‖ + 2 < |(n : ℝ)| := lt_trans hB hbig
  have h1 : |(n : ℝ)| / 2 ≤ ‖c - (n : ℂ)‖ := by
    have htri := norm_sub_norm_le (n : ℂ) c
    rw [norm_sub_rev, Complex.norm_intCast] at htri
    linarith
  have h2 : |(n : ℝ)| / 2 ≤ ‖c - (n : ℂ) + 1‖ := by
    have htri := norm_sub_norm_le (n : ℂ) (c + 1)
    have hrew : (n : ℂ) - (c + 1) = -(c - (n : ℂ) + 1) := by ring
    rw [hrew, norm_neg, Complex.norm_intCast] at htri
    have hc1 : ‖c + 1‖ ≤ ‖c‖ + 1 := by
      simpa using norm_add_le c 1
    linarith
  have hpos : 0 < |(n : ℝ)| := by linarith [norm_nonneg c]
  have hprod : ((n : ℝ) ^ 2) / 4 ≤ ‖(c - (n : ℂ)) * (c - (n : ℂ) + 1)‖ := by
    rw [norm_mul]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsq : |(n : ℝ)| / 2 * (|(n : ℝ)| / 2) = (n : ℝ) ^ 2 / 4 := by
      rw [div_mul_div_comm, ← sq, sq_abs]
      norm_num
    linarith
  have hbound : ‖1 / ((c - (n : ℂ)) * (c - (n : ℂ) + 1))‖ ≤ 4 / ((n : ℝ) ^ 2) := by
    rw [norm_div, norm_one]
    have hn_ne : (n : ℝ) ≠ 0 := abs_pos.mp hpos
    have hden_pos : 0 < (n : ℝ) ^ 2 / 4 := by positivity
    have hinv := one_div_le_one_div_of_le hden_pos hprod
    have heq4 : 1 / ((n : ℝ) ^ 2 / 4) = 4 / ((n : ℝ) ^ 2) := by ring
    linarith
  linarith

private lemma tsum_telescoping_inv_eq_zero (c : ℂ) (hc : c.im ≠ 0) :
    ∑' n : ℤ, (1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))) = 0 := by
  have hs := summable_telescoping_inv c hc
  have h1 : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))))
      atTop (𝓝 (∑' n : ℤ, (1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))))) :=
    hs.hasSum.comp tendsto_symmetricIcc_finset
  have h2 : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))))
      atTop (𝓝 0) := by
    have hsub := (tendsto_inv_sub_nat_zero c).sub (tendsto_inv_add_nat_zero c)
    rw [sub_self] at hsub
    refine hsub.congr fun N => ?_
    exact (sum_Icc_sub_pred (fun k : ℤ => 1 / (c - (k : ℂ))) N).symm
  exact tendsto_nhds_unique h1 h2

private lemma integral_weierstrassP_eq_neg_G2 (τ : UpperHalfPlane) :
    (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
      -EisensteinSeries.G2 τ := by
  let J := ∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))
  have hsumL : HasSum
      (fun p : ℤ × ℤ =>
        ∫ t in (0 : ℝ)..1,
          (1 / (((τ : ℂ) / 2 + (t : ℂ) - ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ))) ^ 2) -
            1 / (((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)) ^ 2))) J :=
    (Equiv.hasSum_iff (latticeEquivIntProd τ)).mpr (hasSum_integral_weierstrassP τ)
  have hinner : ∀ m : ℤ,
      HasSum
        (fun n : ℤ =>
          ∫ t in (0 : ℝ)..1,
            (1 / (((τ : ℂ) / 2 + (t : ℂ) - ((m : ℂ) * (τ : ℂ) + (n : ℂ))) ^ 2) -
              1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2)))
        (-EisensteinSeries.e2Summand m τ) := by
    intro m
    let c : ℂ := (τ : ℂ) / 2 - (m : ℂ) * (τ : ℂ)
    have hc : c.im ≠ 0 := by
      have him : c.im = (1 / 2 - (m : ℝ)) * τ.im := by
        simp only [c, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im, Complex.intCast_re,
          Complex.intCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
        ring
      rw [him]
      apply mul_ne_zero _ (ne_of_gt τ.im_pos)
      intro h0
      have h2m : ((2 * m : ℤ) : ℝ) = 1 := by
        push_cast
        linarith
      have h2m' : (2 * m : ℤ) = 1 := by exact_mod_cast h2m
      omega
    have htel : HasSum (fun n : ℤ => 1 / (c - (n : ℂ)) - 1 / (c - ((n - 1 : ℤ) : ℂ))) 0 := by
      rw [← tsum_telescoping_inv_eq_zero c hc]
      exact (summable_telescoping_inv c hc).hasSum
    have he2 : HasSum (fun n : ℤ => 1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ 2))
        (EisensteinSeries.e2Summand m τ) := by
      have hs := (EisensteinSeries.e2Summand_summable m τ).hasSum
      refine hs.congr_fun fun n => ?_
      simp [EisensteinSeries.eisSummand, zpow_neg, one_div]
    have hdiff := htel.sub he2
    rw [zero_sub] at hdiff
    refine hdiff.congr_fun fun n => ?_
    rw [integral_weierstrassP_summand τ m n]
    simp only [c]
    have h1 : (τ : ℂ) / 2 - (m : ℂ) * (τ : ℂ) - (n : ℂ) =
        (τ : ℂ) / 2 - ((m : ℂ) * (τ : ℂ) + (n : ℂ)) := by ring
    have h2 : (τ : ℂ) / 2 - (m : ℂ) * (τ : ℂ) - ((n - 1 : ℤ) : ℂ) =
        (τ : ℂ) / 2 - ((m : ℂ) * (τ : ℂ) + ((n - 1 : ℤ) : ℂ)) := by ring
    rw [h1, h2]
  have houter : HasSum (fun m : ℤ => -EisensteinSeries.e2Summand m τ) J :=
    hsumL.prod_fiberwise hinner
  have htend1 : Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), -EisensteinSeries.e2Summand m τ)
      atTop (𝓝 J) :=
    houter.comp tendsto_symmetricIcc_finset
  have htend2 : Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), -EisensteinSeries.e2Summand m τ)
      atTop (𝓝 (-EisensteinSeries.G2 τ)) := by
    exact (EisensteinSeries.summable_e2Summand_symmetricIcc (z := τ)).hasSum.neg.comp (Filter.tendsto_map.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique htend1 htend2

private lemma weierstrassP_tau_mul_eq (τ : UpperHalfPlane) (w : ℂ) :
    (tauPeriodPair τ).weierstrassP ((τ : ℂ) * w) =
      ((τ : ℂ) ^ 2)⁻¹ * (tauPeriodPair (S • τ)).weierstrassP w := by
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hS_coe : ((S • τ : UpperHalfPlane) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  let e : (tauPeriodPair (S • τ)).lattice ≃ (tauPeriodPair τ).lattice :=
    (latticeEquivIntProd (S • τ)).symm.trans
      ((Equiv.mk (fun p : ℤ × ℤ => (p.2, -p.1)) (fun q : ℤ × ℤ => (-q.2, q.1))
        (fun p => by ext <;> simp) (fun q => by ext <;> simp)).trans
        (latticeEquivIntProd τ))
  have he_val : ∀ l : (tauPeriodPair (S • τ)).lattice,
      ((e l : (tauPeriodPair τ).lattice) : ℂ) = (τ : ℂ) * (l : ℂ) := by
    intro l
    obtain ⟨⟨m, n⟩, rfl⟩ := (latticeEquivIntProd (S • τ)).surjective l
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
    change ((n : ℂ) * (τ : ℂ) + ((-m : ℤ) : ℂ)) =
      (τ : ℂ) * ((m : ℂ) * ((S • τ : UpperHalfPlane) : ℂ) + (n : ℂ))
    rw [hS_coe]
    push_cast
    field_simp [hτ_ne]
    ring
  unfold PeriodPair.weierstrassP
  rw [← Equiv.tsum_eq e, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [he_val l]
  have h1 : (τ : ℂ) * w - (τ : ℂ) * (l : ℂ) = (τ : ℂ) * (w - (l : ℂ)) := by ring
  rw [h1, mul_pow, mul_pow]
  field_simp [hτ_ne]

private lemma integral_weierstrassP_tau_eq (τ : UpperHalfPlane) :
    (∫ t in (0 : ℝ)..1,
      (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) =
      -(τ : ℂ) * EisensteinSeries.G2 τ + 2 * Real.pi * Complex.I := by
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hS_coe : ((S • τ : UpperHalfPlane) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  have hrew : ∀ t : ℝ,
      (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ) =
        (τ : ℂ)⁻¹ *
          (tauPeriodPair (S • τ)).weierstrassP (((S • τ : UpperHalfPlane) : ℂ) / 2 + ((1 - t : ℝ) : ℂ)) := by
    intro t
    have harg : (1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ) =
        (τ : ℂ) * (-((S • τ : UpperHalfPlane) : ℂ) / 2 + (t : ℂ)) := by
      rw [hS_coe]
      field_simp [hτ_ne]
    rw [harg, weierstrassP_tau_mul_eq]
    have hmul : ((τ : ℂ) ^ 2)⁻¹ *
        (tauPeriodPair (S • τ)).weierstrassP (-((S • τ : UpperHalfPlane) : ℂ) / 2 + (t : ℂ)) * (τ : ℂ) =
        (τ : ℂ)⁻¹ *
          (tauPeriodPair (S • τ)).weierstrassP (-((S • τ : UpperHalfPlane) : ℂ) / 2 + (t : ℂ)) := by
      field_simp [hτ_ne]
    rw [hmul]
    congr 1
    rw [← PeriodPair.weierstrassP_neg]
    let oneL : (tauPeriodPair (S • τ)).lattice := ⟨1, (tauPeriodPair (S • τ)).ω₁_mem_lattice⟩
    have hper : -(-((S • τ : UpperHalfPlane) : ℂ) / 2 + (t : ℂ)) + (oneL : ℂ) =
        ((S • τ : UpperHalfPlane) : ℂ) / 2 + ((1 - t : ℝ) : ℂ) := by
      simp only [oneL, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [← PeriodPair.weierstrassP_add_coe (tauPeriodPair (S • τ)) _ oneL]
    rw [hper]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have hcomp :
      (∫ x in (0 : ℝ)..1,
        (tauPeriodPair (S • τ)).weierstrassP (((S • τ : UpperHalfPlane) : ℂ) / 2 + ((1 - x : ℝ) : ℂ))) =
      ∫ u in (0 : ℝ)..1,
        (tauPeriodPair (S • τ)).weierstrassP (((S • τ : UpperHalfPlane) : ℂ) / 2 + (u : ℂ)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (tauPeriodPair (S • τ)).weierstrassP (((S • τ : UpperHalfPlane) : ℂ) / 2 + (u : ℂ)))
      (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa using h
  rw [hcomp, integral_weierstrassP_eq_neg_G2 (S • τ)]
  have hS := EisensteinSeries.G2_S_transform τ
  have hS' : (τ : ℂ) * EisensteinSeries.G2 τ =
      (τ : ℂ)⁻¹ * EisensteinSeries.G2 (S • τ) + 2 * Real.pi * Complex.I := by
    have := congrArg (fun x => (τ : ℂ) * x) hS
    field_simp [hτ_ne] at this ⊢
    linear_combination this
  linear_combination hS'

end OMA.P_mo_497026

theorem OMA.solution : type_of% @OMA.S_mo_497026.main := by
  intro τ
  have h1 : (∫ t in (0 : ℝ)..1,
      (OMA.S_mo_497026.tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
      -EisensteinSeries.G2 τ :=
    OMA.P_mo_497026.integral_weierstrassP_eq_neg_G2 τ
  have h2 : (∫ t in (0 : ℝ)..1,
      (OMA.S_mo_497026.tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) =
      -(τ : ℂ) * EisensteinSeries.G2 τ + 2 * Real.pi * Complex.I :=
    OMA.P_mo_497026.integral_weierstrassP_tau_eq τ
  have hG2E2 : EisensteinSeries.G2 τ = ((Real.pi : ℂ) ^ 2 / 3) * EisensteinSeries.E2 τ := by
    simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  refine ⟨?_, ?_, ?_, h1, ?_, ?_, h2, ?_, ?_⟩
  · intro z hz
    exact (OMA.S_mo_497026.tauPeriodPair τ).derivWeierstrassP_sq z hz
  · simp
  · simp
  · rw [h1, hG2E2]
    ring
  · rw [h1, EisensteinSeries.G2_eq_tsum_cexp, riemannZeta_two]
    ring
  · rw [h2, hG2E2]
    ring
  · rw [h1, h2]
    ring
