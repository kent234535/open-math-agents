import OMAStatements.S_mo_243700

open MeasureTheory Filter Set OMA.S_mo_243700
open scoped Topology

private lemma cutoffIdentity {L : ℝ} (hL : 0 < L) (b : ℝ → ℝ)
    (hc : ConcaveOn ℝ (Icc 0 L) b) (h₀ : b 0 = 0) (h₁ : b L = L)
    (hbelow : ∀ x ∈ Icc 0 L, b x ≤ x) : EqOn b id (Icc 0 L) := by
  intro x hx
  have ha : 0 ≤ x/L := div_nonneg hx.1 hL.le
  have hb : 0 ≤ 1-x/L := sub_nonneg.mpr ((div_le_one hL).mpr hx.2)
  have hmem₀ : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hmem₁ : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have h := hc.2 hmem₀ hmem₁ hb ha (by ring : (1-x/L)+x/L=1)
  have hxL : x/L*L = x := div_mul_cancel₀ _ hL.ne'
  simp only [h₀, h₁, smul_eq_mul, mul_zero, zero_add, hxL] at h
  exact le_antisymm (hbelow x hx) h

private lemma positivePartIntegrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hY : Integrable (fun y : ℝ => y) μ) (x : ℝ) :
    Integrable (fun y : ℝ => max (y-x) 0) μ := by
  have h := hY.sub (integrable_const x)
  convert (h.add h.abs).div_const 2 using 1
  funext y
  change max (y-x) 0 = ((y-x)+|y-x|)/2
  by_cases hy : 0 ≤ y-x
  · rw [max_eq_left hy, abs_of_nonneg hy]
    ring
  · rw [max_eq_right (le_of_not_ge hy), abs_of_neg (lt_of_not_ge hy)]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_243700.main := by
  intro L m μ _ b φ hL hm₀ hmL hsupport hbconv hb₀ hb₁ hbelow _ hφmap hinv hmean
  have hm : m ∈ Icc (0 : ℝ) L := ⟨hm₀, hmL.le⟩
  have hbid : EqOn b id (Icc 0 L) := cutoffIdentity hL b hbconv hb₀ hb₁ hbelow
  have hφ : EqOn φ id (Icc 0 L) := by
    intro z hz
    exact (hbid (hφmap hz)).symm.trans (hinv.1 hz)
  have hYmean : (∫ y : ℝ, y ∂μ) = m := hmean.symm.trans (hφ hm)
  have hAE : ∀ᵐ y ∂μ, y ∈ Icc 0 L := by
    rw [← hsupport]
    exact μ.support_mem_ae
  have hY : Integrable (fun y : ℝ => y) μ := by
    refine (integrable_const L).mono' continuous_id.aestronglyMeasurable ?_
    filter_upwards [hAE] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
  let h (x : ℝ) := m-x
  let g (x : ℝ) := ∫ y, max (y-x) 0 ∂μ
  let e (x : ℝ) := h x + g x
  have hYsub (x : ℝ) : ∫ y, y-x ∂μ = h x := by
    rw [integral_sub hY (integrable_const x), hYmean]
    simp [h]
  have hIntH : Integrable h μ := (integrable_const m).sub hY
  have hIntPart (x : ℝ) := positivePartIntegrable μ hY x
  have hgNonneg (x : ℝ) : 0 ≤ g x :=
    integral_nonneg (fun y => le_max_right _ _)
  have hgLower (x : ℝ) : h x ≤ g x := by
    rw [← hYsub x]
    exact integral_mono (hY.sub (integrable_const x)) (hIntPart x) (fun _ => le_max_left _ _)
  have hgAnti : Antitone g := by
    intro u v huv
    exact integral_mono (hIntPart v) (hIntPart u) (fun x => max_le_max_right 0 (by linarith))
  have hIntG : Integrable g μ := by
    refine (integrable_const L).mono' hgAnti.measurable.aestronglyMeasurable ?_
    filter_upwards [hAE] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hgNonneg x)]
    have hB : g x ≤ ∫ _y : ℝ, L ∂μ := by
      refine integral_mono_ae (hIntPart x) (integrable_const L) ?_
      filter_upwards [hAE] with y hy
      exact max_le (by linarith [hx.1, hy.2]) hL.le
    simpa using hB
  have hIntE : Integrable e μ := hIntH.add hIntG
  have payoffForm (s : ℝ) :
      payoff μ b m s = (∫ x in Iic s, e x ∂μ) + μ.real (Ioc s m) * ∫ x in Ioc s m, h x ∂μ := by
    unfold payoff
    have hfirst :
        (∫ x in Iic s, ∫ y, if x < y then 2*y-b x-x else y-b x ∂μ ∂μ) =
          ∫ x in Iic s, e x ∂μ := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [hAE] with x hx _
      have heq :
          (fun y : ℝ => if x < y then 2*y-b x-x else y-b x) =
            fun y => (y-x)+max (y-x) 0 := by
        funext y
        have hb : b x = x := hbid hx
        by_cases hy : x < y
        · rw [if_pos hy, hb, max_eq_left (sub_nonneg.mpr hy.le)]
          ring
        · rw [if_neg hy, hb, max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))]
          ring
      have hsub : Integrable (fun y : ℝ => y - x) μ := hY.sub (integrable_const x)
      rw [heq, integral_add hsub (hIntPart x), hYsub x]
      <;> rfl
    rw [hfirst]
    simp_rw [hYsub, setIntegral_const, smul_eq_mul]
  intro s hs t ht hst
  have hsL : s ∈ Icc (0 : ℝ) L := ⟨hs.1, hs.2.trans hmL.le⟩
  have htL : t ∈ Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hmL.le⟩
  have hφs : φ s = s := hφ hsL
  have hφt : φ t = t := hφ htL
  have hφm : φ m = m := hφ hm
  change payoff μ b (φ m) (φ s) < payoff μ b (φ m) (φ t)
  rw [hφs, hφt, hφm, payoffForm s, payoffForm t]
  let S := Ioc s t
  let U := Ioc t m
  let J := ∫ x in S, h x ∂μ
  let K := ∫ x in U, h x ∂μ
  let q := μ.real S
  let p := μ.real U
  have hS : MeasurableSet S := measurableSet_Ioc
  have hU : MeasurableSet U := measurableSet_Ioc
  have hsplit : Ioc s m = S ∪ U := by
    ext x
    change s < x ∧ x ≤ m ↔ (s < x ∧ x ≤ t) ∨ (t < x ∧ x ≤ m)
    constructor
    · intro hx
      by_cases hz : x ≤ t
      · exact Or.inl ⟨hx.1, hz⟩
      · exact Or.inr ⟨lt_of_not_ge hz, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.trans ht.2⟩
      · exact ⟨hst.trans hx.1, hx.2⟩
  have hsplit' : Iic t = Iic s ∪ S := by
    ext x
    change x ≤ t ↔ x ≤ s ∨ (s < x ∧ x ≤ t)
    constructor
    · intro hx
      by_cases hz : x ≤ s
      · exact Or.inl hz
      · exact Or.inr ⟨lt_of_not_ge hz, hx⟩
    · rintro (hx | hx)
      · exact hx.trans hst.le
      · exact hx.2
  have hdis : Disjoint S U := disjoint_left.mpr fun _ hx hx' => (not_lt_of_ge hx.2) hx'.1
  have hdis' : Disjoint (Iic s) S := disjoint_left.mpr fun _ hx hx' => (not_lt_of_ge hx) hx'.1
  have hmass : μ.real (Ioc s m) = q+p := by
    rw [hsplit, measureReal_union hdis hU]
  have htail : (∫ x in Ioc s m, h x ∂μ) = J+K := by
    rw [hsplit, setIntegral_union hdis hU hIntH.integrableOn hIntH.integrableOn]
  have hhead :
      (∫ x in Iic t, e x ∂μ) = (∫ x in Iic s, e x ∂μ)+(∫ x in S, e x ∂μ) := by
    rw [hsplit', setIntegral_union hdis' hS hIntE.integrableOn hIntE.integrableOn]
  have hple : ∀ T : Set ℝ, μ.real T ≤ 1 := fun T =>
    (measureReal_mono (subset_univ T)).trans_eq (by simp)
  have hJnonneg : 0 ≤ J := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact sub_nonneg.mpr (hx.2.trans ht.2)
  have hKle : K ≤ m-t := calc
    _ ≤ ∫ _x in U, m-t ∂μ :=
      setIntegral_mono_on hIntH.integrableOn (integrable_const (m-t)).integrableOn hU
        (fun x hx => by dsimp [h]; linarith [hx.1])
    _ = p*(m-t) := by simp [p, setIntegral_const, smul_eq_mul]
    _ ≤ m-t := mul_le_of_le_one_left (sub_nonneg.mpr ht.2) (hple U)
  have hJstrict : q*(m-t) < J := by
    have hd : Integrable (fun x : ℝ => t-x) μ := (integrable_const t).sub hY
    have hnonneg : 0 ≤ᵐ[μ.restrict S] (fun x => t-x) := by
      filter_upwards [ae_restrict_mem hS] with x hx
      exact sub_nonneg.mpr hx.2
    have hpos : 0 < ∫ x in S, t-x ∂μ := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hd.integrableOn).mpr
      have hmS : (s+t)/2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
      have hmSup : (s+t)/2 ∈ μ.support := by
        rw [hsupport]
        exact ⟨by linarith [hs.1, ht.1], by linarith [hsL.2, htL.2]⟩
      have hpos := (Measure.mem_support_iff_forall ((s+t)/2)).mp hmSup _
        (isOpen_Ioo.mem_nhds hmS)
      exact hpos.trans_le (measure_mono fun x hx =>
        ⟨Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt hx.2)), hx.1, hx.2.le⟩)
    have hdEq : J = q*(m-t)+(∫ x in S, t-x ∂μ) := by
      have hfun : h = fun x => (m-t)+(t-x) := by
        funext x
        dsimp [h]
        ring
      unfold J
      rw [hfun, integral_add (integrable_const (m-t)) hd.integrableOn,
        setIntegral_const, smul_eq_mul]
    linarith only [hdEq, hpos]
  have hEval : 2*J ≤ ∫ x in S, e x ∂μ := by
    have hcomp := setIntegral_mono_on hIntH.integrableOn hIntG.integrableOn hS
      (fun x _ => hgLower x)
    unfold e
    rw [integral_add hIntH.integrableOn hIntG.integrableOn]
    change J ≤ (∫ x in S, g x ∂μ) at hcomp
    change 2*J ≤ J + (∫ x in S, g x ∂μ)
    linarith
  have h1 : (q+p)*J ≤ J := by
    rw [← hmass]
    exact mul_le_of_le_one_left hJnonneg (hple _)
  have h2 : q*K ≤ q*(m-t) := mul_le_mul_of_nonneg_left hKle measureReal_nonneg
  rw [hhead, hmass, htail]
  change (∫ x in Iic s, e x ∂μ) + (q+p)*(J+K) <
    (∫ x in Iic s, e x ∂μ)+(∫ x in S, e x ∂μ)+p*K
  nlinarith only [h1, h2, hJstrict, hEval]
