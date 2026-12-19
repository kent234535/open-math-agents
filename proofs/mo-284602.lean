import OMAStatements.S_mo_284602

open OMA.S_mo_284602 Filter Function.Periodic
open scoped Topology

private theorem into_disk {z : ℂ} (hz : 0 < z.im) : qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using norm_qParam_lt_one (h := 1) one_pos hz

private theorem cover {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hn : w ≠ 0) :
    ∃ z : ℂ, 0 < z.im ∧ qParam 1 z = w := by
  have e := qParam_right_inv (h := 1) one_ne_zero hn
  refine ⟨invQParam 1 w, (norm_qParam_lt_iff one_pos 0 _).mp ?_, e⟩
  simpa [e, Metric.mem_ball] using hw

private theorem at_cusp {F : ℂ → ℂ} (h : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  exact (h.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).continuousAt.tendsto.comp
    ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)

theorem OMA.solution : type_of% @OMA.S_mo_284602.main := by
  have ev : ∀ᶠ z : ℂ in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  constructor
  · intro f
    constructor
    · rintro ⟨hp,hd,hb⟩
      have hp' : Function.Periodic f ((1 : ℝ) : ℂ) := by simpa using hp
      refine ⟨cuspFunction 1 f, ?_, funext fun z => (eq_cuspFunction one_ne_zero hp' z).symm⟩
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      by_cases h : w = 0
      · subst w
        exact differentiableAt_cuspFunction_zero one_pos hp' (ev.mono hd) hb
      · obtain ⟨z,hz,rfl⟩ := cover hw h
        exact differentiableAt_cuspFunction one_ne_zero hp' (hd z hz)
    · rintro ⟨F,hF,rfl⟩
      refine ⟨?_, ?_, (at_cusp hF).isBigO_one ℝ⟩
      · intro z
        simp only [Function.comp_apply, qParam, Complex.ofReal_one, div_one, mul_add, mul_one,
          Complex.exp_periodic _]
      · intro z hz
        exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (into_disk hz))).comp z
          (differentiable_qParam (h := 1) z)
  · intro F hF
    refine ⟨at_cusp hF, ?_, ?_⟩
    · intro z hz
      simpa only [sub_zero, smul_eq_mul, mul_assoc] using
        Complex.hasSum_taylorSeries_on_ball hF (into_disk hz)
    · intro G hG e w hw
      by_cases h : w = 0
      · subst w
        have : NeBot (comap Complex.im atTop) := by
          rw [Filter.comap_neBot_iff]
          intro s hs
          obtain ⟨r,hr⟩ := Filter.nonempty_of_mem hs
          exact ⟨⟨0,r⟩,hr⟩
        exact tendsto_nhds_unique (at_cusp hF) ((at_cusp hG).congr' (ev.mono fun z hz => (e z hz).symm))
      · obtain ⟨z,hz,rfl⟩ := cover hw h
        exact e z hz
