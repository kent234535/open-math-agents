import OMAStatements.S_mo_212518

open Filter Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  intro P _ _ _
  rintro ⟨f, hf⟩
  have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, |(P p.1).coeff p.2 / f p - 1| < 1 / 2 := by
    have hmem : Metric.ball (1 : ℝ) (1 / 2) ∈ nhds (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [hf hmem] with p hp
    simpa [Metric.mem_ball, Real.dist_eq] using hp
  rw [Filter.eventually_prod_iff] at hev
  rcases hev with ⟨p₁, hp₁, p₂, hp₂, himp⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hp₁
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hp₂
  let k : ℕ := max N₂ ((P N₁).natDegree + 1)
  have hlt := himp (hN₁ N₁ le_rfl) (hN₂ k (le_max_left _ _))
  have hzero : (P N₁).coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hzero, zero_div] at hlt
  norm_num at hlt
