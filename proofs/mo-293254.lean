import OMAStatements.S_mo_293254

open Real OMA.S_mo_293254

private lemma eulerMap_norm_sq (τ θ φ : ℝ) :
    let p := eulerMap τ θ φ
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 := by
  dsimp [eulerMap]
  have h1 := cos_sq_add_sin_sq ((τ + φ) / 2)
  have h2 := cos_sq_add_sin_sq ((τ - φ) / 2)
  have h3 := cos_sq_add_sin_sq (θ / 2)
  linear_combination cos (θ / 2) ^ 2 * h1 + sin (θ / 2) ^ 2 * h2 + h3

private lemma eulerMap_pullback_metric
    (τ θ φ : ℝ → ℝ) (t dτ dθ dφ : ℝ)
    (hτ : HasDerivAt τ dτ t) (hθ : HasDerivAt θ dθ t) (hφ : HasDerivAt φ dφ t) :
    ∃ dx₁ dx₂ dx₃ dx₄ : ℝ,
      HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).1) dx₁ t ∧
      HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.1) dx₂ t ∧
      HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.2.1) dx₃ t ∧
      HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.2.2) dx₄ t ∧
      dx₁ ^ 2 + dx₂ ^ 2 + dx₃ ^ 2 + dx₄ ^ 2 = bergerQuad 1 (θ t) dτ dθ dφ := by
  have hθ2 : HasDerivAt (fun s => θ s / 2) (dθ / 2) t := hθ.div_const 2
  have ha : HasDerivAt (fun s => (τ s + φ s) / 2) ((dτ + dφ) / 2) t :=
    (hτ.add hφ).div_const 2
  have hb : HasDerivAt (fun s => (τ s - φ s) / 2) ((dτ - dφ) / 2) t :=
    (hτ.sub hφ).div_const 2
  have hct : HasDerivAt (fun s => cos (θ s / 2)) (-sin (θ t / 2) * (dθ / 2)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_cos (θ t / 2)).comp t hθ2
  have hst : HasDerivAt (fun s => sin (θ s / 2)) (cos (θ t / 2) * (dθ / 2)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_sin (θ t / 2)).comp t hθ2
  have hca : HasDerivAt (fun s => cos ((τ s + φ s) / 2))
      (-sin ((τ t + φ t) / 2) * ((dτ + dφ) / 2)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_cos ((τ t + φ t) / 2)).comp t ha
  have hsa : HasDerivAt (fun s => sin ((τ s + φ s) / 2))
      (cos ((τ t + φ t) / 2) * ((dτ + dφ) / 2)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_sin ((τ t + φ t) / 2)).comp t ha
  have hcb : HasDerivAt (fun s => cos ((τ s - φ s) / 2))
      (-sin ((τ t - φ t) / 2) * ((dτ - dφ) / 2)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_cos ((τ t - φ t) / 2)).comp t hb
  have hsb : HasDerivAt (fun s => sin ((τ s - φ s) / 2))
      (cos ((τ t - φ t) / 2) * ((dτ - dφ) / 2)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_sin ((τ t - φ t) / 2)).comp t hb
  refine ⟨_, _, _, _, hct.mul hca, hct.mul hsa, hst.mul hcb, hst.mul hsb, ?_⟩
  dsimp [bergerQuad]
  have h1 := cos_sq_add_sin_sq ((τ t + φ t) / 2)
  have h2 := cos_sq_add_sin_sq ((τ t - φ t) / 2)
  have h3 := cos_sq_add_sin_sq (θ t / 2)
  have h4 := cos_sq_add_sin_sq (θ t)
  have hcos2 : cos (θ t) = cos (θ t / 2) ^ 2 - sin (θ t / 2) ^ 2 := by
    have h := cos_add (θ t / 2) (θ t / 2)
    rw [show θ t / 2 + θ t / 2 = θ t by ring] at h
    linear_combination h
  linear_combination
    (sin (θ t / 2) ^ 2 * (dθ / 2) ^ 2 + cos (θ t / 2) ^ 2 * ((dτ + dφ) / 2) ^ 2) * h1 +
    (cos (θ t / 2) ^ 2 * (dθ / 2) ^ 2 + sin (θ t / 2) ^ 2 * ((dτ - dφ) / 2) ^ 2) * h2 +
    (dθ ^ 2 / 4 + dτ ^ 2 / 4 + dφ ^ 2 / 4) * h3 -
    (dφ ^ 2 / 4) * h4 -
    (dτ * dφ / 2) * hcos2

private lemma eulerMap_inner_product (τ₁ θ₁ φ₁ τ₂ θ₂ φ₂ : ℝ) :
    let p := eulerMap τ₁ θ₁ φ₁
    let q := eulerMap τ₂ θ₂ φ₂
    let ip := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2
    ip = cos (θ₁ / 2) * cos (θ₂ / 2) * cos (((τ₂ - τ₁) + (φ₂ - φ₁)) / 2) +
         sin (θ₁ / 2) * sin (θ₂ / 2) * cos (((τ₂ - τ₁) - (φ₂ - φ₁)) / 2) ∧
    -1 ≤ ip ∧ ip ≤ 1 ∧ cos (arccos ip) = ip := by
  intro p q ip
  have hip : ip = cos (θ₁ / 2) * cos (θ₂ / 2) * cos (((τ₂ - τ₁) + (φ₂ - φ₁)) / 2) +
      sin (θ₁ / 2) * sin (θ₂ / 2) * cos (((τ₂ - τ₁) - (φ₂ - φ₁)) / 2) := by
    dsimp [ip, p, q, eulerMap]
    have ha : ((τ₂ - τ₁) + (φ₂ - φ₁)) / 2 = (τ₂ + φ₂) / 2 - (τ₁ + φ₁) / 2 := by ring
    have hb : ((τ₂ - τ₁) - (φ₂ - φ₁)) / 2 = (τ₂ - φ₂) / 2 - (τ₁ - φ₁) / 2 := by ring
    rw [ha, hb, cos_sub, cos_sub]
    ring
  have hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 :=
    eulerMap_norm_sq τ₁ θ₁ φ₁
  have hq : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 :=
    eulerMap_norm_sq τ₂ θ₂ φ₂
  have hlo : -1 ≤ ip := by
    dsimp [ip]
    nlinarith [sq_nonneg (p.1 + q.1), sq_nonneg (p.2.1 + q.2.1),
      sq_nonneg (p.2.2.1 + q.2.2.1), sq_nonneg (p.2.2.2 + q.2.2.2)]
  have hhi : ip ≤ 1 := by
    dsimp [ip]
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1),
      sq_nonneg (p.2.2.1 - q.2.2.1), sq_nonneg (p.2.2.2 - q.2.2.2)]
  exact ⟨hip, hlo, hhi, cos_arccos hlo hhi⟩

private lemma bergerQuad_bounds (lam θ dτ dθ dφ : ℝ) (hlam : 0 < lam) :
    min 1 lam ^ 2 * bergerQuad 1 θ dτ dθ dφ ≤ bergerQuad lam θ dτ dθ dφ ∧
    bergerQuad lam θ dτ dθ dφ ≤ max 1 lam ^ 2 * bergerQuad 1 θ dτ dθ dφ ∧
    (dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4 ≤ bergerQuad lam θ dτ dθ dφ ∧
    ((dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4 = bergerQuad lam θ dτ dθ dφ ↔
      dτ + cos θ * dφ = 0) := by
  dsimp [bergerQuad]
  have hA : 0 ≤ (dτ + cos θ * dφ) ^ 2 := sq_nonneg _
  have hB : 0 ≤ dθ ^ 2 + sin θ ^ 2 * dφ ^ 2 := by positivity
  have hmin_nonneg : 0 ≤ min 1 lam := le_min zero_le_one (le_of_lt hlam)
  have hmin1 : min 1 lam ^ 2 ≤ 1 := by nlinarith [min_le_left 1 lam]
  have hmin2 : min 1 lam ^ 2 ≤ lam ^ 2 := by nlinarith [min_le_right 1 lam]
  have hmax1 : 1 ≤ max 1 lam ^ 2 := by nlinarith [le_max_left 1 lam]
  have hmax2 : lam ^ 2 ≤ max 1 lam ^ 2 := by nlinarith [le_max_right 1 lam]
  refine ⟨by nlinarith, by nlinarith, by nlinarith [sq_nonneg lam], ?_⟩
  constructor
  · intro heq
    have hzero : lam ^ 2 * (dτ + cos θ * dφ) ^ 2 = 0 := by linarith
    have hsq : (dτ + cos θ * dφ) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hlam.ne')
    exact sq_eq_zero_iff.mp hsq
  · intro hzero
    rw [hzero]
    ring

private lemma squashed_hopf_fiber
    (lam τ h c L : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hτ_nonneg : 0 ≤ τ) (hτ_le : τ ≤ 2 * π) (hL_pos : 0 < L)
    (hunit : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (hret : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2)
    (hang : 2 * π + (1 - lam ^ 2) * c * L = τ) :
    L = √(π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2) ∧
    lam * τ / 2 < L := by
  have h1m : 0 < 1 - lam ^ 2 := by nlinarith
  have hcL : c * L = -(2 * π - τ) / (1 - lam ^ 2) := by
    rw [eq_div_iff h1m.ne']
    linarith
  have hLsq : L ^ 2 = π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 := by
    have h4L : 4 * L ^ 2 - lam ^ 2 * (1 - lam ^ 2) * (c * L) ^ 2 = 4 * π ^ 2 := by
      have hsub : h ^ 2 + lam ^ 4 * c ^ 2 = 4 - lam ^ 2 * (1 - lam ^ 2) * c ^ 2 := by
        linear_combination hunit
      rw [hsub] at hret
      linear_combination hret
    rw [hcL] at h4L
    have hne : (1 - lam ^ 2) ≠ 0 := h1m.ne'
    have hsimp : lam ^ 2 * (1 - lam ^ 2) * (-(2 * π - τ) / (1 - lam ^ 2)) ^ 2 =
        lam ^ 2 * (2 * π - τ) ^ 2 / (1 - lam ^ 2) := by
      rw [div_pow, neg_sq, mul_div_assoc', mul_comm (lam ^ 2) (1 - lam ^ 2), mul_assoc,
        pow_two (1 - lam ^ 2), mul_div_mul_left _ _ hne]
    rw [hsimp] at h4L
    have h1 : 4 * (1 - lam ^ 2) * L ^ 2 =
        4 * (1 - lam ^ 2) * π ^ 2 + lam ^ 2 * (2 * π - τ) ^ 2 := by
      have hmul := congrArg (fun x => x * (1 - lam ^ 2)) h4L
      rw [sub_mul, div_mul_cancel₀ _ hne] at hmul
      linarith
    set K : ℝ := 4 * (1 - lam ^ 2) with hK_def
    have hK_ne : K ≠ 0 := by positivity
    apply mul_left_cancel₀ hK_ne
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hK_ne]
    linarith
  have hL_eq : L = √(π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2) := by
    rw [← hLsq, sqrt_sq (le_of_lt hL_pos)]
  have hpi_pos : 0 < π := pi_pos
  have hlt : lam * τ / 2 < L := by
    have hsq_lt : (lam * τ / 2) ^ 2 < L ^ 2 := by
      rw [hLsq]
      have hextra : 0 ≤ lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 := by positivity
      have h1 : lam * τ / 2 < π := by nlinarith
      have h2 : 0 ≤ lam * τ / 2 := by positivity
      nlinarith
    nlinarith [sq_nonneg (L - lam * τ / 2)]
  exact ⟨hL_eq, hlt⟩

private lemma stretched_hopf_fiber_iff
    (lam τ : ℝ) (hlam : 1 < lam) (hτ_le : τ ≤ 2 * π) :
    (∃ h c L : ℝ, 0 < L ∧ h ^ 2 + lam ^ 2 * c ^ 2 = 4 ∧
      (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2 ∧
      2 * π + (1 - lam ^ 2) * c * L = τ) ↔
    2 * π / lam ^ 2 ≤ τ := by
  have hm1 : 0 < lam ^ 2 - 1 := by nlinarith
  have hlam2_pos : 0 < lam ^ 2 := by nlinarith
  have hpi_pos : 0 < π := pi_pos
  constructor
  · rintro ⟨h, c, L, hL_pos, hunit, hret, hang⟩
    have hcL : c * L = (2 * π - τ) / (lam ^ 2 - 1) := by
      rw [eq_div_iff hm1.ne']
      linarith
    have h4L : 4 * L ^ 2 + lam ^ 2 * (lam ^ 2 - 1) * (c * L) ^ 2 = 4 * π ^ 2 := by
      have hsub : h ^ 2 + lam ^ 4 * c ^ 2 = 4 + lam ^ 2 * (lam ^ 2 - 1) * c ^ 2 := by
        linear_combination hunit
      rw [hsub] at hret
      linear_combination hret
    have hbound : lam ^ 2 * (c * L) ^ 2 ≤ 4 * L ^ 2 := by
      have h1 : lam ^ 2 * c ^ 2 ≤ 4 := by nlinarith [sq_nonneg h]
      nlinarith [sq_nonneg L]
    have htot : lam ^ 4 * (c * L) ^ 2 ≤ 4 * π ^ 2 := by nlinarith
    rw [hcL, div_pow, ← mul_div_assoc] at htot
    have hmul : lam ^ 4 * (2 * π - τ) ^ 2 ≤ 4 * π ^ 2 * (lam ^ 2 - 1) ^ 2 :=
      (div_le_iff₀ (pow_pos hm1 2)).mp htot
    have hlin : lam ^ 2 * (2 * π - τ) ≤ 2 * π * (lam ^ 2 - 1) := by
      have ha : 0 ≤ lam ^ 2 * (2 * π - τ) := by nlinarith
      have hb : 0 ≤ 2 * π * (lam ^ 2 - 1) := by nlinarith
      nlinarith
    rw [div_le_iff₀ hlam2_pos]
    linarith
  · intro hτ_ge
    have h2pi_le : 2 * π ≤ lam ^ 2 * τ := by
      have h := (div_le_iff₀ hlam2_pos).mp hτ_ge
      linarith
    have hdiff_le : lam ^ 2 * (2 * π - τ) ≤ 2 * π * (lam ^ 2 - 1) := by linarith
    have hdiff_nonneg : 0 ≤ 2 * π - τ := by linarith
    have hrad_pos : 0 < π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2 := by
      have hsq : lam ^ 4 * (2 * π - τ) ^ 2 ≤ 4 * π ^ 2 * (lam ^ 2 - 1) ^ 2 := by
        nlinarith [mul_nonneg (le_of_lt hlam2_pos) hdiff_nonneg]
      have h1 : lam ^ 2 * (2 * π - τ) ^ 2 < 4 * π ^ 2 * (lam ^ 2 - 1) := by
        have h2 : lam ^ 4 * (2 * π - τ) ^ 2 < 4 * π ^ 2 * (lam ^ 2 - 1) * lam ^ 2 := by
          nlinarith [sq_pos_of_pos hpi_pos]
        nlinarith
      rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (lam ^ 2 - 1))]
      linarith
    let L : ℝ := √(π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2)
    have hL_pos : 0 < L := sqrt_pos.mpr hrad_pos
    have hLsq : L ^ 2 = π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2 :=
      sq_sqrt (le_of_lt hrad_pos)
    let c : ℝ := (2 * π - τ) / ((lam ^ 2 - 1) * L)
    have hcL : c * L = (2 * π - τ) / (lam ^ 2 - 1) := by
      dsimp [c]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hL_pos.ne']
    have h4L : 4 * L ^ 2 + lam ^ 2 * (lam ^ 2 - 1) * (c * L) ^ 2 = 4 * π ^ 2 := by
      rw [hLsq, hcL, div_pow]
      have hne : (lam ^ 2 - 1) ≠ 0 := hm1.ne'
      have h1 : 4 * (lam ^ 2 - 1) * (π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2) =
          4 * (lam ^ 2 - 1) * π ^ 2 - lam ^ 2 * (2 * π - τ) ^ 2 := by
        set K : ℝ := 4 * (lam ^ 2 - 1)
        have hK_ne : K ≠ 0 := by positivity
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hK_ne]
      have h2 : lam ^ 2 * (lam ^ 2 - 1) * ((2 * π - τ) ^ 2 / (lam ^ 2 - 1) ^ 2) =
          lam ^ 2 * (2 * π - τ) ^ 2 / (lam ^ 2 - 1) := by
        rw [mul_div_assoc', mul_comm (lam ^ 2) (lam ^ 2 - 1), mul_assoc,
          pow_two (lam ^ 2 - 1), mul_div_mul_left _ _ hne]
      rw [h2]
      have h3 : (4 * (π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2) +
          lam ^ 2 * (2 * π - τ) ^ 2 / (lam ^ 2 - 1)) * (lam ^ 2 - 1) =
          4 * π ^ 2 * (lam ^ 2 - 1) := by
        rw [add_mul, div_mul_cancel₀ _ hne]
        linarith
      exact mul_right_cancel₀ hne h3
    have hsq_nonneg : 0 ≤ 4 - lam ^ 2 * c ^ 2 := by
      have hmul : lam ^ 2 * (c * L) ^ 2 ≤ 4 * L ^ 2 := by
        have htot : lam ^ 4 * (c * L) ^ 2 ≤ 4 * π ^ 2 := by
          rw [hcL, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hm1 2)]
          nlinarith [mul_nonneg (le_of_lt hlam2_pos) hdiff_nonneg]
        nlinarith
      have h1 : lam ^ 2 * c ^ 2 * L ^ 2 ≤ 4 * L ^ 2 := by linarith
      have h2 : lam ^ 2 * c ^ 2 ≤ 4 := le_of_mul_le_mul_right h1 (pow_pos hL_pos 2)
      linarith
    refine ⟨√(4 - lam ^ 2 * c ^ 2), c, L, hL_pos, ?_, ?_, ?_⟩
    · rw [sq_sqrt hsq_nonneg]; ring
    · rw [sq_sqrt hsq_nonneg]
      linear_combination h4L
    · have h1 : (1 - lam ^ 2) * c * L = -(lam ^ 2 - 1) * (c * L) := by ring
      rw [h1, hcL, neg_mul, mul_div_cancel₀ _ hm1.ne']
      ring

private lemma stretched_hopf_fiber_formula
    (lam τ h c L : ℝ) (hlam : 1 < lam)
    (hτ_ge : 2 * π / lam ^ 2 ≤ τ) (hL_pos : 0 < L)
    (hunit : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (hret : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2)
    (hang : 2 * π + (1 - lam ^ 2) * c * L = τ) :
    L = √(π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2) ∧
    (lam * τ / 2) ^ 2 - L ^ 2 = (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) ∧
    L ≤ lam * τ / 2 ∧
    (2 * π / lam ^ 2 < τ → L < lam * τ / 2) := by
  have hm1 : 0 < lam ^ 2 - 1 := by nlinarith
  have hlam2_pos : 0 < lam ^ 2 := by nlinarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos (by positivity) hlam2_pos) hτ_ge
  have hcL : c * L = (2 * π - τ) / (lam ^ 2 - 1) := by
    rw [eq_div_iff hm1.ne']
    linarith
  have h4L : 4 * L ^ 2 + lam ^ 2 * (lam ^ 2 - 1) * (c * L) ^ 2 = 4 * π ^ 2 := by
    have hsub : h ^ 2 + lam ^ 4 * c ^ 2 = 4 + lam ^ 2 * (lam ^ 2 - 1) * c ^ 2 := by
      linear_combination hunit
    rw [hsub] at hret
    linear_combination hret
  have hLsq : L ^ 2 = π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2 := by
    rw [hcL, div_pow] at h4L
    have hne : (lam ^ 2 - 1) ≠ 0 := hm1.ne'
    have h2 : lam ^ 2 * (lam ^ 2 - 1) * ((2 * π - τ) ^ 2 / (lam ^ 2 - 1) ^ 2) =
        lam ^ 2 * (2 * π - τ) ^ 2 / (lam ^ 2 - 1) := by
      rw [mul_div_assoc', mul_comm (lam ^ 2) (lam ^ 2 - 1), mul_assoc,
        pow_two (lam ^ 2 - 1), mul_div_mul_left _ _ hne]
    rw [h2] at h4L
    have h3 : 4 * (lam ^ 2 - 1) * L ^ 2 =
        4 * (lam ^ 2 - 1) * π ^ 2 - lam ^ 2 * (2 * π - τ) ^ 2 := by
      have hmul := congrArg (fun x => x * (lam ^ 2 - 1)) h4L
      rw [add_mul, div_mul_cancel₀ _ hne] at hmul
      linarith
    set K : ℝ := 4 * (lam ^ 2 - 1) with hK_def
    have hK_ne : K ≠ 0 := by positivity
    apply mul_left_cancel₀ hK_ne
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hK_ne]
    linarith
  have hL_eq : L = √(π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2) := by
    rw [← hLsq, sqrt_sq (le_of_lt hL_pos)]
  have hdiff : (lam * τ / 2) ^ 2 - L ^ 2 = (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by
    rw [hLsq]
    set K : ℝ := 4 * (lam ^ 2 - 1) with hK_def
    have hK_ne : K ≠ 0 := by positivity
    apply mul_left_cancel₀ hK_ne
    rw [mul_div_cancel₀ _ hK_ne, mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hK_ne, hK_def]
    ring
  have hvert_pos : 0 < lam * τ / 2 := by positivity
  have hle : L ≤ lam * τ / 2 := by
    have hsq_le : L ^ 2 ≤ (lam * τ / 2) ^ 2 := by
      have hnonneg : 0 ≤ (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by positivity
      linarith
    nlinarith
  have hstrict : 2 * π / lam ^ 2 < τ → L < lam * τ / 2 := by
    intro hlt
    have hpos_num : 0 < lam ^ 2 * τ - 2 * π := by
      have h1 := (div_lt_iff₀ hlam2_pos).mp hlt
      linarith
    have hsq_lt : L ^ 2 < (lam * τ / 2) ^ 2 := by
      have hpos_rhs : 0 < (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by positivity
      linarith
    nlinarith
  exact ⟨hL_eq, hdiff, hle, hstrict⟩

theorem OMA.solution : type_of% @OMA.S_mo_293254.main :=
  ⟨⟨eulerMap_norm_sq, eulerMap_pullback_metric, eulerMap_inner_product⟩,
   bergerQuad_bounds,
   ⟨squashed_hopf_fiber, stretched_hopf_fiber_iff, stretched_hopf_fiber_formula⟩⟩
