import OMAStatements.S_mo_237387

open OMA.S_mo_237387

private theorem norm_eq_one_of_mem_ball_and_eval_one
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) {x : X}
    (hx : x ∈ Metric.closedBall (0 : X) 1) (hfx : f x = 1) : ‖x‖ = 1 := by
  have hxle : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have h1 : (1 : ℝ) ≤ ‖x‖ := by
    have hle1 : ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    have hle2 : ‖f‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
    rw [hfx, norm_one] at hle1
    rw [one_mul] at hle2
    exact le_trans hle1 hle2
  exact le_antisymm hxle h1

private theorem strictly_convex_extreme_unit
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSC : IsStrictlyConvexBall X) (z : X) (hz : ‖z‖ = 1) :
    z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := by
  refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hz], ?_⟩
  intro x hx y hy hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hxle : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hyle : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have htri : (1 : ℝ) ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      (1 : ℝ) = ‖z‖ := hz.symm
      _ = ‖a • x + b • y‖ := by rw [hcomb]
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = |a| * ‖x‖ + |b| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖x‖ + b * ‖y‖ := by rw [abs_of_pos ha, abs_of_pos hb]
  have hx1 : ‖x‖ = 1 := by
    by_contra hne
    have hxlt : ‖x‖ < 1 := lt_of_le_of_ne hxle hne
    have h1 : a * ‖x‖ < a * 1 := mul_lt_mul_of_pos_left hxlt ha
    have h2 : b * ‖y‖ ≤ b * 1 := mul_le_mul_of_nonneg_left hyle (le_of_lt hb)
    have hsum : a * ‖x‖ + b * ‖y‖ < 1 := by
      calc
        a * ‖x‖ + b * ‖y‖ < a * 1 + b * 1 := add_lt_add_of_lt_of_le h1 h2
        _ = a + b := by rw [mul_one, mul_one]
        _ = 1 := hab
    exact not_lt_of_ge htri hsum
  have hy1 : ‖y‖ = 1 := by
    by_contra hne
    have hylt : ‖y‖ < 1 := lt_of_le_of_ne hyle hne
    have h1 : a * ‖x‖ ≤ a * 1 := mul_le_mul_of_nonneg_left hxle (le_of_lt ha)
    have h2 : b * ‖y‖ < b * 1 := mul_lt_mul_of_pos_left hylt hb
    have hsum : a * ‖x‖ + b * ‖y‖ < 1 := by
      calc
        a * ‖x‖ + b * ‖y‖ < a * 1 + b * 1 := add_lt_add_of_le_of_lt h1 h2
        _ = a + b := by rw [mul_one, mul_one]
        _ = 1 := hab
    exact not_lt_of_ge htri hsum
  have hxy : x = y := by
    by_contra hne
    have hlt2 : ‖x + y‖ < 2 := hSC x y hx1 hy1 hne
    cases le_total a b with
    | inl hle =>
      have hdecomp : a • x + b • y = a • (x + y) + (b - a) • y := by
        rw [smul_add, sub_smul, add_assoc, add_sub_cancel]
      have hle_z : (1 : ℝ) ≤ a * ‖x + y‖ + (b - a) * 1 := by
        calc
          (1 : ℝ) = ‖z‖ := hz.symm
          _ = ‖a • (x + y) + (b - a) • y‖ := by rw [← hcomb, hdecomp]
          _ ≤ ‖a • (x + y)‖ + ‖(b - a) • y‖ := norm_add_le _ _
          _ = a * ‖x + y‖ + (b - a) * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr hle), hy1]
      have hlt1 : a * ‖x + y‖ + (b - a) * 1 < 1 := by
        have h1 : a * ‖x + y‖ < a * 2 := mul_lt_mul_of_pos_left hlt2 ha
        calc
          a * ‖x + y‖ + (b - a) * 1 < a * 2 + (b - a) * 1 := by linarith
          _ = a + b := by ring
          _ = 1 := hab
      exact not_lt_of_ge hle_z hlt1
    | inr hle =>
      have hdecomp : a • x + b • y = b • (x + y) + (a - b) • x := by
        rw [smul_add, sub_smul, add_comm (b • x) (b • y), add_assoc, add_sub_cancel, add_comm]
      have hle_z : (1 : ℝ) ≤ b * ‖x + y‖ + (a - b) * 1 := by
        calc
          (1 : ℝ) = ‖z‖ := hz.symm
          _ = ‖b • (x + y) + (a - b) • x‖ := by rw [← hcomb, hdecomp]
          _ ≤ ‖b • (x + y)‖ + ‖(a - b) • x‖ := norm_add_le _ _
          _ = b * ‖x + y‖ + (a - b) * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hb, abs_of_nonneg (sub_nonneg.mpr hle), hx1]
      have hlt1 : b * ‖x + y‖ + (a - b) * 1 < 1 := by
        have h1 : b * ‖x + y‖ < b * 2 := mul_lt_mul_of_pos_left hlt2 hb
        calc
          b * ‖x + y‖ + (a - b) * 1 < b * 2 + (a - b) * 1 := by linarith
          _ = a + b := by ring
          _ = 1 := hab
      exact not_lt_of_ge hle_z hlt1
  have hxz : x = z := by
    calc
      x = (1 : ℝ) • x := (one_smul ℝ x).symm
      _ = (a + b) • x := by rw [hab]
      _ = a • x + b • x := add_smul a b x
      _ = a • x + b • y := by rw [hxy]
      _ = z := hcomb
  exact hxz

private theorem strictly_convex_unique_norm_attaining
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSC : IsStrictlyConvexBall X)
    (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x y : X)
    (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : X) 1)
    (hfx : f x = 1) (hfy : f y = 1) : x = y := by
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_ball_and_eval_one hf hx hfx
  have hy1 : ‖y‖ = 1 := norm_eq_one_of_mem_ball_and_eval_one hf hy hfy
  by_contra hne
  have hlt2 : ‖x + y‖ < 2 := hSC x y hx1 hy1 hne
  have hge2 : (2 : ℝ) ≤ ‖x + y‖ := by
    have hsum : f (x + y) = 2 := by
      rw [map_add, hfx, hfy]
      norm_num
    have h1 : ‖f (x + y)‖ ≤ ‖f‖ * ‖x + y‖ := f.le_opNorm (x + y)
    have h2 : ‖f‖ * ‖x + y‖ ≤ 1 * ‖x + y‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    rw [hsum] at h1
    rw [one_mul] at h2
    have hnorm2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [hnorm2] at h1
    exact le_trans h1 h2
  exact not_lt_of_ge hge2 hlt2

private theorem duality_lifting_extreme_points
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSC : IsStrictlyConvexBall X) (hSm : IsSmoothUnitSphere X)
    (F : Set (X →L[ℝ] ℝ))
    (hF : F ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : X →L[ℝ] ℝ) 1))
    (hAtt : ∀ f ∈ F, ∃ x ∈ Metric.closedBall (0 : X) 1, f x = 1) :
    (∃ φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1), Function.Injective φ) ∧
    (¬ Countable F → ¬ Countable (Set.extremePoints ℝ (Metric.closedBall (0 : X) 1))) := by
  have hnorm_le : ∀ f ∈ F, ‖f‖ ≤ 1 := by
    intro f hf
    have hmem : f ∈ Metric.closedBall (0 : X →L[ℝ] ℝ) 1 := (hF hf).1
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := fun ⟨f, hf⟩ =>
    let x := Classical.choose (hAtt f hf)
    let hx := Classical.choose_spec (hAtt f hf)
    have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_ball_and_eval_one (hnorm_le f hf) hx.1 hx.2
    ⟨x, strictly_convex_extreme_unit X hSC x hx1⟩
  have hinj : Function.Injective φ := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ heq
    have hx_eq : Classical.choose (hAtt f hf) = Classical.choose (hAtt g hg) :=
      congrArg Subtype.val heq
    let x := Classical.choose (hAtt f hf)
    have hfx := Classical.choose_spec (hAtt f hf)
    have hgx := Classical.choose_spec (hAtt g hg)
    have hgx' : x ∈ Metric.closedBall (0 : X) 1 ∧ g x = 1 := by
      simpa [x, hx_eq] using hgx
    have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_ball_and_eval_one (hnorm_le f hf) hfx.1 hfx.2
    have hfg : f = g := hSm x hx1 f g (hnorm_le f hf) (hnorm_le g hg) hfx.2 hgx'.2
    exact Subtype.ext hfg
  refine ⟨⟨φ, hinj⟩, fun hnc hc => hnc (hinj.countable)⟩

private theorem inner_product_strictly_convex
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStrictlyConvexBall H := by
  intro x y hx hy hne
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_add_sq_real x y
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    linarith
  have hsub_pos : 0 < ‖x - y‖ ^ 2 := by
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact sq_pos_of_pos hpos
  have hsq_lt : ‖x + y‖ ^ 2 < 2 ^ 2 := by
    rw [hx, hy] at hpar
    linarith
  nlinarith [norm_nonneg (x + y)]

private theorem inner_product_unique_riesz
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : H) (hy : ‖y‖ = 1) :
    y ∈ Set.extremePoints ℝ (Metric.closedBall (0 : H) 1) ∧
    ∀ x ∈ Metric.closedBall (0 : H) 1, inner ℝ y x = 1 ↔ x = y := by
  refine ⟨strictly_convex_extreme_unit H (inner_product_strictly_convex H) y hy, ?_⟩
  intro x hx
  have hxle : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  constructor
  · intro hinner
    have hsub : ‖x - y‖ ^ 2 ≤ 0 := by
      have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
      have hsym : inner ℝ x y = inner ℝ y x := real_inner_comm y x
      have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [hsym, hinner, hy] at h1
      linarith
    have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, hy]
    norm_num

private theorem prod_linf_counterexample :
    ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 ∧
    ((1 : ℝ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧
    ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (0 : ℝ)) = 1 ∧
    ((1 : ℝ), (0 : ℝ)) ∉ Set.extremePoints ℝ (Metric.closedBall (0 : ℝ × ℝ) 1) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun p => ?_)
    rw [one_mul]
    exact le_max_left ‖p.1‖ ‖p.2‖
  · simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  · intro hext
    have hx : ((1 : ℝ), (1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hy : ((1 : ℝ), (-1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hseg : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> norm_num
    have hEq := hext.2 hx hy hseg
    have h2 : (1 : ℝ) = 0 := congrArg Prod.snd hEq
    norm_num at h2

theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  refine ⟨?_, ?_, ?_, prod_linf_counterexample⟩
  · intro X _ _ hSC
    exact ⟨strictly_convex_extreme_unit X hSC, strictly_convex_unique_norm_attaining X hSC⟩
  · intro X _ _ hSC hSm F hF hAtt
    exact duality_lifting_extreme_points X hSC hSm F hF hAtt
  · intro H _ _
    exact ⟨inner_product_strictly_convex H, inner_product_unique_riesz H⟩
