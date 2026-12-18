import OMAStatements.S_mo_423852

open OMA.S_mo_423852 MeasureTheory Filter Topology

private lemma posDef_fin2_props {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    G 1 0 = G 0 1 ∧ 0 < G 0 0 ∧ 0 < G.det := by
  have hsym : G 1 0 = G 0 1 := by
    have h := congr_fun (congr_fun hG.1.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have h00 : 0 < G 0 0 := by
    have h := @hG.2 (Finsupp.single (0 : Fin 2) (1 : ℝ)) (by simp)
    simpa using h
  exact ⟨hsym, h00, hG.det_pos⟩

private lemma simultaneous_diag (G F : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G.PosDef) (hF : F.IsSymm) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      P.transpose * G * P = 1 ∧ P.transpose * F * P = Matrix.diagonal lam := by
  obtain ⟨hsym, h00, hdet⟩ := posDef_fin2_props hG
  set a := Real.sqrt (G 0 0) with ha_def
  set d := Real.sqrt G.det with hd_def
  have ha_pos : 0 < a := Real.sqrt_pos.mpr h00
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdet
  have ha_sq : a ^ 2 = G 0 0 := Real.sq_sqrt h00.le
  have hd_sq : d ^ 2 = G.det := Real.sq_sqrt hdet.le
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / a, -G 0 1 / (a * d); 0, a / d]
  have hAGA : A.transpose * G * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, hsym]
    · field_simp [ha_pos.ne']
      rw [ha_sq]
    · field_simp [ha_pos.ne', hd_pos.ne']
      rw [ha_sq]
      ring
    · left
      field_simp [ha_pos.ne', hd_pos.ne']
      rw [ha_sq]
      ring
    · field_simp [ha_pos.ne', hd_pos.ne']
      have hdet_eq : G.det = G 0 0 * G 1 1 - G 0 1 * G 0 1 := by
        simp [Matrix.det_fin_two, hsym]
      rw [ha_sq, hd_sq, hdet_eq]
      ring
  let H : Matrix (Fin 2) (Fin 2) ℝ := A.transpose * F * A
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hF.eq]
  let U : Matrix (Fin 2) (Fin 2) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  have hUtU : U.transpose * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtHU : U.transpose * H * U = Matrix.diagonal hH.eigenvalues := by
    have hspec := hH.spectral_theorem
    have hspec' : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.transpose := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hspec
    calc U.transpose * H * U
        = U.transpose * (U * Matrix.diagonal hH.eigenvalues * U.transpose) * U := by
            simpa using congrArg (fun M => U.transpose * M * U) hspec'
      _ = (U.transpose * U) * Matrix.diagonal hH.eigenvalues * (U.transpose * U) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by
            rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  refine ⟨A * U, hH.eigenvalues, ?_, ?_⟩
  · calc (A * U).transpose * G * (A * U)
        = U.transpose * (A.transpose * G * A) * U := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hAGA, Matrix.mul_one, hUtU]
  · calc (A * U).transpose * F * (A * U)
        = U.transpose * H * U := by
            simp [H, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := hUtHU

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ =>
      (2 ^ k * (k.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hbound : |x| ^ k ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
    have hpow : (x ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) k
    have hmul : (x ^ 2 / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      have := (div_le_iff₀ hfac).mp hpow
      linarith
    have h2 : (x ^ 2) ^ k ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      have : (x ^ 2) ^ k = 2 ^ k * (x ^ 2 / 2) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
      rw [this, mul_assoc]
      gcongr
    by_cases hx : |x| ≤ 1
    · have hle1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h2' : (1 : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
      have h3 : (1 : ℝ) ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
      have h1le : (1 : ℝ) ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
        nlinarith [mul_le_mul h1 h2' (by positivity) (by positivity)]
      linarith
    · push Not at hx
      have hle_sq : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith
      exact le_trans (pow_le_pow_left₀ (abs_nonneg x) hle_sq k) h2
  have hmid : |x| ^ k * Real.exp (-(x ^ 2 / 2)) ≤ 2 ^ k * (k.factorial : ℝ) := by
    calc |x| ^ k * Real.exp (-(x ^ 2 / 2))
        ≤ (2 ^ k * (k.factorial : ℝ) * Real.exp (x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
            gcongr
      _ = 2 ^ k * (k.factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc |x| ^ k * Real.exp (-x ^ 2)
      = (|x| ^ k * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ (2 ^ k * (k.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          gcongr

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => ((k + 1).factorial : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hfac : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0, abs_of_pos (Real.exp_pos _)]
  have hpow : (x ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (x ^ 2) :=
    Real.pow_div_factorial_le_exp (x ^ 2) (by positivity) (k + 1)
  have hmul : (x ^ 2) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (x ^ 2) := by
    have := (div_le_iff₀ hfac).mp hpow
    linarith
  have hxk : x ^ (k + 1) ≤ (x ^ 2) ^ (k + 1) := by
    gcongr
    nlinarith
  have hle : x ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (x ^ 2) := le_trans hxk hmul
  rw [le_div_iff₀ hx0]
  have h1 : x ^ k * Real.exp (-x ^ 2) * x = x ^ (k + 1) * Real.exp (-x ^ 2) := by
    rw [pow_succ]
    ring
  rw [h1]
  calc x ^ (k + 1) * Real.exp (-x ^ 2)
      ≤ (((k + 1).factorial : ℝ) * Real.exp (x ^ 2)) * Real.exp (-x ^ 2) := by gcongr
    _ = ((k + 1).factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma tendsto_pow_mul_exp_neg_sq_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_sq_atTop k).comp tendsto_neg_atBot_atTop
  have hnorm : Tendsto (fun x : ℝ => ‖x ^ k * Real.exp (-x ^ 2)‖) atBot (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), neg_sq]
    rw [abs_of_nonpos hx]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma integral_pow_mul_exp_neg_sq_odd (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-x ^ 2) = 0 := by
  have h := integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-x ^ 2))
  have hneg : ∀ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-(-x) ^ 2) =
      -(x ^ (2 * k + 1) * Real.exp (-x ^ 2)) := by
    intro x
    rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq, neg_mul]
  simp_rw [hneg, integral_neg] at h
  linarith

private lemma integral_pow_mul_exp_neg_sq_even (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) * Real.exp (-x ^ 2) =
      Real.sqrt Real.pi * (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ j := by
  induction j with
  | zero =>
    simpa [one_mul] using integral_gaussian (1 : ℝ)
  | succ j ih =>
    have hderiv : ∀ x : ℝ, HasDerivAt
        (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * j + 1) * Real.exp (-t ^ 2)))
        (x ^ (2 * (j + 1)) * Real.exp (-x ^ 2) -
          ((2 * (j : ℝ) + 1) / 2) * (x ^ (2 * j) * Real.exp (-x ^ 2))) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * j + 1)) ((2 * j + 1 : ℕ) * x ^ (2 * j)) x := by
        simpa using hasDerivAt_pow (2 * j + 1) x
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2))
          (Real.exp (-x ^ 2) * (-(2 * x))) x := by
        have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x :=
          ((hasDerivAt_pow 2 x).neg).congr_deriv (by simp)
        exact hsq.exp
      have h3 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * j + 1) * Real.exp (-t ^ 2)))
          (-(1 / 2 : ℝ) * (((2 * j + 1 : ℕ) * x ^ (2 * j)) * Real.exp (-x ^ 2) +
            x ^ (2 * j + 1) * (Real.exp (-x ^ 2) * -(2 * x)))) x :=
        (h1.mul h2).const_mul (-(1 / 2 : ℝ))
      refine h3.congr_deriv ?_
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]
      push_cast
      ring
    have hint : Integrable (fun x : ℝ =>
        x ^ (2 * (j + 1)) * Real.exp (-x ^ 2) -
          ((2 * (j : ℝ) + 1) / 2) * (x ^ (2 * j) * Real.exp (-x ^ 2))) :=
      (integrable_pow_mul_exp_neg_sq (2 * (j + 1))).sub
        ((integrable_pow_mul_exp_neg_sq (2 * j)).const_mul _)
    have htop : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * j + 1) * Real.exp (-t ^ 2)))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atTop (2 * j + 1)).const_mul (-(1 / 2 : ℝ))
    have hbot : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * j + 1) * Real.exp (-t ^ 2)))
        atBot (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atBot (2 * j + 1)).const_mul (-(1 / 2 : ℝ))
    have h0 := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
    rw [sub_self, integral_sub (integrable_pow_mul_exp_neg_sq _)
      ((integrable_pow_mul_exp_neg_sq _).const_mul _), integral_const_mul] at h0
    have hstep : ∫ x : ℝ, x ^ (2 * (j + 1)) * Real.exp (-x ^ 2) =
        ((2 * (j : ℝ) + 1) / 2) * ∫ x : ℝ, x ^ (2 * j) * Real.exp (-x ^ 2) := by
      linarith
    rw [hstep, ih, Finset.prod_range_succ, pow_succ]
    ring

private lemma integrable_pow_mul_shifted_gaussian (m : ℕ) (c : ℝ) :
    Integrable (fun u : ℝ => u ^ m * Real.exp (-u ^ 2 + c * u)) := by
  have hshift : Integrable (fun v : ℝ => (v + c / 2) ^ m * Real.exp (-v ^ 2 + c ^ 2 / 4)) := by
    have hexp : ∀ v : ℝ, (v + c / 2) ^ m * Real.exp (-v ^ 2 + c ^ 2 / 4) =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * (c / 2) ^ (m - r) * Real.exp (c ^ 2 / 4)) *
            (v ^ r * Real.exp (-v ^ 2)) := by
      intro v
      rw [add_pow, Real.exp_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    simp_rw [hexp]
    exact integrable_finsetSum _ fun r _ => (integrable_pow_mul_exp_neg_sq r).const_mul _
  have hcomp := hshift.comp_sub_right (c / 2)
  refine hcomp.congr (ae_of_all _ fun u => ?_)
  dsimp only
  have h1 : u - c / 2 + c / 2 = u := by ring
  have h2 : -(u - c / 2) ^ 2 + c ^ 2 / 4 = -u ^ 2 + c * u := by ring
  rw [h1, h2]

private lemma integral_shifted_gaussian_even (m : ℕ) (c : ℝ) :
    ∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2 + c * u) = gaussianMomentEven m c := by
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ => u ^ (2 * m) * Real.exp (-u ^ 2 + c * u)) (c / 2)
  rw [← hshift]
  have hrew : ∀ v : ℝ,
      (v + c / 2) ^ (2 * m) * Real.exp (-(v + c / 2) ^ 2 + c * (v + c / 2)) =
        ∑ r ∈ Finset.range (2 * m + 1),
          (Real.exp (c ^ 2 / 4) * ((2 * m).choose r : ℝ) * (c / 2) ^ (2 * m - r)) *
            (v ^ r * Real.exp (-v ^ 2)) := by
    intro v
    have hq : -(v + c / 2) ^ 2 + c * (v + c / 2) = -v ^ 2 + c ^ 2 / 4 := by ring
    rw [hq, Real.exp_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  simp_rw [hrew]
  rw [integral_finsetSum _ fun r _ => (integrable_pow_mul_exp_neg_sq r).const_mul _]
  simp_rw [integral_const_mul]
  have hsplit : ∀ (M : ℕ) (f : ℕ → ℝ), (∀ k, f (2 * k + 1) = 0) →
      ∑ r ∈ Finset.range (2 * M + 1), f r = ∑ j ∈ Finset.range (M + 1), f (2 * j) := by
    intro M f hodd
    induction M with
    | zero => simp
    | succ M' ih =>
      rw [show 2 * (M' + 1) + 1 = (2 * M' + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, hodd M', add_zero, ih,
        show 2 * M' + 2 = 2 * (M' + 1) by omega]
      simp only [Finset.sum_range_succ]
  rw [hsplit m _ (fun k => by rw [integral_pow_mul_exp_neg_sq_odd k, mul_zero])]
  simp_rw [integral_pow_mul_exp_neg_sq_even]
  simp only [gaussianMomentEven, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show 2 * m - 2 * j = 2 * (m - j) by omega]
  ring

private lemma integral_fin2_change_of_vars (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0)
    (g : (Fin 2 → ℝ) → ℝ) :
    ∫ x : Fin 2 → ℝ, g x = |P.det| * ∫ u : Fin 2 → ℝ, g (P.mulVec u) := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' P) (Matrix.toLin' P⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv P hu, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul P hu, Matrix.toLin'_one])
  let ec : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := e.toContinuousLinearEquiv
  have hdet : LinearMap.det (ec.toContinuousLinearMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = P.det := by
    change LinearMap.det (Matrix.toLin' P) = P.det
    exact LinearMap.det_toLin' P
  have hcomp := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    MeasurableSet.univ (fun x _ => ec.hasFDerivAt.hasFDerivWithinAt) ec.injective.injOn g
  rw [Set.image_univ, ec.surjective.range_eq, setIntegral_univ, setIntegral_univ] at hcomp
  rw [hcomp]
  simp only [ContinuousLinearMap.det, hdet, smul_eq_mul, integral_const_mul]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_423852.main := by
  intro G F hG hF
  refine ⟨simultaneous_diag G F hG hF, ?_⟩
  intro P lam h n hPG hPF
  obtain ⟨_, _, hGdet⟩ := posDef_fin2_props hG
  have hdet_sq : P.det ^ 2 * G.det = 1 := by
    have h1 := congrArg Matrix.det hPG
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    rw [h0] at hdet_sq
    norm_num at hdet_sq
  have habs_det : |P.det| = 1 / Real.sqrt G.det := by
    have h1 : |P.det| ^ 2 = (1 / Real.sqrt G.det) ^ 2 := by
      rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hGdet.le]
      field_simp [hGdet.ne']
      linarith
    have hpos1 : 0 ≤ |P.det| := abs_nonneg _
    have hpos2 : 0 ≤ 1 / Real.sqrt G.det := by positivity
    nlinarith
  rw [integral_fin2_change_of_vars P hPdet_ne, habs_det]
  congr 1
  set c := P.transpose.mulVec h with hc_def
  have hquadF : ∀ u : Fin 2 → ℝ,
      dotProduct (P.mulVec u) (F.mulVec (P.mulVec u)) =
        lam 0 * u 0 ^ 2 + lam 1 * u 1 ^ 2 := by
    intro u
    have h1 : dotProduct (P.mulVec u) (F.mulVec (P.mulVec u)) =
        dotProduct u ((P.transpose * F * P).mulVec u) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
      ring
    rw [h1, hPF]
    simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    ring
  have hquadG : ∀ u : Fin 2 → ℝ,
      dotProduct (P.mulVec u) (G.mulVec (P.mulVec u)) = u 0 ^ 2 + u 1 ^ 2 := by
    intro u
    have h1 : dotProduct (P.mulVec u) (G.mulVec (P.mulVec u)) =
        dotProduct u ((P.transpose * G * P).mulVec u) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
      ring
    rw [h1, hPG]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hlin : ∀ u : Fin 2 → ℝ, dotProduct (P.mulVec u) h = u 0 * c 0 + u 1 * c 1 := by
    intro u
    simp [c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [hquadF, hquadG, hlin]
  have hexpand : ∀ u : Fin 2 → ℝ,
      (lam 0 * u 0 ^ 2 + lam 1 * u 1 ^ 2) ^ n *
          Real.exp (-(u 0 ^ 2 + u 1 ^ 2) + (u 0 * c 0 + u 1 * c 1)) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * lam 0 ^ k * lam 1 ^ (n - k)) *
            ((u 0 ^ (2 * k) * Real.exp (-u 0 ^ 2 + c 0 * u 0)) *
              (u 1 ^ (2 * (n - k)) * Real.exp (-u 1 ^ 2 + c 1 * u 1))) := by
    intro u
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : Real.exp (-(u 0 ^ 2 + u 1 ^ 2) + (u 0 * c 0 + u 1 * c 1)) =
        Real.exp (-u 0 ^ 2 + c 0 * u 0) * Real.exp (-u 1 ^ 2 + c 1 * u 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    ring
  simp_rw [hexpand]
  have hprod_int : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun u : Fin 2 → ℝ =>
        ((n.choose k : ℝ) * lam 0 ^ k * lam 1 ^ (n - k)) *
          ((u 0 ^ (2 * k) * Real.exp (-u 0 ^ 2 + c 0 * u 0)) *
            (u 1 ^ (2 * (n - k)) * Real.exp (-u 1 ^ 2 + c 1 * u 1)))) := by
    intro k _
    have h1 := integrable_pow_mul_shifted_gaussian (2 * k) (c 0)
    have h2 := integrable_pow_mul_shifted_gaussian (2 * (n - k)) (c 1)
    have h12 : Integrable (fun p : ℝ × ℝ =>
        (p.1 ^ (2 * k) * Real.exp (-p.1 ^ 2 + c 0 * p.1)) *
          (p.2 ^ (2 * (n - k)) * Real.exp (-p.2 ^ 2 + c 1 * p.2))) := h1.mul_prod h2
    have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
    exact (hmp.integrable_comp_emb (MeasurableEquiv.finTwoArrow.measurableEmbedding) |>.mpr h12).const_mul _
  rw [integral_finsetSum _ hprod_int]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hfub : ∫ u : Fin 2 → ℝ,
      (u 0 ^ (2 * k) * Real.exp (-u 0 ^ 2 + c 0 * u 0)) *
        (u 1 ^ (2 * (n - k)) * Real.exp (-u 1 ^ 2 + c 1 * u 1)) =
      (∫ u : ℝ, u ^ (2 * k) * Real.exp (-u ^ 2 + c 0 * u)) *
        (∫ v : ℝ, v ^ (2 * (n - k)) * Real.exp (-v ^ 2 + c 1 * v)) := by
    rw [← MeasureTheory.integral_prod_mul]
    exact hmp.integral_comp' (g := fun p : ℝ × ℝ =>
      (p.1 ^ (2 * k) * Real.exp (-p.1 ^ 2 + c 0 * p.1)) *
        (p.2 ^ (2 * (n - k)) * Real.exp (-p.2 ^ 2 + c 1 * p.2)))
  rw [hfub, integral_shifted_gaussian_even, integral_shifted_gaussian_even]
  ring
