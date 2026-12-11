import OMAStatements.S_mo_321067

open OMA.S_mo_321067 Complex MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

noncomputable section

private def gaussian (a : ℝ) (b : ℂ) (x : ℝ) : ℂ :=
  exp (-(a : ℂ) * (x : ℂ)^2 + b * (x : ℂ))

private theorem gaussian_integrable {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Integrable (gaussian a b) := by
  unfold gaussian
  simpa only [add_zero] using
    integrable_cexp_quadratic (b := (a : ℂ)) (by simpa using ha) b 0

private theorem gaussian_integral {a : ℝ} (ha : 0 < a) (b : ℂ) :
    ∫ x : ℝ, gaussian a b x =
      (Real.sqrt (Real.pi / a) : ℝ) * exp (b^2 / (4 * (a : ℂ))) := by
  have h : 0 ≤ Real.pi / a := by positivity
  have hroot : ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / (a : ℂ)) ^ ((1 / 2 : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
    push_cast
    norm_num
  rw [hroot]
  simpa [gaussian, show (-(a : ℂ)).re < 0 by simpa using ha, mul_neg, div_neg] using
    (integral_cexp_quadratic (b := -(a : ℂ)) (by simpa using ha) b 0)

private theorem gaussian_norm {a : ℝ} (ha : 0 < a) (b : ℂ) (x : ℝ) :
    ‖gaussian a b x‖ =
      Real.exp (b.re^2 / (4*a)) * Real.exp (-a * (x - b.re / (2*a))^2) := by
  rw [gaussian, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [← Complex.ofReal_pow, Complex.mul_re]
  field_simp
  ring

private theorem gaussian_moment_integrable {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Integrable (fun x : ℝ => (x : ℂ) * gaussian a b x) := by
  let u : ℝ := b.re / (2*a)
  let d : ℝ := b.re^2 / (4*a)
  have h₁ := ((integrable_mul_exp_neg_mul_sq ha).norm.comp_sub_right u)
  have h₀ := ((integrable_exp_neg_mul_sq ha).comp_sub_right u).const_mul |u|
  refine ((h₁.add h₀).const_mul (Real.exp d)).mono' (by unfold gaussian; fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have htriangle : |x| ≤ |x-u| + |u| := by
    simpa only [sub_add_cancel] using abs_add_le (x-u) u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, gaussian_norm ha]
  change |x| * (Real.exp d * Real.exp (-a * (x-u)^2)) ≤
    Real.exp d * (‖(x-u) * Real.exp (-a * (x-u)^2)‖ + |u| * Real.exp (-a * (x-u)^2))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le, ← add_mul]
  calc
    _ = (Real.exp d * Real.exp (-a * (x-u)^2)) * |x| := by ring
    _ ≤ (Real.exp d * Real.exp (-a * (x-u)^2)) * (|x-u| + |u|) :=
      mul_le_mul_of_nonneg_left htriangle (by positivity)
    _ = _ := by ring

/-- Integrate the spatial derivative of a shifted Gaussian over the real line. -/
private theorem gaussian_moment {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (∫ x : ℝ, (x : ℂ) * gaussian a b x) =
      (b / (2 * (a : ℂ))) * (∫ x : ℝ, gaussian a b x) := by
  have hd (x : ℝ) : HasDerivAt (gaussian a b)
      ((-2 * (a : ℂ)) * ((x : ℂ) * gaussian a b x) + b * gaussian a b x) x := by
    have h := (((hasDerivAt_pow 2 (x : ℂ)).const_mul (-(a : ℂ))).add
      ((hasDerivAt_id (x : ℂ)).const_mul b)).cexp.comp_ofReal
    convert h using 1
    · rfl
    · simp [gaussian]; ring
  let u : ℝ := b.re / (2*a)
  let d : ℝ := b.re^2 / (4*a)
  have tail {l : Filter ℝ} (h : Tendsto (fun x : ℝ => (x-u)^2) l atTop) :
      Tendsto (gaussian a b) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [gaussian_norm ha]
    change Tendsto (fun x : ℝ => Real.exp d * Real.exp (-a * (x-u)^2)) l (𝓝 0)
    simpa only [mul_zero, Function.comp_def] using Tendsto.const_mul (Real.exp d)
      (Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)))
  have top : Tendsto (fun x : ℝ => x-u) atTop atTop :=
    tendsto_atTop_add_const_right _ (-u) tendsto_id
  have bot : Tendsto (fun x : ℝ => x-u) atBot atBot :=
    tendsto_atBot_add_const_right _ (-u) tendsto_id
  have top' := tail ((tendsto_pow_atTop (n := 2) (by decide)).comp top)
  have bot' : Tendsto (gaussian a b) atBot (𝓝 0) := by
    apply tail
    simpa only [Function.comp_def, neg_sq] using
      ((tendsto_pow_atTop (n := 2) (by decide)).comp (tendsto_neg_atBot_atTop.comp bot))
  have hp := (gaussian_moment_integrable ha b).const_mul (-2 * (a : ℂ))
  have hq := (gaussian_integrable ha b).const_mul b
  have hz := integral_of_hasDerivAt_of_tendsto hd (hp.add hq) bot' top'
  change (∫ x : ℝ, (-2 * (a : ℂ)) * ((x : ℂ) * gaussian a b x) + b * gaussian a b x) = _ at hz
  rw [integral_add hp hq, integral_const_mul, integral_const_mul, sub_self] at hz
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero (by norm_num) ha')).mpr
  linear_combination -hz

private def reduced (a : ℝ) (x y : ℂ) : ℂ :=
  (wedge x y : ℂ) * exp (-(a : ℂ) * (((‖x‖^2 + ‖y‖^2 : ℝ) : ℂ) - x * (starRingEnd ℂ) y))

private theorem reduced_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℂ × ℂ => reduced a p.1 p.2) := by
  let g := fun x : ℂ => ‖x‖ * Real.exp (-(a/2) * ‖x‖^2)
  have hg : Integrable g := by
    have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := a/2)
      (by norm_num) (by norm_num) (by positivity)
    simp only [Real.rpow_one] at h
    by_contra hn
    have hpos : 0 < 2 * Real.pi / (2 : ℝ) *
        (a/2) ^ (-((1 : ℝ)+2)/2) * Real.Gamma (((1 : ℝ)+2)/2) :=
      mul_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))
    have hz : (∫ x : ℂ, g x) = 0 := integral_undef hn
    have he : (∫ x : ℂ, g x) = 2 * Real.pi / (2 : ℝ) *
        (a/2) ^ (-((1 : ℝ)+2)/2) * Real.Gamma (((1 : ℝ)+2)/2) := by
      simpa [g, Real.rpow_two] using h
    exact hpos.ne' (he.symm.trans hz)
  have hp : Integrable (fun p : ℂ × ℂ => g p.1 * g p.2) := hg.mul_prod hg
  refine hp.mono' (by unfold reduced wedge; fun_prop) (Filter.Eventually.of_forall fun ⟨x,y⟩ ↦ ?_)
  have hw : wedge x y = -(x * (starRingEnd ℂ) y).im := by simp [wedge, Complex.mul_im]; ring
  have hW : |wedge x y| ≤ ‖x‖ * ‖y‖ := by
    rw [hw, abs_neg, ← Complex.norm_conj y, ← Complex.norm_mul]
    exact Complex.abs_im_le_norm _
  have hdot : (x * (starRingEnd ℂ) y).re ≤ ‖x‖ * ‖y‖ := by
    rw [← Complex.norm_conj y, ← Complex.norm_mul]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hdot' : (x * (starRingEnd ℂ) y).re ≤ (‖x‖^2 + ‖y‖^2) / 2 := by
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have hE : Real.exp (-(a * (‖x‖^2 + ‖y‖^2 - (x * (starRingEnd ℂ) y).re))) ≤
      Real.exp (-(a/2) * ‖x‖^2) * Real.exp (-(a/2) * ‖y‖^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hdot' ha.le]
  simp only [reduced, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re]
  calc
    _ ≤ (‖x‖ * ‖y‖) *
        (Real.exp (-(a/2) * ‖x‖^2) * Real.exp (-(a/2) * ‖y‖^2)) :=
      mul_le_mul hW hE (Real.exp_pos _).le (by positivity)
    _ = _ := by dsimp [g]; ring

private theorem inner_integral {a : ℝ} (ha : 0 < a) (y : ℂ) :
    (∫ x : ℂ, reduced a x y) =
      -(I / 2) * (Real.pi / a : ℝ) *
        (‖y‖^2 : ℝ) * exp (-(a : ℂ) * (‖y‖^2 : ℝ)) := by
  let b : ℂ := (a : ℂ) * (starRingEnd ℂ) y
  let c : ℂ := I * b
  let Y : ℂ := exp (-(a : ℂ) * (‖y‖^2 : ℝ))
  let g := gaussian a
  let m := fun z (t : ℝ) => (t : ℂ) * g z t
  have hsplit (x : ℂ) : reduced a x y =
      Y * (((y.im : ℂ) * m b x.re) * g c x.im - m c x.im * ((y.re : ℂ) * g b x.re)) := by
    have hx : (x.re : ℂ) + I * (x.im : ℂ) = x := by apply Complex.ext <;> simp
    have hsq : ‖x‖^2 = x.re^2 + x.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have he : -(a : ℂ) * (((‖x‖^2 + ‖y‖^2 : ℝ) : ℂ) - x * (starRingEnd ℂ) y) =
        (-(a : ℂ) * (‖y‖^2 : ℝ)) + (-(a : ℂ) * (x.re : ℂ)^2 + b * (x.re : ℂ)) +
        (-(a : ℂ) * (x.im : ℂ)^2 + c * (x.im : ℂ)) := by
      dsimp [b, c]
      rw [hsq]
      push_cast
      linear_combination -(a : ℂ) * (starRingEnd ℂ) y * hx
    rw [reduced, he, Complex.exp_add, Complex.exp_add]
    simp only [m, g, gaussian, Y, wedge, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hp := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
  have hi₁ := ((gaussian_moment_integrable ha b).const_mul (y.im : ℂ)).mul_prod
    (gaussian_integrable ha c)
  have hi₂ := ((gaussian_integrable ha b).const_mul (y.re : ℂ)).mul_prod
    (gaussian_moment_integrable ha c)
  rw [← hp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [hsplit]
  change (∫ p : ℝ × ℝ, Y * (((y.im : ℂ) * m b p.1) * g c p.2 -
    m c p.2 * ((y.re : ℂ) * g b p.1)) ∂((volume : Measure ℝ).prod volume)) = _
  simp_rw [mul_comm (m c _)]
  rw [integral_const_mul, integral_sub hi₁ hi₂,
    integral_prod_mul (fun t : ℝ => (y.im : ℂ) * m b t) (g c),
    integral_prod_mul (fun t : ℝ => (y.re : ℂ) * g b t) (m c),
    integral_const_mul, integral_const_mul]
  dsimp [m, g]
  rw [gaussian_moment ha b, gaussian_moment ha c, gaussian_integral ha b, gaussian_integral ha c]
  let G := fun z : ℂ => (Real.sqrt (Real.pi / a) : ℝ) * exp (z^2 / (4 * (a : ℂ)))
  change Y * (((y.im : ℂ) * (b / (2 * (a : ℂ)) * G b)) * G c -
    ((y.re : ℂ) * G b) * (c / (2 * (a : ℂ)) * G c)) = _
  have hz : (b^2 / (4 * (a : ℂ))) + c^2 / (4 * (a : ℂ)) = 0 := by
    have hc2 : c^2 = -(b^2) := by
      change (I*b)^2 = _
      rw [mul_pow, Complex.I_sq, neg_one_mul]
    rw [hc2, neg_div, add_neg_cancel]
  have hG : G b * G c = (Real.pi / a : ℝ) := by
    dsimp only [G]
    rw [mul_mul_mul_comm, ← Complex.exp_add, hz, Complex.exp_zero, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
  have hy : (y.im : ℂ) - (y.re : ℂ) * I = -I * y := by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hc : (y.im : ℂ) * b - (y.re : ℂ) * c =
      -I * (a : ℂ) * (‖y‖^2 : ℝ) := by
    dsimp only [c, b]
    calc
      _ = ((y.im : ℂ) - (y.re : ℂ) * I) * (a : ℂ) * (starRingEnd ℂ) y := by ring
      _ = -I * (a : ℂ) * (y * (starRingEnd ℂ) y) := by rw [hy]; ring
      _ = _ := by rw [Complex.mul_conj', Complex.ofReal_pow]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  calc
    _ = Y * ((y.im * b - y.re * c) / (2 * (a : ℂ))) * (G b * G c) := by ring
    _ = _ := by rw [hc, hG]; dsimp [Y]; field_simp

private theorem radial_integral {a : ℝ} (ha : 0 < a) :
    (∫ y : ℂ, (‖y‖^2 : ℝ) * exp (-(a : ℂ) * (‖y‖^2 : ℝ))) =
      (Real.pi : ℂ) / (a : ℂ)^2 := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2)
    (by norm_num) (by norm_num) ha
  norm_num [Real.Gamma_two, Real.rpow_neg, Real.rpow_two] at h
  have he (y : ℂ) :
      (‖y‖^2 : ℝ) * exp (-(a : ℂ) * (‖y‖^2 : ℝ)) =
        ((‖y‖^2 * Real.exp (-a * ‖y‖^2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
  simp_rw [he]
  calc
    _ = ((∫ y : ℂ, ‖y‖^2 * Real.exp (-a * ‖y‖^2) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun y : ℂ => ‖y‖^2 * Real.exp (-a * ‖y‖^2))
    _ = _ := by
      exact_mod_cast (show (∫ y : ℂ, ‖y‖^2 * Real.exp (-a * ‖y‖^2)) =
        Real.pi / a^2 by simpa [neg_mul, div_eq_mul_inv] using h)

private theorem conjugation_derivative (a : ℝ) (j : Fin 2) (x y : ℂ) :
    HasDerivAt (fun t : ℝ =>
      exp (-I * (t : ℂ) * (coord j x : ℂ)) * kernel a x y *
      exp (I * (t : ℂ) * (coord j y : ℂ))) (derivative a j x y) 0 := by
  let c : ℂ := -I * ((coord j x - coord j y : ℝ) : ℂ)
  have he (t : ℝ) :
      exp (-I * (t : ℂ) * (coord j x : ℂ)) * kernel a x y *
        exp (I * (t : ℂ) * (coord j y : ℂ)) = exp (c * (t : ℂ)) * kernel a x y := by
    calc
      _ = exp ((-I * (t : ℂ) * (coord j x : ℂ)) +
          (I * (t : ℂ) * (coord j y : ℂ))) * kernel a x y := by rw [Complex.exp_add]; ring
      _ = _ := by congr 2; dsimp [c]; push_cast; ring
  simp_rw [he]
  have h := ((((hasDerivAt_id (0 : ℂ)).const_mul c).cexp).mul_const
    (kernel a x y)).comp_ofReal (z := (0 : ℝ))
  simpa [c, derivative] using h

private theorem commutator_kernel (a : ℝ) (j : Fin 2) (f : ℂ → ℂ) (x : ℂ)
    (h₀ : Integrable (fun y => kernel a x y * f y))
    (h₁ : Integrable (fun y => kernel a x y * ((coord j y : ℂ) * f y))) :
    applyKernel (derivative a j) f x =
      -I * ((coord j x : ℂ) * applyKernel (kernel a) f x -
        applyKernel (kernel a) (fun y => (coord j y : ℂ) * f y) x) := by
  have he (y : ℂ) : derivative a j x y * f y =
      -I * ((coord j x : ℂ) * (kernel a x y * f y) -
        kernel a x y * ((coord j y : ℂ) * f y)) := by
    unfold derivative
    push_cast
    ring
  unfold applyKernel
  simp_rw [he]
  rw [integral_const_mul, integral_sub (h₀.const_mul _) h₁, integral_const_mul]

private theorem closed_loop (a : ℝ) (o x y : ℂ) :
    diagonal a o (o+x) (o+y) = -((a / Real.pi : ℝ) : ℂ)^3 * reduced a x y := by
  have hdist : ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * (x * (starRingEnd ℂ) y).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hphase : wedge o (o+x) + wedge (o+x) (o+y) + wedge (o+y) o = wedge x y := by
    simp [wedge]
    ring
  have hxy : ((x * (starRingEnd ℂ) y).re : ℂ) - I * (wedge x y : ℂ) = x * (starRingEnd ℂ) y := by
    apply Complex.ext <;> simp [wedge, Complex.mul_re, Complex.mul_im]; ring
  have he : (-(a/2 : ℝ) * (‖x‖^2 : ℝ) - I * (a : ℂ) * (wedge o (o+x) : ℂ)) +
      (-(a/2 : ℝ) * (‖x-y‖^2 : ℝ) - I * (a : ℂ) * (wedge (o+x) (o+y) : ℂ)) +
      (-(a/2 : ℝ) * (‖y‖^2 : ℝ) - I * (a : ℂ) * (wedge (o+y) o : ℂ)) =
        -(a : ℂ) * (((‖x‖^2+‖y‖^2 : ℝ) : ℂ) - x * (starRingEnd ℂ) y) := by
    rw [hdist]
    push_cast
    have hp : (wedge o (o+x) : ℂ) + (wedge (o+x) (o+y) : ℂ) +
        (wedge (o+y) o : ℂ) = (wedge x y : ℂ) := by exact_mod_cast hphase
    linear_combination -(I * (a : ℂ)) * hp + (a : ℂ) * hxy
  have hk : kernel a o (o+x) * kernel a (o+x) (o+y) * kernel a (o+y) o =
      ((a / Real.pi : ℝ) : ℂ)^3 *
        exp (-(a : ℂ) * (((‖x‖^2+‖y‖^2 : ℝ) : ℂ) - x * (starRingEnd ℂ) y)) := by
    simp only [kernel, sub_add_cancel_left, norm_neg, add_sub_add_left_eq_sub, add_sub_cancel_left]
    rw [← he, Complex.exp_add, Complex.exp_add]
    ring
  calc
    _ = (-(wedge x y : ℂ)) *
        (kernel a o (o+x) * kernel a (o+x) (o+y) * kernel a (o+y) o) := by
      simp only [diagonal, kernelPath, derivative, coord, if_true,
        Complex.add_re, Complex.add_im, wedge, Complex.ofReal_sub, Complex.ofReal_mul]
      have hf : (1 : Fin 2) ≠ 0 := by decide
      simp only [hf, if_false]
      push_cast
      linear_combination
        ((x.re : ℂ) * (y.im : ℂ) - (x.im : ℂ) * (y.re : ℂ)) *
        kernel a o (o+x) * kernel a (o+x) (o+y) * kernel a (o+y) o * Complex.I_sq
    _ = _ := by rw [hk]; unfold reduced; ring


private structure Controlled (k : ℂ → ℂ → ℂ) where
  measurable : Measurable (Function.uncurry k)
  bound : ℝ
  mass : ℝ
  bound_nonneg : 0 ≤ bound
  mass_nonneg : 0 ≤ mass
  le_bound : ∀ x y, ‖k x y‖ ≤ bound
  row : ∀ x, Integrable (k x)
  row_le : ∀ x, ∫ y, ‖k x y‖ ≤ mass

private theorem Controlled.fixedLeft {k : ℂ → ℂ → ℂ} (h : Controlled k) (x : ℂ) :
    Measurable (k x) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

private theorem Controlled.fixedRight {k : ℂ → ℂ → ℂ} (h : Controlled k) (y : ℂ) :
    Measurable (fun x => k x y) :=
  h.measurable.comp (measurable_id.prodMk measurable_const)

private theorem measurable_apply {k : ℂ → ℂ → ℂ} (h : Controlled k)
    {f : ℂ → ℂ} (hf : Measurable f) : Measurable (applyKernel k f) := by
  have hm : Measurable (fun p : ℂ × ℂ => k p.1 p.2 * f p.2) :=
    h.measurable.mul (hf.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private theorem bounded_apply {k : ℂ → ℂ → ℂ} (h : Controlled k)
    {f : ℂ → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x : ℂ) :
    ‖applyKernel k f x‖ ≤ h.mass * C := by
  have hi := (h.row x).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC)
  have hc : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  calc
    _ ≤ ∫ y, ‖k x y * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖k x y‖ * C := integral_mono_ae hi.norm ((h.row x).norm.mul_const _)
      (Eventually.of_forall fun y => by simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hC y) (norm_nonneg (k x y)))
    _ ≤ _ := by rw [integral_mul_const]; gcongr; exact h.row_le x

private theorem prodIntegrable {k l : ℂ → ℂ → ℂ} (hk : Controlled k)
    (hl : Controlled l) (x : ℂ) {f : ℂ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable (fun p : ℂ × ℂ => k x p.1 * l p.1 p.2 * f p.2) := by
  have hm := (((hk.fixedLeft x).comp measurable_fst).mul hl.measurable).mul
    (hf.comp measurable_snd)
  have hsec (y : ℂ) := ((hl.row y).const_mul (k x y)).mul_bdd
    hf.aestronglyMeasurable (Eventually.of_forall hC)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨Eventually.of_forall hsec, ?_⟩
  have hmeas : Measurable (fun y => ∫ z, ‖k x y * l y z * f z‖) :=
    hm.norm.stronglyMeasurable.integral_prod_right.measurable
  have hc : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  refine ((hk.row x).norm.mul_const (hl.mass * C)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ z, ‖k x y‖ * ‖l y z‖ * C := integral_mono_ae (hsec y).norm
      (((hl.row y).norm.const_mul _).mul_const _)
      (Eventually.of_forall fun z => by simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hC z) (mul_nonneg (norm_nonneg (k x y)) (norm_nonneg (l y z))))
    _ ≤ _ := by
      rw [integral_mul_const, integral_const_mul, ← mul_assoc]
      gcongr
      exact hl.row_le y

private theorem apply_product {k l : ℂ → ℂ → ℂ} (hk : Controlled k)
    (hl : Controlled l) {f : ℂ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (x : ℂ) :
    applyKernel (kernelProduct k l) f x = applyKernel k (applyKernel l f) x := by
  have h := prodIntegrable hk hl x hf hC
  calc
    _ = ∫ p : ℂ × ℂ, k x p.1 * l p.1 p.2 * f p.2 ∂((volume : Measure ℂ).prod volume) := by
      rw [integral_prod_symm _ h]
      simp only [applyKernel, kernelProduct, integral_mul_const]
    _ = _ := by
      rw [integral_prod _ h]
      simp only [applyKernel, mul_assoc, integral_const_mul]

private def product_controlled {k l : ℂ → ℂ → ℂ} (hk : Controlled k)
    (hl : Controlled l) : Controlled (kernelProduct k l) := by
  let F := fun (p : ℂ × ℂ) (z : ℂ) => k p.1 z * l z p.2
  have hF : Measurable (Function.uncurry F) :=
    (hk.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hl.measurable.comp (measurable_snd.prodMk measurable_fst.snd))
  refine ⟨hF.stronglyMeasurable.integral_prod_right.measurable, hk.mass * hl.bound,
    hk.mass * hl.mass, mul_nonneg hk.mass_nonneg hl.bound_nonneg,
    mul_nonneg hk.mass_nonneg hl.mass_nonneg, ?_, ?_, ?_⟩
  · intro x y
    simpa only [kernelProduct, applyKernel] using
      bounded_apply hk (hl.fixedRight y) (fun z => hl.le_bound z y) x
  · intro x
    have hi : Integrable (fun p : ℂ × ℂ => k x p.1 * l p.1 p.2) := by
      simpa only [mul_one] using prodIntegrable hk hl x (measurable_const (a := (1 : ℂ)))
        (C := 1) (by simp)
    exact hi.integral_prod_right
  · intro x
    have hi : Integrable (fun p : ℂ × ℂ => k x p.1 * l p.1 p.2) := by
      simpa only [mul_one] using prodIntegrable hk hl x (measurable_const (a := (1 : ℂ)))
        (C := 1) (by simp)
    have hnorm := hi.norm
    calc
      _ ≤ ∫ y : ℂ, ∫ z : ℂ, ‖k x z * l z y‖ :=
        integral_mono_ae ((hi.integral_prod_right).norm) hnorm.integral_prod_right
          (Eventually.of_forall fun y => norm_integral_le_integral_norm _)
      _ = ∫ z : ℂ, ∫ y : ℂ, ‖k x z * l z y‖ := by
        rw [← integral_prod_symm _ hnorm, integral_prod _ hnorm]
      _ ≤ ∫ z : ℂ, ‖k x z‖ * hl.mass := by
        apply integral_mono_ae hnorm.integral_prod_left ((hk.row x).norm.mul_const _)
        exact Eventually.of_forall fun z => by simp_rw [norm_mul, integral_const_mul]; gcongr; exact hl.row_le z
      _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hk.row_le x) hl.mass_nonneg

private def controlled_sub {k l : ℂ → ℂ → ℂ} (hk : Controlled k)
    (hl : Controlled l) : Controlled (fun x y => k x y - l x y) := by
  refine ⟨hk.measurable.sub hl.measurable, hk.bound + hl.bound, hk.mass + hl.mass,
    add_nonneg hk.bound_nonneg hl.bound_nonneg, add_nonneg hk.mass_nonneg hl.mass_nonneg,
    fun x y => (norm_sub_le _ _).trans (add_le_add (hk.le_bound x y) (hl.le_bound x y)),
    fun x => (hk.row x).sub (hl.row x), ?_⟩
  intro x
  calc
    _ ≤ ∫ y, ‖k x y‖ + ‖l x y‖ := integral_mono_ae (((hk.row x).sub (hl.row x)).norm)
      ((hk.row x).norm.add (hl.row x).norm) (Eventually.of_forall fun _ => norm_sub_le _ _)
    _ ≤ _ := by rw [integral_add (hk.row x).norm (hl.row x).norm]; exact add_le_add (hk.row_le x) (hl.row_le x)

private theorem radial_majorant_integrable {a : ℝ} (ha : 0 < a) (q : ℝ)
    (hq : -2 < q) :
    Integrable (fun z : ℂ => ‖z‖ ^ q * Real.exp (-a * ‖z‖ ^ 2)) := by
  have hq' : -2 < q := hq
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q)
    (by norm_num) hq' ha
  by_contra hn
  rw [show (∫ z : ℂ, ‖z‖ ^ q * Real.exp (-a * ‖z‖ ^ (2 : ℝ))) = 0 by
    simpa only [Real.rpow_two] using integral_undef hn] at h
  exact (ne_of_gt (mul_pos
    (mul_pos (by positivity) (Real.rpow_pos_of_pos ha _))
    (Real.Gamma_pos_of_pos (by linarith)) )) h.symm

private def majorant (a : ℝ) (z : ℂ) : ℝ :=
  (a / Real.pi) * ((1 + ‖z‖) * Real.exp (-((a / 2) * ‖z‖ ^ 2)))

private theorem majorant_integrable {a : ℝ} (ha : 0 < a) : Integrable (majorant a) := by
  have h₀ := radial_majorant_integrable (a := a/2) (by positivity) 0 (by norm_num)
  have h₁ := radial_majorant_integrable (a := a/2) (by positivity) 1 (by norm_num)
  convert (h₀.add h₁).const_mul (a / Real.pi) using 1
  funext z
  simp [majorant, Real.rpow_zero, Real.rpow_one, add_mul]

private theorem majorant_bound {a : ℝ} (ha : 0 < a) (z : ℂ) :
    majorant a z ≤ (a / Real.pi) * (2 + 2/a) := by
  let t : ℝ := (a / 2) * ‖z‖ ^ 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htE : t * Real.exp (-t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp t))
      (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hquad : ‖z‖ ^ 2 * Real.exp (-t) ≤ 2 / a := by
    have h := mul_le_mul_of_nonneg_left htE (show 0 ≤ 2 / a by positivity)
    have heq : (2 / a) * t = ‖z‖ ^ 2 := by dsimp [t]; field_simp
    rwa [← mul_assoc, heq, mul_one] at h
  unfold majorant
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (1 + ‖z‖) * Real.exp (-t) ≤ _
  calc
    _ ≤ (2 + ‖z‖ ^ 2) * Real.exp (-t) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖ - 1)]) (Real.exp_pos _).le
    _ ≤ _ := by rw [add_mul]; linarith

private def controlled_of_majorant {a : ℝ} (ha : 0 < a) {k : ℂ → ℂ → ℂ}
    (hm : Measurable (Function.uncurry k))
    (hb : ∀ x y, ‖k x y‖ ≤ majorant a (y - x)) : Controlled k := by
  have hi := majorant_integrable ha
  have hind (z : ℂ) : 0 ≤ majorant a z := by unfold majorant; positivity
  have hrow (x : ℂ) := (hi.comp_sub_right x).mono'
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hb x y)
  refine ⟨hm, _, ∫ z, majorant a z, by positivity, integral_nonneg hind,
    fun x y => (hb x y).trans (majorant_bound ha _), hrow, ?_⟩
  intro x
  calc
    _ ≤ ∫ y, majorant a (y - x) := integral_mono_ae (hrow x).norm (hi.comp_sub_right x)
      (Eventually.of_forall fun y => hb x y)
    _ = _ := (measurePreserving_sub_right volume x).integral_comp
      (MeasurableEquiv.subRight x).measurableEmbedding (majorant a)

private theorem norm_kernel {a : ℝ} (ha : 0 < a) (x y : ℂ) :
    ‖kernel a x y‖ = (a / Real.pi) * Real.exp (-(a / 2) * ‖y-x‖^2) := by
  unfold kernel
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im, abs_of_pos ha,
    abs_of_pos Real.pi_pos, norm_sub_rev x y,
    show (((‖y - x‖ : ℝ) : ℂ)^2).re = ‖y-x‖^2 by
      rw [← Complex.ofReal_pow]; rfl]

private def kernel_controlled {a : ℝ} (ha : 0 < a) : Controlled (kernel a) := by
  apply controlled_of_majorant ha (by unfold Function.uncurry kernel wedge; fun_prop)
  intro x y
  rw [norm_kernel ha, majorant, neg_mul]
  have h : 1 ≤ 1 + ‖y - x‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le h) (by positivity)

private def derivative_controlled {a : ℝ} (ha : 0 < a) (j : Fin 2) :
    Controlled (derivative a j) := by
  have hcoord (x y : ℂ) : |coord j x - coord j y| ≤ ‖y-x‖ := by
    unfold coord
    split <;> rw [norm_sub_rev y x]
    · exact Complex.abs_re_le_norm (x-y)
    · exact Complex.abs_im_le_norm (x-y)
  refine controlled_of_majorant ha ?_ ?_
  · change Measurable (fun p : ℂ × ℂ => derivative a j p.1 p.2)
    by_cases hj : j = 0 <;> simp only [derivative, coord, hj, if_true, if_false, kernel, wedge] <;> fun_prop
  · intro x y
    simp only [derivative, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_kernel ha, majorant, neg_mul]
    rw [mul_left_comm]
    gcongr
    exact (hcoord x y).trans (by linarith)

private theorem Controlled.row_memLp {k : ℂ → ℂ → ℂ} (h : Controlled k) (x : ℂ) :
    MemLp (k x) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (h.row x).aestronglyMeasurable]
  refine ((h.row x).norm.mul_const h.bound).mono' (((h.fixedLeft x).norm.pow_const 2).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_left (h.le_bound x y) (norm_nonneg _)

private theorem projected_apply {a : ℝ} (ha : 0 < a) (f : ℂ → ℂ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (o : ℂ) :
    applyKernel (projected a) f o =
      applyKernel (kernel a) (fun x =>
        applyKernel (derivative a 0) (applyKernel (derivative a 1) f) x -
          applyKernel (derivative a 1) (applyKernel (derivative a 0) f) x) o := by
  have h₀ := derivative_controlled ha 0
  have h₁ := derivative_controlled ha 1
  have hp := product_controlled h₀ h₁
  have hq := product_controlled h₁ h₀
  have hc : Controlled (derivativeCommutator a) := controlled_sub hp hq
  rw [projected, apply_product (kernel_controlled ha) hc hf hC]
  congr 1
  funext x
  have he : applyKernel (derivativeCommutator a) f x =
      applyKernel (kernelProduct (derivative a 0) (derivative a 1)) f x -
        applyKernel (kernelProduct (derivative a 1) (derivative a 0)) f x := by
    unfold applyKernel derivativeCommutator
    simp_rw [sub_mul]
    exact integral_sub ((hp.row x).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC))
      ((hq.row x).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC))
  rw [he, apply_product h₀ h₁ hf hC, apply_product h₁ h₀ hf hC]

private theorem projected_path {a : ℝ} (ha : 0 < a) (o w : ℂ) :
    Integrable (fun p : ℂ × ℂ => kernelPath a o w p.1 p.2) ∧
    projected a o w = ∫ p : ℂ × ℂ, kernelPath a o w p.1 p.2 := by
  have hk := kernel_controlled ha
  have h₀ := derivative_controlled ha 0
  have h₁ := derivative_controlled ha 1
  have hp := prodIntegrable hk h₀ o (h₁.fixedRight w) (fun y => h₁.le_bound y w)
  have hq := prodIntegrable hk h₁ o (h₀.fixedRight w) (fun y => h₀.le_bound y w)
  have he (p : ℂ × ℂ) : kernelPath a o w p.1 p.2 =
      kernel a o p.1 * derivative a 0 p.1 p.2 * derivative a 1 p.2 w -
        kernel a o p.1 * derivative a 1 p.1 p.2 * derivative a 0 p.2 w := by
    unfold kernelPath
    ring
  simp_rw [he]
  refine ⟨hp.sub hq, ?_⟩
  change projected a o w = ∫ p : ℂ × ℂ,
    ((fun p : ℂ × ℂ => kernel a o p.1 * derivative a 0 p.1 p.2 * derivative a 1 p.2 w) -
      (fun p : ℂ × ℂ => kernel a o p.1 * derivative a 1 p.1 p.2 * derivative a 0 p.2 w)) p
      ∂((volume : Measure ℂ).prod volume)
  rw [integral_prod _ (hp.sub hq)]
  unfold projected kernelProduct derivativeCommutator
  congr 1
  funext x
  have hi := ((h₀.row x).const_mul (kernel a o x)).mul_bdd
    (h₁.fixedRight w).aestronglyMeasurable (Eventually.of_forall fun y => h₁.le_bound y w)
  have hj := ((h₁.row x).const_mul (kernel a o x)).mul_bdd
    (h₀.fixedRight w).aestronglyMeasurable (Eventually.of_forall fun y => h₀.le_bound y w)
  dsimp only [Pi.sub_apply]
  rw [integral_sub hi hj, mul_sub]
  simp only [kernelProduct, mul_assoc, integral_const_mul]

private def phase (a : ℝ) (o z : ℂ) : ℂ :=
  exp (-I * (a : ℂ) * (wedge o z : ℂ))

private def MagneticCovariance (a : ℝ) (k : ℂ → ℂ → ℂ) : Prop :=
  ∀ o x y, k (o+x) (o+y) = phase a o (y-x) * k x y

private theorem wedge_translate (o x y : ℂ) :
    wedge (o+x) (o+y) = wedge o (y-x) + wedge x y := by
  simp [wedge]
  ring

private theorem phase_add (a : ℝ) (o z w : ℂ) :
    phase a o (z+w) = phase a o z * phase a o w := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp [wedge]
  ring

private theorem kernel_covariant (a : ℝ) : MagneticCovariance a (kernel a) := by
  intro o x y
  unfold kernel phase
  rw [add_sub_add_left_eq_sub, wedge_translate, Complex.ofReal_add]
  rw [← mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem derivative_covariant (a : ℝ) (j : Fin 2) :
    MagneticCovariance a (derivative a j) := by
  intro o x y
  have h : coord j (o+x) - coord j (o+y) = coord j x - coord j y := by
    unfold coord
    split <;> simp
  rw [derivative, h, kernel_covariant a o x y, derivative]
  ring

private theorem product_covariant {a : ℝ} {k l : ℂ → ℂ → ℂ}
    (hk : MagneticCovariance a k) (hl : MagneticCovariance a l) : MagneticCovariance a (kernelProduct k l) := by
  intro o x y
  have he (z : ℂ) : k (o+x) (o+z) * l (o+z) (o+y) =
      phase a o (y-x) * (k x z * l z y) := by
    rw [hk, hl, mul_mul_mul_comm, ← phase_add, show z-x + (y-z) = y-x by ring]
  have htrans := (measurePreserving_add_right (volume : Measure ℂ) o).integral_comp
      (MeasurableEquiv.addRight o).measurableEmbedding
      (fun z => k (o+x) z * l z (o+y))
  unfold kernelProduct
  calc
    _ = ∫ z, k (o+x) (o+z) * l (o+z) (o+y) := by
      exact htrans.symm.trans (integral_congr_ae (Eventually.of_forall fun z => by
        change k (o+x) (z+o) * l (z+o) (o+y) = _
        rw [add_comm z o]))
    _ = _ := by simp_rw [he, integral_const_mul]

private theorem covariant_sub {a : ℝ} {k l : ℂ → ℂ → ℂ}
    (hk : MagneticCovariance a k) (hl : MagneticCovariance a l) :
    MagneticCovariance a (fun x y => k x y - l x y) := by
  intro o x y
  simp only [hk o x y, hl o x y, mul_sub]

private theorem commutator_covariant (a : ℝ) : MagneticCovariance a (derivativeCommutator a) :=
  covariant_sub (product_covariant (derivative_covariant a 0) (derivative_covariant a 1))
    (product_covariant (derivative_covariant a 1) (derivative_covariant a 0))

private theorem magnetic_representation {a : ℝ} {k : ℂ → ℂ → ℂ}
    (hk : MagneticCovariance a k) : k = magneticKernel a (k 0) := by
  funext x y
  have hw : wedge x (y-x) = wedge x y := by simp [wedge]; ring
  simpa [magneticKernel, phase, hw] using hk x 0 (y-x)

private theorem kernel_hermitian (a : ℝ) (x y : ℂ) :
    kernel a y x = star (kernel a x y) := by
  have hs : wedge y x = -wedge x y := by unfold wedge; ring
  unfold kernel
  rw [hs, norm_sub_rev y x]
  change _ = (starRingEnd ℂ) (_ * _)
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem trace_gns (a : ℝ) (f g : ℂ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2) :
    tracePair f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ ∧
      tracePair f g = profileProduct a (profileAdjoint f) g 0 := by
  constructor
  · rw [MeasureTheory.L2.inner_def, tracePair]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp only [hx, hy, RCLike.inner_apply]
    change star (f x) * g x = g x * star (f x)
    exact mul_comm _ _
  · unfold tracePair profileProduct profileAdjoint
    simp only [zero_sub, wedge, zero_re, zero_im, zero_mul, sub_self,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact (integral_neg_eq_self (μ := (volume : Measure ℂ)) (fun z => star (f z) * g z)).symm

private theorem projected_profile (a : ℝ) (w : ℂ) :
    projected a 0 w = profileProduct a (kernel a 0) (derivativeCommutator a 0) w := by
  unfold projected kernelProduct profileProduct
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have h := congrFun (congrFun (magnetic_representation (commutator_covariant a)) z) w
  change kernel a 0 z * derivativeCommutator a z w =
    kernel a 0 z * derivativeCommutator a 0 (w-z) * exp (I * (a : ℂ) * (wedge w z : ℂ))
  rw [h]
  unfold magneticKernel
  have hw : wedge z w = -wedge w z := by unfold wedge; ring
  rw [hw]
  push_cast
  simp only [mul_neg, neg_mul, neg_neg]
  ring

private theorem projected_trace {a : ℝ} (ha : 0 < a) (o : ℂ) :
    projected a o o = tracePair (kernel a 0) (derivativeCommutator a 0) := by
  have hp := product_covariant (kernel_covariant a) (commutator_covariant a) o 0 0
  have hz : projected a o o = projected a 0 0 := by
    simpa [projected, phase, wedge] using hp
  have hadj : profileAdjoint (kernel a 0) = kernel a 0 := by
    funext z
    have hk := congrFun (congrFun (magnetic_representation (kernel_covariant a)) z) 0
    have h : kernel a z 0 = kernel a 0 (-z) := by simpa [magneticKernel, wedge] using hk
    rw [profileAdjoint, ← h, kernel_hermitian a 0 z, star_star]
  have hd₀ := derivative_controlled ha 0
  have hd₁ := derivative_controlled ha 1
  have hc : Controlled (derivativeCommutator a) :=
    controlled_sub (product_controlled hd₀ hd₁) (product_controlled hd₁ hd₀)
  have ht := (trace_gns a (kernel a 0) (derivativeCommutator a 0)
    ((kernel_controlled ha).row_memLp 0) (hc.row_memLp 0)).2
  rw [hadj] at ht
  exact hz.trans ((projected_profile a 0).trans ht.symm)

private theorem trace_area {a : ℝ} (ha : 0 < a) (s : Set ℂ) (hs : 0 < volume.real s) :
    (∫ o in s, projected a o o) / (volume.real s : ℂ) =
      tracePair (kernel a 0) (derivativeCommutator a 0) := by
  simp_rw [projected_trace ha]
  rw [integral_const]
  simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [Complex.real_smul, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast hs.ne'


private theorem controlled_norm_sq {k : ℂ → ℂ → ℂ} (hk : Controlled k) (x : ℂ) :
    ‖(hk.row_memLp x).toLp (k x)‖ ^ 2 ≤ hk.bound * hk.mass := by
  let h := hk.row_memLp x
  have hi : Integrable (fun y => ‖k x y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (hk.row x).aestronglyMeasurable).mp h
  have hq : ‖h.toLp (k x)‖ ^ 2 = ∫ y, ‖k x y‖ ^ 2 := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (h.toLp (k x))
    rw [MeasureTheory.L2.inner_def] at hh
    have he : (∫ y, ⟪(h.toLp (k x)) y, (h.toLp (k x)) y⟫_ℂ) =
        ∫ y, (((‖k x y‖ ^ 2 : ℝ)) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with y hy
      simp [hy, inner_self_eq_norm_sq_to_K]
    have hev := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℂ))
      (f := fun y => ‖k x y‖ ^ 2)
    have hv := hev.symm.trans (he.symm.trans hh)
    exact_mod_cast hv.symm
  rw [hq]
  calc
    _ ≤ ∫ y, hk.bound * ‖k x y‖ := integral_mono_ae hi ((hk.row x).norm.const_mul _)
      (Eventually.of_forall fun y => by
        change ‖k x y‖ ^ 2 ≤ hk.bound * ‖k x y‖
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hk.le_bound x y) (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hk.row_le x) hk.bound_nonneg

private def controlled_star {k : ℂ → ℂ → ℂ} (hk : Controlled k) :
    Controlled (fun x y => star (k x y)) := by
  have he : ∀ z : ℂ, ‖star z‖ = ‖z‖ := Complex.norm_conj
  refine ⟨continuous_star.measurable.comp hk.measurable, hk.bound, hk.mass,
    hk.bound_nonneg, hk.mass_nonneg, ?_, ?_, ?_⟩
  · simpa only [he] using hk.le_bound
  · intro x
    exact (hk.row x).congr' ((continuous_star.measurable.comp (hk.fixedLeft x)).aestronglyMeasurable)
      (Eventually.of_forall fun y => (he (k x y)).symm)
  · simpa only [he] using hk.row_le

private def controlled_flip_product {k l : ℂ → ℂ → ℂ}
    (hk : Controlled (fun x y => k y x)) (hl : Controlled (fun x y => l y x)) :
    Controlled (fun x y => kernelProduct k l y x) := by
  have he : (fun x y => kernelProduct k l y x) =
      kernelProduct (fun x y => l y x) (fun x y => k y x) := by
    funext x y
    unfold kernelProduct
    simp_rw [mul_comm (k y _)]
  rw [he]
  exact product_controlled hl hk

private theorem derivative_star_swap (a : ℝ) (j : Fin 2) (x y : ℂ) :
    derivative a j y x = star (derivative a j x y) := by
  rw [derivative, derivative, kernel_hermitian a x y, ← neg_sub (coord j x) (coord j y)]
  change _ = (starRingEnd ℂ) (_ * _)
  push_cast
  simp only [map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg]
  change _ = I * ((coord j x : ℂ) - (coord j y : ℂ)) * star (kernel a x y)
  ring

private def controlled_flip_commutator {a : ℝ} (ha : 0 < a) :
    Controlled (fun x y => derivativeCommutator a y x) := by
  have hd (j : Fin 2) : Controlled (fun x y => derivative a j y x) := by
    have he : (fun x y => derivative a j y x) = (fun x y => star (derivative a j x y)) :=
      funext fun x => funext fun y => derivative_star_swap a j x y
    rw [he]
    exact controlled_star (derivative_controlled ha j)
  exact controlled_sub (controlled_flip_product (hd 0) (hd 1))
    (controlled_flip_product (hd 1) (hd 0))

private theorem measurable_apply_ae {k : ℂ → ℂ → ℂ} (hk : Controlled k)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) :
    Measurable (applyKernel k f) := by
  have he : applyKernel k f = applyKernel k (hf.mk f) := by
    funext x
    exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy => by dsimp; rw [hy])
  rw [he]
  exact measurable_apply hk hf.stronglyMeasurable_mk.measurable

private theorem inner_rows {f g : ℂ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ y, star (f y) * g y := by
  exact ((trace_gns 0 f g hf hg).1).symm

private theorem parseval_sq {ι : Type} (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ)))
    (v : Lp ℂ 2 (volume : Measure ℂ)) :
    HasSum (fun i => ‖⟪b i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) (b.repr v) (b.repr v))
  have h₁ (z : ℂ) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  have h₂ (z : lp (fun _ : ι => ℂ) 2) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  simpa only [Complex.reCLM_apply, h₁, h₂, LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] using h

private theorem coefficient_energy {ι : Type} [Countable ι] {α : Type}
    [MeasurableSpace α] {μ : Measure α} {F : ι → α → ℂ} {M : ℝ}
    (hμ : μ Set.univ ≠ ∞) (hm : ∀ i, Measurable (F i))
    (hb : ∀ x, ∃ q : ℝ, q ≤ M ∧ HasSum (fun i => ‖F i x‖ ^ 2) q) :
    (∑' i, ∫⁻ x, ENNReal.ofReal (‖F i x‖ ^ 2) ∂μ) ≠ ∞ := by
  rw [← lintegral_tsum (fun i => ((hm i).norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  have h : (∫⁻ x, ∑' i, ENNReal.ofReal (‖F i x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal M * μ Set.univ := by
    rw [← lintegral_const]
    apply lintegral_mono
    intro x
    obtain ⟨q, hq, hs⟩ := hb x
    change (∑' i, ENNReal.ofReal (‖F i x‖ ^ 2)) ≤ ENNReal.ofReal M
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
    exact ENNReal.ofReal_le_ofReal hq
  exact ne_of_lt (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.lt_top))

private theorem countable_basis {ι : Type}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ))) : Countable ι := by
  classical
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) < ∞) := ⟨by norm_num⟩
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (b i) (1/2)) ?_ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  have hl : dist x (b i) < 1/2 := hxi
  have hr : dist x (b j) < 1/2 := hxj
  have ht := dist_triangle (b i) x (b j)
  rw [dist_comm (b i) x] at ht
  have hz : ⟪b i, b j⟫_ℂ = 0 := by
    simpa only [if_neg hij] using (orthonormal_iff_ite.mp b.orthonormal i j)
  have hs : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℂ, b.orthonormal.1 i, b.orthonormal.1 j, hz]
    norm_num
  have hd : dist (b i) (b j) < 1 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) (dist_nonneg (x := b i) (y := b j))]

private theorem local_trace_product {ι : Type} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ))) (s : Set ℂ)
    (hs : volume s ≠ ∞) {k l : ℂ → ℂ → ℂ} (hk : Controlled k)
    (hl : Controlled (fun x y => l y x)) :
    (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖applyKernel k (b i) x‖ ^ 2)) ≠ ∞ ∧
    (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖applyKernel (fun x y => l y x) (fun y => star (b i y)) x‖ ^ 2)) ≠ ∞ ∧
    (∑' i, ∫ x in s, applyKernel k (b i) x *
      applyKernel (fun x y => l y x) (fun y => star (b i y)) x) =
        ∫ x in s, kernelProduct k l x x := by
  let μ := (volume : Measure ℂ).restrict s
  have hμ : μ Set.univ ≠ ∞ := by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hs
  let L (x : ℂ) := ((controlled_star hk).row_memLp x).toLp (fun y => star (k x y))
  let R (x : ℂ) := (hl.row_memLp x).toLp (fun y => l y x)
  let A (i : ι) (x : ℂ) := applyKernel k (b i) x
  let B (i : ι) (x : ℂ) := applyKernel (fun x y => l y x) (fun y => star (b i y)) x
  have hA (i x) : A i x = ⟪L x, b i⟫_ℂ := by
    have he := inner_rows ((controlled_star hk).row_memLp x) (Lp.memLp (b i))
    simpa [A, L, applyKernel] using he.symm
  have hB (i x) : B i x = ⟪b i, R x⟫_ℂ := by
    have he := inner_rows (Lp.memLp (b i)) (hl.row_memLp x)
    simpa [B, R, applyKernel, mul_comm] using he.symm
  have hma (i : ι) : Measurable (A i) := measurable_apply_ae hk (Lp.aestronglyMeasurable _)
  have hmb (i : ι) : Measurable (B i) :=
    measurable_apply_ae hl ((Lp.aestronglyMeasurable (b i)).star)
  have hea := coefficient_energy hμ hma (fun x => ⟨_, controlled_norm_sq (controlled_star hk) x, by
    simpa only [hA, norm_inner_symm] using parseval_sq b (L x)⟩)
  have heb := coefficient_energy hμ hmb (fun x => ⟨_, controlled_norm_sq hl x, by
    simpa only [hB] using parseval_sq b (R x)⟩)
  refine ⟨hea, heb, ?_⟩
  change (∑' i, ∫ x, A i x * B i x ∂μ) = _
  have hab : (∑' i, ∫⁻ x, ‖A i x * B i x‖ₑ ∂μ) ≠ ∞ := by
    have hle (i : ι) (x : ℂ) :
        ‖A i x * B i x‖ₑ ≤ ENNReal.ofReal (‖A i x‖ ^ 2) + ENNReal.ofReal (‖B i x‖ ^ 2) := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by rw [norm_mul]; nlinarith [sq_nonneg (‖A i x‖ - ‖B i x‖)])
    have h := ENNReal.tsum_le_tsum (fun i => lintegral_mono (μ := μ) (hle i))
    have he (i : ι) :
        (∫⁻ x, (ENNReal.ofReal (‖A i x‖ ^ 2) + ENNReal.ofReal (‖B i x‖ ^ 2)) ∂μ) =
          (∫⁻ x, ENNReal.ofReal (‖A i x‖ ^ 2) ∂μ) +
            (∫⁻ x, ENNReal.ofReal (‖B i x‖ ^ 2) ∂μ) :=
      lintegral_add_left (((hma i).norm.pow_const 2).ennreal_ofReal) _
    simp_rw [he, ENNReal.tsum_add] at h
    exact (h.trans_lt (ENNReal.add_lt_top.mpr ⟨hea.lt_top, heb.lt_top⟩)).ne
  rw [← integral_tsum (f := fun i x => A i x * B i x)
    (fun i => ((hma i).mul (hmb i)).aestronglyMeasurable) hab]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp_rw [hA, hB, b.tsum_inner_mul_inner]
    have he := inner_rows ((controlled_star hk).row_memLp x) (hl.row_memLp x)
    simpa [L, R, kernelProduct] using he

private theorem diagonal_evaluation {a : ℝ} (ha : 0 < a) (o : ℂ) :
    Integrable (fun p : ℂ × ℂ => diagonal a o p.1 p.2) ∧
      (2 * (Real.pi : ℂ) * I) * (∫ p : ℂ × ℂ, diagonal a o p.1 p.2) = -1 := by
  let f := fun p : ℂ × ℂ => -((a / Real.pi : ℝ) : ℂ)^3 * reduced a p.1 p.2
  have hf : Integrable f := (reduced_integrable ha).const_mul _
  have hshift (p : ℂ × ℂ) : diagonal a o p.1 p.2 = f (p-(o,o)) := by
    simpa [f, sub_eq_add_neg, add_comm o] using closed_loop a o (p.1-o) (p.2-o)
  have htrans := (measurePreserving_sub_right (volume : Measure ℂ) o).prod
    (measurePreserving_sub_right (volume : Measure ℂ) o)
  refine ⟨(htrans.integrable_comp_of_integrable hf).congr
    (Filter.Eventually.of_forall fun p => (hshift p).symm), ?_⟩
  simp_rw [hshift]
  rw [show (∫ p : ℂ × ℂ, f (p-(o,o))) = ∫ p : ℂ × ℂ, f p by
    exact htrans.integral_comp ((MeasurableEquiv.subRight o).prodCongr
      (MeasurableEquiv.subRight o)).measurableEmbedding f, show (∫ p : ℂ × ℂ, f p) =
    -((a / Real.pi : ℝ) : ℂ)^3 * ∫ p : ℂ × ℂ, reduced a p.1 p.2 by
      exact integral_const_mul _ _]
  have hs : (∫ p : ℂ × ℂ, reduced a p.1 p.2) =
      ∫ y : ℂ, ∫ x : ℂ, reduced a x y := by
    exact integral_prod_symm _ (reduced_integrable ha)
  rw [hs]
  simp_rw [inner_integral ha, mul_assoc (-(I / 2) * (Real.pi / a : ℝ)),
    integral_const_mul]
  rw [radial_integral ha]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [Complex.I_sq]

theorem OMA.solution : type_of% @OMA.S_mo_321067.main := by
  intro a ha
  have hd₀ := derivative_controlled ha 0
  have hd₁ := derivative_controlled ha 1
  have hc : Controlled (derivativeCommutator a) :=
    controlled_sub (product_controlled hd₀ hd₁) (product_controlled hd₁ hd₀)
  refine ⟨conjugation_derivative a, commutator_kernel a, ?_, ?_, ?_, projected_path ha,
    ⟨magnetic_representation (kernel_covariant a),
      fun j => magnetic_representation (derivative_covariant a j),
      magnetic_representation (commutator_covariant a),
      (kernel_controlled ha).row 0, fun j => (derivative_controlled ha j).row 0, hc.row 0,
      (kernel_controlled ha).row_memLp 0, hc.row_memLp 0, kernel_hermitian a⟩,
    trace_gns a, projected_profile a, projected_trace ha, trace_area ha, ?_, ?_, ?_⟩
  · intro o
    have hw : wedge o o = 0 := by unfold wedge; ring
    simp [kernel, hw]
  · intro o x y
    simpa [reduced, mul_assoc] using closed_loop a o x y
  · intro f hf hb o
    obtain ⟨C, hC⟩ := hb
    exact projected_apply ha f hf C hC o
  · intro ι b s _ hs
    letI := countable_basis b
    obtain ⟨hA, hB, hT⟩ :=
      local_trace_product b s hs (kernel_controlled ha) (controlled_flip_commutator ha)
    refine ⟨hA, hB, hT, fun hpos => ?_⟩
    rw [windowTrace, hT]
    exact trace_area ha s hpos
  · unfold chern
    rw [← projected_trace ha 0, (projected_path ha 0 0).2, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun ⟨x, y⟩ => by
      have h := closed_loop a 0 x y
      simp only [zero_add] at h
      change (2 * (Real.pi : ℂ) * I) * diagonal a 0 x y = _
      rw [h]
      have hw : x * (starRingEnd ℂ) y - y * (starRingEnd ℂ) x = -2 * I * (wedge x y : ℂ) := by
        apply Complex.ext <;> simp [wedge, Complex.mul_re, Complex.mul_im] <;> ring
      dsimp only
      rw [hw]
      unfold reduced
      ring
  · unfold chern
    rw [← projected_trace ha 0, (projected_path ha 0 0).2]
    exact (diagonal_evaluation ha 0).2
