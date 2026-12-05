import OMAStatements.S_mo_431528

open Complex MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

namespace OMA.S_mo_431528

private noncomputable def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * ((t : ℂ) * I))

private theorem wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem wave_add (j k : ℤ) (t : ℝ) :
    wave (j + k) t = wave j t * wave k t := by
  simp [wave, add_mul, Complex.exp_add]

private theorem wave_conj (k : ℤ) (t : ℝ) : conj (wave k t) = wave (-k) t := by
  simp [wave, ← Complex.exp_conj]

private theorem wave_pow (k : ℤ) (t : ℝ) (n : ℕ) :
    wave k t ^ n = wave ((n : ℤ) * k) t := by
  rw [wave, ← Complex.exp_nat_mul]
  simp [wave, mul_assoc]

private theorem integral_wave (k : ℤ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave k t) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, wave]
  · have hk' : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have he (t : ℝ) : wave k t = Complex.exp (((k : ℂ) * I) * t) := by
      rw [wave]; congr 1; ring
    simp only [he, if_neg hk, integral_exp_mul_complex hk', ofReal_zero, mul_zero, exp_zero]
    rw [show ((k : ℂ) * I) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
    simp

private theorem coeff_eq (a : ℝ) (j : ℕ) :
    coeff a j = Ring.choose ((a : ℂ) + j - 1) j := by
  rw [← Ring.multichoose_eq]
  unfold coeff
  symm
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).2
  simpa [mul_comm, Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] using
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer (a : ℂ) j

private theorem coeff_conj (a : ℝ) (j : ℕ) : conj (coeff a j) = coeff a j := by
  have h : coeff a j = ((Ring.choose (a + (j : ℝ) - 1) j : ℝ) : ℂ) := by
    rw [coeff_eq, Complex.ofReal_choose]
    push_cast; rfl
  rw [h, conj_ofReal]

private noncomputable def expansion (a : ℝ) (x : ℂ) : ℂ :=
  1 / (1 - x) ^ (a : ℂ)

private theorem coeff_hasSum (a : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j => coeff a j * x ^ j) (expansion a x) := by
  have hmem : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hx
  simpa [coeff_eq, FormalMultilinearSeries.ofScalars_apply_eq, expansion, mul_comm] using
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum hmem

private theorem expansion_mul_conj (m : ℕ) (x : ℂ) :
    expansion ((m : ℝ) / 2) x * conj (expansion ((m : ℝ) / 2) x) =
      (1 : ℂ) / ((‖1 - x‖ ^ m : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [expansion, norm_div, norm_one, Complex.norm_cpow_real, div_pow]
  rw [← Real.rpow_mul_natCast (norm_nonneg (1 - x))]
  rw [show (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  push_cast
  simp

private theorem disk_norm {w : ℂ} (t : ℝ) :
    ‖wave 1 t - w‖ = ‖1 - w * wave (-1) t‖ := by
  have h : wave 1 t * wave (-1) t = 1 := by
    rw [← wave_add]
    norm_num [wave]
  calc
    ‖wave 1 t - w‖ = ‖(wave 1 t - w) * wave (-1) t‖ := by simp [wave_norm]
    _ = ‖1 - w * wave (-1) t‖ := by rw [sub_mul, h]

private noncomputable def summand (a : ℝ) (w : ℂ) (k : ℤ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  (coeff a p.1 * w ^ p.1 * (coeff a p.2 * conj w ^ p.2)) *
    wave (k - (p.1 : ℤ) + (p.2 : ℤ)) t

/-- Integrate the absolutely summable product of the two binomial series.
Only the pairs whose frequencies cancel contribute. -/
private theorem integral_disk (w : ℂ) (hw : ‖w‖ < 1) (m : ℕ) (k : ℤ) :
    let a : ℝ := (m : ℝ) / 2
    (∫ t : ℝ in 0..2 * Real.pi, wave k t / ((‖wave 1 t - w‖ ^ m : ℝ) : ℂ)) =
      ∑' p : ℕ × ℕ,
        if k - (p.1 : ℤ) + (p.2 : ℤ) = 0 then
          (2 * Real.pi : ℝ) * (coeff a p.1 * w ^ p.1 * (coeff a p.2 * conj w ^ p.2))
        else (0 : ℂ) := by
  dsimp only
  let a : ℝ := (m : ℝ) / 2
  let B (j : ℕ) : ℝ := ‖coeff a j * (‖w‖ : ℂ) ^ j‖
  have hB : Summable B := by
    let p : FormalMultilinearSeries ℂ ℂ ℂ :=
      .ofScalars ℂ (fun j => Ring.choose ((a : ℂ) + j - 1) j)
    have h : 1 ≤ p.radius := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).r_le
    have hr : (‖w‖ : ℂ) ∈ Metric.eball 0 p.radius := by
      apply Metric.eball_subset_eball h
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa using hw
    simpa [p, B, coeff_eq, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      (p.summable_norm_apply hr)
  have hb : Summable fun p : ℕ × ℕ => B p.1 * B p.2 :=
    hB.mul_of_nonneg hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs (p : ℕ × ℕ) (t : ℝ) : ‖summand a w k p t‖ = B p.1 * B p.2 := by
    simp [summand, B, wave_norm, norm_pow]
  have hpoint (t : ℝ) :
      HasSum (fun p => summand a w k p t)
        (wave k t / ((‖wave 1 t - w‖ ^ m : ℝ) : ℂ)) := by
    let x := w * wave (-1) t
    have hx : ‖x‖ < 1 := by simpa [x, norm_mul, wave_norm] using hw
    have h₁ := coeff_hasSum a hx
    have h₂ := (Complex.hasSum_conj').2 h₁
    have hp (p : ℕ × ℕ) :
        wave k t * (coeff a p.1 * x ^ p.1 * conj (coeff a p.2 * x ^ p.2)) =
          summand a w k p t := by
      simp only [x, map_mul, map_pow, coeff_conj, wave_conj, mul_pow, wave_pow, summand,
        neg_neg, mul_neg, mul_one, sub_eq_add_neg]
      rw [wave_add, wave_add]
      ring
    have hprod : Summable (fun p : ℕ × ℕ =>
        coeff a p.1 * x ^ p.1 * conj (coeff a p.2 * x ^ p.2)) := by
      refine hb.of_norm_bounded fun p => ?_
      simp [B, x, wave_norm, norm_pow]
    have hsum := (h₁.mul h₂ hprod).mul_left (wave k t)
    simp only [hp] at hsum
    rw [show wave k t / ((‖wave 1 t - w‖ ^ m : ℝ) : ℂ) =
        wave k t * (expansion a x * conj (expansion a x)) by
      rw [expansion_mul_conj, disk_norm, div_eq_mul_one_div]]
    exact hsum
  have hcont (p : ℕ × ℕ) : Continuous (summand a w k p) := by
    unfold summand wave
    fun_prop
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := summand a w k) (f := fun t => wave k t / ((‖wave 1 t - w‖ ^ m : ℝ) : ℂ))
      (μ := volume) (a := 0) (b := 2 * Real.pi)
      (fun p _ => B p.1 * B p.2)
      (fun p => (hcont p).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun t _ => (hs p t).le)
      (Eventually.of_forall fun _ _ => hb) intervalIntegrable_const
      (Eventually.of_forall fun t _ => hpoint t)
  rw [← hi.tsum_eq]
  apply tsum_congr
  intro p
  simp only [summand, intervalIntegral.integral_const_mul, integral_wave]
  split <;> simp [mul_comm, a]

private theorem pochhammer_shift (a : ℂ) (n j : ℕ) :
    (ascPochhammer ℂ (n + j)).eval a =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ j).eval (a + n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private theorem coeff_product (a : ℝ) (n j : ℕ) :
    coeff a (j + n) * coeff a j =
      coeff a n * ordinaryHypergeometricCoefficient (a : ℂ) ((a : ℂ) + n) ((n : ℂ) + 1) j := by
  have hf := factorial_mul_ascPochhammer ℂ n j
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj : ((n + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : (ascPochhammer ℂ j).eval ((n : ℂ) + 1) ≠ 0 :=
    fun h => hnj (by simpa [h] using hf.symm)
  rw [Nat.add_comm j n]
  simp only [coeff, pochhammer_shift, ordinaryHypergeometricCoefficient]
  field_simp
  linear_combination
    ((ascPochhammer ℂ n).eval (a : ℂ) * (ascPochhammer ℂ j).eval ((a : ℂ) + n) *
      (ascPochhammer ℂ j).eval (a : ℂ)) * hf

/-- The surviving diagonal is the Gauss hypergeometric series. -/
private theorem hypergeometric_diagonal (a : ℝ) (w : ℂ) (k : ℤ) :
    (∑' p : ℕ × ℕ,
        if k - (p.1 : ℤ) + (p.2 : ℤ) = 0 then
          (2 * Real.pi : ℝ) * (coeff a p.1 * w ^ p.1 * (coeff a p.2 * conj w ^ p.2))
        else (0 : ℂ)) =
      (2 * Real.pi : ℝ) * (w ^ k.toNat * conj w ^ (-k).toNat) * coeff a k.natAbs *
        ordinaryHypergeometric (a : ℂ) ((a : ℂ) + (k.natAbs : ℂ)) ((k.natAbs : ℂ) + 1)
          ((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  classical
  let S : Set (ℕ × ℕ) := {p | k - (p.1 : ℤ) + (p.2 : ℤ) = 0}
  let g (p : ℕ × ℕ) : ℂ :=
    (2 * Real.pi : ℝ) * (coeff a p.1 * w ^ p.1 * (coeff a p.2 * conj w ^ p.2))
  let e : ℕ ≃ S := Equiv.ofBijective
    (fun j => ⟨(j + k.toNat, j + (-k).toNat), by dsimp [S]; omega⟩)
    ⟨by
      intro i j eq
      have h := congrArg (fun p : S => p.val.1) eq
      dsimp at h
      omega,
     by
      rintro ⟨⟨i, j⟩, h⟩
      change k - (i : ℤ) + (j : ℤ) = 0 at h
      refine ⟨min i j, Subtype.ext (Prod.ext ?_ ?_)⟩ <;> dsimp <;> omega⟩
  have hind (p : ℕ × ℕ) :
      (if k - (p.1 : ℤ) + (p.2 : ℤ) = 0 then
          (2 * Real.pi : ℝ) * (coeff a p.1 * w ^ p.1 * (coeff a p.2 * conj w ^ p.2))
        else (0 : ℂ)) = S.indicator g p := by
    by_cases h : k - (p.1 : ℤ) + (p.2 : ℤ) = 0 <;> simp [S, g, h]
  rw [tsum_congr hind]
  rw [← tsum_subtype S g, ← e.tsum_eq (fun p : S => g p)]
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have h₁ : k.toNat = k.natAbs ∧ (-k).toNat = 0 ∨
      k.toNat = 0 ∧ (-k).toNat = k.natAbs := by cases k <;> simp
  have hc : coeff a (j + k.toNat) * coeff a (j + (-k).toNat) =
      coeff a k.natAbs * ordinaryHypergeometricCoefficient (a : ℂ)
        ((a : ℂ) + k.natAbs) ((k.natAbs : ℂ) + 1) j := by
    rcases h₁ with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · simpa [hp, hn] using coeff_product a k.natAbs j
    · simpa [hp, hn, mul_comm (coeff a j)] using coeff_product a k.natAbs j
  have hw : w * conj w = ((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change g (j + k.toNat, j + (-k).toNat) = _
  dsimp [g]
  simp only [pow_add]
  calc
    _ = (2 * Real.pi : ℝ) * (w ^ k.toNat * conj w ^ (-k).toNat) *
        (coeff a (j + k.toNat) * coeff a (j + (-k).toNat)) * (w * conj w) ^ j := by
      rw [mul_pow]; ring
    _ = _ := by
      rw [hc, hw]
      simp only [ordinaryHypergeometricCoefficient, mul_assoc]

private theorem norm_fold (z : ℂ) (hz : ‖z‖ ≠ 1) : ‖fold z‖ < 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp [fold, h]
  · simp [fold, not_lt_of_ge h.le, norm_inv, inv_lt_one_of_one_lt₀ h]

private theorem norm_factor (z : ℂ) (hz : ‖z‖ ≠ 1) (t : ℝ) :
    ‖wave 1 t - z‖ = max 1 ‖z‖ * ‖wave 1 t - fold z‖ := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp [fold, h, max_eq_left h.le]
  rw [fold, if_neg (not_lt_of_ge h.le), max_eq_right h.le,
    disk_norm (w := (conj z)⁻¹) t]
  have hz' : z ≠ 0 := by
    rintro rfl
    norm_num at h
  have he : conj (1 - (conj z)⁻¹ * wave (-1) t) = 1 - z⁻¹ * wave 1 t := by
    simp [wave_conj]
  rw [← Complex.norm_conj (1 - (conj z)⁻¹ * wave (-1) t), he, ← norm_mul]
  rw [← norm_neg (wave 1 t - z)]
  congr 1
  rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz', one_mul]
  ring

end OMA.S_mo_431528

open OMA.S_mo_431528 in
theorem OMA.solution : type_of% @OMA.S_mo_431528.main := by
  intro t₀ k m ht₀
  dsimp only
  let z := Complex.exp (t₀ * I)
  let r := max 1 ‖z‖
  let w := fold z
  have hz : ‖z‖ ≠ 1 := by
    intro h
    change ‖Complex.exp (t₀ * I)‖ = 1 at h
    rw [Complex.norm_exp, Complex.mul_re, I_re, I_im, mul_zero, mul_one, zero_sub,
      ← Real.exp_zero] at h
    exact ht₀ (neg_eq_zero.mp (Real.exp_injective h))
  have he (t : ℝ) :
      Complex.exp ((k : ℂ) * (t : ℂ) * I) /
          ((‖Complex.exp ((t : ℂ) * I) - z‖ ^ m : ℝ) : ℂ) =
        ((r ^ m : ℝ) : ℂ)⁻¹ * (wave k t / ((‖wave 1 t - w‖ ^ m : ℝ) : ℂ)) := by
    have h1 : (Complex.exp ((t : ℂ) * I)) = wave 1 t := by simp [wave]
    rw [h1, norm_factor z hz t, mul_pow, ofReal_mul, div_mul_eq_div_div_swap, div_eq_inv_mul]
    simp [wave, mul_assoc, w, r]
  change (∫ t : ℝ in 0..2 * Real.pi, Complex.exp ((k : ℂ) * (t : ℂ) * I) /
    ((‖Complex.exp ((t : ℂ) * I) - z‖ ^ m : ℝ) : ℂ)) =
      ((2 * Real.pi / r ^ m : ℝ) : ℂ) * (w ^ k.toNat * conj w ^ (-k).toNat) *
        coeff ((m : ℝ) / 2) k.natAbs *
        ordinaryHypergeometric (((m : ℝ) / 2 : ℝ) : ℂ)
          ((((m : ℝ) / 2 : ℝ) : ℂ) + (k.natAbs : ℂ)) ((k.natAbs : ℂ) + 1)
          ((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_disk w (norm_fold z hz),
    hypergeometric_diagonal]
  push_cast
  ring
