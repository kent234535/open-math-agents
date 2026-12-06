import OMAStatements.S_mo_147288

open MeasureTheory Set OMA.S_mo_147288
open scoped BigOperators

namespace OMA.P_mo_147288

private lemma norm_cis_sub_one_le (t : ℝ) : ‖cis t - 1‖ ≤ |t| := by
  have hsq : ‖cis t - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    have hnormsq : ‖cis t - 1‖ ^ 2 = (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [cis, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hnormsq]
    have htrig : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have ht : 2 * (t / 2) = t := by ring
      rw [ht] at this
      linarith
    have hsc := Real.sin_sq_add_cos_sq t
    rw [mul_pow, sq_abs]
    nlinarith
  have hnorm_eq : ‖cis t - 1‖ = 2 * |Real.sin (t / 2)| := by
    have h1 : 0 ≤ ‖cis t - 1‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * |Real.sin (t / 2)| := by positivity
    nlinarith
  rw [hnorm_eq]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hsin
  linarith

private lemma norm_cis_sub_cis_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have hfac : cis a - cis b = cis b * (cis (a - b) - 1) := by
    dsimp only [cis]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, norm_mul]
  have h1 : ‖cis b‖ = 1 := Complex.norm_exp_ofReal_mul_I b
  rw [h1, one_mul]
  exact norm_cis_sub_one_le (a - b)

private theorem proof_main
    {n : ℕ} (cells : Fin n → Measure Point) [∀ i, IsFiniteMeasure (cells i)]
    (nodes : Fin n → Point) (samples : Fin n → ℂ) (radius err : Fin n → ℝ)
    (f : Point → ℂ) (k : Point) (value : ℂ) (tolerance : ℝ)
    (hcover : diskArea = ∑ i, cells i)
    (hint : ∀ i, Integrable (fun x => f x * wave k x) (cells i))
    (hdata : ∀ i, ∀ᵐ x ∂cells i, ‖x - nodes i‖ ≤ radius i ∧ ‖f x - samples i‖ ≤ err i)
    (hcompute : ‖rule cells nodes samples k - value‖ ≤ tolerance) :
    ‖field f k - value‖ ≤
      (∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
        (cells i).real univ) + tolerance := by
  have htri : ‖field f k - value‖ ≤
      ‖field f k - rule cells nodes samples k‖ + ‖rule cells nodes samples k - value‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  refine le_trans htri (add_le_add ?_ hcompute)
  have hfield : field f k = ∑ i, ∫ x, f x * wave k x ∂(cells i) := by
    rw [field, hcover]
    exact integral_finsetSum_measure fun i _ => hint i
  have hrule : rule cells nodes samples k =
      ∑ i, ∫ _x, samples i * wave k (nodes i) ∂(cells i) := by
    dsimp only [rule]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_const _).symm
  rw [hfield, hrule, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_sub (hint i) (integrable_const _)]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have hae : ∀ᵐ x ∂(cells i),
      ‖f x * wave k x - samples i * wave k (nodes i)‖ ≤
        err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i) := by
    filter_upwards [hdata i] with x hx
    have hsplit : f x * wave k x - samples i * wave k (nodes i) =
        (f x - samples i) * wave k x + samples i * (wave k x - wave k (nodes i)) := by ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul]
    have hwave1 : ‖wave k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hwave1, mul_one]
    have hwave_diff : ‖wave k x - wave k (nodes i)‖ ≤ 2 * Real.pi * ‖k‖ * radius i := by
      calc
        ‖wave k x - wave k (nodes i)‖
            ≤ |2 * Real.pi * inner ℝ k x - 2 * Real.pi * inner ℝ k (nodes i)| :=
          norm_cis_sub_cis_le _ _
        _ = 2 * Real.pi * |inner ℝ k (x - nodes i)| := by
          rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos (by positivity)]
        _ ≤ 2 * Real.pi * (‖k‖ * ‖x - nodes i‖) := by
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k (x - nodes i)) (by positivity)
        _ ≤ 2 * Real.pi * (‖k‖ * radius i) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx.1 (norm_nonneg k)) (by positivity)
        _ = 2 * Real.pi * ‖k‖ * radius i := by ring
    exact add_le_add hx.2 (mul_le_mul_of_nonneg_left hwave_diff (norm_nonneg _))
  have hint_norm : Integrable (fun x => ‖f x * wave k x - samples i * wave k (nodes i)‖) (cells i) :=
    ((hint i).sub (integrable_const _)).norm
  calc
    ∫ x, ‖f x * wave k x - samples i * wave k (nodes i)‖ ∂(cells i)
        ≤ ∫ _x, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) ∂(cells i) :=
      integral_mono_ae hint_norm (integrable_const _) hae
    _ = (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) * (cells i).real univ := by
      rw [integral_const, smul_eq_mul, mul_comm]

end OMA.P_mo_147288

theorem OMA.solution : type_of% @OMA.S_mo_147288.main :=
  fun cells _ nodes samples radius err f k value tolerance hcover hint hdata hcompute =>
    OMA.P_mo_147288.proof_main cells nodes samples radius err f k value tolerance
      hcover hint hdata hcompute
