import OMAStatements.S_mo_402062

open Filter Set
open scoped Topology
open OMA.S_mo_402062

namespace SpectralDegree

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Four nef pairings control the matrix entry between the two perturbations. -/
private theorem norm_pairing_le
    (B : E ≃L[ℂ] (E →L[ℂ] ℂ)) (d z u v : E)
    (pp : 0 ≤ (B (d + u) (z + v)).re)
    (pm : 0 ≤ (B (d + u) (z - v)).re)
    (mp : 0 ≤ (B (d - u) (z + v)).re)
    (mm : 0 ≤ (B (d - u) (z - v)).re)
    (ipp : (B (d + u) (z + v)).im = 0)
    (ipm : (B (d + u) (z - v)).im = 0)
    (imp : (B (d - u) (z + v)).im = 0)
    (imm : (B (d - u) (z - v)).im = 0) :
    ‖B u v‖ ≤ (B d z).re := by
  simp only [map_add, map_sub, add_apply, sub_apply,
    Complex.add_re, Complex.sub_re] at pp pm mp mm
  simp only [map_add, map_sub, add_apply, sub_apply,
    Complex.add_im, Complex.sub_im] at ipp ipm imp imm
  have hv : (B u v).im = 0 := by linarith
  have he : B u v = ((B u v).re : ℂ) := by
    apply Complex.ext <;> simp [hv]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SpectralDegree

open SpectralDegree

theorem OMA.solution : type_of% @OMA.S_mo_402062.main := by
  intro E ι _ _ _ _ _ basis B effective push pull D symmetric adjoint
    pull_effective nef_in_closure ample_nef ample_perturbations
  classical
  let C : Set E := {x | Nef B.toContinuousLinearMap effective x}
  have map_nef (x : E) (hx : x ∈ C) : push x ∈ C := by
    intro c hc
    change (0 ≤ (B (push x) c).re) ∧ (B (push x) c).im = 0
    rw [adjoint]
    exact hx (pull c) (pull_effective hc)
  have pow_nef (n : ℕ) (x : E) (hx : x ∈ C) : (push ^ n) x ∈ C := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      exact map_nef _ ih
  have pair_pos (x y : E) (hx : x ∈ C) (hy : y ∈ C) :
      0 ≤ (B x y).re ∧ (B x y).im = 0 := by
    have hclosed : IsClosed {z : E | 0 ≤ (B x z).re ∧ (B x z).im = 0} :=
      (isClosed_le continuous_const (Complex.continuous_re.comp (B x).continuous)).inter
        (isClosed_eq (Complex.continuous_im.comp (B x).continuous) continuous_const)
    exact (closure_minimal hx hclosed) (nef_in_closure hy)
  let degree (n : ℕ) : ℝ := (B D ((push ^ n) D)).re
  have degree_nonneg (n : ℕ) : 0 ≤ degree n :=
    (pair_pos D _ ample_nef (pow_nef n D ample_nef)).1
  obtain ⟨K, K_pos, hK⟩ := basis.exists_opNorm_le (F := E)
  obtain ⟨L, L_pos, hL⟩ := basis.exists_opNorm_le (F := ℂ)
  let upper : ℝ := K * (max ‖B.symm.toContinuousLinearMap‖ 1 * L)
  have inverse_bound_pos : 0 < max ‖B.symm.toContinuousLinearMap‖ 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have upper_pos : 0 < upper := by
    exact mul_pos K_pos (mul_pos inverse_bound_pos L_pos)
  have norm_upper (n : ℕ) : ‖push ^ n‖ ≤ upper * degree n := by
    have entry (i j : ι) : ‖B ((push ^ n) (basis j)) (basis i)‖ ≤ degree n := by
      have hp : (push ^ n) D + (push ^ n) (basis j) ∈ C := by
        rw [← map_add]
        exact pow_nef n _ (ample_perturbations j).1
      have hm : (push ^ n) D - (push ^ n) (basis j) ∈ C := by
        rw [← map_sub]
        exact pow_nef n _ (ample_perturbations j).2
      have hpp := pair_pos _ _ (ample_perturbations i).1 hp
      have hpm := pair_pos _ _ (ample_perturbations i).1 hm
      have hmp := pair_pos _ _ (ample_perturbations i).2 hp
      have hmm := pair_pos _ _ (ample_perturbations i).2 hm
      rw [symmetric ((push ^ n) (basis j)) (basis i)]
      exact norm_pairing_le B _ _ _ _ hpp.1 hpm.1 hmp.1 hmm.1 hpp.2 hpm.2 hmp.2 hmm.2
    have aux (j : ι) : ‖(push ^ n) (basis j)‖ ≤
        (max ‖B.symm.toContinuousLinearMap‖ 1 * L) * degree n := by
      let z := (push ^ n) (basis j)
      calc
        ‖z‖ = ‖B.symm (B z)‖ := by rw [B.symm_apply_apply]
        _ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖B z‖ :=
          B.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ max ‖B.symm.toContinuousLinearMap‖ 1 * (L * degree n) :=
          mul_le_mul (le_max_left _ _) (hL (degree_nonneg n) (fun i => entry i j))
            (norm_nonneg _) inverse_bound_pos.le
        _ = _ := by ring
    calc
      ‖push ^ n‖ ≤ K * ((max ‖B.symm.toContinuousLinearMap‖ 1 * L) * degree n) :=
        hK (mul_nonneg (mul_nonneg inverse_bound_pos.le L_pos.le) (degree_nonneg n)) aux
      _ = _ := by unfold upper; ring
  let lower : ℝ := max (‖B D‖ * ‖D‖) 1
  have lower_pos : 0 < lower := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have degree_upper (n : ℕ) : degree n ≤ lower * ‖push ^ n‖ := by
    calc
      degree n ≤ ‖B D ((push ^ n) D)‖ := Complex.re_le_norm _
      _ ≤ ‖B D‖ * ‖(push ^ n) D‖ := (B D).le_opNorm _
      _ ≤ ‖B D‖ * (‖push ^ n‖ * ‖D‖) :=
        mul_le_mul_of_nonneg_left ((push ^ n).le_opNorm _) (norm_nonneg _)
      _ = (‖B D‖ * ‖D‖) * ‖push ^ n‖ := by ring
      _ ≤ lower * ‖push ^ n‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  change Tendsto (fun n : ℕ => degree n ^ (1 / (n : ℝ))) atTop _
  have exp_limit : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have norm_limit :
      Tendsto (fun n : ℕ => ‖push ^ n‖ ^ (1 / (n : ℝ))) atTop
        (𝓝 (spectralRadius ℂ push).toReal) := by
    have hfinite : spectralRadius ℂ push ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm push)
    have h := (ENNReal.continuousAt_toReal hfinite).tendsto.comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius push)
    simpa only [Function.comp_def, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (norm_nonneg _) _)] using h
  have scaled_limit (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => (c * ‖push ^ n‖) ^ (1 / (n : ℝ))) atTop
        (𝓝 (spectralRadius ℂ push).toReal) := by
    have hc1 : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow (b := 0) hc.ne').tendsto.comp exp_limit
    simpa only [Real.mul_rpow hc.le (norm_nonneg _), one_mul] using hc1.mul norm_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (scaled_limit upper⁻¹ (inv_pos.mpr upper_pos)) (scaled_limit lower lower_pos) ?_ ?_
  · intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [← div_eq_inv_mul, div_le_iff₀ upper_pos]
    simpa [mul_comm] using norm_upper n
  · intro n
    exact Real.rpow_le_rpow (degree_nonneg n) (degree_upper n) (by positivity)
