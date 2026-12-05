import OMAStatements.S_mo_206710
import Mathlib

/-!
# Proof for mo-206710: Sub-Gaussian concentration of Gaussian-matrix vector product

After handling the degenerate `n = 0` and `v = 0` cases, shows each entry `X i j` has
`HasSubgaussianMGF (X i j) 1 P`, scales and sums along each row via `HasSubgaussianMGF.const_mul`
and `HasSubgaussianMGF.sum_of_iIndepFun` to get `HasSubgaussianMGF (Y i) c P` with
`(c : ℝ) = ∑ j, v j ^ 2 ≤ ε ^ 2`, bounds both tails of each row at level `δ / √n`, and sums
over the `n` rows using `measureReal_biUnion_finset_le`.
-/

open MeasureTheory ProbabilityTheory

/-- Proof of `OMA.S_mo_206710.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X hmap hind v ε δ hε hδ hv
  by_cases hn : n = 0
  · subst hn
    have hempty : {ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hδ
    rw [hempty, measureReal_empty]
    simp
  by_cases hsum0 : ∑ j : Fin m, v j ^ 2 = 0
  · have hv0 : ∀ j, v j = 0 := by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsum0
      intro j
      exact sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j))
    have hempty : {ω | δ ≤ Real.sqrt (∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simp [hv0, hδ]
    rw [hempty, measureReal_empty]
    positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsum_pos : 0 < ∑ j : Fin m, v j ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg (v j)) (Ne.symm hsum0)
  have hsum_le : ∑ j : Fin m, v j ^ 2 ≤ ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (v j))] at hsq
  let c : NNReal := ∑ j : Fin m, Real.toNNReal (v j ^ 2) * (1 : NNReal)
  have hsubX : ∀ i j, HasSubgaussianMGF (X i j) 1 P := by
    intro i j
    have haemeas : AEMeasurable (X i j) P :=
      aemeasurable_of_map_neZero (by rw [hmap i j]; infer_instance)
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine (integrable_map_measure
        (Real.continuous_exp.comp (continuous_const_mul t)).aestronglyMeasurable haemeas).mp ?_
      rw [hmap i j]
      exact integrable_exp_mul_gaussianReal t
    · have hmgf : mgf (X i j) P t = mgf id (gaussianReal 0 1) t := by
        change ∫ ω, Real.exp (t * X i j ω) ∂P = ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1)
        rw [← hmap i j]
        exact (integral_map haemeas
          (Real.continuous_exp.comp (continuous_const_mul t)).aestronglyMeasurable
          (f := fun x => Real.exp (t * x))).symm
      rw [hmgf, mgf_id_gaussianReal]
      simp
  let Y : Fin n → Ω → ℝ := fun i ω => ∑ j : Fin m, v j * X i j ω
  have hY_subG : ∀ i : Fin n, HasSubgaussianMGF (Y i) c P := by
    intro i
    have hrow_indep : iIndepFun (fun j : Fin m => X i j) P :=
      hind.precomp (g := fun j : Fin m => (i, j)) fun j₁ j₂ h => (Prod.ext_iff.mp h).2
    have hrow_scaled : iIndepFun (fun j : Fin m => fun ω => v j * X i j ω) P :=
      hrow_indep.comp (fun j x => v j * x) fun j => (continuous_const_mul (v j)).measurable
    exact HasSubgaussianMGF.sum_of_iIndepFun hrow_scaled
      (c := fun j : Fin m => Real.toNNReal (v j ^ 2) * (1 : NNReal)) (s := Finset.univ)
      fun j _ => by
        have hcm := (hsubX i j).const_mul (v j)
        rwa [show (⟨v j ^ 2, sq_nonneg (v j)⟩ : NNReal) = Real.toNNReal (v j ^ 2) from
          (Real.toNNReal_of_nonneg (sq_nonneg (v j))).symm] at hcm
  let a : ℝ := δ / Real.sqrt n
  have ha_nonneg : 0 ≤ a := div_nonneg hδ.le (Real.sqrt_nonneg _)
  have ha_sq : a ^ 2 = δ ^ 2 / n := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hc_val : (c : ℝ) = ∑ j : Fin m, v j ^ 2 := by
    simp only [c, NNReal.coe_sum, mul_one, Real.coe_toNNReal', max_eq_left (sq_nonneg _)]

  have hexp_le : Real.exp (-a ^ 2 / (2 * ↑c)) ≤ Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
    rw [Real.exp_le_exp]
    have h2c_pos : 0 < 2 * (c : ℝ) := by rw [hc_val]; linarith
    have h2e_pos : 0 < 2 * ε ^ 2 := by positivity
    have hfrac1 : a ^ 2 / (2 * ε ^ 2) ≤ a ^ 2 / (2 * (c : ℝ)) := by
      refine div_le_div_of_nonneg_left (sq_nonneg a) h2c_pos ?_
      rw [hc_val]
      linarith
    have hfrac2 : δ ^ 2 / (2 * n * ε ^ 2) = a ^ 2 / (2 * ε ^ 2) := by
      rw [ha_sq, div_div]
      ring_nf
    linarith [show -a ^ 2 / (2 * ↑c) = -(a ^ 2 / (2 * ↑c)) by ring,
      show -δ ^ 2 / (2 * n * ε ^ 2) = -(δ ^ 2 / (2 * n * ε ^ 2)) by ring]
  have hsubset :
      {ω | δ ≤ Real.sqrt (∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2)} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), ({ω | a ≤ Y i ω} ∪ {ω | a ≤ -Y i ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_union,
      exists_true_left] at hω ⊢
    have hsq_le : δ ^ 2 ≤ ∑ i : Fin n, Y i ω ^ 2 := by
      have h1 : δ ^ 2 ≤ (Real.sqrt (∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hδ.le hω 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      simpa [Y, mul_comm] using h1
    have hex : ∃ i : Fin n, δ ^ 2 / n ≤ Y i ω ^ 2 := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ i : Fin n, Y i ω ^ 2 < ∑ _ : Fin n, (δ ^ 2 / n) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
          (fun i _ => hall i)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at hsum_lt
      linarith
    obtain ⟨i, hi⟩ := hex
    have hsq_a : a ^ 2 ≤ Y i ω ^ 2 := by rwa [ha_sq]
    have hle_abs : a ≤ |Y i ω| := by
      rw [← Real.sqrt_sq ha_nonneg, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_a
    exact ⟨i, le_abs.mp hle_abs⟩
  have hmono : P.real {ω | δ ≤ Real.sqrt (∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2)} ≤
      P.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), ({ω | a ≤ Y i ω} ∪ {ω | a ≤ -Y i ω})) :=
    measureReal_mono hsubset (measure_ne_top P _)
  have hunion :
      P.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), ({ω | a ≤ Y i ω} ∪ {ω | a ≤ -Y i ω})) ≤
        ∑ i : Fin n, P.real ({ω | a ≤ Y i ω} ∪ {ω | a ≤ -Y i ω}) :=
    measureReal_biUnion_finset_le _ _
  have hterm : ∀ i : Fin n, P.real ({ω | a ≤ Y i ω} ∪ {ω | a ≤ -Y i ω}) ≤
      2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
    intro i
    have hu := measureReal_union_le (μ := P) {ω | a ≤ Y i ω} {ω | a ≤ -Y i ω}
    have ht1 : P.real {ω | a ≤ Y i ω} ≤ Real.exp (-a ^ 2 / (2 * ↑c)) :=
      (hY_subG i).measure_ge_le ha_nonneg
    have ht2 : P.real {ω | a ≤ -Y i ω} ≤ Real.exp (-a ^ 2 / (2 * ↑c)) :=
      (hY_subG i).neg.measure_ge_le ha_nonneg
    linarith
  calc
    P.real {ω | δ ≤ Real.sqrt (∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2)}
        ≤ ∑ i : Fin n, P.real ({ω | a ≤ Y i ω} ∪ {ω | a ≤ -Y i ω}) := hmono.trans hunion
    _ ≤ ∑ _ : Fin n, (2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2))) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
