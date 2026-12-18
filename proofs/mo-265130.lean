import OMAStatements.S_mo_265130

/-!
# Proof of `mo-265130`: Tensors and Nuclear/Fredholm Operators

We prove all four parts from first principles:
1. Algebraic injectivity of `algPsi E : E* ⊗_ℝ E → End_ℝ(E)` by elementary induction on tensor rank.
2. Norm/trace bounds, Grothendieck's null-sequence rescaling via telescoping `√(T_n)`,
   and `HasApproxProp E →` injectivity of `ψ̄` on `E' ⊗̂_π E` for arbitrary Banach spaces `E`.
3. Locally convex generalization on directed seminorm families `(E, S)` via finite partial sums
   and equicontinuous tail estimates.
4. Concrete infinite-dimensional Banach instantiation on `lp (fun _ : ℕ => ℝ) 1` via coordinate
   truncation operators.
-/

namespace OMA.S_mo_265130

open scoped TensorProduct

/-! ## Part 1: Algebraic Injectivity of `algPsi E` -/

private lemma exists_fin_tmul_sum {E : Type} [AddCommGroup E] [Module ℝ E]
    (t : (E →ₗ[ℝ] ℝ) ⊗[ℝ] E) :
    ∃ (m : ℕ) (φ : Fin m → (E →ₗ[ℝ] ℝ)) (x : Fin m → E),
      t = ∑ i : Fin m, φ i ⊗ₜ[ℝ] x i := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · intro f v
    exact ⟨1, fun _ => f, fun _ => v, by simp⟩
  · rintro t₁ t₂ ⟨m₁, φ₁, x₁, rfl⟩ ⟨m₂, φ₂, x₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append φ₁ φ₂, Fin.append x₁ x₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]

private lemma algPsi_sum_eq_zero {E : Type} [AddCommGroup E] [Module ℝ E] :
    ∀ (m : ℕ) (φ : Fin m → (E →ₗ[ℝ] ℝ)) (x : Fin m → E),
      algPsi E (∑ i : Fin m, φ i ⊗ₜ[ℝ] x i) = 0 →
      (∑ i : Fin m, φ i ⊗ₜ[ℝ] x i) = 0 := by
  intro m
  induction m with
  | zero =>
    intro φ x _
    simp
  | succ k ih =>
    intro φ x hzero
    by_cases hli : LinearIndependent ℝ x
    · have hφ0 : ∀ i : Fin (k + 1), φ i = 0 := by
        have hall : ∀ y : E, ∀ i : Fin (k + 1), φ i y = 0 := by
          intro y
          have hy : (algPsi E (∑ i : Fin (k + 1), φ i ⊗ₜ[ℝ] x i)) y = 0 := by
            rw [hzero]; rfl
          rw [map_sum, LinearMap.sum_apply] at hy
          have hsum : ∑ i : Fin (k + 1), φ i y • x i = 0 := by
            simpa [algPsi] using hy
          exact fun i => Fintype.linearIndependent_iff.mp hli (fun j => φ j y) hsum i
        intro i
        exact LinearMap.ext fun y => hall y i
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hφ0 i, TensorProduct.zero_tmul]
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      rcases hli with ⟨c, hc_sum, j, hcj⟩
      have hxj : x j = ∑ i : Fin k, (-(c (j.succAbove i) / c j)) • x (j.succAbove i) := by
        have hsplit := Fin.sum_univ_succAbove (fun i : Fin (k + 1) => c i • x i) j
        rw [hc_sum] at hsplit
        have hcj_eq : c j • x j = - ∑ i : Fin k, c (j.succAbove i) • x (j.succAbove i) :=
          eq_neg_of_add_eq_zero_left hsplit.symm
        calc x j = (c j)⁻¹ • (c j • x j) := by rw [inv_smul_smul₀ hcj]
          _ = (c j)⁻¹ • (- ∑ i : Fin k, c (j.succAbove i) • x (j.succAbove i)) := by rw [hcj_eq]
          _ = ∑ i : Fin k, (-(c (j.succAbove i) / c j)) • x (j.succAbove i) := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, ← neg_smul]
              congr 1; ring
      let φ' : Fin k → (E →ₗ[ℝ] ℝ) := fun i =>
        φ (j.succAbove i) + (-(c (j.succAbove i) / c j)) • φ j
      let x' : Fin k → E := fun i => x (j.succAbove i)
      have hred : (∑ i : Fin (k + 1), φ i ⊗ₜ[ℝ] x i) = ∑ i : Fin k, φ' i ⊗ₜ[ℝ] x' i := by
        rw [Fin.sum_univ_succAbove _ j, hxj, TensorProduct.tmul_sum, add_comm,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [φ', x']
        rw [TensorProduct.add_tmul, TensorProduct.smul_tmul]
      rw [hred] at hzero ⊢
      exact ih φ' x' hzero

private theorem part1_algPsi_injective
    (E : Type) [AddCommGroup E] [Module ℝ E] :
    Function.Injective (algPsi E) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  rcases exists_fin_tmul_sum t with ⟨m, φ, x, rfl⟩
  exact algPsi_sum_eq_zero m φ x ht

/-! ## Part 2: Banach Space Bounds and Grothendieck AP Theorem -/

private lemma nuclear_summable_trace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : NuclearRep E) : Summable (fun n : ℕ => ‖t.phi n (t.vec n)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) t.summable_norm
  exact (t.phi n).le_opNorm (t.vec n)

private lemma nuclear_summable_op_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : NuclearRep E) (y : E) : Summable (fun n : ℕ => ‖t.phi n y • t.vec n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (t.summable_norm.mul_right ‖y‖)
  rw [norm_smul]
  calc ‖t.phi n y‖ * ‖t.vec n‖
      ≤ (‖t.phi n‖ * ‖y‖) * ‖t.vec n‖ :=
        mul_le_mul_of_nonneg_right ((t.phi n).le_opNorm y) (norm_nonneg _)
    _ = (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by ring

private lemma part2_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : NuclearRep E) :
    |nuclearTrace t| ≤ (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) ∧
    ∀ y : E, ‖nuclearOp t y‖ ≤ (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by
  constructor
  · have h1 : |nuclearTrace t| = ‖∑' n : ℕ, t.phi n (t.vec n)‖ := (Real.norm_eq_abs _).symm
    rw [h1]
    calc ‖∑' n : ℕ, t.phi n (t.vec n)‖
        ≤ ∑' n : ℕ, ‖t.phi n (t.vec n)‖ := norm_tsum_le_tsum_norm (nuclear_summable_trace t)
      _ ≤ ∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖ :=
          (nuclear_summable_trace t).tsum_le_tsum (fun n => (t.phi n).le_opNorm (t.vec n))
            t.summable_norm
  · intro y
    calc ‖nuclearOp t y‖
        ≤ ∑' n : ℕ, ‖t.phi n y • t.vec n‖ :=
          norm_tsum_le_tsum_norm (nuclear_summable_op_norm t y)
      _ ≤ ∑' n : ℕ, (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by
          refine (nuclear_summable_op_norm t y).tsum_le_tsum (fun n => ?_)
            (t.summable_norm.mul_right ‖y‖)
          rw [norm_smul]
          calc ‖t.phi n y‖ * ‖t.vec n‖
              ≤ (‖t.phi n‖ * ‖y‖) * ‖t.vec n‖ :=
                mul_le_mul_of_nonneg_right ((t.phi n).le_opNorm y) (norm_nonneg _)
            _ = (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by ring
      _ = (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := tsum_mul_right

private lemma summable_tail_tendsto_zero {a : ℕ → ℝ} (ha : Summable a) :
    Filter.Tendsto (fun n : ℕ => ∑' m : ℕ, a (m + n)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (∑' k : ℕ, a k) - ∑ k ∈ Finset.range n, a k)
      Filter.atTop (nhds ((∑' k : ℕ, a k) - ∑' k : ℕ, a k)) :=
    tendsto_const_nhds.sub ha.hasSum.tendsto_sum_nat
  rw [sub_self] at h1
  refine h1.congr fun n => ?_
  have hsplit := ha.sum_add_tsum_nat_add n
  linarith

private lemma summable_rescale {a : ℕ → ℝ} (hnn : ∀ n, 0 ≤ a n) (ha : Summable a) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (nhds 0) ∧
      Summable (fun n : ℕ => a n / r n) := by
  let T : ℕ → ℝ := fun n => (∑' m : ℕ, a (m + n)) + (1 / 2 : ℝ) ^ n
  let r : ℕ → ℝ := fun n => Real.sqrt (T n)
  have hTpos : ∀ n, 0 < T n := fun n => by
    have h1 : 0 ≤ ∑' m : ℕ, a (m + n) := tsum_nonneg fun m => hnn (m + n)
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hrpos : ∀ n, 0 < r n := fun n => Real.sqrt_pos.mpr (hTpos n)
  have hT_tend : Filter.Tendsto T Filter.atTop (nhds 0) := by
    have h1 := summable_tail_tendsto_zero ha
    have h2 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hT_tend
    rw [Real.sqrt_zero] at h
    exact h
  have hstep : ∀ n : ℕ, a n / r n ≤ 2 * (r n - r (n + 1)) := by
    intro n
    have htail_eq : (∑' m : ℕ, a (m + n)) = a n + ∑' m : ℕ, a (m + (n + 1)) := by
      have hsh : Summable (fun m : ℕ => a (m + n)) := (summable_nat_add_iff n).mpr ha
      rw [hsh.tsum_eq_zero_add]
      simp only [zero_add]
      exact congrArg (a n + ·) (tsum_congr fun m => congrArg a (by omega))
    have hTdiff : a n ≤ T n - T (n + 1) := by
      dsimp [T]
      rw [htail_eq, pow_succ]
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    have hTle : T (n + 1) ≤ T n := by linarith [hnn n]
    have hrle : r (n + 1) ≤ r n := Real.sqrt_le_sqrt hTle
    have hfac : T n - T (n + 1) = (r n - r (n + 1)) * (r n + r (n + 1)) := by
      dsimp [r]
      have hsq1 : Real.sqrt (T n) * Real.sqrt (T n) = T n := Real.mul_self_sqrt (le_of_lt (hTpos n))
      have hsq2 : Real.sqrt (T (n + 1)) * Real.sqrt (T (n + 1)) = T (n + 1) :=
        Real.mul_self_sqrt (le_of_lt (hTpos (n + 1)))
      linarith
    have hprod_le : (r n - r (n + 1)) * (r n + r (n + 1)) ≤ (r n - r (n + 1)) * (2 * r n) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hrle)
    rw [div_le_iff₀ (hrpos n)]
    linarith
  have hsum : Summable (fun n : ℕ => a n / r n) := by
    refine summable_of_sum_range_le (c := 2 * r 0)
      (fun n => div_nonneg (hnn n) (le_of_lt (hrpos n))) fun N => ?_
    calc ∑ n ∈ Finset.range N, a n / r n
        ≤ ∑ n ∈ Finset.range N, 2 * (r n - r (n + 1)) :=
          Finset.sum_le_sum fun n _ => hstep n
      _ = 2 * ∑ n ∈ Finset.range N, (r n - r (n + 1)) := (Finset.mul_sum _ _ _).symm
      _ = 2 * (r 0 - r N) := by
          congr 1
          induction N with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ 2 * r 0 := by linarith [hrpos N]
  exact ⟨r, hrpos, hr_tend, hsum⟩

private lemma part2_ap_implies_inj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hAP : HasApproxProp E) (t : NuclearRep E)
    (hzero : ∀ y : E, nuclearOp t y = 0) :
    IsProjTensorZero t ∧ nuclearTrace t = 0 := by
  have hproj : IsProjTensorZero t := by
    classical
    intro B
    rcases summable_rescale (fun n => mul_nonneg (norm_nonneg (t.phi n)) (norm_nonneg (t.vec n)))
      t.summable_norm with ⟨r, hrpos, hr_tend, hr_sum⟩
    let phi' : ℕ → (E →L[ℝ] ℝ) := fun n =>
      if t.vec n = 0 then 0 else (‖t.vec n‖ / r n) • t.phi n
    let vec' : ℕ → E := fun n =>
      if t.vec n = 0 then 0 else (r n / ‖t.vec n‖) • t.vec n
    have hphi'_sum : Summable (fun n : ℕ => ‖phi' n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hr_sum
      by_cases h0 : t.vec n = 0
      · simp [phi', h0]
      · simp only [phi', h0, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt (hrpos n)))]
        ring_nf; exact le_rfl
    have hvec'_norm : ∀ n : ℕ, ‖vec' n‖ ≤ r n := by
      intro n
      by_cases h0 : t.vec n = 0
      · simp only [vec', h0, ↓reduceIte, norm_zero]
        exact le_of_lt (hrpos n)
      · have hpos : 0 < ‖t.vec n‖ := norm_pos_iff.mpr h0
        simp only [vec', h0, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonneg (div_nonneg (le_of_lt (hrpos n)) (le_of_lt hpos))]
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hvec'_tend : Filter.Tendsto vec' Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) hvec'_norm hr_tend
    have hvec'_bdd : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ n : ℕ, ‖vec' n‖ ≤ Mv := by
      rw [Metric.tendsto_atTop] at hr_tend
      rcases hr_tend 1 one_pos with ⟨N, hN⟩
      by_cases hN0 : N = 0
      · refine ⟨1, zero_le_one, fun n => ?_⟩
        have hlt := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hrpos n)] at hlt
        exact (hvec'_norm n).trans (le_of_lt hlt)
      · have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩
        refine ⟨max 1 ((Finset.range N).sup' hne r), le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
        by_cases hn : n < N
        · exact (hvec'_norm n).trans (le_trans (Finset.le_sup' r (Finset.mem_range.mpr hn)) (le_max_right _ _))
        · have hlt := hN n (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_pos (hrpos n)] at hlt
          exact (hvec'_norm n).trans (le_trans (le_of_lt hlt) (le_max_left _ _))
    rcases hvec'_bdd with ⟨Mv, hMv_nn, hMv⟩
    have hpair_B : ∀ n : ℕ, B (phi' n) (vec' n) = B (t.phi n) (t.vec n) := by
      intro n
      by_cases h0 : t.vec n = 0
      · simp [phi', vec', h0]
      · have hpos : ‖t.vec n‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        have hrne : r n ≠ 0 := ne_of_gt (hrpos n)
        simp only [phi', vec', h0, ↓reduceIte, map_smul, smul_apply, smul_eq_mul]
        field_simp [hpos, hrne]
    have hpair_op : ∀ (n : ℕ) (y : E), phi' n y • vec' n = t.phi n y • t.vec n := by
      intro n y
      by_cases h0 : t.vec n = 0
      · simp [phi', vec', h0]
      · have hpos : ‖t.vec n‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        have hrne : r n ≠ 0 := ne_of_gt (hrpos n)
        simp only [phi', vec', h0, ↓reduceIte, smul_apply, smul_eq_mul, smul_smul]
        congr 1
        field_simp [hpos, hrne]
    have hB_sum : Summable (fun n : ℕ => B (phi' n) (vec' n)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hphi'_sum.mul_left (‖B‖ * Mv))
      calc ‖B (phi' n) (vec' n)‖
          ≤ ‖B (phi' n)‖ * ‖vec' n‖ := (B (phi' n)).le_opNorm (vec' n)
        _ ≤ (‖B‖ * ‖phi' n‖) * Mv :=
            mul_le_mul (B.le_opNorm (phi' n)) (hMv n) (norm_nonneg _)
              (mul_nonneg (norm_nonneg B) (norm_nonneg _))
        _ = (‖B‖ * Mv) * ‖phi' n‖ := by ring
    -- Prove |∑' n, B (phi' n) (vec' n)| ≤ ε for every ε > 0
    have hval0 : (∑' n : ℕ, B (phi' n) (vec' n)) = 0 := by
      by_contra hne
      have hpos : 0 < ‖∑' n : ℕ, B (phi' n) (vec' n)‖ := norm_pos_iff.mpr hne
      set Sphi : ℝ := ∑' n : ℕ, ‖phi' n‖
      have hSphi_nn : 0 ≤ Sphi := tsum_nonneg fun _ => norm_nonneg _
      set denom : ℝ := ‖B‖ * Sphi + 1
      have hdenom_pos : 0 < denom := by
        have : 0 ≤ ‖B‖ * Sphi := mul_nonneg (norm_nonneg B) hSphi_nn
        linarith
      have hε : 0 < ‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom) := by positivity
      rcases hAP vec' hvec'_tend _ hε with ⟨F, ⟨m, α, u, hF⟩, hF_approx⟩
      -- For each j : Fin m, ∑' n, α j (vec' n) * B (phi' n) (u j) = 0
      have hterm_zero : ∀ j : Fin m, (∑' n : ℕ, α j (vec' n) * B (phi' n) (u j)) = 0 := by
        intro j
        have hsum_dual : Summable (fun n : ℕ => α j (vec' n) • phi' n) := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
            (hphi'_sum.mul_left (‖α j‖ * Mv))
          rw [norm_smul]
          calc ‖α j (vec' n)‖ * ‖phi' n‖
              ≤ (‖α j‖ * ‖vec' n‖) * ‖phi' n‖ :=
                mul_le_mul_of_nonneg_right ((α j).le_opNorm (vec' n)) (norm_nonneg _)
            _ ≤ (‖α j‖ * Mv) * ‖phi' n‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hMv n) (norm_nonneg _)) (norm_nonneg _)
        have hdual_zero : (∑' n : ℕ, α j (vec' n) • phi' n) = 0 := by
          ext y
          let evalY : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
            LinearMap.mkContinuous
              { toFun := fun φ => φ y
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
              ‖y‖
              (fun φ => by rw [mul_comm]; exact φ.le_opNorm y)
          have heval : evalY (∑' n : ℕ, α j (vec' n) • phi' n) =
              ∑' n : ℕ, evalY (α j (vec' n) • phi' n) :=
            evalY.map_tsum hsum_dual
          change evalY (∑' n : ℕ, α j (vec' n) • phi' n) = 0
          rw [heval]
          have hop_sum : Summable (fun n : ℕ => phi' n y • vec' n) := by
            have h1 := Summable.of_norm (nuclear_summable_op_norm t y)
            exact h1.congr fun n => (hpair_op n y).symm
          have hcomm : (∑' n : ℕ, evalY (α j (vec' n) • phi' n)) =
              (∑' n : ℕ, α j (phi' n y • vec' n)) := by
            refine tsum_congr fun n => ?_
            change (α j (vec' n) • phi' n) y = α j (phi' n y • vec' n)
            rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
          rw [hcomm, ← (α j).map_tsum hop_sum]
          have hsum_eq : (∑' n : ℕ, phi' n y • vec' n) = nuclearOp t y := by
            unfold nuclearOp
            exact tsum_congr fun n => hpair_op n y
          rw [hsum_eq, hzero y, map_zero]
        let Buj : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          LinearMap.mkContinuous
            { toFun := fun φ => B φ (u j)
              map_add' := fun φ₁ φ₂ => by rw [map_add]; rfl
              map_smul' := fun c φ => by rw [map_smul]; rfl }
            (‖B‖ * ‖u j‖)
            (fun φ => by
              calc ‖B φ (u j)‖ ≤ ‖B φ‖ * ‖u j‖ := (B φ).le_opNorm (u j)
                _ ≤ (‖B‖ * ‖φ‖) * ‖u j‖ := mul_le_mul_of_nonneg_right (B.le_opNorm φ) (norm_nonneg _)
                _ = ‖B‖ * ‖u j‖ * ‖φ‖ := by ring)
        have hB_uj : Buj (∑' n : ℕ, α j (vec' n) • phi' n) =
            ∑' n : ℕ, Buj (α j (vec' n) • phi' n) :=
          Buj.map_tsum hsum_dual
        rw [hdual_zero, map_zero] at hB_uj
        have hterm : (∑' n : ℕ, Buj (α j (vec' n) • phi' n)) =
            ∑' n : ℕ, α j (vec' n) * B (phi' n) (u j) :=
          tsum_congr fun n => by
            change B (α j (vec' n) • phi' n) (u j) = α j (vec' n) * B (phi' n) (u j)
            rw [map_smul, smul_apply, smul_eq_mul]
        rw [← hterm, ← hB_uj]
      have hBF_sum : Summable (fun n : ℕ => B (phi' n) (F (vec' n))) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hphi'_sum.mul_left (‖B‖ * (‖F‖ * Mv)))
        calc ‖B (phi' n) (F (vec' n))‖
            ≤ ‖B (phi' n)‖ * ‖F (vec' n)‖ := (B (phi' n)).le_opNorm _
          _ ≤ (‖B‖ * ‖phi' n‖) * (‖F‖ * ‖vec' n‖) :=
              mul_le_mul (B.le_opNorm _) (F.le_opNorm _) (norm_nonneg _)
                (mul_nonneg (norm_nonneg B) (norm_nonneg _))
          _ ≤ (‖B‖ * ‖phi' n‖) * (‖F‖ * Mv) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMv n) (norm_nonneg _))
                (mul_nonneg (norm_nonneg B) (norm_nonneg _))
          _ = (‖B‖ * (‖F‖ * Mv)) * ‖phi' n‖ := by ring
      have hBF_zero : (∑' n : ℕ, B (phi' n) (F (vec' n))) = 0 := by
        have hpw : ∀ n : ℕ, B (phi' n) (F (vec' n)) =
            ∑ j : Fin m, α j (vec' n) * B (phi' n) (u j) := by
          intro n
          rw [hF (vec' n), map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        simp_rw [hpw]
        have hsum_j : ∀ j : Fin m, Summable (fun n : ℕ => α j (vec' n) * B (phi' n) (u j)) := by
          intro j
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
            (hphi'_sum.mul_left ((‖α j‖ * Mv) * (‖B‖ * ‖u j‖)))
          rw [norm_mul]
          have h1 : ‖α j (vec' n)‖ ≤ ‖α j‖ * Mv :=
            ((α j).le_opNorm (vec' n)).trans (mul_le_mul_of_nonneg_left (hMv n) (norm_nonneg _))
          have h2 : ‖B (phi' n) (u j)‖ ≤ ‖B‖ * ‖phi' n‖ * ‖u j‖ :=
            ((B (phi' n)).le_opNorm (u j)).trans
              (mul_le_mul_of_nonneg_right (B.le_opNorm (phi' n)) (norm_nonneg _))
          calc ‖α j (vec' n)‖ * ‖B (phi' n) (u j)‖
              ≤ (‖α j‖ * Mv) * (‖B‖ * ‖phi' n‖ * ‖u j‖) :=
                mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) hMv_nn)
            _ = ((‖α j‖ * Mv) * (‖B‖ * ‖u j‖)) * ‖phi' n‖ := by ring
        rw [Summable.tsum_finsetSum (fun j _ => hsum_j j)]
        exact Finset.sum_eq_zero fun j _ => hterm_zero j
      have hdiff_eq : (∑' n : ℕ, B (phi' n) (vec' n)) =
          ∑' n : ℕ, B (phi' n) (vec' n - F (vec' n)) := by
        have hsub := hB_sum.tsum_sub hBF_sum
        rw [hBF_zero, sub_zero] at hsub
        rw [← hsub]
        exact tsum_congr fun n => (map_sub (B (phi' n)) (vec' n) (F (vec' n))).symm
      have hdiff_norm : Summable (fun n : ℕ => ‖B (phi' n) (vec' n - F (vec' n))‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hphi'_sum.mul_left (‖B‖ * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom))))
        have hdist : ‖vec' n - F (vec' n)‖ ≤ ‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom) := by
          rw [norm_sub_rev]; exact hF_approx n
        calc ‖B (phi' n) (vec' n - F (vec' n))‖
            ≤ ‖B (phi' n)‖ * ‖vec' n - F (vec' n)‖ := (B (phi' n)).le_opNorm _
          _ ≤ (‖B‖ * ‖phi' n‖) * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) :=
              mul_le_mul (B.le_opNorm _) hdist (norm_nonneg _)
                (mul_nonneg (norm_nonneg B) (norm_nonneg _))
          _ = (‖B‖ * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom))) * ‖phi' n‖ := by ring
      have hbound : ‖∑' n : ℕ, B (phi' n) (vec' n)‖ ≤
          (‖B‖ * Sphi) * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) := by
        conv_lhs => rw [hdiff_eq]
        calc ‖∑' n : ℕ, B (phi' n) (vec' n - F (vec' n))‖
            ≤ ∑' n : ℕ, ‖B (phi' n) (vec' n - F (vec' n))‖ := norm_tsum_le_tsum_norm hdiff_norm
          _ ≤ ∑' n : ℕ, (‖B‖ * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom))) * ‖phi' n‖ := by
              refine hdiff_norm.tsum_le_tsum (fun n => ?_)
                (hphi'_sum.mul_left _)
              have hdist : ‖vec' n - F (vec' n)‖ ≤ ‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom) := by
                rw [norm_sub_rev]; exact hF_approx n
              calc ‖B (phi' n) (vec' n - F (vec' n))‖
                  ≤ ‖B (phi' n)‖ * ‖vec' n - F (vec' n)‖ := (B (phi' n)).le_opNorm _
                _ ≤ (‖B‖ * ‖phi' n‖) * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) :=
                    mul_le_mul (B.le_opNorm _) hdist (norm_nonneg _)
                      (mul_nonneg (norm_nonneg B) (norm_nonneg _))
                _ = (‖B‖ * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom))) * ‖phi' n‖ := by ring
          _ = (‖B‖ * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom))) * Sphi := tsum_mul_left
          _ = (‖B‖ * Sphi) * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) := by ring
      have hstrict : (‖B‖ * Sphi) * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) <
          denom * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) :=
        mul_lt_mul_of_pos_right (by linarith) hε
      have hsimp : denom * (‖∑' n : ℕ, B (phi' n) (vec' n)‖ / (2 * denom)) =
          ‖∑' n : ℕ, B (phi' n) (vec' n)‖ / 2 := by
        field_simp [ne_of_gt hdenom_pos]
      linarith
    have heq_t : (∑' n : ℕ, B (t.phi n) (t.vec n)) = ∑' n : ℕ, B (phi' n) (vec' n) := by
      congr 1; funext n; exact (hpair_B n).symm
    rw [heq_t, hval0]
  refine ⟨hproj, ?_⟩
  exact hproj (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))

/-! ## Part 3: Locally Convex Space Generalization (Directed Seminorms) -/

private lemma lcsNullSeq_bounded {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) {x : ℕ → E} (hx : LcsNullSeq S x) (j : S.ι) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, S.p j (x n) ≤ M := by
  rcases hx j 1 one_pos with ⟨N, hN⟩
  by_cases hN0 : N = 0
  · refine ⟨1, zero_le_one, fun n => hN n (by omega)⟩
  · have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩
    refine ⟨max 1 ((Finset.range N).sup' hne (fun n => S.p j (x n))),
      le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.le_sup' (fun n => S.p j (x n)) (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · exact le_trans (hN n (by omega)) (le_max_left _ _)

private lemma lcsDual_finset_sum {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) (N : ℕ) (a : ℕ → ℝ) (φ : ℕ → LcsDual S) :
    ∃ ψ : LcsDual S, ψ.toLinear = ∑ n ∈ Finset.range N, a n • (φ n).toLinear := by
  induction N with
  | zero =>
    rcases S.nonempty with ⟨i₀⟩
    refine ⟨⟨0, i₀, 0, le_rfl, fun x => by simp⟩, by simp⟩
  | succ k ih =>
    rcases ih with ⟨ψ, hψ⟩
    rcases ψ.bound with ⟨i₁, C₁, hC₁, hbd₁⟩
    rcases (φ k).bound with ⟨i₂, C₂, hC₂, hbd₂⟩
    rcases S.directed i₁ i₂ with ⟨i₃, hi₃⟩
    refine ⟨⟨ψ.toLinear + a k • (φ k).toLinear, i₃, C₁ + |a k| * C₂,
      add_nonneg hC₁ (mul_nonneg (abs_nonneg _) hC₂), fun x => ?_⟩, ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      calc |ψ.toLinear x + a k * (φ k).toLinear x|
          ≤ |ψ.toLinear x| + |a k * (φ k).toLinear x| := abs_add_le _ _
        _ = |ψ.toLinear x| + |a k| * |(φ k).toLinear x| := by rw [abs_mul]
        _ ≤ C₁ * S.p i₁ x + |a k| * (C₂ * S.p i₂ x) :=
            add_le_add (hbd₁ x) (mul_le_mul_of_nonneg_left (hbd₂ x) (abs_nonneg _))
        _ ≤ C₁ * S.p i₃ x + |a k| * (C₂ * S.p i₃ x) :=
            add_le_add (mul_le_mul_of_nonneg_left (hi₃ x).1 hC₁)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi₃ x).2 hC₂) (abs_nonneg _))
        _ = (C₁ + |a k| * C₂) * S.p i₃ x := by ring
    · change ψ.toLinear + a k • (φ k).toLinear = _
      rw [Finset.sum_range_succ, hψ]

private lemma lcsBilin_finset_sum_left {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) {B : LcsDual S → E → ℝ} (hB : IsLcsProjBilin S B)
    (N : ℕ) (a : ℕ → ℝ) (φ : ℕ → LcsDual S) (u : E) :
    ∀ ψ : LcsDual S, ψ.toLinear = ∑ n ∈ Finset.range N, a n • (φ n).toLinear →
      B ψ u = ∑ n ∈ Finset.range N, a n * B (φ n) u := by
  induction N with
  | zero =>
    intro ψ hψ
    have h0 : ψ.toLinear = (0 : ℝ) • (φ 0).toLinear := by simp [hψ]
    rw [hB.2.1 0 (φ 0) u ψ h0]
    simp
  | succ k ih =>
    intro ψ hψ
    rcases lcsDual_finset_sum S k a φ with ⟨ψ₁, hψ₁⟩
    rcases (φ k).bound with ⟨i₂, C₂, hC₂, hbd₂⟩
    let ψ₂ : LcsDual S := ⟨a k • (φ k).toLinear, i₂, |a k| * C₂,
      mul_nonneg (abs_nonneg _) hC₂, fun x => by
        simp only [LinearMap.smul_apply, smul_eq_mul, abs_mul]
        calc |a k| * |(φ k).toLinear x|
            ≤ |a k| * (C₂ * S.p i₂ x) := mul_le_mul_of_nonneg_left (hbd₂ x) (abs_nonneg _)
          _ = (|a k| * C₂) * S.p i₂ x := by ring⟩
    have hadd : ψ.toLinear = ψ₁.toLinear + ψ₂.toLinear := by
      rw [hψ, Finset.sum_range_succ, hψ₁]
    rw [hB.1 ψ₁ ψ₂ u ψ hadd, ih ψ₁ hψ₁, hB.2.1 (a k) (φ k) u ψ₂ rfl, Finset.sum_range_succ]

private lemma lcsBilin_finset_sum_right {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) {B : LcsDual S → E → ℝ} (hB : IsLcsProjBilin S B)
    (φ : LcsDual S) {m : ℕ} (f : Fin m → E) :
    B φ (∑ r : Fin m, f r) = ∑ r : Fin m, B φ (f r) := by
  have hzero : B φ 0 = 0 := by
    have h := hB.2.2.2.1 φ 0 0
    simpa using h
  refine Finset.induction_on Finset.univ (by simp [hzero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.2.2.1, ih]

private lemma lcsBilin_sub_right {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) {B : LcsDual S → E → ℝ} (hB : IsLcsProjBilin S B)
    (φ : LcsDual S) (x y : E) :
    B φ (x - y) = B φ x - B φ y := by
  rw [sub_eq_add_neg, hB.2.2.1]
  have hneg : B φ (-y) = -B φ y := by
    have h := hB.2.2.2.1 φ (-1) y
    simpa using h
  rw [hneg, sub_eq_add_neg]

private theorem part3_lcs_ap {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) (hAP : LcsHasApproxProp S) (t : LcsNuclearRep S)
    (hweak : ∀ (α : LcsDual S) (y : E),
      (∑' n : ℕ, (t.phi n).toLinear y * α.toLinear (t.vec n)) = 0) :
    (∀ B : LcsDual S → E → ℝ, IsLcsProjBilin S B →
      (∑' n : ℕ, B (t.phi n) (t.vec n)) = 0) ∧
    (∑' n : ℕ, (t.phi n).toLinear (t.vec n)) = 0 := by
  have hmain : ∀ B : LcsDual S → E → ℝ, IsLcsProjBilin S B →
      (∑' n : ℕ, B (t.phi n) (t.vec n)) = 0 := by
    intro B hB
    rcases t.equicont with ⟨i, c, hc_nn, hc_sum, hphi_bd⟩
    rcases hB.2.2.2.2 i with ⟨j, C, hC_nn, hB_bd⟩
    rcases lcsNullSeq_bounded S t.vec_null j with ⟨Mv, hMv_nn, hMv⟩
    have hB_sum : Summable (fun n : ℕ => B (t.phi n) (t.vec n)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hc_sum.mul_left (C * Mv))
      rw [Real.norm_eq_abs]
      calc |B (t.phi n) (t.vec n)|
          ≤ C * c n * S.p j (t.vec n) := hB_bd (t.phi n) (c n) (hc_nn n) (hphi_bd n) (t.vec n)
        _ ≤ C * c n * Mv := mul_le_mul_of_nonneg_left (hMv n) (mul_nonneg hC_nn (hc_nn n))
        _ = (C * Mv) * c n := by ring
    by_contra hne
    have hpos : 0 < |∑' n : ℕ, B (t.phi n) (t.vec n)| := abs_pos.mpr hne
    set Sc : ℝ := ∑' n : ℕ, c n
    have hSc_nn : 0 ≤ Sc := tsum_nonneg hc_nn
    set denom : ℝ := C * Sc + 1
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ C * Sc := mul_nonneg hC_nn hSc_nn
      linarith
    have hε : 0 < |∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom) := by positivity
    rcases hAP t.vec t.vec_null j _ hε with ⟨m, α, u, hF_approx⟩
    -- For each r : Fin m, ∑' n, (α r).toLinear (t.vec n) * B (t.phi n) (u r) = 0
    have hterm_zero : ∀ r : Fin m,
        (∑' n : ℕ, (α r).toLinear (t.vec n) * B (t.phi n) (u r)) = 0 := by
      intro r
      rcases (α r).bound with ⟨kr, Cr, hCr_nn, hαr_bd⟩
      rcases lcsNullSeq_bounded S t.vec_null kr with ⟨Mr, hMr_nn, hMr⟩
      have hα_bdd : ∀ n : ℕ, |(α r).toLinear (t.vec n)| ≤ Cr * Mr := fun n =>
        (hαr_bd (t.vec n)).trans (mul_le_mul_of_nonneg_left (hMr n) hCr_nn)
      have hsum_r : Summable (fun n : ℕ => (α r).toLinear (t.vec n) * B (t.phi n) (u r)) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hc_sum.mul_left ((Cr * Mr) * (C * S.p j (u r))))
        rw [Real.norm_eq_abs, abs_mul]
        have hBu : |B (t.phi n) (u r)| ≤ C * c n * S.p j (u r) :=
          hB_bd (t.phi n) (c n) (hc_nn n) (hphi_bd n) (u r)
        calc |(α r).toLinear (t.vec n)| * |B (t.phi n) (u r)|
            ≤ (Cr * Mr) * (C * c n * S.p j (u r)) :=
              mul_le_mul (hα_bdd n) hBu (abs_nonneg _) (mul_nonneg hCr_nn hMr_nn)
          _ = ((Cr * Mr) * (C * S.p j (u r))) * c n := by ring
      -- Bound partial sums using finite-sum dual element and hweak
      have hpart_bd : ∀ N : ℕ,
          |∑ n ∈ Finset.range N, (α r).toLinear (t.vec n) * B (t.phi n) (u r)| ≤
            C * ((Cr * Mr) * (∑' k : ℕ, c (k + N))) * S.p j (u r) := by
        intro N
        rcases lcsDual_finset_sum S N (fun n => (α r).toLinear (t.vec n)) t.phi with ⟨ψN, hψN⟩
        rw [← lcsBilin_finset_sum_left S hB N (fun n => (α r).toLinear (t.vec n)) t.phi (u r) ψN hψN]
        refine hB_bd ψN ((Cr * Mr) * ∑' k : ℕ, c (k + N))
          (mul_nonneg (mul_nonneg hCr_nn hMr_nn) (tsum_nonneg fun k => hc_nn (k + N))) ?_ (u r)
        intro y
        have hsum_y : Summable (fun n : ℕ => (t.phi n).toLinear y * (α r).toLinear (t.vec n)) := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
            (hc_sum.mul_left ((Cr * Mr) * S.p i y))
          rw [Real.norm_eq_abs, abs_mul]
          calc |(t.phi n).toLinear y| * |(α r).toLinear (t.vec n)|
              ≤ (c n * S.p i y) * (Cr * Mr) :=
                mul_le_mul (hphi_bd n y) (hα_bdd n) (abs_nonneg _)
                  (mul_nonneg (hc_nn n) (S.nonneg i y))
            _ = ((Cr * Mr) * S.p i y) * c n := by ring
        have hsplit := hsum_y.sum_add_tsum_nat_add N
        rw [hweak (α r) y] at hsplit
        have hψN_val : ψN.toLinear y =
            - ∑' k : ℕ, (t.phi (k + N)).toLinear y * (α r).toLinear (t.vec (k + N)) := by
          rw [hψN, LinearMap.sum_apply]
          have h1 : (∑ n ∈ Finset.range N, ((α r).toLinear (t.vec n) • (t.phi n).toLinear) y) =
              ∑ n ∈ Finset.range N, (t.phi n).toLinear y * (α r).toLinear (t.vec n) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            simp only [LinearMap.smul_apply, smul_eq_mul]; ring
          rw [h1]
          linarith
        rw [hψN_val, abs_neg]
        have htail_norm : Summable (fun k : ℕ =>
            ‖(t.phi (k + N)).toLinear y * (α r).toLinear (t.vec (k + N))‖) := by
          have hc_sh : Summable (fun k : ℕ => c (k + N)) := (summable_nat_add_iff N).mpr hc_sum
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
            (hc_sh.mul_left ((Cr * Mr) * S.p i y))
          rw [Real.norm_eq_abs, abs_mul]
          calc |(t.phi (k + N)).toLinear y| * |(α r).toLinear (t.vec (k + N))|
              ≤ (c (k + N) * S.p i y) * (Cr * Mr) :=
                mul_le_mul (hphi_bd (k + N) y) (hα_bdd (k + N)) (abs_nonneg _)
                  (mul_nonneg (hc_nn (k + N)) (S.nonneg i y))
            _ = ((Cr * Mr) * S.p i y) * c (k + N) := by ring
        calc |∑' k : ℕ, (t.phi (k + N)).toLinear y * (α r).toLinear (t.vec (k + N))|
            = ‖∑' k : ℕ, (t.phi (k + N)).toLinear y * (α r).toLinear (t.vec (k + N))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖(t.phi (k + N)).toLinear y * (α r).toLinear (t.vec (k + N))‖ :=
              norm_tsum_le_tsum_norm htail_norm
          _ ≤ ∑' k : ℕ, ((Cr * Mr) * S.p i y) * c (k + N) := by
              refine htail_norm.tsum_le_tsum (fun k => ?_)
                (((summable_nat_add_iff N).mpr hc_sum).mul_left _)
              rw [Real.norm_eq_abs, abs_mul]
              calc |(t.phi (k + N)).toLinear y| * |(α r).toLinear (t.vec (k + N))|
                  ≤ (c (k + N) * S.p i y) * (Cr * Mr) :=
                    mul_le_mul (hphi_bd (k + N) y) (hα_bdd (k + N)) (abs_nonneg _)
                      (mul_nonneg (hc_nn (k + N)) (S.nonneg i y))
                _ = ((Cr * Mr) * S.p i y) * c (k + N) := by ring
          _ = ((Cr * Mr) * S.p i y) * ∑' k : ℕ, c (k + N) := tsum_mul_left
          _ = (Cr * Mr * ∑' k : ℕ, c (k + N)) * S.p i y := by ring
      have htend_lhs : Filter.Tendsto
          (fun N : ℕ => |∑ n ∈ Finset.range N, (α r).toLinear (t.vec n) * B (t.phi n) (u r)|)
          Filter.atTop (nhds |∑' n : ℕ, (α r).toLinear (t.vec n) * B (t.phi n) (u r)|) :=
        (continuous_abs.tendsto _).comp hsum_r.hasSum.tendsto_sum_nat
      have htend_rhs : Filter.Tendsto
          (fun N : ℕ => C * ((Cr * Mr) * (∑' k : ℕ, c (k + N))) * S.p j (u r))
          Filter.atTop (nhds 0) := by
        have h := ((summable_tail_tendsto_zero hc_sum).const_mul (Cr * Mr)).const_mul C
          |>.mul_const (S.p j (u r))
        simpa using h
      have hle0 : |∑' n : ℕ, (α r).toLinear (t.vec n) * B (t.phi n) (u r)| ≤ 0 :=
        le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hpart_bd)
      exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
    -- Sum over r : Fin m
    have hsum_r_each : ∀ r : Fin m,
        Summable (fun n : ℕ => (α r).toLinear (t.vec n) * B (t.phi n) (u r)) := by
      intro r
      rcases (α r).bound with ⟨kr, Cr, hCr_nn, hαr_bd⟩
      rcases lcsNullSeq_bounded S t.vec_null kr with ⟨Mr, hMr_nn, hMr⟩
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hc_sum.mul_left ((Cr * Mr) * (C * S.p j (u r))))
      rw [Real.norm_eq_abs, abs_mul]
      have hαb : |(α r).toLinear (t.vec n)| ≤ Cr * Mr :=
        (hαr_bd (t.vec n)).trans (mul_le_mul_of_nonneg_left (hMr n) hCr_nn)
      have hBu : |B (t.phi n) (u r)| ≤ C * c n * S.p j (u r) :=
        hB_bd (t.phi n) (c n) (hc_nn n) (hphi_bd n) (u r)
      calc |(α r).toLinear (t.vec n)| * |B (t.phi n) (u r)|
          ≤ (Cr * Mr) * (C * c n * S.p j (u r)) :=
            mul_le_mul hαb hBu (abs_nonneg _) (mul_nonneg hCr_nn hMr_nn)
        _ = ((Cr * Mr) * (C * S.p j (u r))) * c n := by ring
    let Fvec : ℕ → E := fun n => ∑ r : Fin m, (α r).toLinear (t.vec n) • u r
    have hBF_pw : ∀ n : ℕ, B (t.phi n) (Fvec n) =
        ∑ r : Fin m, (α r).toLinear (t.vec n) * B (t.phi n) (u r) := by
      intro n
      dsimp [Fvec]
      rw [lcsBilin_finset_sum_right S hB]
      refine Finset.sum_congr rfl fun r _ => hB.2.2.2.1 _ _ _
    have hBF_sum : Summable (fun n : ℕ => B (t.phi n) (Fvec n)) := by
      simp_rw [hBF_pw]
      exact summable_sum fun r _ => hsum_r_each r
    have hBF_zero : (∑' n : ℕ, B (t.phi n) (Fvec n)) = 0 := by
      simp_rw [hBF_pw]
      rw [Summable.tsum_finsetSum (fun r _ => hsum_r_each r)]
      exact Finset.sum_eq_zero fun r _ => hterm_zero r
    have hdiff_eq : (∑' n : ℕ, B (t.phi n) (t.vec n)) =
        - ∑' n : ℕ, B (t.phi n) (Fvec n - t.vec n) := by
      have hsub := hBF_sum.tsum_sub hB_sum
      rw [hBF_zero, zero_sub] at hsub
      have h1 : (∑' n : ℕ, (B (t.phi n) (Fvec n) - B (t.phi n) (t.vec n))) =
          ∑' n : ℕ, B (t.phi n) (Fvec n - t.vec n) := by
        congr 1; funext n; exact (lcsBilin_sub_right S hB _ _ _).symm
      rw [h1] at hsub
      linarith
    have hdiff_norm : Summable (fun n : ℕ => ‖B (t.phi n) (Fvec n - t.vec n)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hc_sum.mul_left (C * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom))))
      rw [Real.norm_eq_abs]
      calc |B (t.phi n) (Fvec n - t.vec n)|
          ≤ C * c n * S.p j (Fvec n - t.vec n) :=
            hB_bd (t.phi n) (c n) (hc_nn n) (hphi_bd n) (Fvec n - t.vec n)
        _ ≤ C * c n * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) :=
            mul_le_mul_of_nonneg_left (hF_approx n) (mul_nonneg hC_nn (hc_nn n))
        _ = (C * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom))) * c n := by ring
    have hbound : |∑' n : ℕ, B (t.phi n) (t.vec n)| ≤
        (C * Sc) * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) := by
      conv_lhs => rw [hdiff_eq, abs_neg, ← Real.norm_eq_abs]
      calc ‖∑' n : ℕ, B (t.phi n) (Fvec n - t.vec n)‖
          ≤ ∑' n : ℕ, ‖B (t.phi n) (Fvec n - t.vec n)‖ := norm_tsum_le_tsum_norm hdiff_norm
        _ ≤ ∑' n : ℕ, (C * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom))) * c n := by
            refine hdiff_norm.tsum_le_tsum (fun n => ?_) (hc_sum.mul_left _)
            rw [Real.norm_eq_abs]
            calc |B (t.phi n) (Fvec n - t.vec n)|
                ≤ C * c n * S.p j (Fvec n - t.vec n) :=
                  hB_bd (t.phi n) (c n) (hc_nn n) (hphi_bd n) (Fvec n - t.vec n)
              _ ≤ C * c n * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) :=
                  mul_le_mul_of_nonneg_left (hF_approx n) (mul_nonneg hC_nn (hc_nn n))
              _ = (C * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom))) * c n := by ring
        _ = (C * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom))) * Sc := tsum_mul_left
        _ = (C * Sc) * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) := by ring
    have hstrict : (C * Sc) * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) <
        denom * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) :=
      mul_lt_mul_of_pos_right (by linarith) hε
    have hsimp : denom * (|∑' n : ℕ, B (t.phi n) (t.vec n)| / (2 * denom)) =
        |∑' n : ℕ, B (t.phi n) (t.vec n)| / 2 := by
      field_simp [ne_of_gt hdenom_pos]
    linarith
  refine ⟨hmain, ?_⟩
  refine hmain (fun φ x => φ.toLinear x) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ x φ₃ h; dsimp only; rw [h]; rfl
  · intro c φ x φ' h; dsimp only; rw [h]; rfl
  · intro φ x y; exact map_add φ.toLinear x y
  · intro φ c x; exact map_smul φ.toLinear c x
  · intro i
    refine ⟨i, 1, zero_le_one, fun φ M _ hbd x => ?_⟩
    rw [one_mul]
    exact hbd x

/-! ## Part 4: Concrete Infinite-Dimensional Banach Instantiation on `ℓ¹(ℕ, ℝ)` -/

private abbrev Ell1 : Type := lp (fun _ : ℕ => ℝ) 1

private noncomputable def ell1Basis (k : ℕ) : Ell1 :=
  lp.single (E := fun _ : ℕ => ℝ) 1 k (1 : ℝ)

private noncomputable def ell1Coord (k : ℕ) : Ell1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x k)

private lemma ell1Coord_apply (k : ℕ) (x : Ell1) : ell1Coord k x = x k := rfl

private lemma ell1_linIndep (n : ℕ) :
    ∃ v : Fin n → Ell1, LinearIndependent ℝ v := by
  refine ⟨fun i => ell1Basis i.1, Fintype.linearIndependent_iff.mpr fun c hc i => ?_⟩
  have heval : (∑ j : Fin n, c j • ell1Basis j.1) i.1 = 0 := by rw [hc]; rfl
  have hsum : (∑ j : Fin n, c j • ell1Basis j.1) i.1 =
      ∑ j : Fin n, c j * (ell1Basis j.1) i.1 := by
    have hlin : (ell1Coord i.1) (∑ j : Fin n, c j • ell1Basis j.1) =
        ∑ j : Fin n, c j * (ell1Coord i.1) (ell1Basis j.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    exact hlin
  rw [hsum] at heval
  have hsingle : ∑ j : Fin n, c j * (ell1Basis j.1) i.1 = c i := by
    rw [Finset.sum_eq_single i]
    · simp [ell1Basis, lp.single_apply]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
      simp [ell1Basis, lp.single_apply, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  rwa [hsingle] at heval

private noncomputable def ell1Trunc (N : ℕ) : Ell1 →L[ℝ] Ell1 :=
  ∑ j : Fin N, (ell1Coord j.1).smulRight (ell1Basis j.1)

private lemma ell1Trunc_finiteRank (N : ℕ) : IsFiniteRankOp (ell1Trunc N) := by
  refine ⟨N, fun j => ell1Coord j.1, fun j => ell1Basis j.1, fun x => ?_⟩
  simp [ell1Trunc, ContinuousLinearMap.smulRight_apply]

private lemma ell1Trunc_apply_coord (N : ℕ) (x : Ell1) (k : ℕ) :
    (ell1Trunc N x) k = if k < N then x k else 0 := by
  have h1 : (ell1Coord k) (ell1Trunc N x) =
      ∑ j : Fin N, (ell1Coord j.1 x) * (ell1Coord k (ell1Basis j.1)) := by
    simp only [ell1Trunc, sum_apply, ContinuousLinearMap.smulRight_apply,
      map_sum, map_smul, smul_eq_mul]
  change (ell1Coord k) (ell1Trunc N x) = if k < N then x k else 0
  rw [h1]
  by_cases hk : k < N
  · rw [if_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp [ell1Coord_apply, ell1Basis, lp.single_apply]
    · intro j _ hjk
      have hne : k ≠ j.1 := fun h => hjk (Fin.ext h.symm)
      simp [ell1Coord_apply, ell1Basis, lp.single_apply, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ j.1 := by omega
    simp [ell1Coord_apply, ell1Basis, lp.single_apply, hne]

private lemma ell1_norm_eq_tsum (x : Ell1) :
    ‖x‖ = ∑' k : ℕ, ‖x k‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by norm_num) x
  simpa using h

private lemma ell1_summable_norm (x : Ell1) : Summable (fun k : ℕ => ‖x k‖) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at h
  simpa using h

private lemma ell1Trunc_sub_norm (N : ℕ) (x : Ell1) :
    ‖ell1Trunc N x - x‖ = ∑' k : ℕ, ‖x (k + N)‖ := by
  rw [ell1_norm_eq_tsum]
  have hsum : Summable (fun k : ℕ => ‖(ell1Trunc N x - x) k‖) := ell1_summable_norm _
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, ‖(ell1Trunc N x - x) k‖ = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    change ‖(ell1Trunc N x) k - x k‖ = 0
    rw [ell1Trunc_apply_coord, if_pos hkN, sub_self, norm_zero]
  rw [hhead, zero_add]
  congr 1; funext k
  change ‖(ell1Trunc N x) (k + N) - x (k + N)‖ = ‖x (k + N)‖
  have hnot : ¬ (k + N < N) := by omega
  rw [ell1Trunc_apply_coord, if_neg hnot, zero_sub, norm_neg]

private lemma ell1Trunc_sub_norm_le (N : ℕ) (x : Ell1) :
    ‖ell1Trunc N x - x‖ ≤ ‖x‖ := by
  rw [ell1Trunc_sub_norm, ell1_norm_eq_tsum]
  have hsplit := (ell1_summable_norm x).sum_add_tsum_nat_add N
  have hhead : 0 ≤ ∑ k ∈ Finset.range N, ‖x k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma ell1_hasApproxProp : HasApproxProp Ell1 := by
  intro x hx ε hε
  rw [Metric.tendsto_atTop] at hx
  rcases hx ε hε with ⟨M, hM⟩
  have hex : ∀ n : ℕ, ∃ N : ℕ, ∀ K ≥ N, ‖ell1Trunc K (x n) - x n‖ ≤ ε := by
    intro n
    have htend : Filter.Tendsto (fun K : ℕ => ‖ell1Trunc K (x n) - x n‖) Filter.atTop (nhds 0) := by
      simp_rw [ell1Trunc_sub_norm]
      exact summable_tail_tendsto_zero (ell1_summable_norm (x n))
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨N, hN⟩
    refine ⟨N, fun K hK => ?_⟩
    have hlt := hN K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact le_of_lt hlt
  choose N_of hN_of using hex
  let N : ℕ := (Finset.range M).sup N_of
  refine ⟨ell1Trunc N, ell1Trunc_finiteRank N, fun n => ?_⟩
  by_cases hn : n < M
  · exact hN_of n N (Finset.le_sup (f := N_of) (Finset.mem_range.mpr hn))
  · have hlt := hM n (by omega)
    rw [dist_zero_right] at hlt
    exact (ell1Trunc_sub_norm_le N (x n)).trans (le_of_lt hlt)

private lemma ell1_nonzero_nuclear :
    ∃ t₀ : NuclearRep Ell1, nuclearTrace t₀ = 1 ∧ ∃ y : Ell1, nuclearOp t₀ y ≠ 0 := by
  let t₀ : NuclearRep Ell1 :=
    { phi := fun n => if n = 0 then ell1Coord 0 else 0
      vec := fun n => if n = 0 then ell1Basis 0 else 0
      summable_norm := summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have hne : n ≠ 0 := Finset.notMem_singleton.mp hn
        simp [hne] }
  refine ⟨t₀, ?_, ell1Basis 0, ?_⟩
  · unfold nuclearTrace
    rw [tsum_eq_single 0]
    · simp [t₀, ell1Coord_apply, ell1Basis, lp.single_apply]
    · intro n hn; simp [t₀, hn]
  · unfold nuclearOp
    rw [tsum_eq_single 0]
    · intro h0
      have hcoord : (ell1Coord 0) ((if (0 : ℕ) = 0 then ell1Coord 0 else 0) (ell1Basis 0) •
          (if (0 : ℕ) = 0 then ell1Basis 0 else 0)) = 0 := by
        simpa [t₀] using congrArg (ell1Coord 0) h0
      simp [ell1Coord_apply, ell1Basis, lp.single_apply] at hcoord
    · intro n hn; simp [t₀, hn]

end OMA.S_mo_265130

/-! ## Final Assembly -/

open OMA.S_mo_265130 in
theorem OMA.solution : type_of% @OMA.S_mo_265130.main :=
  ⟨part1_algPsi_injective,
   fun _ _ _ _ =>
     ⟨part2_bounds,
      part2_ap_implies_inj,
      fun ⟨t, hzero, hnot⟩ hAP => hnot (part2_ap_implies_inj hAP t hzero).1⟩,
   fun _ _ _ S hAP t hweak => part3_lcs_ap S hAP t hweak,
   ⟨ell1_linIndep, ell1_hasApproxProp,
    part2_ap_implies_inj ell1_hasApproxProp, ell1_nonzero_nuclear⟩⟩
