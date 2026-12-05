import OMAStatements.S_mo_333512
import Mathlib

/-!
# Countably many positive-measure closed pieces in ℝⁿ

Proves `OMA.S_mo_333512.main` for every `n : ℕ` and pairwise disjoint family
`s : ι → Set (EuclideanSpace ℝ (Fin n))` of closed sets:
- Exhausting `ℝⁿ` by countably many compact closed balls `closedBall 0 k`, the
  pieces with `volume (s i ∩ closedBall 0 k) > 1 / (m + 1)` form a finite set
  for each `(k, m)`, so `{i | 0 < volume (s i)}` is countable.
- Since every index has either `0 < volume (s i)` or `volume (s i) = 0`, an
  uncountable index type forces `{i | volume (s i) = 0}` to be uncountable.
-/

open Function MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s hs_closed hs_disj
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => Metric.closedBall 0 (k : ℝ)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ => measurableSet_closedBall
  have hB_lt_top : ∀ k, volume (B k) < ⊤ := fun k => isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) |>.measure_lt_top
  have hB_union : (⋃ k : ℕ, B k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Metric.mem_closedBall, dist_zero_right]
    exact exists_nat_ge ‖x‖
  let T : ℕ → ℕ → Set ι := fun k m => {i | ENNReal.ofReal (1 / ((m : ℝ) + 1)) < volume (s i ∩ B k)}
  have hT_finite : ∀ k m : ℕ, (T k m).Finite := by
    intro k m
    by_contra hinf
    have hinf' : (T k m).Infinite := hinf
    obtain ⟨M, hM⟩ := exists_nat_gt ((volume (B k)).toReal * ((m : ℝ) + 1))
    obtain ⟨F, hFT, hFcard⟩ := hinf'.exists_subset_card_eq M
    have hdisj_F : Set.PairwiseDisjoint (F : Set ι) (fun i => s i ∩ B k) := by
      intro i _ j _ hij
      exact (hs_disj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_F : ∀ i ∈ F, MeasurableSet (s i ∩ B k) := fun i _ => (hs_closed i).measurableSet.inter (hB_meas k)
    have hsum_eq : ∑ i ∈ F, volume (s i ∩ B k) = volume (⋃ i ∈ F, s i ∩ B k) :=
      (measure_biUnion_finset hdisj_F hmeas_F).symm
    have hsum_le : ∑ i ∈ F, volume (s i ∩ B k) ≤ volume (B k) := by
      rw [hsum_eq]
      exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
    have hlow : (F.card : ENNReal) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ ∑ i ∈ F, volume (s i ∩ B k) := by
      have hc : (F.card : ENNReal) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) =
          ∑ _ ∈ F, ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by simp
      rw [hc]
      exact Finset.sum_le_sum fun i hi => le_of_lt (hFT hi)
    have hM_le : (M : ENNReal) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ volume (B k) := by
      calc (M : ENNReal) * ENNReal.ofReal (1 / ((m : ℝ) + 1))
          = (F.card : ENNReal) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by rw [hFcard]
        _ ≤ ∑ i ∈ F, volume (s i ∩ B k) := hlow
        _ ≤ volume (B k) := hsum_le
    have hM_real : (M : ℝ) * (1 / ((m : ℝ) + 1)) ≤ (volume (B k)).toReal := by
      have h1 := ENNReal.toReal_mono (hB_lt_top k).ne hM_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hM_gt : (volume (B k)).toReal < (M : ℝ) * (1 / ((m : ℝ) + 1)) := by
      rw [← div_lt_iff₀ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))]
      simpa [div_eq_mul_inv] using hM
    linarith
  have hsub : {i | 0 < volume (s i)} ⊆ ⋃ k : ℕ, ⋃ m : ℕ, T k m := by
    intro i hi
    have hpos : ∃ k : ℕ, 0 < volume (s i ∩ B k) := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ k : ℕ, volume (s i ∩ B k) = 0 := fun k => le_antisymm (hnone k) zero_le
      have hunion_eq : s i = ⋃ k : ℕ, s i ∩ B k := by
        rw [← Set.inter_iUnion, hB_union, Set.inter_univ]
      have hvol0 : volume (s i) = 0 := by
        rw [hunion_eq]
        exact measure_iUnion_null hzero
      exact absurd hvol0 hi.ne'
    obtain ⟨k, hk⟩ := hpos
    have hfin_ik : volume (s i ∩ B k) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hB_lt_top k)
    have hr_pos : 0 < (volume (s i ∩ B k)).toReal := ENNReal.toReal_pos hk.ne' hfin_ik.ne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
    change ENNReal.ofReal (1 / ((m : ℝ) + 1)) < volume (s i ∩ B k)
    have hm' : 1 / ((m : ℝ) + 1) < (volume (s i ∩ B k)).toReal := by simpa using hm
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin_ik.ne).mpr hm'
  have hpos_countable : Set.Countable {i | 0 < volume (s i)} :=
    (Set.countable_iUnion fun k => Set.countable_iUnion fun m => (hT_finite k m).countable).mono hsub
  refine ⟨hpos_countable, ?_⟩
  intro huncount hzero_count
  have huniv : (Set.univ : Set ι) = {i | 0 < volume (s i)} ∪ {i | volume (s i) = 0} := by
    ext i
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, pos_iff_ne_zero]
    exact ne_or_eq (volume (s i)) 0
  apply huncount
  rw [huniv]
  exact hpos_countable.union hzero_count
