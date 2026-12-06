import OMAStatements.S_mo_243567

namespace Mo243567Proof

open OMA.S_mo_243567 MeasureTheory Set

private lemma summable_sq_iff (y : ℕ → ℝ) :
    Summable (fun i : ℕ => (y i) ^ 2) ↔
      ∃ R : ℕ, ∀ n : ℕ, ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ) := by
  constructor
  · intro hsum
    obtain ⟨R, hR⟩ := exists_nat_ge (∑' i : ℕ, (y i) ^ 2)
    refine ⟨R, fun n => ?_⟩
    exact (hsum.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)).trans hR
  · rintro ⟨R, hR⟩
    exact summable_of_sum_range_le (fun _ => sq_nonneg _) hR

private lemma measurableSet_partialSum_le (n R : ℕ) :
    MeasurableSet {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)} := by
  have hcont : Continuous (fun y : ℕ → ℝ => ∑ i ∈ Finset.range n, (y i) ^ 2) :=
    continuous_finset_sum (Finset.range n) fun i _ => (continuous_apply i).pow 2
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma measurableSet_summable_sq :
    MeasurableSet {y : ℕ → ℝ | Summable (fun i : ℕ => (y i) ^ 2)} := by
  have heq : {y : ℕ → ℝ | Summable (fun i : ℕ => (y i) ^ 2)} =
      ⋃ R : ℕ, ⋂ n : ℕ, {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)} := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact summable_sq_iff y
  rw [heq]
  exact MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => measurableSet_partialSum_le n R

end Mo243567Proof

open OMA.S_mo_243567 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  have hmap : (μ.map Q) {y | Summable (fun i : ℕ => (y i) ^ 2)} =
      ⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)} := by
    rw [Measure.map_apply Q.continuous.measurable Mo243567Proof.measurableSet_summable_sq]
    have hpre : Q ⁻¹' {y | Summable (fun i : ℕ => (y i) ^ 2)} =
        ⋃ R : ℕ, ⋂ n : ℕ, {x : H | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)} := by
      ext x
      simp only [mem_preimage, mem_setOf_eq, mem_iUnion, mem_iInter]
      exact Mo243567Proof.summable_sq_iff (Q x)
    rw [hpre]
    have hmonoR : Monotone
        (fun R : ℕ => ⋂ n : ℕ, {x : H | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)}) := by
      intro R₁ R₂ hR x hx
      simp only [mem_iInter, mem_setOf_eq] at hx ⊢
      intro n
      have hcast : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR
      exact (hx n).trans hcast
    rw [hmonoR.measure_iUnion]
    refine iSup_congr fun R => ?_
    have hanti : Antitone
        (fun n : ℕ => {x : H | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)}) := by
      intro n₁ n₂ hn x hx
      simp only [mem_setOf_eq] at hx ⊢
      have hsub : Finset.range n₁ ⊆ Finset.range n₂ := Finset.range_mono hn
      have hsum : ∑ i ∈ Finset.range n₁, (Q x i) ^ 2 ≤ ∑ i ∈ Finset.range n₂, (Q x i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      exact hsum.trans hx
    have hmeas : ∀ n : ℕ,
        NullMeasurableSet {x : H | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)} μ := by
      intro n
      exact ((Mo243567Proof.measurableSet_partialSum_le n R).preimage
        Q.continuous.measurable).nullMeasurableSet
    exact hanti.measure_iInter hmeas ⟨0, measure_ne_top μ _⟩
  rw [hmap]
