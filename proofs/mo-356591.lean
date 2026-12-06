import OMAStatements.S_mo_356591

open MeasureTheory Metric Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C hC
  let t0 : Set (M × ℝ) :=
    {p | 0 < p.2 ∧ IsCompact (closedBall p.1 p.2) ∧
      μ (closedBall p.1 (3 * p.2)) ≤ (C : ENNReal) * μ (closedBall p.1 p.2)}
  have hvit := Vitali.exists_disjoint_covering_ae μ (univ : Set M) t0 C
    Prod.snd Prod.fst (fun p => closedBall p.1 p.2)
    (fun _ _ => Subset.rfl)
    (fun _ hp => hp.2.2)
    (fun p hp => ⟨p.1, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hp.1)⟩)
    (fun _ _ => isClosed_closedBall)
    (fun x _ ε hε => by
      obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds x
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hK_nhds
      have hδ2 : 0 < δ / 2 := half_pos hδ
      have hmin : 0 < min ε (δ / 2) := lt_min hε hδ2
      have hfreq : ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          (μ (closedBall x (3 * r)) ≤ (C : ENNReal) * μ (closedBall x r)) ∧
            r ∈ Ioc (0 : ℝ) (min ε (δ / 2)) :=
        (hC x).and_eventually (Ioc_mem_nhdsGT hmin)
      obtain ⟨r, hr_doub, hr_pos, hr_le⟩ := hfreq.exists
      have hr_le_ε : r ≤ ε := hr_le.trans (min_le_left _ _)
      have hr_lt_δ : r < δ := (hr_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
      have hcomp : IsCompact (closedBall x r) :=
        hK.of_isClosed_subset isClosed_closedBall ((closedBall_subset_ball hr_lt_δ).trans hball)
      exact ⟨(x, r), ⟨hr_pos, hcomp, hr_doub⟩, hr_le_ε, rfl⟩)
  obtain ⟨u, hut, hu_count, hu_disj, hu_ae⟩ := hvit
  exact ⟨u, hu_count, fun p hp => ⟨(hut hp).1, (hut hp).2.1⟩, hu_disj, hu_ae⟩
