import OMAStatements.S_mo_177214

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_177214.main := by
  intro U hU hf E _ _ chart hc
  let f := ContinuousMap.const (ℕ × ℝ) false
  let g : ℕ → C(ℕ × ℝ, Bool) := fun n =>
    ⟨fun x => decide (x.1 = n),
      (continuous_of_discreteTopology (f := fun i : ℕ => decide (i = n))).comp continuous_fst⟩
  have hg : Tendsto g atTop (𝓝 f) := by
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK V _ hV
    obtain ⟨N, hN⟩ := (hK.image continuous_fst).finite_of_discrete.bddAbove
    filter_upwards [eventually_gt_atTop N] with n hn
    intro x hx
    have hne : x.1 ≠ n := ne_of_lt (lt_of_le_of_lt (hN (mem_image_of_mem Prod.fst hx)) hn)
    have he : g n x = f x := by simp [g, f, hne]
    rw [he]
    exact hV hx
  obtain ⟨V, _, ho, hv, hconn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    hc.locallyConnectedSpace (⟨f, hf⟩ : U) univ univ_mem
  have hf' : f ∈ Subtype.val '' V := ⟨⟨f, hf⟩, hv, rfl⟩
  have hn := (hU.isOpenEmbedding_subtypeVal.isOpenMap V ho).mem_nhds hf'
  obtain ⟨n, hgn⟩ := (hg.eventually hn).exists
  have hp := hconn.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
  have bad : f (n, 0) = g n (n, 0) :=
    hp.constant (continuous_eval_const (n, (0 : ℝ))).continuousOn hf' hgn
  simp [f, g] at bad
