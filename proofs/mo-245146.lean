import OMAStatements.S_mo_245146

open Set Submodule

theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  intro G R V _ _ _ _ _ _ _ _ ρ hone hmul hcont L hfg hopen
  obtain ⟨S, hS, hL⟩ := Submodule.fg_def.mp hfg
  let U : Set V := ⋃ x ∈ S, Set.range (fun g => ρ g x)
  have hU : IsCompact U :=
    hS.isCompact_biUnion (fun x _ => isCompact_range (hcont x))
  have hSU : S ⊆ U := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, 1, hone x⟩
  let M := Submodule.span R U
  have hLM : L ≤ M := hL ▸ Submodule.span_mono hSU
  have stable (g : G) (x : V) (hx : x ∈ M) : ρ g x ∈ M := by
    have hmap : M.map (ρ g) ≤ M := by
      apply (Submodule.map_span_le (ρ g) U M).mpr
      intro y hy
      obtain ⟨v, hv, h, rfl⟩ := mem_iUnion₂.mp hy
      apply Submodule.subset_span
      exact mem_iUnion₂.mpr ⟨v, hv, g * h, hmul g h v⟩
    exact hmap ⟨x, hx, rfl⟩
  refine ⟨M, hLM, ?_, Submodule.isOpen_mono hLM hopen, ?_⟩
  · let c : V → Set V := fun x => (fun y => y - x) ⁻¹' (L : Set V)
    have ho : ∀ x ∈ U, IsOpen (c x) := fun x _ =>
      hopen.preimage (continuous_id.sub continuous_const)
    have cover : U ⊆ ⋃ x ∈ U, c x := by
      intro x hx
      refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      change x - x ∈ L
      rw [sub_self]
      exact L.zero_mem
    obtain ⟨T, hTU, hT, hcov⟩ := hU.elim_finite_subcover_image ho cover
    refine Submodule.fg_def.mpr ⟨S ∪ T, hS.union hT, le_antisymm
      (Submodule.span_mono (union_subset hSU hTU)) ?_⟩
    have hsmall : L ≤ Submodule.span R (S ∪ T) := by
      rw [← hL]
      exact Submodule.span_mono subset_union_left
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨z, hz, hdiff⟩ := mem_iUnion₂.mp (hcov hy)
    have hsub : y - z ∈ Submodule.span R (S ∪ T) := hsmall hdiff
    have hz' : z ∈ Submodule.span R (S ∪ T) := Submodule.subset_span (Or.inr hz)
    change y ∈ Submodule.span R (S ∪ T)
    simpa only [sub_add_cancel] using (Submodule.span R (S ∪ T)).add_mem hsub hz'
  · intro g x
    refine ⟨fun h => ?_, stable g x⟩
    have h' := stable g⁻¹ (ρ g x) h
    rw [← hmul, inv_mul_cancel, hone] at h'
    exact h'
