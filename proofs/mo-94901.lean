import OMAStatements.S_mo_94901

open OMA.S_mo_94901

theorem OMA.solution : type_of% @OMA.S_mo_94901.main := by
  intro K inst k n m x a t ha
  let f := completeCoordinates k x a t
  let y := fun j : Fin n ⊕ Fin m => f (some j) / f none
  have recover (i : Fin n) : y (.inl i) = x i :=
    mul_div_cancel_left₀ (x i) ha
  refine ⟨ha, recover, le_antisymm ?_ ?_⟩
  · change chartField k y ≤ chartField k x
    apply Subfield.closure_le.mpr
    intro z hz
    rcases hz with hz | ⟨j, rfl⟩
    · exact Subfield.subset_closure (Or.inl hz)
    · cases j with
      | inl i =>
        rw [recover]
        exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
      | inr j =>
        exact (chartField k x).div_mem (t j).property a.property
  · change chartField k x ≤ chartField k y
    apply Subfield.closure_le.mpr
    intro z hz
    rcases hz with hz | ⟨i, rfl⟩
    · exact Subfield.subset_closure (Or.inl hz)
    · exact Subfield.subset_closure (Or.inr ⟨.inl i, recover i⟩)
