import OMAStatements.S_mo_462475

private theorem vacuousList {α : Type*} (P : α → Prop) :
    (∀ x ∈ ([] : List α), P x) ↔ True := by simp

/-- Vertex covers of a three-vertex path disjoint from a single edge. -/
theorem OMA.solution : type_of% @OMA.S_mo_462475.main := by
  refine ⟨5, [{0, 1}, {1, 2}, {3, 4}], {1, 3}, {1, 4}, {0, 2, 3}, {0, 2, 4}, ?_⟩
  simp only [List.forall_mem_cons, vacuousList, and_true]
  decide
