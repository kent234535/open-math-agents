import OMAStatements.S_mo_65118

open OMA.S_mo_65118

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  have walkCard :
      Fintype.card {w : G.Walk u v // w.length = n} = (G.finsetWalkLength n u v).card := by
    exact Fintype.card_ofFinset _ (fun w => SimpleGraph.mem_finsetWalkLength_iff)
  constructor
  · rw [G.adjMatrix_pow_apply_eq_card_walk]
    simp only [Nat.cast_id]
    change Fintype.card {w : G.Walk u v // w.length = n} = _
    rw [walkCard]
    exact (Finset.card_filter_add_card_filter_not
      (s := G.finsetWalkLength n u v) (fun w => w.IsPath)).symm
  · unfold simplePathCount
    symm
    exact Fintype.card_ofFinset _ (by
      intro w
      change w ∈ (G.finsetWalkLength n u v).filter (fun w => w.IsPath) ↔
        w.IsPath ∧ w.length = n
      simp only [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff, and_comm])
