import OMAStatements.S_mo_316981

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem OMA.solution : type_of% @OMA.S_mo_316981.main := by
  intro S S' X X' f g _ U i _ hU hsub Y j
  have dense : Dense (Set.range i) :=
    (hU.preimage (pullback.snd f g).isOpenMap).mono hsub
  have surj : AlgebraicGeometry.Surjective i := by
    rw [surjective_iff, ← Set.range_eq_univ, ← i.isClosedEmbedding.isClosed_range.closure_eq]
    exact dense.closure_eq
  have h : IsHomeomorph (pullback.fst j i) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(pullback.fst j i).isClosedEmbedding.isEmbedding, (pullback.fst j i).surjective⟩
  let e := h.homeomorph (pullback.fst j i)
  refine ⟨h, ?_, ?_⟩
  · intro hp
    exact e.surjective.denseRange.preconnectedSpace e.continuous
  · intro hp
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
