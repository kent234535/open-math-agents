import OMAStatements.S_mo_289374

open OMA.S_mo_289374

theorem OMA.solution : type_of% @OMA.S_mo_289374.main := by
  intro X Y _ m r C
  let _ : ∀ x, Field (C.K x) := C.field
  have rankLe (x : X) : (C.A x).rank ≤ r := by
    simpa using (C.A x).rank_le_card_width
  have bound (y : Y) : C.dim y + (C.A (C.π y)).rank ≤ C.baseDim (C.π y) + m := by
    simpa only [Matrix.rank_transpose] using C.fiberBound y
  let U : Set Y := {y | stabilizer C (C.π y) = 0}
  constructor
  · intro vg y
    obtain ⟨z, hz, hy⟩ := C.cover y
    have hzU : z ∈ U := by
      change stabilizer C (C.π z) = 0
      by_contra h
      have hcod := vg _ (Nat.pos_of_ne_zero h) (C.π z) rfl
      unfold stabilizer at hcod h
      have := C.height z hz
      have := bound z
      omega
    exact closure_mono (Set.singleton_subset_iff.mpr hzU) hy
  · intro hd n hn x hx
    obtain ⟨y, hy, he⟩ := C.fiberGeneric x
    rw [Matrix.rank_transpose] at he
    have hclosed : IsClosed (⋃ z ∈ C.generic ∩ U, closure ({z} : Set Y)) :=
      (C.finite.inter_of_left U).isClosed_biUnion fun _ _ => isClosed_closure
    have hsub : U ⊆ ⋃ z ∈ C.generic ∩ U, closure ({z} : Set Y) := by
      intro t ht
      obtain ⟨z, hz, htz⟩ := C.cover t
      by_cases hzu : z ∈ U
      · exact Set.mem_iUnion₂.mpr ⟨z, ⟨hz, hzu⟩, htz⟩
      · exfalso
        apply hzu
        change stabilizer C (C.π t) = 0 at ht
        change stabilizer C (C.π z) = 0
        unfold stabilizer at ht ⊢
        have := C.rankMono t z htz
        omega
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (closure_minimal hsub hclosed (hd y))
    have hzU : stabilizer C (C.π z) = 0 := hz.2
    have hne : y ≠ z := by
      rintro rfl
      rw [hy, hx] at hzU
      omega
    have := C.drop y z hyz hne
    have := bound z
    have := C.baseLe (C.π z)
    have := rankLe x
    unfold stabilizer at hx hzU
    omega
