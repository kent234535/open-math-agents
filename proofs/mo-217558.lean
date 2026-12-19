import OMAStatements.S_mo_217558

open OMA.S_mo_217558

theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨⟨?_, ?_⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro hu A c hc
    constructor
    · intro i x y
      change u i (c i (addCycle A i x y)) = addCycle C i (u i (c i x)) (u i (c i y))
      rw [hc.1 i x y, hu.1 i (c i x) (c i y)]
    · intro k i j e x
      change u j (c j (A.op e x)) = C.op e (u i (c i x))
      rw [hc.2 k i j e x, hu.2 k i j e (c i x)]
  · intro h
    let unit : Family B B := fun _ x => x
    have hid : compatible unit := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    exact h B unit hid
