import OMAStatements.S_mo_426988

open OMA.S_mo_426988

/-- Every assignment satisfying a covered column also satisfies its covering row. -/
theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hprime hcover assignment
  constructor
  · rintro ⟨row, hr, hholds⟩
    obtain ⟨_, himp, _⟩ := hprime row hr
    exact himp assignment hholds
  · rintro ⟨column, hc, hholds⟩
    obtain ⟨row, hr, hsub⟩ := hcover column hc
    exact ⟨row, hr, fun lit hlit => hholds lit (hsub hlit)⟩
