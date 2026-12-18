import OMAStatements.S_mo_87132

theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  intro k instK V hV hM hfin Z B
  rintro ⟨e⟩
  let m := (TensorProduct.lid (Polynomial k) (Polynomial k)).restrictScalars k
  exact Polynomial.not_finite (Module.Finite.equiv (e.trans m))
