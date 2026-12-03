import OMAStatements.S_mo_225648

open OMA.S_mo_225648

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  let k (x : Fin 2) (j : Fin 3) : ℝ :=
    if x.val = 0 then
      if j.val = 0 then 1 else 0
    else
      if j.val = 0 then 0 else 1 / 2
  let ν (j : Fin 3) : ℝ := if j.val = 1 then 0 else 1 / 2
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hn20 : (2 : ℕ) ≠ 0 := by decide
  have hn02 : (0 : ℕ) ≠ 2 := hn20.symm
  refine ⟨k, ν, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro j
      fin_cases x <;> fin_cases j <;> norm_num [hn20, hn02, h02, Ne.symm h02, k]
    · fin_cases x <;> norm_num [hn20, hn02, h02, Ne.symm h02, k, Fin.sum_univ_three]
  · constructor
    · intro j
      fin_cases j <;> norm_num [hn20, hn02, h02, Ne.symm h02, ν]
    · norm_num [hn20, hn02, h02, Ne.symm h02, ν, Fin.sum_univ_three]
  · intro E
    have allEvents : ∀ E : Finset (Fin 3),
        E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = {2} ∨ E = {0, 1} ∨
          E = {0, 2} ∨ E = {1, 2} ∨ E = Finset.univ := by decide
    rcases allEvents E with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · exact ⟨⟨1, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν]⟩, ⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν]⟩⟩
    · exact ⟨⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν]⟩, ⟨1, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν]⟩⟩
    · exact ⟨⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν]⟩, ⟨1, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν]⟩⟩
    · exact ⟨⟨1, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Finset.sum_pair, h01, h02, h12]⟩,
        ⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Finset.sum_pair, h01, h02, h12]⟩⟩
    · exact ⟨⟨1, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Finset.sum_pair, h01, h02, h12]⟩,
        ⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Finset.sum_pair, h01, h02, h12]⟩⟩
    · exact ⟨⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Finset.sum_pair, h01, h02, h12]⟩,
        ⟨1, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Finset.sum_pair, h01, h02, h12]⟩⟩
    · exact ⟨⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Fin.sum_univ_three]⟩,
        ⟨0, by norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Fin.sum_univ_three]⟩⟩
  · rintro ⟨μ, _, heq⟩
    have h₁ := heq 1
    have h₂ := heq 2
    norm_num [hn20, hn02, h02, Ne.symm h02, k, ν, Fin.sum_univ_two] at h₁ h₂
    linarith
