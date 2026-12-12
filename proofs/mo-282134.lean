import OMAStatements.S_mo_282134

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_282134.main := by
  intro C _ ι A B degree hprime
  constructor
  · refine ⟨1, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := hprime i l hl
    have hval : (degree f).factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hf
    exact ⟨f, by simp [hval], by simp [hval]⟩
  · intro B' degree_comp m hm q hq
    refine ⟨m, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := hprime i l hl
    have hf_ne : degree f ≠ 0 := by
      intro hz
      exact hf (hz ▸ dvd_zero l)
    have hval : (degree (f ≫ q i)).factorization l = m.factorization l := by
      rw [degree_comp, hq i, Nat.factorization_mul hf_ne hm.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hf, zero_add]
    refine ⟨f ≫ q i, hval, ?_⟩
    rw [hval]
    exact (hl.pow_dvd_iff_le_factorization hm.ne').2 le_rfl
