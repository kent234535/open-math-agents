import OMAStatements.S_mo_321543

open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := by
  intro h
  constructor
  · have hlim := (h ℵ₀ le_rfl).mp isSuccLimit_aleph0
    have hc : ℵ₀ < (2 : Cardinal.{0}) ^ ℵ₀ := cantor _
    obtain ⟨o, ho⟩ := mem_range_aleph_iff.mpr hc.le
    have hl : IsSuccLimit o := by
      rcases zero_or_succ_or_isSuccLimit o with hz | ⟨a, ha⟩ | hl
      · rw [hz, aleph_zero] at ho
        exact (hc.ne ho).elim
      · rw [← ha, succ_eq_add_one, ← succ_aleph] at ho
        exact (not_isSuccLimit_succ _ (ho.symm ▸ hlim)).elim
      · exact hl
    refine lt_of_le_of_ne ?_ ?_
    · rw [← ho, aleph_le_aleph]
      exact omega0_le_of_isSuccLimit hl
    · intro he
      have hk : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
        lt_cof_ord_power le_rfl one_lt_two
      rw [← he, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at hk
      exact lt_irrefl _ hk
  · have hs : IsSingular (ℶ_ (ω : Ordinal.{0})) := by
      refine ⟨aleph0_le_beth _, ?_⟩
      have hc : (ℶ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ :=
        (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) isSuccLimit_omega0).trans cof_omega0
      rw [hc]
      exact ne_of_lt (by simpa using beth_strictMono (show 0 < (ω : Ordinal.{0}) from omega0_pos))
    refine ⟨_, isStrongLimit_beth.mpr isSuccLimit_omega0.isSuccPrelimit, hs, ?_⟩
    exact ((h _ hs.aleph0_le).mp hs.isSuccLimit).succ_lt (cantor _)
