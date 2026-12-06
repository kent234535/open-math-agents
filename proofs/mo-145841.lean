import OMAStatements.S_mo_145841

namespace OMA.P_mo_145841

open OMA.S_mo_145841

private lemma level_id_eq {X : Type*} (h : X → ℝ) (a : ℝ) :
    level id h a = h ⁻¹' {a} := by
  ext x
  simp only [level, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
  have hev : (fun n : ℕ => birkhoffAverage ℝ id h n x) =ᶠ[Filter.atTop] fun _ => h x := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [birkhoffAverage, birkhoffSum, Function.iterate_id, id_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
    field_simp [hn0]
  rw [Filter.tendsto_congr' hev, tendsto_const_nhds_iff]

private lemma nonempty_equiv_prod_real : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rw [← Cardinal.eq]
  rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

end OMA.P_mo_145841

theorem OMA.solution : type_of% @OMA.S_mo_145841.main := by
  obtain ⟨e⟩ := OMA.P_mo_145841.nonempty_equiv_prod_real
  let f : ℝ → ℝ := Real.exp
  let g : (ℝ × ℝ) → ℝ := fun p => Real.exp (e p)
  have hf_inj : Function.Injective f := Real.exp_injective
  have hg_inj : Function.Injective g := Real.exp_injective.comp e.injective
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro a
    rw [OMA.P_mo_145841.level_id_eq f a, OMA.P_mo_145841.level_id_eq g a]
    have hf_sub : (f ⁻¹' {a}).Subsingleton := fun x hx y hy =>
      hf_inj (Eq.trans hx hy.symm)
    have hg_sub : (g ⁻¹' {a}).Subsingleton := fun x hx y hy =>
      hg_inj (Eq.trans hx hy.symm)
    refine ⟨hf_sub.dimH_zero, hg_sub.dimH_zero, ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e.symm x, ?_⟩
      change Real.exp (e (e.symm x)) = a
      rw [e.apply_symm_apply]
      exact hx
    · rintro ⟨p, hp⟩
      exact ⟨e p, by simpa [g, f] using hp⟩
  · have hunion : (⋃ (a : ℝ) (_ : 0 < a), OMA.S_mo_145841.level id f a) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, OMA.P_mo_145841.level_id_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨f x, Real.exp_pos x, rfl⟩
    rw [hunion, Real.dimH_univ]
  · have hunion : (⋃ (a : ℝ) (_ : 0 < a), OMA.S_mo_145841.level id g a) = Set.univ := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, OMA.P_mo_145841.level_id_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨g p, Real.exp_pos (e p), rfl⟩
    rw [hunion, Real.dimH_univ_eq_finrank (ℝ × ℝ), Module.finrank_prod, Module.finrank_self]
    norm_num
