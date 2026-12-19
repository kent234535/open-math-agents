import OMAStatements.S_mo_229315

open OMA.S_mo_229315 Polynomial

private theorem point_not_flat (k : Type) [Field k] (p : Option k) :
    ¬ Module.Flat k[X] (k[X] ⧸ chartIdeal k p) := by
  intro h
  let I := chartIdeal k p
  let a := p.getD 0
  have he : X - C a ∈ I := by
    change eval a (X - C a) = 0
    simp
  have hone : (1 : k[X]) ∉ I := by
    change ¬ eval a (1 : k[X]) = 0
    simp
  have hinj := Module.Flat.isSMulRegular_of_isRegular (M := k[X] ⧸ I)
    (IsRegular.of_ne_zero (X_sub_C_ne_zero a))
  have hz : (X - C a) • (Submodule.Quotient.mk (1 : k[X]) : k[X] ⧸ I) = 0 := by
    change (Submodule.Quotient.mk ((X - C a) * 1) : k[X] ⧸ I) = 0
    rw [mul_one, Submodule.Quotient.mk_eq_zero]
    exact he
  apply hone
  rw [← Submodule.Quotient.mk_eq_zero I]
  apply hinj
  exact hz.trans (smul_zero (X - C a)).symm

theorem OMA.solution : type_of% @OMA.S_mo_229315.main := by
  intro k _ _
  refine ⟨inferInstance, point_not_flat k, ?_⟩
  rintro ⟨D, hD, hf⟩
  have hz : D = 0 := by
    ext p
    by_contra hp
    exact point_not_flat k p (hf p hp)
  let deg : (Option k →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => 1)
  have hdeg : principalDivisors k ≤ LinearMap.ker deg := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply LinearMap.mem_ker.mpr
    simp [deg, Finsupp.linearCombination_single]
  have he := LinearMap.mem_ker.mp (hdeg hD)
  simp [hz, deg, Finsupp.linearCombination_single] at he
