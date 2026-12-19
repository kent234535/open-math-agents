import OMAStatements.S_mo_46346

theorem OMA.solution : type_of% @OMA.S_mo_46346.main := by
  intro K A _ _ _ _ n b
  have art : IsArtinianRing A := IsArtinianRing.of_finite K A
  have red : IsSemisimpleRing A ↔ IsReduced A := by
    constructor
    · intro h
      infer_instance
    · intro h
      exact IsArtinianRing.isSemisimpleRing_of_isReduced A
  rw [red, isReduced_iff_pow_one_lt 2 (by decide)]
  have coords (x : Fin n → K) (k : Fin n) :
      b.equivFun ((b.equivFun.symm x) ^ 2) k =
      ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k := by
    rw [pow_two, b.equivFun_symm_apply, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]
  constructor
  · intro h x hx
    have sq : (b.equivFun.symm x) ^ 2 = 0 := by
      apply b.equivFun.injective
      rw [map_zero]
      funext k
      exact (coords x k).trans (hx k)
    apply b.equivFun.symm.injective
    rw [map_zero]
    exact h _ sq
  · intro h a ha
    apply b.equivFun.injective
    rw [map_zero]
    apply h
    intro k
    rw [← coords, b.equivFun.symm_apply_apply, ha, map_zero]
    rfl
