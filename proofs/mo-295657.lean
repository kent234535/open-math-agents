import OMAStatements.S_mo_295657

open OMA.S_mo_295657 LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_295657.main := by
  have frame (B : Type) [CommRing B] (u : B) : HasFrame u ↔ u ^ 2 = 1 := by
    constructor
    · rintro ⟨f,g,_,hg,e,h⟩
      have eqc (p : Polynomial B) : (Polynomial.toLaurent p).coeff 0 = p.coeff 0 := by
        rw [coeff_toLaurent]
        exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ 0
      have c : f.coeff 0 = g.coeff 0 := by rw [← eqc, e, invert_apply, neg_zero, eqc]
      have unit : IsUnit (g.coeff 0) := hg.map Polynomial.constantCoeff
      exact unit.mul_right_cancel (show u ^ 2 * g.coeff 0 = 1 * g.coeff 0 from
        h.symm.trans (c.trans (one_mul _).symm))
    · intro h
      exact ⟨1,1,isUnit_one,isUnit_one,by simp,by rw [h, one_mul]⟩
  refine ⟨frame, ?_⟩
  intro K _ hc
  let A := LaurentPolynomial K
  let t : A := T 1
  let I : Ideal A := Ideal.span {(t - 1)^2}
  have neq : t - 1 ≠ 0 := by
    intro h
    have h' : Polynomial.toLaurent (Polynomial.X : Polynomial K) =
        Polynomial.toLaurent 1 := by rw [map_one, Polynomial.toLaurent_X]; exact sub_eq_zero.mp h
    have ed := congrArg (fun p : Polynomial K => p.coeff 1) (Polynomial.toLaurent_injective h')
    rw [Polynomial.coeff_X_one, Polynomial.coeff_one, if_neg (by decide)] at ed
    exact one_ne_zero ed
  have two : (1:A) + 1 = 0 := by
    simpa only [map_add,map_one,map_zero] using congrArg (LaurentPolynomial.C (R:=K)) hc
  have sq : (t - 1)^2 = t^2 - 1 := by
    have neg : -(1:A) = 1 := neg_eq_of_add_eq_zero_right two
    rw [sub_eq_add_neg, neg, pow_two, add_mul, mul_add, one_mul, mul_one,
        add_assoc, ← add_assoc t t, ← mul_two, show (2:A) = 0 by rw [← one_add_one_eq_two,two],
        mul_zero, zero_add, pow_two, sub_eq_add_neg, neg]
  refine ⟨inferInstance, isUnit_iff_exists_inv.mpr ⟨T (-1), by
    rw [← T_add, add_neg_cancel,T_zero]⟩, ?_, ?_, ?_⟩
  · intro J
    rw [frame, ← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, ← sq, ← Ideal.span_singleton_le_iff_mem]
  · intro h
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have ht : 1 = (t - 1) * q := by
      apply mul_left_cancel₀ neq
      rw [mul_one,← mul_assoc,← pow_two]
      exact hq
    let ev := LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
    have ht1 : ev t = 1 := by
      change LaurentPolynomial.eval₂ _ _ (T 1) = 1
      rw [eval₂_T, one_zpow]
      rfl
    have hf := congrArg ev ht
    rw [map_one,map_mul,map_sub,ht1,map_one,sub_self,zero_mul] at hf
    exact one_ne_zero hf
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
