import OMAStatements.S_mo_186138

open OMA.S_mo_186138 LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_186138.main := by
  intro K hK
  have negative (b : Polynomial K) :
      trunc (invert (Polynomial.toLaurent b) * T (-1)) = 0 := by
    refine b.induction_on' ?_ ?_
    · intro f g hf hg
      rw [map_add, map_add, add_mul, map_add, hf, hg, zero_add]
    · intro n r
      rw [Polynomial.toLaurent_C_mul_T, map_mul invert, invert_C, invert_T, mul_T_assoc,
        trunc_C_mul_T, if_neg (by omega)]
  have dual (a b : Polynomial K) (h : DualPair a b) : a = 0 ∧ b = 0 := by
    unfold DualPair at h
    have ha : a = 0 := by
      rw [← Polynomial.trunc_toLaurent a, h, negative]
    rw [ha, map_zero] at h
    have hb := congrArg (fun z : LaurentPolynomial K => z * T 1) h
    change 0 * T 1 = invert (Polynomial.toLaurent b) * T (-1) * T 1 at hb
    rw [zero_mul, mul_T_assoc, neg_add_cancel, T_zero, mul_one] at hb
    refine ⟨ha, Polynomial.toLaurent_eq_zero.mp ?_⟩
    apply invert.injective
    rw [map_zero]
    exact hb.symm
  refine ⟨⟨1, Polynomial.X, Polynomial.X, 1, ?_, ?_, ?_, ?_⟩, dual, ?_⟩
  · simp only [SectionPair, Polynomial.toLaurent_X, invert_T, map_one, one_mul]
  · rw [SectionPair, map_one, map_one, Polynomial.toLaurent_X, ← T_add, add_neg_cancel, T_zero]
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩
  · rintro ⟨a, b, c, d, hac, hbd, ⟨u,v,huv⟩, _⟩
    rw [(dual a c hac).1, (dual b d hbd).1, mul_zero, mul_zero, zero_add] at huv
    exact zero_ne_one huv
