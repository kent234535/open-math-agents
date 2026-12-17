import OMAStatements.S_mo_302628

open OMA.S_mo_302628

private theorem cg_mul_one {G : Type} (cg : ConjAbGrp G) (a : G) :
    cg.mul a cg.one = a := by
  rw [cg.mul_comm, cg.one_mul]

private theorem cg_conj_one {G : Type} (cg : ConjAbGrp G) :
    cg.conj cg.one = cg.one := by
  have h := cg.conj_mul cg.negOne cg.negOne
  rw [cg.negOne_sq, cg.conj_negOne, cg.negOne_sq] at h
  exact h

private theorem gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [gMul, Prod.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]

private theorem gMul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  simp only [gMul, Prod.mk.injEq]
  constructor
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    simp only [Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    simp only [Int.mul_assoc]
    omega

private theorem gMul_one (a : GaussInt) : gMul a gOne = a := by
  rcases a with ⟨a1, a2⟩
  simp [gMul, gOne]

private theorem gOne_mul (a : GaussInt) : gMul gOne a = a := by
  rw [gMul_comm, gMul_one]

private theorem gMul_zero (a : GaussInt) : gMul a gZero = gZero := by
  rcases a with ⟨a1, a2⟩
  simp [gMul, gZero]

private theorem gZero_mul (a : GaussInt) : gMul gZero a = gZero := by
  rw [gMul_comm, gMul_zero]

private theorem gAdd_zero (a : GaussInt) : gAdd a gZero = a := by
  rcases a with ⟨a1, a2⟩
  simp [gAdd, gZero]

private theorem gZero_add (a : GaussInt) : gAdd gZero a = a := by
  rcases a with ⟨a1, a2⟩
  simp [gAdd, gZero]

private theorem gNeg_one_mul (a : GaussInt) : gMul (gNeg gOne) a = gNeg a := by
  rcases a with ⟨a1, a2⟩
  simp [gMul, gNeg, gOne]

private theorem gMul_neg_one (a : GaussInt) : gMul a (gNeg gOne) = gNeg a := by
  rw [gMul_comm, gNeg_one_mul]

private theorem gNeg_neg (a : GaussInt) : gNeg (gNeg a) = a := by
  rcases a with ⟨a1, a2⟩
  simp [gNeg]

private theorem gNeg_zero : gNeg gZero = gZero := rfl

private theorem gSub_eq_zero_iff (a b : GaussInt) :
    gAdd a (gNeg b) = gZero ↔ a = b := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [gAdd, gNeg, gZero, Prod.mk.injEq]
  omega

private theorem gMul_add_right (a b c : GaussInt) :
    gMul (gAdd a b) c = gAdd (gMul a c) (gMul b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  simp only [gMul, gAdd, Prod.mk.injEq]
  constructor
  · rw [Int.add_mul, Int.add_mul]
    omega
  · rw [Int.add_mul, Int.add_mul]
    omega

private theorem gMul_neg_left (a b : GaussInt) :
    gMul (gNeg a) b = gNeg (gMul a b) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [gMul, gNeg, Prod.mk.injEq]
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hn hn

private theorem gMul_eq_zero (a b : GaussInt) (h : gMul a b = gZero) :
    a = gZero ∨ b = gZero := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [gMul, gZero, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩
  have hnorm1 : a1 * (b1 * b1 + b2 * b2) = 0 := by
    have heq : a1 * (b1 * b1 + b2 * b2) =
        (a1 * b1 - a2 * b2) * b1 + (a1 * b2 + a2 * b1) * b2 := by
      rw [Int.mul_add, Int.sub_mul, Int.add_mul]
      have hc : a2 * b2 * b1 = a2 * b1 * b2 := by
        rw [Int.mul_assoc, Int.mul_comm b2 b1, ← Int.mul_assoc]
      simp only [Int.mul_assoc] at hc ⊢
      omega
    rw [heq, h1, h2]
    simp
  have hnorm2 : a2 * (b1 * b1 + b2 * b2) = 0 := by
    have heq : a2 * (b1 * b1 + b2 * b2) =
        (a1 * b2 + a2 * b1) * b1 - (a1 * b1 - a2 * b2) * b2 := by
      rw [Int.mul_add, Int.add_mul, Int.sub_mul]
      have hc : a1 * b2 * b1 = a1 * b1 * b2 := by
        rw [Int.mul_assoc, Int.mul_comm b2 b1, ← Int.mul_assoc]
      simp only [Int.mul_assoc] at hc ⊢
      omega
    rw [heq, h1, h2]
    simp
  rcases Int.mul_eq_zero.mp hnorm1 with ha1 | hbn
  · rcases Int.mul_eq_zero.mp hnorm2 with ha2 | hbn
    · exact Or.inl ⟨ha1, ha2⟩
    · have hb1nn := int_sq_nonneg b1
      have hb2nn := int_sq_nonneg b2
      have hb1sq : b1 * b1 = 0 := by omega
      have hb2sq : b2 * b2 = 0 := by omega
      exact Or.inr ⟨(Int.mul_eq_zero.mp hb1sq).elim id id, (Int.mul_eq_zero.mp hb2sq).elim id id⟩
  · have hb1nn := int_sq_nonneg b1
    have hb2nn := int_sq_nonneg b2
    have hb1sq : b1 * b1 = 0 := by omega
    have hb2sq : b2 * b2 = 0 := by omega
    exact Or.inr ⟨(Int.mul_eq_zero.mp hb1sq).elim id id, (Int.mul_eq_zero.mp hb2sq).elim id id⟩

private theorem weil_group_laws {G : Type} (cg : ConjAbGrp G)
    (u v w : WeilElem G) (z : G) :
    weilMul cg (weilMul cg u v) w = weilMul cg u (weilMul cg v w) ∧
    weilMul cg (weilOne cg) u = u ∧
    weilMul cg (weilInv cg u) u = weilOne cg ∧
    weilMul cg (weilJ cg) (weilJ cg) = weilIncl cg.negOne ∧
    weilMul cg (weilMul cg (weilJ cg) (weilIncl z)) (weilInv cg (weilJ cg)) =
      weilIncl (cg.conj z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases u with ⟨bu, a⟩
    rcases v with ⟨bv, b⟩
    rcases w with ⟨bw, c⟩
    cases bu <;> cases bv <;> cases bw <;> simp only [weilMul, Prod.mk.injEq, true_and]
    · exact cg.mul_assoc a b c
    · rw [cg.conj_mul, cg.mul_assoc]
    · rw [cg.mul_assoc]
    · rw [cg.conj_mul, cg.conj_invol, cg.mul_assoc a, ← cg.mul_assoc cg.negOne a,
        cg.mul_comm cg.negOne a, cg.mul_assoc a]
    · rw [cg.mul_assoc]
    · rw [cg.conj_mul, cg.mul_assoc]
    · rw [cg.mul_assoc, cg.mul_assoc]
    · rw [cg.conj_mul, cg.conj_negOne, cg.conj_mul, cg.conj_invol,
        ← cg.mul_assoc cg.negOne a, cg.mul_comm cg.negOne a, cg.mul_assoc a,
        cg.mul_assoc a, cg.mul_assoc cg.negOne]
  · rcases u with ⟨bu, a⟩
    cases bu <;> simp only [weilMul, weilOne, Prod.mk.injEq, true_and]
    · exact cg.one_mul a
    · rw [cg_conj_one, cg.one_mul]
  · rcases u with ⟨bu, a⟩
    cases bu <;> simp only [weilMul, weilInv, weilOne, Prod.mk.injEq, true_and]
    · exact cg.inv_mul a
    · rw [cg.conj_mul, cg.conj_negOne, cg.conj_invol, cg.mul_assoc cg.negOne (cg.inv a) a,
        ← cg.mul_assoc cg.negOne cg.negOne, cg.negOne_sq, cg.one_mul, cg.inv_mul]
  · simp only [weilMul, weilJ, weilIncl, Prod.mk.injEq, true_and]
    rw [cg_conj_one, cg.one_mul, cg_mul_one]
  · simp only [weilMul, weilJ, weilIncl, weilInv, Prod.mk.injEq, true_and]
    have hinv1 : cg.inv cg.one = cg.one := by
      have h := cg.inv_mul cg.one
      rw [cg_mul_one] at h
      exact h
    rw [hinv1, cg_conj_one, cg_mul_one, cg.one_mul,
      cg.mul_comm (cg.conj z) cg.negOne, ← cg.mul_assoc, cg.negOne_sq, cg.one_mul]

private theorem wr_char_base_change {G : Type} (cg : ConjAbGrp G)
    (ψ : WeilElem G → GaussInt) (hψ : IsWRChar cg ψ) :
    (∀ z : G, ψ (weilIncl (cg.conj z)) = ψ (weilIncl z)) ∧
    IsWRChar cg (fun w => gMul (ψ w) (weilSgn w)) ∧
    (∀ z : G, gMul (ψ (weilIncl z)) (weilSgn (weilIncl z)) = ψ (weilIncl z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hconj := (weil_group_laws cg (weilJ cg) (weilJ cg) (weilJ cg) z).2.2.2.2
    rw [← hconj, hψ.2, hψ.2, gMul_assoc, gMul_comm (ψ (weilIncl z)), ← gMul_assoc]
    have hjj : gMul (ψ (weilJ cg)) (ψ (weilInv cg (weilJ cg))) = gOne := by
      rw [← hψ.2]
      have hji : weilMul cg (weilJ cg) (weilInv cg (weilJ cg)) = weilOne cg := by
        have hinv1 : cg.inv cg.one = cg.one := by
          have h := cg.inv_mul cg.one
          rw [cg_mul_one] at h
          exact h
        simp only [weilMul, weilJ, weilInv, weilOne, Prod.mk.injEq, true_and]
        rw [hinv1, cg_conj_one, cg_mul_one, cg.one_mul, cg.negOne_sq]
      rw [hji, hψ.1]
    rw [hjj, gOne_mul]
  · refine ⟨?_, ?_⟩
    · dsimp only
      rw [hψ.1, weilOne, weilSgn, gMul_one]
    · intro u v
      dsimp only
      rw [hψ.2]
      have hsgn : weilSgn (weilMul cg u v) = gMul (weilSgn u) (weilSgn v) := by
        rcases u with ⟨bu, a⟩
        rcases v with ⟨bv, b⟩
        cases bu <;> cases bv <;> rfl
      rw [hsgn, gMul_assoc, gMul_assoc]
      congr 1
      rw [← gMul_assoc, gMul_comm (ψ v) (weilSgn u), gMul_assoc]
  · intro z
    exact gMul_one (ψ (weilIncl z))

private theorem indRep_laws {G : Type} (cg : ConjAbGrp G)
    (χ : G → GaussInt) (hχ : IsWCChar cg χ) :
    (indRep cg χ (weilOne cg) = matId ∧
      ∀ u v, indRep cg χ (weilMul cg u v) = matMul (indRep cg χ u) (indRep cg χ v)) ∧
    (∀ z : G, indRep cg χ (weilIncl z) = ⟨χ z, gZero, gZero, conjChar cg χ z⟩) ∧
    (let D : Mat2G := ⟨gOne, gZero, gZero, gNeg gOne⟩
     ∀ w, matMul (matMul D (indRep cg χ w)) D = matScale (weilSgn w) (indRep cg χ w)) ∧
    (let P : Mat2G := ⟨gZero, χ cg.negOne, gOne, gZero⟩
     let Pinv : Mat2G := ⟨gZero, gOne, χ cg.negOne, gZero⟩
     matMul P Pinv = matId ∧
     ∀ w, matMul (matMul P (indRep cg χ w)) Pinv = indRep cg (conjChar cg χ) w) ∧
    ((∃ z : G, χ z ≠ conjChar cg χ z) →
      ∀ v : GaussInt × GaussInt, v ≠ (gZero, gZero) →
        ¬ ∀ w : WeilElem G, ∃ lam : GaussInt,
          matApply (indRep cg χ w) v = (gMul lam v.1, gMul lam v.2)) := by
  have hnegSq : gMul (χ cg.negOne) (χ cg.negOne) = gOne := by
    rw [← hχ.2, cg.negOne_sq, hχ.1]
  refine ⟨⟨?_, ?_⟩, fun _ => rfl, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [indRep, weilOne, matId, cg_conj_one, hχ.1]
  · intro u v
    rcases u with ⟨bu, a⟩
    rcases v with ⟨bv, b⟩
    cases bu <;> cases bv <;>
      simp only [weilMul, indRep, matMul, Mat2G.mk.injEq,
        gZero_mul, gMul_zero, gZero_add, gAdd_zero, true_and, and_true]
    · exact ⟨hχ.2 a b, by rw [cg.conj_mul, hχ.2]⟩
    · refine ⟨?_, hχ.2 (cg.conj a) b⟩
      rw [cg.conj_mul, cg.conj_invol, hχ.2,
        ← gMul_assoc, gMul_comm (χ cg.negOne) (χ a), gMul_assoc]
    · exact ⟨by rw [cg.conj_mul, hχ.2, gMul_assoc], hχ.2 a b⟩
    · refine ⟨by rw [hχ.2, hχ.2, gMul_assoc], ?_⟩
      rw [cg.conj_mul, cg.conj_negOne, cg.conj_mul, cg.conj_invol,
        hχ.2, hχ.2, ← gMul_assoc, gMul_comm (χ cg.negOne) (χ a), gMul_assoc]
  · dsimp only
    intro w
    rcases w with ⟨bw, z⟩
    cases bw
    · simp only [indRep, matMul, matScale, weilSgn,
        gZero_mul, gMul_zero, gZero_add, gAdd_zero,
        gOne_mul, gMul_one, gNeg_one_mul, gMul_neg_one, gNeg_neg, gNeg_zero]
    · simp only [indRep, matMul, matScale, weilSgn,
        gZero_mul, gMul_zero, gZero_add, gAdd_zero,
        gOne_mul, gMul_one, gNeg_one_mul, gMul_neg_one, gNeg_zero]
  · simp only [matMul, matId,
      gZero_mul, gMul_zero, gZero_add, gAdd_zero, gOne_mul, hnegSq]
  · intro w
    rcases w with ⟨bw, z⟩
    cases bw <;>
      simp only [indRep, conjChar, matMul, Mat2G.mk.injEq,
        gZero_mul, gMul_zero, gZero_add, gAdd_zero, gOne_mul, gMul_one,
        true_and, and_true]
    · exact ⟨by rw [gMul_comm (χ cg.negOne) (χ (cg.conj z)), gMul_assoc, hnegSq, gMul_one],
        by rw [cg.conj_invol]⟩
    · exact ⟨by rw [cg.conj_negOne, cg.conj_invol],
        by rw [gMul_comm (χ cg.negOne) (χ (cg.conj z)), gMul_assoc, hnegSq, gMul_one]⟩
  · rintro ⟨z, hz⟩ ⟨v1, v2⟩ hvne heig
    rcases heig (weilIncl z) with ⟨lam, hlam⟩
    simp only [indRep, weilIncl, matApply, gZero_mul, gAdd_zero, gZero_add, Prod.mk.injEq] at hlam
    rcases hlam with ⟨h1, h2⟩
    have hdiff1 : gMul (gAdd (χ z) (gNeg lam)) v1 = gZero := by
      rw [gMul_add_right, gMul_neg_left, h1]
      exact (gSub_eq_zero_iff _ _).mpr rfl
    have hdiff2 : gMul (gAdd (conjChar cg χ z) (gNeg lam)) v2 = gZero := by
      simp only [conjChar]
      rw [gMul_add_right, gMul_neg_left, h2]
      exact (gSub_eq_zero_iff _ _).mpr rfl
    have hvzero : v1 = gZero ∨ v2 = gZero := by
      rcases gMul_eq_zero _ _ hdiff1 with hEq1 | hv1
      · rcases gMul_eq_zero _ _ hdiff2 with hEq2 | hv2
        · exfalso
          exact hz (((gSub_eq_zero_iff _ _).mp hEq1).trans ((gSub_eq_zero_iff _ _).mp hEq2).symm)
        · exact Or.inr hv2
      · exact Or.inl hv1
    rcases heig (weilJ cg) with ⟨mu, hmu⟩
    simp only [indRep, weilJ, matApply, cg_conj_one, hχ.1, gMul_one, gZero_mul, gZero_add,
      gAdd_zero, gOne_mul, Prod.mk.injEq] at hmu
    rcases hmu with ⟨hj1, hj2⟩
    rcases hvzero with rfl | rfl
    · rw [gMul_zero] at hj1
      have hv2 : v2 = gZero := by
        have h := congrArg (gMul (χ cg.negOne)) hj1
        rw [← gMul_assoc, hnegSq, gOne_mul, gMul_zero] at h
        exact h
      exact hvne (Prod.ext rfl hv2)
    · rw [gMul_zero] at hj2
      exact hvne (Prod.ext hj2 rfl)

private theorem unit4_witness :
    IsWCChar unit4Grp unit4Char ∧
      ∃ z : Fin 4, unit4Char z ≠ conjChar unit4Grp unit4Char z :=
  ⟨⟨rfl, by decide⟩, ⟨⟨1, by decide⟩, by decide⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_302628.main := by
  refine ⟨?_, ?_, ?_, unit4_witness⟩
  · intro G cg u v w z
    exact weil_group_laws cg u v w z
  · intro G cg ψ hψ
    exact wr_char_base_change cg ψ hψ
  · intro G cg χ hχ
    exact indRep_laws cg χ hχ
