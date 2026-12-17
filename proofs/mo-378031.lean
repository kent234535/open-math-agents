import OMAStatements.S_mo_378031

namespace OMA.S_mo_378031.Proof

open OMA.S_mo_378031

private theorem coeff_monomial_not_linear {k : Type} [Field k]
    (d : Fin 2 →₀ Nat) (hd : d 0 + d 1 ≠ 1) (c : k) :
    MvPolynomial.monomial d c ∈ pinchedSubring k := by
  constructor
  · rw [MvPolynomial.coeff_monomial]
    have hne : d ≠ expX := by
      intro h
      have h0 : d 0 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
        simpa [expX] using this
      have h1 : d 1 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
        simpa [expX] using this
      omega
    simp [hne]
  · rw [MvPolynomial.coeff_monomial]
    have hne : d ≠ expY := by
      intro h
      have h0 : d 0 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
        simpa [expY] using this
      have h1 : d 1 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
        simpa [expY] using this
      omega
    simp [hne]

private theorem pow_mem_pinched {k : Type} [Field k] (a b : Nat) (hab : a + b ≠ 1) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b ∈ pinchedSubring k := by
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a =
      MvPolynomial.monomial (Finsupp.single 0 a) (1 : k) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
    simp
  have h2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b =
      MvPolynomial.monomial (Finsupp.single 1 b) (1 : k) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
    simp
  rw [h1, h2, MvPolynomial.monomial_mul, one_mul]
  apply coeff_monomial_not_linear
  simpa using hab

private noncomputable def xCube (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3, by
    simpa using pow_mem_pinched (k := k) 3 0 (by omega)⟩

private noncomputable def yCube (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 3, by
    simpa using pow_mem_pinched (k := k) 0 3 (by omega)⟩

private noncomputable def xyElem (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k), by
    simpa using pow_mem_pinched (k := k) 1 1 (by omega)⟩

private noncomputable def xSqY (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k), by
    simpa using pow_mem_pinched (k := k) 2 1 (by omega)⟩

private noncomputable def xYSq (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2, by
    simpa using pow_mem_pinched (k := k) 1 2 (by omega)⟩

private theorem not_integrally_closed_pinched (k : Type) [Field k] :
    ¬ IsIntegrallyClosed (pinchedSubring k) := by
  intro hIC
  let R := pinchedSubring k
  let K := FractionRing R
  let x2 : R := xSq k
  let x3 : R := xCube k
  have hx0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hx2_ne : x2 ≠ 0 := by
    intro h
    have hv : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 = 0 := congrArg Subtype.val h
    exact pow_ne_zero 2 hx0_ne hv
  have hax2_ne : algebraMap R K x2 ≠ 0 := by
    intro h
    exact hx2_ne (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let q : K := algebraMap R K x3 / algebraMap R K x2
  have hq_sq : q ^ 2 = algebraMap R K x2 := by
    have hrel : x3 ^ 2 = x2 * x2 ^ 2 := by
      apply Subtype.ext
      change ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) ^ 2 =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2) ^ 2
      ring
    dsimp [q]
    rw [div_pow, ← map_pow, ← map_pow, hrel, map_mul, mul_div_cancel_right₀]
    rw [map_pow]
    exact pow_ne_zero 2 hax2_ne
  have hq_int : IsIntegral R q := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x2, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C x2 (by decide)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, hq_sq]
  rcases hIC.isIntegral_iff.mp hq_int with ⟨r, hr⟩
  have hmul : algebraMap R K (r * x2) = algebraMap R K x3 := by
    rw [map_mul, hr]
    dsimp [q]
    exact div_mul_cancel₀ _ hax2_ne
  have hrx2 : r * x2 = x3 := IsFractionRing.injective R K hmul
  have hval : (r : MvPolynomial (Fin 2) k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 := by
    have hv := congrArg Subtype.val hrx2
    change (r : MvPolynomial (Fin 2) k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3 at hv
    rw [hv]
    ring
  have hr_eq_x : (r : MvPolynomial (Fin 2) k) = MvPolynomial.X 0 :=
    mul_right_cancel₀ (pow_ne_zero 2 hx0_ne) hval
  have hcoeff := r.2.1
  rw [hr_eq_x, MvPolynomial.coeff_X] at hcoeff
  simp [expX] at hcoeff

private theorem evalOrigin_ker_isMaximal (k : Type) [Field k] :
    (RingHom.ker (evalOrigin k)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  have hc_mem : (MvPolynomial.C c : MvPolynomial (Fin 2) k) ∈ pinchedSubring k := by
    have hC : (MvPolynomial.C c : MvPolynomial (Fin 2) k) = MvPolynomial.monomial 0 c := by
      rw [MvPolynomial.C_apply]
    rw [hC]
    exact coeff_monomial_not_linear 0 (by simp) c
  refine ⟨⟨MvPolynomial.C c, hc_mem⟩, ?_⟩
  simp [evalOrigin]

private theorem span_X0_isPrime (k : Type) [Field k] :
    (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k))).IsPrime := by
  let ev0 : MvPolynomial (Fin 2) k →+* Polynomial k :=
    (MvPolynomial.aeval (![(0 : Polynomial k), Polynomial.X] : Fin 2 → Polynomial k)).toRingHom
  have hker : Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k)) = RingHom.ker ev0 := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ev0 (MvPolynomial.X 0) = 0
      simp [ev0]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      apply Submodule.sum_mem
      intro d hd
      by_cases hd0 : d 0 = 0
      · have hzero : MvPolynomial.coeff d p = 0 := by
          have heval : (ev0 p).coeff (d 1) = MvPolynomial.coeff d p := by
            rw [MvPolynomial.as_sum p, map_sum, Polynomial.finsetSum_coeff]
            have hterm : ∀ e ∈ p.support,
                (ev0 (MvPolynomial.monomial e (MvPolynomial.coeff e p))).coeff (d 1) =
                  if e = d then MvPolynomial.coeff d p else 0 := by
              intro e _
              have hmon : ev0 (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
                  Polynomial.C (MvPolynomial.coeff e p) *
                    (0 : Polynomial k) ^ (e 0) * Polynomial.X ^ (e 1) := by
                simp [ev0, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
                  mul_assoc]
              rw [hmon]
              by_cases he0 : e 0 = 0
              · rw [he0, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
                by_cases he1 : e 1 = d 1
                · have hed : e = d := by
                    ext i
                    fin_cases i <;> simp [he0, hd0, he1]
                  simp [hed]
                · have hed : e ≠ d := fun h => he1 (congrArg (fun f : Fin 2 →₀ Nat => f 1) h)
                  simp [hed, Ne.symm he1]
              · rw [zero_pow he0, mul_zero, zero_mul, Polynomial.coeff_zero]
                have hed : e ≠ d := fun h => he0 (by rw [h, hd0])
                simp [hed]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support d]
            simp [hd]
          rw [← heval, hp, Polynomial.coeff_zero]
        rw [hzero, map_zero]
        exact Ideal.zero_mem _
      · have hpos : 1 ≤ d 0 := Nat.pos_of_ne_zero hd0
        let d' : Fin 2 →₀ Nat := Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1)
        have hdecomp : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.X 0 * MvPolynomial.monomial d' (MvPolynomial.coeff d p) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d p)) ?_
          ext i
          fin_cases i <;> (simp [d']; try omega)
        rw [hdecomp]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  rw [hker]
  exact RingHom.ker_isPrime ev0

private theorem span_X1_isPrime (k : Type) [Field k] :
    (Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k))).IsPrime := by
  let ev1 : MvPolynomial (Fin 2) k →+* Polynomial k :=
    (MvPolynomial.aeval (![Polynomial.X, (0 : Polynomial k)] : Fin 2 → Polynomial k)).toRingHom
  have hker : Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) = RingHom.ker ev1 := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ev1 (MvPolynomial.X 1) = 0
      simp [ev1]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      apply Submodule.sum_mem
      intro d hd
      by_cases hd1 : d 1 = 0
      · have hzero : MvPolynomial.coeff d p = 0 := by
          have heval : (ev1 p).coeff (d 0) = MvPolynomial.coeff d p := by
            rw [MvPolynomial.as_sum p, map_sum, Polynomial.finsetSum_coeff]
            have hterm : ∀ e ∈ p.support,
                (ev1 (MvPolynomial.monomial e (MvPolynomial.coeff e p))).coeff (d 0) =
                  if e = d then MvPolynomial.coeff d p else 0 := by
              intro e _
              have hmon : ev1 (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
                  Polynomial.C (MvPolynomial.coeff e p) *
                    Polynomial.X ^ (e 0) * (0 : Polynomial k) ^ (e 1) := by
                simp [ev1, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
                  mul_assoc]
              rw [hmon]
              by_cases he1 : e 1 = 0
              · rw [he1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
                by_cases he0 : e 0 = d 0
                · have hed : e = d := by
                    ext i
                    fin_cases i <;> simp [he0, hd1, he1]
                  simp [hed]
                · have hed : e ≠ d := fun h => he0 (congrArg (fun f : Fin 2 →₀ Nat => f 0) h)
                  simp [hed, Ne.symm he0]
              · rw [zero_pow he1, mul_zero, Polynomial.coeff_zero]
                have hed : e ≠ d := fun h => he1 (by rw [h, hd1])
                simp [hed]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support d]
            simp [hd]
          rw [← heval, hp, Polynomial.coeff_zero]
        rw [hzero, map_zero]
        exact Ideal.zero_mem _
      · have hpos : 1 ≤ d 1 := Nat.pos_of_ne_zero hd1
        let d' : Fin 2 →₀ Nat := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1 - 1)
        have hdecomp : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.X 1 * MvPolynomial.monomial d' (MvPolynomial.coeff d p) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d p)) ?_
          ext i
          fin_cases i <;> (simp [d']; try omega)
        rw [hdecomp]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  rw [hker]
  exact RingHom.ker_isPrime ev1

private theorem support_deg_ge_two {k : Type} [Field k] (r : pinchedSubring k)
    (hr0 : evalOrigin k r = 0) {d : Fin 2 →₀ Nat} (hd : d ∈ r.1.support) :
    2 ≤ d 0 + d 1 := by
  have hne : MvPolynomial.coeff d r.1 ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  by_contra hlt
  have hle : d 0 + d 1 ≤ 1 := by omega
  rcases (by omega : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hd0 : d = 0 := by
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [hd0] at hne
    have hcc : MvPolynomial.coeff 0 r.1 = 0 := by
      simpa [evalOrigin, MvPolynomial.constantCoeff_eq] using hr0
    exact hne hcc
  · have hdx : d = expX := by
      ext i
      fin_cases i <;> simp [expX, h0, h1]
    rw [hdx] at hne
    exact hne r.2.1
  · have hdy : d = expY := by
      ext i
      fin_cases i <;> simp [expY, h0, h1]
    rw [hdy] at hne
    exact hne r.2.2

private theorem contraction_and_cover {k : Type} [Field k] (r : pinchedSubring k)
    (hr0 : evalOrigin k r = 0) :
    blowupChart1 k r ∈ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k)) ∧
    blowupChart2 k r ∈ Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) ∧
    r ^ 2 ∈ Ideal.span ({xSq k, ySq k} : Set (pinchedSubring k)) := by
  refine ⟨?_, ?_, ?_⟩
  · change (MvPolynomial.aeval
      (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
         (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
           (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)] :
        Fin 2 → MvPolynomial (Fin 2) k)) r.1 ∈ Ideal.span {MvPolynomial.X 0}
    rw [MvPolynomial.as_sum r.1, map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hdeg := support_deg_ge_two r hr0 hd
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (d 0) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) ^ (d 1) =
        MvPolynomial.X 0 *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (d 0 + d 1 - 1) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (d 1)) := by
      rw [mul_pow, ← mul_assoc, ← pow_add]
      have hexp : d 0 + d 1 = 1 + (d 0 + d 1 - 1) := by omega
      conv_lhs => rw [hexp, pow_add, pow_one, mul_assoc]
    rw [hpow, mul_left_comm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · change (MvPolynomial.aeval
      (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
           (MvPolynomial.X 1 : MvPolynomial (Fin 2) k),
         (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)] :
        Fin 2 → MvPolynomial (Fin 2) k)) r.1 ∈ Ideal.span {MvPolynomial.X 1}
    rw [MvPolynomial.as_sum r.1, map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hdeg := support_deg_ge_two r hr0 hd
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype d _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hpow : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) ^ (d 0) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (d 1) =
        MvPolynomial.X 1 *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (d 0) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (d 0 + d 1 - 1)) := by
      rw [mul_pow, mul_assoc, ← pow_add]
      have hexp : d 0 + d 1 = 1 + (d 0 + d 1 - 1) := by omega
      conv_lhs => rw [hexp, pow_add, pow_one]
      ring
    rw [hpow, mul_left_comm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · have hr2_deg : ∀ d ∈ (r.1 ^ 2).support, 4 ≤ d 0 + d 1 := by
      intro d hd
      have hne : MvPolynomial.coeff d (r.1 * r.1) ≠ 0 := by
        rw [← sq]
        exact MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_mul] at hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨⟨d1, d2⟩, hmem, hprod⟩
      rw [Finset.mem_antidiagonal] at hmem
      have hd1 : d1 ∈ r.1.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hprod)
      have hd2 : d2 ∈ r.1.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hprod)
      have h1 := support_deg_ge_two r hr0 hd1
      have h2 := support_deg_ge_two r hr0 hd2
      have h0eq : d 0 = d1 0 + d2 0 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) hmem
        simpa using this.symm
      have h1eq : d 1 = d1 1 + d2 1 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) hmem
        simpa using this.symm
      omega
    have hsum2 : r ^ 2 = ∑ d ∈ (r.1 ^ 2).support.attach,
        (⟨MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 (r.1 ^ 2)),
          coeff_monomial_not_linear d.1 (by have := hr2_deg d.1 d.2; omega) _⟩ :
          pinchedSubring k) := by
      apply Subtype.ext
      simp only [Subring.coe_pow, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_attach (s := (r.1 ^ 2).support)
        (f := fun d => MvPolynomial.monomial d (MvPolynomial.coeff d (r.1 ^ 2)))]
      exact MvPolynomial.as_sum (r.1 ^ 2)
    rw [hsum2]
    apply Submodule.sum_mem
    intro d _
    have hdeg := hr2_deg d.1 d.2
    by_cases hd0 : 2 ≤ d.1 0
    · let d' : Fin 2 →₀ Nat := Finsupp.single 0 (d.1 0 - 2) + Finsupp.single 1 (d.1 1)
      have hd'_mem : MvPolynomial.monomial d' (MvPolynomial.coeff d.1 (r.1 ^ 2)) ∈ pinchedSubring k :=
        coeff_monomial_not_linear d' (by simp [d']; omega) _
      have heq : (⟨MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 (r.1 ^ 2)),
          coeff_monomial_not_linear d.1 (by omega) _⟩ : pinchedSubring k) =
          xSq k * ⟨MvPolynomial.monomial d' (MvPolynomial.coeff d.1 (r.1 ^ 2)), hd'_mem⟩ := by
        apply Subtype.ext
        change MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 (r.1 ^ 2)) =
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 *
            MvPolynomial.monomial d' (MvPolynomial.coeff d.1 (r.1 ^ 2))
        rw [pow_two (MvPolynomial.X 0), MvPolynomial.X, MvPolynomial.monomial_mul,
          MvPolynomial.monomial_mul, one_mul, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d.1 (r.1 ^ 2))) ?_
        ext i
        fin_cases i <;> (simp [d']; try omega)
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · let d' : Fin 2 →₀ Nat := Finsupp.single 0 (d.1 0) + Finsupp.single 1 (d.1 1 - 2)
      have hd'_mem : MvPolynomial.monomial d' (MvPolynomial.coeff d.1 (r.1 ^ 2)) ∈ pinchedSubring k :=
        coeff_monomial_not_linear d' (by simp [d']; omega) _
      have heq : (⟨MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 (r.1 ^ 2)),
          coeff_monomial_not_linear d.1 (by omega) _⟩ : pinchedSubring k) =
          ySq k * ⟨MvPolynomial.monomial d' (MvPolynomial.coeff d.1 (r.1 ^ 2)), hd'_mem⟩ := by
        apply Subtype.ext
        change MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 (r.1 ^ 2)) =
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 *
            MvPolynomial.monomial d' (MvPolynomial.coeff d.1 (r.1 ^ 2))
        rw [pow_two (MvPolynomial.X 1), MvPolynomial.X, MvPolynomial.monomial_mul,
          MvPolynomial.monomial_mul, one_mul, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d.1 (r.1 ^ 2))) ?_
        ext i
        fin_cases i <;> (simp [d']; try omega)
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private theorem chart1_monomial_step {k : Type} [Field k]
    (uImg vImg : Localization.Away (xSq k))
    (huImg_mul : uImg * algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) =
      algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xCube k))
    (huvImg_mul : (uImg * vImg) * algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) =
      algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSqY k))
    (a b : Nat) (hab : a + b ≠ 1) :
    uImg ^ a * (uImg * vImg) ^ b =
      algebraMap (pinchedSubring k) (Localization.Away (xSq k))
        ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b, pow_mem_pinched a b hab⟩ := by
  have hunit_pow : IsUnit (algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ (a + b)) :=
    (IsLocalization.Away.algebraMap_isUnit (xSq k)).pow (a + b)
  apply hunit_pow.mul_right_cancel
  have hrel : (xCube k) ^ a * (xSqY k) ^ b =
      ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b, pow_mem_pinched a b hab⟩ *
        (xSq k) ^ (a + b) := by
    apply Subtype.ext
    change ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) ^ a *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 * MvPolynomial.X 1) ^ b =
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2) ^ (a + b)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
      mul_right_comm _ ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b), ← pow_add]
    congr 2
    omega
  calc
    uImg ^ a * (uImg * vImg) ^ b *
        algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ (a + b)
        = uImg ^ a * (uImg * vImg) ^ b *
            (algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ a *
              algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ b) := by
          rw [pow_add]
    _ = (uImg ^ a * algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ a) *
          ((uImg * vImg) ^ b *
            algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ b) :=
          mul_mul_mul_comm _ _ _ _
    _ = (uImg * algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k)) ^ a *
          ((uImg * vImg) *
            algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k)) ^ b := by
          rw [← mul_pow, ← mul_pow]
    _ = algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xCube k) ^ a *
          algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSqY k) ^ b := by
          rw [huImg_mul, huvImg_mul]
    _ = algebraMap (pinchedSubring k) (Localization.Away (xSq k)) ((xCube k) ^ a * (xSqY k) ^ b) := by
          rw [← map_pow, ← map_pow, ← map_mul]
    _ = algebraMap (pinchedSubring k) (Localization.Away (xSq k))
          ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b, pow_mem_pinched a b hab⟩ *
          algebraMap (pinchedSubring k) (Localization.Away (xSq k)) (xSq k) ^ (a + b) := by
          rw [hrel, map_mul, map_pow]

private theorem chart2_monomial_step {k : Type} [Field k]
    (sImg tImg : Localization.Away (ySq k))
    (hstImg_mul : (sImg * tImg) * algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) =
      algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (xYSq k))
    (htImg_mul : tImg * algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) =
      algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (yCube k))
    (a b : Nat) (hab : a + b ≠ 1) :
    (sImg * tImg) ^ a * tImg ^ b =
      algebraMap (pinchedSubring k) (Localization.Away (ySq k))
        ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b, pow_mem_pinched a b hab⟩ := by
  have hunit_pow : IsUnit (algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ (a + b)) :=
    (IsLocalization.Away.algebraMap_isUnit (ySq k)).pow (a + b)
  apply hunit_pow.mul_right_cancel
  have hrel : (xYSq k) ^ a * (yCube k) ^ b =
      ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b, pow_mem_pinched a b hab⟩ *
        (ySq k) ^ (a + b) := by
    apply Subtype.ext
    change ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2) ^ a *
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 3) ^ b =
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b) *
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2) ^ (a + b)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  calc
    (sImg * tImg) ^ a * tImg ^ b *
        algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ (a + b)
        = (sImg * tImg) ^ a * tImg ^ b *
            (algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ a *
              algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ b) := by
          rw [pow_add]
    _ = ((sImg * tImg) ^ a *
          algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ a) *
          (tImg ^ b * algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ b) :=
          mul_mul_mul_comm _ _ _ _
    _ = ((sImg * tImg) *
          algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k)) ^ a *
          (tImg * algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k)) ^ b := by
          rw [← mul_pow, ← mul_pow]
    _ = algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (xYSq k) ^ a *
          algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (yCube k) ^ b := by
          rw [hstImg_mul, htImg_mul]
    _ = algebraMap (pinchedSubring k) (Localization.Away (ySq k)) ((xYSq k) ^ a * (yCube k) ^ b) := by
          rw [← map_pow, ← map_pow, ← map_mul]
    _ = algebraMap (pinchedSubring k) (Localization.Away (ySq k))
          ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b, pow_mem_pinched a b hab⟩ *
          algebraMap (pinchedSubring k) (Localization.Away (ySq k)) (ySq k) ^ (a + b) := by
          rw [hrel, map_mul, map_pow]

private theorem chart1_localization_iso (k : Type) [Field k] :
    ∃ e1 : Localization.Away (xSq k) ≃+* Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
      ∀ r : pinchedSubring k,
        e1 (algebraMap (pinchedSubring k) (Localization.Away (xSq k)) r) =
          algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
            (blowupChart1 k r) := by
  let R := pinchedSubring k
  let S := MvPolynomial (Fin 2) k
  let LR := Localization.Away (xSq k)
  let LS := Localization.Away (MvPolynomial.X 0 : S)
  let f1 : R →+* LS := (algebraMap S LS).comp (blowupChart1 k)
  have hf1_unit : IsUnit (f1 (xSq k)) := by
    have hval : blowupChart1 k (xSq k) = (MvPolynomial.X 0 : S) ^ 2 := by
      simp [blowupChart1, xSq]
    change IsUnit (algebraMap S LS (blowupChart1 k (xSq k)))
    rw [hval, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0 : S)).pow 2
  let phi1 : LR →+* LS := IsLocalization.Away.lift (xSq k) hf1_unit
  let uImg : LR := algebraMap R LR (xCube k) * IsLocalization.Away.invSelf (xSq k)
  let vImg : LR := algebraMap R LR (xyElem k) * IsLocalization.Away.invSelf (xSq k)
  have hx2_mul_inv : algebraMap R LR (xSq k) * IsLocalization.Away.invSelf (xSq k) = 1 :=
    IsLocalization.Away.mul_invSelf (xSq k)
  have huImg_mul : uImg * algebraMap R LR (xSq k) = algebraMap R LR (xCube k) := by
    dsimp [uImg]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (xSq k)), hx2_mul_inv, mul_one]
  have hvImg_mul : vImg * algebraMap R LR (xSq k) = algebraMap R LR (xyElem k) := by
    dsimp [vImg]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (xSq k)), hx2_mul_inv, mul_one]
  have huImg_sq : uImg ^ 2 = algebraMap R LR (xSq k) := by
    have hrel : (xCube k) ^ 2 = (xSq k) ^ 3 := by
      apply Subtype.ext
      change ((MvPolynomial.X 0 : S) ^ 3) ^ 2 = ((MvPolynomial.X 0 : S) ^ 2) ^ 3
      ring
    dsimp [uImg]
    rw [mul_pow, ← map_pow, hrel, pow_succ', map_mul, mul_assoc, map_pow, ← mul_pow,
      hx2_mul_inv, one_pow, mul_one]
  have huvImg_mul : (uImg * vImg) * algebraMap R LR (xSq k) = algebraMap R LR (xSqY k) := by
    have hrel : xCube k * xyElem k = xSq k * xSqY k := by
      apply Subtype.ext
      change (MvPolynomial.X 0 : S) ^ 3 * ((MvPolynomial.X 0 : S) * MvPolynomial.X 1) =
        (MvPolynomial.X 0 : S) ^ 2 * ((MvPolynomial.X 0 : S) ^ 2 * MvPolynomial.X 1)
      ring
    have hmul2 : (uImg * vImg) * algebraMap R LR (xSq k) * algebraMap R LR (xSq k) =
        algebraMap R LR (xSqY k) * algebraMap R LR (xSq k) := by
      calc
        (uImg * vImg) * algebraMap R LR (xSq k) * algebraMap R LR (xSq k)
            = (uImg * algebraMap R LR (xSq k)) * (vImg * algebraMap R LR (xSq k)) := by ring
        _ = algebraMap R LR (xCube k) * algebraMap R LR (xyElem k) := by rw [huImg_mul, hvImg_mul]
        _ = algebraMap R LR (xCube k * xyElem k) := (map_mul _ _ _).symm
        _ = algebraMap R LR (xSq k * xSqY k) := by rw [hrel]
        _ = algebraMap R LR (xSqY k) * algebraMap R LR (xSq k) := by rw [map_mul, mul_comm]
    have hcancel := congrArg (· * IsLocalization.Away.invSelf (xSq k)) hmul2
    simpa [mul_assoc, hx2_mul_inv] using hcancel
  have huImg_unit : IsUnit uImg := by
    refine ⟨⟨uImg, uImg * IsLocalization.Away.invSelf (xSq k), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, ← sq, huImg_sq, hx2_mul_inv]
    · rw [mul_comm, ← mul_assoc, ← sq, huImg_sq, hx2_mul_inv]
  let g1 : S →+* LR :=
    MvPolynomial.eval₂Hom
      ((algebraMap R LR).comp
        { toFun := fun c => ⟨MvPolynomial.C c, by
            rw [MvPolynomial.C_apply]
            exact coeff_monomial_not_linear 0 (by simp) c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) })
      ![uImg, vImg]
  have hg1_C : ∀ c : k, g1 (MvPolynomial.C c) =
      algebraMap R LR ⟨MvPolynomial.C c, by
        rw [MvPolynomial.C_apply]
        exact coeff_monomial_not_linear 0 (by simp) c⟩ := by
    intro c
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C c) = _
    rw [MvPolynomial.eval₂_C]
    rfl
  have hg1_X0 : g1 (MvPolynomial.X 0 : S) = uImg := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X 0) = uImg
    rw [MvPolynomial.eval₂_X]
    rfl
  have hg1_X1 : g1 (MvPolynomial.X 1 : S) = vImg := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X 1) = vImg
    rw [MvPolynomial.eval₂_X]
    rfl
  have hg1_unit : IsUnit (g1 (MvPolynomial.X 0 : S)) := by
    rw [hg1_X0]
    exact huImg_unit
  let psi1 : LS →+* LR := IsLocalization.Away.lift (MvPolynomial.X 0 : S) hg1_unit
  have hphi_psi : phi1.comp psi1 = RingHom.id LS := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : S))
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      dsimp only [psi1]
      rw [IsLocalization.Away.lift_eq, hg1_C]
      dsimp only [phi1]
      rw [IsLocalization.Away.lift_eq]
      simp [f1, blowupChart1]; rfl
    · intro i
      have hphi_x2 : phi1 (algebraMap R LR (xSq k)) = algebraMap S LS ((MvPolynomial.X 0 : S) ^ 2) := by
        dsimp only [phi1]
        rw [IsLocalization.Away.lift_eq]
        simp [f1, blowupChart1, xSq]
      have hphi_inv : phi1 (IsLocalization.Away.invSelf (xSq k)) *
          algebraMap S LS ((MvPolynomial.X 0 : S) ^ 2) = 1 := by
        have h1 := congrArg phi1 hx2_mul_inv
        rw [map_mul, map_one, mul_comm, hphi_x2] at h1
        exact h1
      have hu2 : IsUnit (algebraMap S LS ((MvPolynomial.X 0 : S) ^ 2)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0 : S)).pow 2
      fin_cases i
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
        dsimp only [psi1]
        rw [IsLocalization.Away.lift_eq]
        change phi1 (g1 (MvPolynomial.X 0 : S)) = algebraMap S LS (MvPolynomial.X 0 : S)
        rw [hg1_X0]
        apply hu2.mul_right_cancel
        dsimp only [uImg]
        rw [map_mul, mul_assoc, hphi_inv, mul_one]
        have hx3 : phi1 (algebraMap R LR (xCube k)) = algebraMap S LS ((MvPolynomial.X 0 : S) ^ 3) := by
          dsimp only [phi1]
          rw [IsLocalization.Away.lift_eq]
          simp [f1, blowupChart1, xCube]
        rw [hx3, ← map_mul]
        congr 1
        ring
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
        dsimp only [psi1]
        rw [IsLocalization.Away.lift_eq]
        change phi1 (g1 (MvPolynomial.X 1 : S)) = algebraMap S LS (MvPolynomial.X 1 : S)
        rw [hg1_X1]
        apply hu2.mul_right_cancel
        dsimp only [vImg]
        rw [map_mul, mul_assoc, hphi_inv, mul_one]
        have hxy : phi1 (algebraMap R LR (xyElem k)) =
            algebraMap S LS ((MvPolynomial.X 0 : S) ^ 2 * MvPolynomial.X 1) := by
          dsimp only [phi1]
          rw [IsLocalization.Away.lift_eq]
          simp [f1, blowupChart1, xyElem, sq, mul_assoc]
        rw [hxy, ← map_mul]
        congr 1
        ring
  have hpsi_phi : psi1.comp phi1 = RingHom.id LR := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (xSq k))
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
    dsimp only [phi1]
    rw [IsLocalization.Away.lift_eq]
    dsimp only [f1, RingHom.comp_apply, psi1]
    rw [IsLocalization.Away.lift_eq]
    have hr_sum : r = ∑ d ∈ r.1.support.attach,
        (⟨MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 r.1),
          coeff_monomial_not_linear d.1 (by
            have hne := MvPolynomial.mem_support_iff.mp d.2
            intro h1
            rcases (by omega : (d.1 0 = 1 ∧ d.1 1 = 0) ∨ (d.1 0 = 0 ∧ d.1 1 = 1)) with
              ⟨h0, h1'⟩ | ⟨h0, h1'⟩
            · have : d.1 = expX := by ext i; fin_cases i <;> simp [expX, h0, h1']
              rw [this] at hne; exact hne r.2.1
            · have : d.1 = expY := by ext i; fin_cases i <;> simp [expY, h0, h1']
              rw [this] at hne; exact hne r.2.2) _⟩ : R) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_attach (s := r.1.support)
        (f := fun d => MvPolynomial.monomial d (MvPolynomial.coeff d r.1))]
      exact MvPolynomial.as_sum r.1
    conv_lhs => rw [hr_sum]
    conv_rhs => rw [hr_sum]
    rw [map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hd_nl : d.1 0 + d.1 1 ≠ 1 := by
      have hne := MvPolynomial.mem_support_iff.mp d.2
      intro h1
      rcases (by omega : (d.1 0 = 1 ∧ d.1 1 = 0) ∨ (d.1 0 = 0 ∧ d.1 1 = 1)) with
        ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have : d.1 = expX := by ext i; fin_cases i <;> simp [expX, h0, h1']
        rw [this] at hne; exact hne r.2.1
      · have : d.1 = expY := by ext i; fin_cases i <;> simp [expY, h0, h1']
        rw [this] at hne; exact hne r.2.2
    let a := d.1 0
    let b := d.1 1
    let c := MvPolynomial.coeff d.1 r.1
    have hmon_eq : MvPolynomial.monomial d.1 c =
        MvPolynomial.C c * ((MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b) := by
      have h1 : (MvPolynomial.X 0 : S) ^ a = MvPolynomial.monomial (Finsupp.single 0 a) (1 : k) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]; simp
      have h2 : (MvPolynomial.X 1 : S) ^ b = MvPolynomial.monomial (Finsupp.single 1 b) (1 : k) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]; simp
      rw [h1, h2, MvPolynomial.C_apply, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, mul_one, zero_add]
      refine congrArg (fun e => MvPolynomial.monomial e c) ?_
      ext i
      fin_cases i <;> simp [a, b]
    have hmon_R : (⟨MvPolynomial.monomial d.1 c, coeff_monomial_not_linear d.1 hd_nl c⟩ : R) =
        ⟨MvPolynomial.C c, by rw [MvPolynomial.C_apply]; exact coeff_monomial_not_linear 0 (by simp) c⟩ *
        ⟨(MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b, pow_mem_pinched a b hd_nl⟩ := by
      apply Subtype.ext
      exact hmon_eq
    rw [hmon_R, map_mul, map_mul, map_mul]
    congr 1
    · have hC : blowupChart1 k
          ⟨MvPolynomial.C c, by rw [MvPolynomial.C_apply]; exact coeff_monomial_not_linear 0 (by simp) c⟩ =
          MvPolynomial.C c := by
        simp [blowupChart1]
      rw [hC, hg1_C]
    · have hpow_eq : g1 (blowupChart1 k
          ⟨(MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b, pow_mem_pinched a b hd_nl⟩) =
          uImg ^ a * (uImg * vImg) ^ b := by
        have hb : blowupChart1 k
            ⟨(MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b, pow_mem_pinched a b hd_nl⟩ =
            (MvPolynomial.X 0 : S) ^ a * ((MvPolynomial.X 0 : S) * MvPolynomial.X 1) ^ b := by
          simp [blowupChart1]
        rw [hb, map_mul, map_pow, map_pow, map_mul, hg1_X0, hg1_X1]
      rw [hpow_eq]
      exact chart1_monomial_step uImg vImg huImg_mul huvImg_mul a b hd_nl
  let e1 : LR ≃+* LS :=
    { toFun := phi1
      invFun := psi1
      left_inv := fun z => congrArg (fun h : LR →+* LR => h z) hpsi_phi
      right_inv := fun z => congrArg (fun h : LS →+* LS => h z) hphi_psi
      map_mul' := phi1.map_mul
      map_add' := phi1.map_add }
  refine ⟨e1, ?_⟩
  intro r
  exact IsLocalization.Away.lift_eq (xSq k) hf1_unit r

private theorem chart2_localization_iso (k : Type) [Field k] :
    ∃ e2 : Localization.Away (ySq k) ≃+* Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k),
      ∀ r : pinchedSubring k,
        e2 (algebraMap (pinchedSubring k) (Localization.Away (ySq k)) r) =
          algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k))
            (blowupChart2 k r) := by
  let R := pinchedSubring k
  let S := MvPolynomial (Fin 2) k
  let LR := Localization.Away (ySq k)
  let LS := Localization.Away (MvPolynomial.X 1 : S)
  let f2 : R →+* LS := (algebraMap S LS).comp (blowupChart2 k)
  have hf2_unit : IsUnit (f2 (ySq k)) := by
    have hval : blowupChart2 k (ySq k) = (MvPolynomial.X 1 : S) ^ 2 := by
      simp [blowupChart2, ySq]
    change IsUnit (algebraMap S LS (blowupChart2 k (ySq k)))
    rw [hval, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 1 : S)).pow 2
  let phi2 : LR →+* LS := IsLocalization.Away.lift (ySq k) hf2_unit
  let sImg : LR := algebraMap R LR (xyElem k) * IsLocalization.Away.invSelf (ySq k)
  let tImg : LR := algebraMap R LR (yCube k) * IsLocalization.Away.invSelf (ySq k)
  have hy2_mul_inv : algebraMap R LR (ySq k) * IsLocalization.Away.invSelf (ySq k) = 1 :=
    IsLocalization.Away.mul_invSelf (ySq k)
  have hsImg_mul : sImg * algebraMap R LR (ySq k) = algebraMap R LR (xyElem k) := by
    dsimp [sImg]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (ySq k)), hy2_mul_inv, mul_one]
  have htImg_mul : tImg * algebraMap R LR (ySq k) = algebraMap R LR (yCube k) := by
    dsimp [tImg]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (ySq k)), hy2_mul_inv, mul_one]
  have htImg_sq : tImg ^ 2 = algebraMap R LR (ySq k) := by
    have hrel : (yCube k) ^ 2 = (ySq k) ^ 3 := by
      apply Subtype.ext
      change ((MvPolynomial.X 1 : S) ^ 3) ^ 2 = ((MvPolynomial.X 1 : S) ^ 2) ^ 3
      ring
    dsimp [tImg]
    rw [mul_pow, ← map_pow, hrel, pow_succ', map_mul, mul_assoc, map_pow, ← mul_pow,
      hy2_mul_inv, one_pow, mul_one]
  have hstImg_mul : (sImg * tImg) * algebraMap R LR (ySq k) = algebraMap R LR (xYSq k) := by
    have hrel : xyElem k * yCube k = ySq k * xYSq k := by
      apply Subtype.ext
      change ((MvPolynomial.X 0 : S) * MvPolynomial.X 1) * (MvPolynomial.X 1 : S) ^ 3 =
        (MvPolynomial.X 1 : S) ^ 2 * ((MvPolynomial.X 0 : S) * (MvPolynomial.X 1 : S) ^ 2)
      ring
    have hmul2 : (sImg * tImg) * algebraMap R LR (ySq k) * algebraMap R LR (ySq k) =
        algebraMap R LR (xYSq k) * algebraMap R LR (ySq k) := by
      calc
        (sImg * tImg) * algebraMap R LR (ySq k) * algebraMap R LR (ySq k)
            = (sImg * algebraMap R LR (ySq k)) * (tImg * algebraMap R LR (ySq k)) := by ring
        _ = algebraMap R LR (xyElem k) * algebraMap R LR (yCube k) := by rw [hsImg_mul, htImg_mul]
        _ = algebraMap R LR (xyElem k * yCube k) := (map_mul _ _ _).symm
        _ = algebraMap R LR (ySq k * xYSq k) := by rw [hrel]
        _ = algebraMap R LR (xYSq k) * algebraMap R LR (ySq k) := by rw [map_mul, mul_comm]
    have hcancel := congrArg (· * IsLocalization.Away.invSelf (ySq k)) hmul2
    simpa [mul_assoc, hy2_mul_inv] using hcancel
  have htImg_unit : IsUnit tImg := by
    refine ⟨⟨tImg, tImg * IsLocalization.Away.invSelf (ySq k), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, ← sq, htImg_sq, hy2_mul_inv]
    · rw [mul_comm, ← mul_assoc, ← sq, htImg_sq, hy2_mul_inv]
  let g2 : S →+* LR :=
    MvPolynomial.eval₂Hom
      ((algebraMap R LR).comp
        { toFun := fun c => ⟨MvPolynomial.C c, by
            rw [MvPolynomial.C_apply]
            exact coeff_monomial_not_linear 0 (by simp) c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) })
      ![sImg, tImg]
  have hg2_C : ∀ c : k, g2 (MvPolynomial.C c) =
      algebraMap R LR ⟨MvPolynomial.C c, by
        rw [MvPolynomial.C_apply]
        exact coeff_monomial_not_linear 0 (by simp) c⟩ := by
    intro c
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C c) = _
    rw [MvPolynomial.eval₂_C]
    rfl
  have hg2_X0 : g2 (MvPolynomial.X 0 : S) = sImg := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X 0) = sImg
    rw [MvPolynomial.eval₂_X]
    rfl
  have hg2_X1 : g2 (MvPolynomial.X 1 : S) = tImg := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X 1) = tImg
    rw [MvPolynomial.eval₂_X]
    rfl
  have hg2_unit : IsUnit (g2 (MvPolynomial.X 1 : S)) := by
    rw [hg2_X1]
    exact htImg_unit
  let psi2 : LS →+* LR := IsLocalization.Away.lift (MvPolynomial.X 1 : S) hg2_unit
  have hphi_psi : phi2.comp psi2 = RingHom.id LS := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : S))
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      dsimp only [psi2]
      rw [IsLocalization.Away.lift_eq, hg2_C]
      dsimp only [phi2]
      rw [IsLocalization.Away.lift_eq]
      simp [f2, blowupChart2]; rfl
    · intro i
      have hphi_y2 : phi2 (algebraMap R LR (ySq k)) = algebraMap S LS ((MvPolynomial.X 1 : S) ^ 2) := by
        dsimp only [phi2]
        rw [IsLocalization.Away.lift_eq]
        simp [f2, blowupChart2, ySq]
      have hphi_inv : phi2 (IsLocalization.Away.invSelf (ySq k)) *
          algebraMap S LS ((MvPolynomial.X 1 : S) ^ 2) = 1 := by
        have h1 := congrArg phi2 hy2_mul_inv
        rw [map_mul, map_one, mul_comm, hphi_y2] at h1
        exact h1
      have hu2 : IsUnit (algebraMap S LS ((MvPolynomial.X 1 : S) ^ 2)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 1 : S)).pow 2
      fin_cases i
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
        dsimp only [psi2]
        rw [IsLocalization.Away.lift_eq]
        change phi2 (g2 (MvPolynomial.X 0 : S)) = algebraMap S LS (MvPolynomial.X 0 : S)
        rw [hg2_X0]
        apply hu2.mul_right_cancel
        dsimp only [sImg]
        rw [map_mul, mul_assoc, hphi_inv, mul_one]
        have hxy : phi2 (algebraMap R LR (xyElem k)) =
            algebraMap S LS ((MvPolynomial.X 0 : S) * (MvPolynomial.X 1 : S) ^ 2) := by
          dsimp only [phi2]
          rw [IsLocalization.Away.lift_eq]
          simp [f2, blowupChart2, xyElem, sq, mul_assoc]
        rw [hxy, ← map_mul]
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
        dsimp only [psi2]
        rw [IsLocalization.Away.lift_eq]
        change phi2 (g2 (MvPolynomial.X 1 : S)) = algebraMap S LS (MvPolynomial.X 1 : S)
        rw [hg2_X1]
        apply hu2.mul_right_cancel
        dsimp only [tImg]
        rw [map_mul, mul_assoc, hphi_inv, mul_one]
        have hy3 : phi2 (algebraMap R LR (yCube k)) = algebraMap S LS ((MvPolynomial.X 1 : S) ^ 3) := by
          dsimp only [phi2]
          rw [IsLocalization.Away.lift_eq]
          simp [f2, blowupChart2, yCube]
        rw [hy3, ← map_mul]
        congr 1
        ring
  have hpsi_phi : psi2.comp phi2 = RingHom.id LR := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (ySq k))
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
    dsimp only [phi2]
    rw [IsLocalization.Away.lift_eq]
    dsimp only [f2, RingHom.comp_apply, psi2]
    rw [IsLocalization.Away.lift_eq]
    have hr_sum : r = ∑ d ∈ r.1.support.attach,
        (⟨MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 r.1),
          coeff_monomial_not_linear d.1 (by
            have hne := MvPolynomial.mem_support_iff.mp d.2
            intro h1
            rcases (by omega : (d.1 0 = 1 ∧ d.1 1 = 0) ∨ (d.1 0 = 0 ∧ d.1 1 = 1)) with
              ⟨h0, h1'⟩ | ⟨h0, h1'⟩
            · have : d.1 = expX := by ext i; fin_cases i <;> simp [expX, h0, h1']
              rw [this] at hne; exact hne r.2.1
            · have : d.1 = expY := by ext i; fin_cases i <;> simp [expY, h0, h1']
              rw [this] at hne; exact hne r.2.2) _⟩ : R) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_attach (s := r.1.support)
        (f := fun d => MvPolynomial.monomial d (MvPolynomial.coeff d r.1))]
      exact MvPolynomial.as_sum r.1
    conv_lhs => rw [hr_sum]
    conv_rhs => rw [hr_sum]
    rw [map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hd_nl : d.1 0 + d.1 1 ≠ 1 := by
      have hne := MvPolynomial.mem_support_iff.mp d.2
      intro h1
      rcases (by omega : (d.1 0 = 1 ∧ d.1 1 = 0) ∨ (d.1 0 = 0 ∧ d.1 1 = 1)) with
        ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have : d.1 = expX := by ext i; fin_cases i <;> simp [expX, h0, h1']
        rw [this] at hne; exact hne r.2.1
      · have : d.1 = expY := by ext i; fin_cases i <;> simp [expY, h0, h1']
        rw [this] at hne; exact hne r.2.2
    let a := d.1 0
    let b := d.1 1
    let c := MvPolynomial.coeff d.1 r.1
    have hmon_eq : MvPolynomial.monomial d.1 c =
        MvPolynomial.C c * ((MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b) := by
      have h1 : (MvPolynomial.X 0 : S) ^ a = MvPolynomial.monomial (Finsupp.single 0 a) (1 : k) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]; simp
      have h2 : (MvPolynomial.X 1 : S) ^ b = MvPolynomial.monomial (Finsupp.single 1 b) (1 : k) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]; simp
      rw [h1, h2, MvPolynomial.C_apply, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, mul_one, zero_add]
      refine congrArg (fun e => MvPolynomial.monomial e c) ?_
      ext i
      fin_cases i <;> simp [a, b]
    have hmon_R : (⟨MvPolynomial.monomial d.1 c, coeff_monomial_not_linear d.1 hd_nl c⟩ : R) =
        ⟨MvPolynomial.C c, by rw [MvPolynomial.C_apply]; exact coeff_monomial_not_linear 0 (by simp) c⟩ *
        ⟨(MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b, pow_mem_pinched a b hd_nl⟩ := by
      apply Subtype.ext
      exact hmon_eq
    rw [hmon_R, map_mul, map_mul, map_mul]
    congr 1
    · have hC : blowupChart2 k
          ⟨MvPolynomial.C c, by rw [MvPolynomial.C_apply]; exact coeff_monomial_not_linear 0 (by simp) c⟩ =
          MvPolynomial.C c := by
        simp [blowupChart2]
      rw [hC, hg2_C]
    · have hpow_eq : g2 (blowupChart2 k
          ⟨(MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b, pow_mem_pinched a b hd_nl⟩) =
          (sImg * tImg) ^ a * tImg ^ b := by
        have hb : blowupChart2 k
            ⟨(MvPolynomial.X 0 : S) ^ a * (MvPolynomial.X 1 : S) ^ b, pow_mem_pinched a b hd_nl⟩ =
            ((MvPolynomial.X 0 : S) * MvPolynomial.X 1) ^ a * (MvPolynomial.X 1 : S) ^ b := by
          simp [blowupChart2]
        rw [hb, map_mul, map_pow, map_pow, map_mul, hg2_X0, hg2_X1]
      rw [hpow_eq]
      exact chart2_monomial_step sImg tImg hstImg_mul htImg_mul a b hd_nl
  let e2 : LR ≃+* LS :=
    { toFun := phi2
      invFun := psi2
      left_inv := fun z => congrArg (fun h : LR →+* LR => h z) hpsi_phi
      right_inv := fun z => congrArg (fun h : LS →+* LS => h z) hphi_psi
      map_mul' := phi2.map_mul
      map_add' := phi2.map_add }
  refine ⟨e2, ?_⟩
  intro r
  exact IsLocalization.Away.lift_eq (ySq k) hf2_unit r

end OMA.S_mo_378031.Proof

theorem OMA.solution : type_of% @OMA.S_mo_378031.main := by
  intro k _
  have : UniqueFactorizationMonoid (MvPolynomial (Fin 2) k) := inferInstance
  refine ⟨UniqueFactorizationMonoid.instIsIntegrallyClosed,
    inferInstance,
    OMA.S_mo_378031.Proof.not_integrally_closed_pinched k,
    OMA.S_mo_378031.Proof.evalOrigin_ker_isMaximal k,
    OMA.S_mo_378031.Proof.span_X0_isPrime k,
    OMA.S_mo_378031.Proof.span_X1_isPrime k,
    OMA.S_mo_378031.Proof.contraction_and_cover,
    OMA.S_mo_378031.Proof.chart1_localization_iso k,
    OMA.S_mo_378031.Proof.chart2_localization_iso k⟩
