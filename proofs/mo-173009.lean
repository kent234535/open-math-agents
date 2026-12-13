import OMAStatements.S_mo_173009

open OMA.S_mo_173009

namespace MO173009Proof

section Functoriality

private lemma complexDet_one {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ) :
    complexDet (fun i => (1 : Matrix (Fin (c i)) (Fin (c i)) K)) = 1 := by
  unfold complexDet
  simp [Matrix.det_one]

private lemma complexDet_mul {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (A B : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K) :
    complexDet (fun i => A i * B i) = complexDet A * complexDet B := by
  unfold complexDet
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.det_mul, mul_zpow]

private lemma complexDet_transpose {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K) :
    complexDet (fun i => (D i).transpose) = complexDet D := by
  unfold complexDet
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.det_transpose]

end Functoriality

section LocalSystemComparison

private lemma twistedComplexDet_localSystem {K : Type*} [Field K] {m r : ℕ}
    (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    twistedComplexDet (twistByLocalSystem D M) =
      (complexDet D) ^ r * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
  unfold twistedComplexDet twistByLocalSystem complexDet
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin, mul_zpow]
  congr 1
  · rw [← zpow_natCast (D i).det r, ← zpow_mul, mul_comm (r : ℤ), zpow_mul, zpow_natCast]
  · rw [← zpow_natCast (M i).det (c i), ← zpow_mul, mul_comm ((c i : ℤ))]

private lemma twistedComplexDet_comparison {K : Type*} [Field K] {m r : ℕ}
    (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) (hr : 1 ≤ r) :
    twistedComplexDet (twistByLocalSystem D M) =
      (complexDet D) ^ (r - 1) * twistedComplexDet (twistByDetBundle D M) := by
  have hL := twistedComplexDet_localSystem c D M
  have hdet1 : ∀ i : Fin (m + 1),
      Matrix.det (fun (_ _ : Fin 1) => (M i).det) = (M i).det :=
    fun i => Matrix.det_fin_one _
  have hR : twistedComplexDet (twistByDetBundle D M) =
      complexDet D * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
    change twistedComplexDet (twistByLocalSystem D (fun i => (fun (_ _ : Fin 1) => (M i).det))) = _
    rw [twistedComplexDet_localSystem c D (fun i => (fun (_ _ : Fin 1) => (M i).det)), pow_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hdet1 i]
  rw [hL, hR, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]

private lemma prod_zpow_of_ne_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : K) (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ (f i) = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ ha]

private lemma twistedComplexDet_const {K : Type*} [Field K] {m r : ℕ}
    (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M₀ : Matrix (Fin r) (Fin r) K) (hM₀ : M₀.det ≠ 0) :
    twistedComplexDet (twistByLocalSystem D (fun _ => M₀)) =
      (complexDet D) ^ r * M₀.det ^ (complexEulerChar c) := by
  rw [twistedComplexDet_localSystem c D (fun _ => M₀)]
  congr 1
  exact prod_zpow_of_ne_zero (Finset.univ : Finset (Fin (m + 1))) M₀.det hM₀
    (fun i : Fin (m + 1) => (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ))

end LocalSystemComparison

section ShiftedDualAndMilnorDuality

private lemma shifted_dual_sign (m : ℕ) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) =
      (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) := by
  have hrev : ((Fin.rev i : Fin (m + 1)) : ℕ) = m - (i : ℕ) := by rw [Fin.val_rev]; omega
  have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.2
  have hsum : (m + 1) + (m - (i : ℕ)) = ((i : ℕ) + 1) + 2 * (m - (i : ℕ)) := by omega
  rw [hrev, ← pow_add, hsum, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow,
    mul_one, pow_succ]

private lemma neg_one_pow_rev_odd {m : ℕ} (hm : m % 2 = 1) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) = -((-1 : ℤ) ^ (i : ℕ)) := by
  have h := shifted_dual_sign m i
  have hm1 : (-1 : ℤ) ^ (m + 1) = 1 := by
    have heven : m + 1 = 2 * ((m + 1) / 2) := by omega
    rw [heven, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
  rw [hm1, one_mul, mul_neg_one] at h
  exact h.symm

private lemma eulerChar_odd_vanish (m : ℕ) (c : Fin (m + 1) → ℕ) (hm : m % 2 = 1)
    (hsym : ∀ i : Fin (m + 1), c (Fin.rev i) = c i) :
    complexEulerChar c = 0 := by
  have hneg : complexEulerChar c = - complexEulerChar c := by
    unfold complexEulerChar
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => Fin.rev i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h
      have := congrArg Fin.rev h
      simpa using this
    · intro j _
      exact ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩
    · intro i _
      rw [neg_one_pow_rev_odd hm i, hsym i, neg_mul, neg_neg]
  omega

private lemma milnor_duality_sq {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (hm : m % 2 = 1) (hD : ∀ i, (D i).det ≠ 0)
    (hsym : ∀ i : Fin (m + 1), (D (Fin.rev i)).det = (D i).det) :
    (complexDet D) ^ 2 = 1 := by
  have hrev : complexDet D = ∏ i : Fin (m + 1), (D i).det ^ (-((-1 : ℤ) ^ (i : ℕ))) := by
    unfold complexDet
    refine Finset.prod_bij (fun i _ => Fin.rev i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h
      have := congrArg Fin.rev h
      simpa using this
    · intro j _
      exact ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩
    · intro i _
      rw [hsym i, neg_one_pow_rev_odd hm i, neg_neg]
  rw [sq]
  conv_rhs => rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin (m + 1))))]
  conv_lhs => arg 2; rw [hrev]
  unfold complexDet
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_add₀ (hD i), add_neg_cancel, zpow_zero]

private lemma milnor_duality_fourth {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (hm : m % 2 = 1) (hD : ∀ i, (D i).det ≠ 0)
    (hsym : ∀ i : Fin (m + 1), (D (Fin.rev i)).det ^ 2 = (D i).det ^ 2) :
    (complexDet D) ^ 4 = 1 := by
  have hsq : (complexDet D) ^ 2 = ∏ i : Fin (m + 1), ((D i).det ^ 2) ^ ((-1 : ℤ) ^ (i : ℕ)) := by
    unfold complexDet
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast ((D i).det ^ ((-1 : ℤ) ^ (i : ℕ))) 2, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast]
  have hrev : (complexDet D) ^ 2 =
      ∏ i : Fin (m + 1), ((D i).det ^ 2) ^ (-((-1 : ℤ) ^ (i : ℕ))) := by
    rw [hsq]
    refine Finset.prod_bij (fun i _ => Fin.rev i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h
      have := congrArg Fin.rev h
      simpa using this
    · intro j _
      exact ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩
    · intro i _
      rw [hsym i, neg_one_pow_rev_odd hm i, neg_neg]
  have h4 : (complexDet D) ^ 4 = (complexDet D) ^ 2 * (complexDet D) ^ 2 := by
    rw [← pow_add]
  rw [h4]
  conv_lhs => arg 1; rw [hsq]
  conv_lhs => arg 2; rw [hrev]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hne : (D i).det ^ 2 ≠ 0 := pow_ne_zero 2 (hD i)
  rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero]

end ShiftedDualAndMilnorDuality

end MO173009Proof

theorem OMA.solution : type_of% @OMA.S_mo_173009.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro K _ m c
    exact ⟨MO173009Proof.complexDet_one c,
      MO173009Proof.complexDet_mul c,
      MO173009Proof.complexDet_transpose c⟩
  · intro K _ m r c D M
    exact ⟨MO173009Proof.twistedComplexDet_localSystem c D M,
      MO173009Proof.twistedComplexDet_comparison c D M⟩
  · intro K _ m r c D M₀ hM₀
    exact MO173009Proof.twistedComplexDet_const c D M₀ hM₀
  · exact MO173009Proof.shifted_dual_sign
  · exact MO173009Proof.eulerChar_odd_vanish
  · intro K _ m c D hm hD hsym
    exact MO173009Proof.milnor_duality_sq c D hm hD hsym
  · intro K _ m c D hm hD hsym
    exact MO173009Proof.milnor_duality_fourth c D hm hD hsym
