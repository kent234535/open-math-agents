import OMAStatements.S_mo_310397

/-!
# Proof of MathOverflow 310397: Base Change of Automorphic Representations via L-Homomorphisms
-/

namespace OMA.S_mo_310397

private lemma unitaryTheta_involutive_proof (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    unitaryTheta n (unitaryTheta n g) = g := by
  have hsq : unitaryLAction n
      (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
    have h0 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rw [h0, map_one]
  have h1 : unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2)) = unitaryTheta n := by
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1
      else unitaryTheta n) = _
    rw [toAdd_ofAdd, if_neg (by decide)]
  have hmul := map_mul (unitaryLAction n)
    (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  rw [hsq, h1] at hmul
  have hg := congr_arg (fun e : MulAut _ => e g) hmul.symm
  simpa using hg

private lemma baseChangeU_inj_and_rightHom (n : ℕ) :
    Function.Injective (baseChangeU n) ∧
    SemidirectProduct.rightHom.comp (baseChangeU n) = SemidirectProduct.rightHom := by
  refine ⟨?_, ?_⟩
  · intro p q h
    apply SemidirectProduct.ext
    · have hl := congr_arg (fun y : LGroupResGL2 n => y.left) h
      exact congr_arg Prod.fst hl
    · exact congr_arg (fun y : LGroupResGL2 n => y.right) h
  · ext p
    rfl

private lemma unitaryTheta_diagGL (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    unitaryTheta n (diagGL α hα) =
      diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (hα i.rev)) := by
  apply Units.ext
  change Phi n * (Matrix.diagonal (fun i => (α i)⁻¹)).transpose *
      (((-1 : ℂ) ^ (n - 1)) • Phi n) = Matrix.diagonal (fun i => (α i.rev)⁻¹)
  rw [Matrix.diagonal_transpose, Matrix.mul_smul]
  ext i k
  simp only [Matrix.smul_apply, Matrix.mul_apply, Phi, Matrix.of_apply, Matrix.diagonal_apply,
    smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul]
  have hrev_add : i.val + i.rev.val + 1 = n := by
    rw [Fin.val_rev, add_assoc]
    have hi := i.isLt
    have h1 : n - (i.val + 1) + 1 = n - i.val := by
      have := Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)
      have h2 : n - (i.val + 1) = n - i.val - 1 := Nat.sub_sub n i.val 1
      rw [h2, this]
    rw [h1, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  rw [Finset.sum_eq_single i.rev]
  · rw [Finset.sum_eq_single i.rev]
    · rw [if_pos rfl, if_pos hrev_add]
      by_cases hik : i = k
      · subst hik
        have h2 : i.rev.val + i.val + 1 = n := by
          rw [add_comm i.rev.val i.val]; exact hrev_add
        rw [if_pos h2, if_pos rfl]
        have hpow : (-1 : ℂ) ^ (n - 1) * ((-1 : ℂ) ^ i.val * (α i.rev)⁻¹ * (-1 : ℂ) ^ i.rev.val) =
            ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (i.val + i.rev.val)) * (α i.rev)⁻¹ := by
          rw [pow_add]; ring
        rw [hpow, Nat.eq_sub_of_add_eq hrev_add, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · have h2 : ¬ (i.rev.val + k.val + 1 = n) := by
          intro heq
          apply hik
          apply Fin.ext
          have h1' : i.val + (i.rev.val + 1) = n := by rw [← add_assoc]; exact hrev_add
          have h2' : k.val + (i.rev.val + 1) = n := by
            rw [← add_assoc, add_comm k.val i.rev.val]; exact heq
          exact Nat.add_right_cancel (h1'.trans h2'.symm)
        rw [if_neg h2, if_neg hik, mul_zero]
    · intro l _ hl
      rw [if_neg hl]
    · intro hmem
      exact (hmem (Finset.mem_univ i.rev)).elim
  · intro j _ hj
    have hne : ¬ (i.val + j.val + 1 = n) := by
      intro heq
      apply hj
      apply Fin.ext
      have h1 : i.val + j.val = n - 1 := Nat.eq_sub_of_add_eq heq
      have h2 : i.val + i.rev.val = n - 1 := Nat.eq_sub_of_add_eq hrev_add
      exact Nat.add_left_cancel (h1.trans h2.symm)
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ i.rev)).elim

private lemma baseChangeU_split_diag (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    (baseChangeU n (SemidirectProduct.inl (diagGL α hα))).left =
      (diagGL α hα, diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (hα i.rev))) := by
  change (diagGL α hα, unitaryTheta n (diagGL α hα)) = _
  rw [unitaryTheta_diagGL n α hα]

private lemma baseChangeU_inert (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (baseChangeU n ⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩) ^ 2 =
      SemidirectProduct.inl (g * unitaryTheta n g, unitaryTheta n g * g) ∧
    unitaryTheta n (g * unitaryTheta n g) = g⁻¹ * (g * unitaryTheta n g) * g := by
  refine ⟨?_, ?_⟩
  · rw [sq, ← map_mul]
    have hmul : (⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩ : LGroupU n) *
        ⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩ =
        SemidirectProduct.inl (g * unitaryTheta n g) := by
      apply SemidirectProduct.ext
      · change g * unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2)) g = g * unitaryTheta n g
        simp only [unitaryLAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          if_neg (by decide : (1 : ZMod 2) ≠ 0)]
      · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
        decide
    rw [hmul]
    apply SemidirectProduct.ext
    · change (g * unitaryTheta n g, unitaryTheta n (g * unitaryTheta n g)) =
        (g * unitaryTheta n g, unitaryTheta n g * g)
      rw [map_mul, unitaryTheta_involutive_proof n g]
    · rfl
  · rw [map_mul, unitaryTheta_involutive_proof n g, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma det_inert_diag (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    Matrix.det (diagGL α hα * unitaryTheta n (diagGL α hα)).val = 1 := by
  rw [unitaryTheta_diagGL n α hα]
  change Matrix.det (Matrix.diagonal α * Matrix.diagonal (fun i => (α i.rev)⁻¹)) = 1
  rw [Matrix.diagonal_mul_diagonal, Matrix.det_diagonal, Finset.prod_mul_distrib]
  have hrev : (∏ i : Fin n, (α i.rev)⁻¹) = (∏ i : Fin n, α i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Equiv.prod_comp Fin.revPerm (fun i => (α i)⁻¹)
  rw [hrev]
  apply mul_inv_cancel₀
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact hα i

private lemma prod_one_sub_root_mul (d : ℕ) (hd : 0 < d) (z : ℂ) :
    1 - z ^ d = ∏ k : Fin d,
      (1 - (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val * z) := by
  by_cases hz : z = 0
  · subst hz
    simp [zero_pow hd.ne']
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
    have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
    have hpoly : (Polynomial.X ^ d - 1 : Polynomial ℂ) =
        ∏ k : Fin d, (Polynomial.X - Polynomial.C (ζ ^ k.val)) := by
      have hdvd : (∏ k : Fin d, (Polynomial.X - Polynomial.C (ζ ^ k.val))) ∣
          (Polynomial.X ^ d - 1 : Polynomial ℂ) := by
        apply Finset.prod_dvd_of_coprime
        · intro i _ j _ hij
          apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          apply isUnit_iff_ne_zero.mpr
          apply sub_ne_zero.mpr
          intro heq
          apply hij
          apply Fin.ext
          exact hζ.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) heq
        · intro k _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
          rw [← pow_mul, mul_comm k.val d, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      have hmonicP : (Polynomial.X ^ d - 1 : Polynomial ℂ).Monic :=
        Polynomial.monic_X_pow_sub_C 1 hd.ne'
      have hmonicQ : (∏ k : Fin d, (Polynomial.X - Polynomial.C (ζ ^ k.val))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (ζ ^ k.val))
      have hdegP : (Polynomial.X ^ d - 1 : Polynomial ℂ).natDegree = d :=
        Polynomial.natDegree_X_pow_sub_C
      have hdegQ : (∏ k : Fin d, (Polynomial.X - Polynomial.C (ζ ^ k.val))).natDegree = d := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (ζ ^ k.val))]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rcases hdvd with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hr
        exact hmonicP.ne_zero hr
      have hrdeg : r.natDegree = 0 := by
        have hsum := Polynomial.natDegree_mul hmonicQ.ne_zero hr0
        rw [← hr, hdegP, hdegQ] at hsum
        exact Nat.add_left_cancel (hsum.symm.trans (add_zero d).symm)
      have hrlc : r.leadingCoeff = 1 := by
        have hlc := congr_arg Polynomial.leadingCoeff hr
        rw [hmonicP.leadingCoeff, Polynomial.leadingCoeff_mul, hmonicQ.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hr1 : r = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg, Polynomial.leadingCoeff_C] at hrlc
        rw [hrlc, map_one]
      rw [hr, hr1, mul_one]
    have heval := congr_arg (Polynomial.eval z⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul := congr_arg (fun w => z ^ d * w) heval
    have hlhs : z ^ d * (z⁻¹ ^ d - 1) = 1 - z ^ d := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
    have hrhs : z ^ d * ∏ k : Fin d, (z⁻¹ - ζ ^ k.val) =
        ∏ k : Fin d, (1 - ζ ^ k.val * z) := by
      have hzd : z ^ d = ∏ _ : Fin d, z := by simp
      rw [hzd, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z (ζ ^ k.val)]
    rw [hlhs, hrhs] at hmul
    exact hmul

private lemma baseChangeGL_properties (n d : ℕ) (hd : 0 < d) :
    Function.Injective (baseChangeGL n d) ∧
    (∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (x : Multiplicative (ZMod d)),
      SemidirectProduct.rightHom (baseChangeGL n d (g, x)) = x) ∧
    (∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
      (baseChangeGL n d (g, Multiplicative.ofAdd (1 : ZMod d))) ^ d =
        SemidirectProduct.inl (fun _ => g ^ d)) ∧
    (∀ (X : ℂ) (α : Fin n → ℂ),
      Matrix.det (1 - (X ^ d) • (Matrix.diagonal α) ^ d) =
        ∏ k : Fin d,
          Matrix.det (1 - ((Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val * X) •
            Matrix.diagonal α)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q h
    apply Prod.ext
    · have hl := congr_arg (fun y => y.left (0 : ZMod d)) h
      exact hl
    · exact congr_arg SemidirectProduct.right h
  · intro g x
    rfl
  · intro g
    rw [← map_pow]
    have hpow : (g, Multiplicative.ofAdd (1 : ZMod d)) ^ d = (g ^ d, 1) := by
      apply Prod.ext
      · rfl
      · change Multiplicative.ofAdd (1 : ZMod d) ^ d = 1
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
        rfl
    rw [hpow]
    rfl
  · intro X α
    have hdet : ∀ (c : ℂ) (β : Fin n → ℂ),
        Matrix.det (1 - c • Matrix.diagonal β) = ∏ i : Fin n, (1 - c * β i) := by
      intro c β
      have hmat : (1 : Matrix (Fin n) (Fin n) ℂ) - c • Matrix.diagonal β =
          Matrix.diagonal (fun i => 1 - c * β i) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hmat, Matrix.det_diagonal]
    rw [Matrix.diagonal_pow, hdet]
    simp_rw [hdet]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := prod_one_sub_root_mul d hd (X * α i)
    rw [mul_pow] at h1
    simpa only [Pi.pow_apply, mul_assoc] using h1

end OMA.S_mo_310397

theorem OMA.solution : type_of% @OMA.S_mo_310397.main :=
  ⟨OMA.S_mo_310397.baseChangeU_inj_and_rightHom,
    OMA.S_mo_310397.baseChangeU_split_diag,
    OMA.S_mo_310397.baseChangeU_inert,
    OMA.S_mo_310397.det_inert_diag,
    OMA.S_mo_310397.baseChangeGL_properties⟩
