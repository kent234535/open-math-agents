import OMAStatements.S_mo_50729

namespace OMA.S_mo_50729

/-! ## Section 0: Laurent monomials and the hyperoctahedral Weyl group W(C_n) -/

private theorem laurentX_mul {n : ℕ} (i : Fin n) (a b : ℤ) :
    laurentX n i a * laurentX n i b = laurentX n i (a + b) := by
  unfold laurentX
  rw [AddMonoidAlgebra.single_mul_single, Pi.single_add, one_mul]

private theorem laurentX_zero {n : ℕ} (i : Fin n) :
    laurentX n i 0 = 1 := by
  unfold laurentX
  rw [Pi.single_zero]
  rfl

private theorem laurentX_pow {n : ℕ} (i : Fin n) (a : ℤ) (k : ℕ) :
    laurentX n i a ^ k = laurentX n i (k * a) := by
  induction k with
  | zero => simp [laurentX_zero]
  | succ k ih =>
    rw [pow_succ, ih, laurentX_mul]
    congr 1; push_cast; ring

private theorem prod_laurentX_finset {n : ℕ} (s : Finset (Fin n)) (α : Fin n → ℤ) :
    ∏ i ∈ s, laurentX n i (α i) =
      AddMonoidAlgebra.single (fun j => if j ∈ s then α j else 0) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    unfold laurentX
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext j
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja]

private theorem prod_laurentX {n : ℕ} (α : Fin n → ℤ) :
    ∏ i : Fin n, laurentX n i (α i) = AddMonoidAlgebra.single α 1 := by
  rw [prod_laurentX_finset]
  simp

private theorem coeff_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPoly n) (α : Fin n → ℤ) :
    (∑ x ∈ s, f x).coeff α = ∑ x ∈ s, (f x).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, ih]

private def weylMul {n : ℕ} (w₁ w₂ : Hyperoctahedral n) : Hyperoctahedral n :=
  (fun i => xor (w₁.1 i) (w₂.1 (w₁.2.symm i)), w₁.2 * w₂.2)

private def weylInv {n : ℕ} (w : Hyperoctahedral n) : Hyperoctahedral n :=
  (fun i => w.1 (w.2 i), w.2.symm)

private theorem weylActWeight_comp {n : ℕ} (w₁ w₂ : Hyperoctahedral n) (α : Fin n → ℤ) :
    weylActWeight w₁ (weylActWeight w₂ α) = weylActWeight (weylMul w₁ w₂) α := by
  funext i
  simp only [weylActWeight, weylMul]
  have hsymm : (w₁.2 * w₂.2).symm i = w₂.2.symm (w₁.2.symm i) := rfl
  rw [hsymm]
  by_cases h1 : w₁.1 i = true <;> by_cases h2 : w₂.1 (w₁.2.symm i) = true <;> simp [h1, h2]

private theorem weylMul_inv_left {n : ℕ} (w₁ w₂ : Hyperoctahedral n) :
    weylMul (weylInv w₁) (weylMul w₁ w₂) = w₂ := by
  apply Prod.ext
  · funext i
    simp only [weylMul, weylInv, Equiv.symm_symm, Equiv.symm_apply_apply]
    cases w₁.1 (w₁.2 i) <;> cases w₂.1 i <;> rfl
  · ext i; simp [weylMul, weylInv, Equiv.Perm.mul_apply]

private theorem weylMul_inv_right {n : ℕ} (w₁ w₂ : Hyperoctahedral n) :
    weylMul w₁ (weylMul (weylInv w₁) w₂) = w₂ := by
  apply Prod.ext
  · funext i
    simp only [weylMul, weylInv, Equiv.symm_symm, Equiv.apply_symm_apply]
    cases w₁.1 i <;> cases w₂.1 i <;> rfl
  · ext i; simp [weylMul, weylInv, Equiv.Perm.mul_apply]

private def weylMulEquiv {n : ℕ} (w : Hyperoctahedral n) :
    Hyperoctahedral n ≃ Hyperoctahedral n where
  toFun := weylMul w
  invFun := weylMul (weylInv w)
  left_inv := weylMul_inv_left w
  right_inv := weylMul_inv_right w

private theorem weylSign_mul {n : ℕ} (w₁ w₂ : Hyperoctahedral n) :
    weylSign (weylMul w₁ w₂) = weylSign w₁ * weylSign w₂ := by
  unfold weylSign weylMul
  have hprod :
      (∏ i : Fin n, if xor (w₁.1 i) (w₂.1 (w₁.2.symm i)) then (-1 : ℤ) else 1) =
        (∏ i : Fin n, if w₁.1 i then (-1 : ℤ) else 1) *
        (∏ i : Fin n, if w₂.1 i then (-1 : ℤ) else 1) := by
    have hreidx :
        (∏ i : Fin n, if w₂.1 (w₁.2.symm i) then (-1 : ℤ) else 1) =
          ∏ i : Fin n, if w₂.1 i then (-1 : ℤ) else 1 :=
      Equiv.prod_comp w₁.2.symm (fun i => if w₂.1 i then (-1 : ℤ) else 1)
    rw [← hreidx, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases w₁.1 i <;> cases w₂.1 (w₁.2.symm i) <;> norm_num
  rw [hprod, map_mul, Units.val_mul]
  ring

private theorem weylSign_inv {n : ℕ} (w : Hyperoctahedral n) :
    weylSign (weylInv w) = weylSign w := by
  unfold weylSign weylInv
  have hreidx :
      (∏ i : Fin n, if w.1 (w.2 i) then (-1 : ℤ) else 1) =
        ∏ i : Fin n, if w.1 i then (-1 : ℤ) else 1 :=
    Equiv.prod_comp w.2 (fun i => if w.1 i then (-1 : ℤ) else 1)
  dsimp only
  rw [hreidx]
  exact congr_arg (fun u : ℤˣ => (∏ i : Fin n, if w.1 i then (-1 : ℤ) else 1) * (u : ℤ))
    (Equiv.Perm.sign_inv w.2)

private def weylActWeightAddHom {n : ℕ} (w : Hyperoctahedral n) :
    (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun := weylActWeight w
  map_zero' := by
    funext i; simp [weylActWeight]
  map_add' α β := by
    funext i
    simp only [weylActWeight, Pi.add_apply]
    cases w.1 i
    · simp
    · simp; ring

private noncomputable def weylActRingHom {n : ℕ} (w : Hyperoctahedral n) :
    LaurentPoly n →+* LaurentPoly n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (weylActWeightAddHom w)

private theorem weylAct_eq_ringHom {n : ℕ} (w : Hyperoctahedral n) (f : LaurentPoly n) :
    weylAct w f = weylActRingHom w f := rfl

private theorem weylAct_laurentX {n : ℕ} (w : Hyperoctahedral n) (i : Fin n) (k : ℤ) :
    weylAct w (laurentX n i k) = laurentX n (w.2 i) (if w.1 (w.2 i) then -k else k) := by
  unfold weylAct laurentX
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext j
  simp only [weylActWeight]
  by_cases hj : j = w.2 i
  · subst hj
    simp
  · have hj' : w.2.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    simp [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj]

/-! ## Section 1: Restriction of S_{2n}-symmetric polynomials is W(C_n)-invariant -/

private def weylToFun2n {n : ℕ} (w : Hyperoctahedral n) (k : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (w.2 ⟨k.1 / 2, by omega⟩).1 +
    if w.1 (w.2 ⟨k.1 / 2, by omega⟩) then 1 - k.1 % 2 else k.1 % 2, by
    have h := (w.2 ⟨k.1 / 2, by omega⟩).2
    cases w.1 (w.2 ⟨k.1 / 2, by omega⟩) <;> simp <;> omega⟩

private theorem weylToFun2n_div {n : ℕ} (w : Hyperoctahedral n) (k : Fin (2 * n)) :
    (⟨(weylToFun2n w k).1 / 2, by have := (weylToFun2n w k).2; omega⟩ : Fin n) =
      w.2 ⟨k.1 / 2, by omega⟩ := by
  ext
  simp only [weylToFun2n]
  split_ifs <;> omega

private theorem weylToFun2n_mod {n : ℕ} (w : Hyperoctahedral n) (k : Fin (2 * n)) :
    (weylToFun2n w k).1 % 2 =
      if w.1 (w.2 ⟨k.1 / 2, by omega⟩) = true then 1 - k.1 % 2 else k.1 % 2 := by
  simp only [weylToFun2n]
  split_ifs <;> omega

private theorem weylToFun2n_val {n : ℕ} (w : Hyperoctahedral n) (k : Fin (2 * n)) :
    (weylToFun2n w k).1 =
      2 * (w.2 ⟨k.1 / 2, by omega⟩).1 +
        if w.1 (w.2 ⟨k.1 / 2, by omega⟩) = true then 1 - k.1 % 2 else k.1 % 2 := rfl

private theorem weylToFun2n_inv_left {n : ℕ} (w : Hyperoctahedral n) (k : Fin (2 * n)) :
    weylToFun2n (weylInv w) (weylToFun2n w k) = k := by
  ext
  rw [weylToFun2n_val, weylToFun2n_div, weylToFun2n_mod]
  simp only [weylInv, Equiv.symm_apply_apply]
  split_ifs <;> omega

private theorem weylToFun2n_inv_right {n : ℕ} (w : Hyperoctahedral n) (k : Fin (2 * n)) :
    weylToFun2n w (weylToFun2n (weylInv w) k) = k := by
  ext
  rw [weylToFun2n_val, weylToFun2n_div, weylToFun2n_mod]
  simp only [weylInv, Equiv.apply_symm_apply]
  split_ifs <;> omega

private def weylToPerm2n {n : ℕ} (w : Hyperoctahedral n) : Equiv.Perm (Fin (2 * n)) where
  toFun := weylToFun2n w
  invFun := weylToFun2n (weylInv w)
  left_inv := weylToFun2n_inv_left w
  right_inv := weylToFun2n_inv_right w

private theorem weylAct_resGLtoSp {n : ℕ} (w : Hyperoctahedral n)
    (f : MvPolynomial (Fin (2 * n)) ℤ) :
    weylAct w (resGLtoSp n f) = resGLtoSp n (MvPolynomial.rename (weylToPerm2n w) f) := by
  rw [weylAct_eq_ringHom]
  have hcomp :
      (weylActRingHom w).comp (resGLtoSp n) =
        (resGLtoSp n).comp (MvPolynomial.rename (weylToPerm2n w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, resGLtoSp, MvPolynomial.eval₂Hom_X']
      rw [← weylAct_eq_ringHom]
      change weylAct w (if k.1 % 2 = 0 then laurentX n ⟨k.1 / 2, _⟩ 1
          else laurentX n ⟨k.1 / 2, _⟩ (-1)) =
        if (weylToFun2n w k).1 % 2 = 0 then laurentX n ⟨(weylToFun2n w k).1 / 2, _⟩ 1
        else laurentX n ⟨(weylToFun2n w k).1 / 2, _⟩ (-1)
      rw [weylToFun2n_div, weylToFun2n_mod]
      by_cases hk : k.1 % 2 = 0
      · by_cases hb : w.1 (w.2 ⟨k.1 / 2, by omega⟩) = true <;>
          simp [hk, hb, weylAct_laurentX]
      · have hk1 : k.1 % 2 = 1 := by omega
        by_cases hb : w.1 (w.2 ⟨k.1 / 2, by omega⟩) = true <;>
          simp [hk1, hb, weylAct_laurentX]
  exact RingHom.congr_fun hcomp f

private theorem resGLtoSp_isWeylInvariant {n : ℕ} (f : MvPolynomial (Fin (2 * n)) ℤ)
    (hf : f.IsSymmetric) : IsWeylInvariant (resGLtoSp n f) := by
  intro w
  rw [weylAct_resGLtoSp, hf (weylToPerm2n w)]

/-! ## Section 2: Determinant formula, Weyl denominator product, and W(C_n)-alternation -/

private theorem prod_add_bool {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n → R) :
    (∏ i : Fin n, (a i + b i)) =
      ∑ ε : Fin n → Bool, ∏ i : Fin n, if ε i then b i else a i := by
  have h : (∏ i : Fin n, (a i + b i)) =
      ∏ i : Fin n, ∑ t : Bool, (if t then b i else a i) := by
    apply Finset.prod_congr rfl
    intro i _
    simp [add_comm]
  rw [h, Fintype.prod_sum]

private theorem alternator_eq_det {n : ℕ} (ν : Fin n → ℤ) :
    alternator ν =
      Matrix.det (Matrix.of (fun i j : Fin n => laurentX n i (ν j) - laurentX n i (-ν j))) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) •
        ∏ j : Fin n, (laurentX n (σ j) (ν j) - laurentX n (σ j) (-ν j)) =
      ∑ ε : Fin n → Bool,
        weylSign (ε, σ) • AddMonoidAlgebra.single (weylActWeight (ε, σ) ν) 1 := by
    intro σ
    have hreidx :
        (∏ j : Fin n, (laurentX n (σ j) (ν j) - laurentX n (σ j) (-ν j))) =
          ∏ i : Fin n, (laurentX n i (ν (σ.symm i)) +
            (-1 : ℤ) • laurentX n i (-ν (σ.symm i))) := by
      rw [← Equiv.prod_comp σ.symm (fun j => laurentX n (σ j) (ν j) - laurentX n (σ j) (-ν j))]
      apply Finset.prod_congr rfl
      intro i _
      simp [sub_eq_add_neg]
    rw [hreidx, prod_add_bool, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    have hprod :
        (∏ i : Fin n, if ε i then (-1 : ℤ) • laurentX n i (-ν (σ.symm i))
          else laurentX n i (ν (σ.symm i))) =
        (∏ i : Fin n, if ε i then (-1 : ℤ) else 1) •
          AddMonoidAlgebra.single (weylActWeight (ε, σ) ν) 1 := by
      rw [← prod_laurentX (weylActWeight (ε, σ) ν)]
      have hrewrite :
          (∏ i : Fin n, if ε i then (-1 : ℤ) • laurentX n i (-ν (σ.symm i))
            else laurentX n i (ν (σ.symm i))) =
          (∏ i : Fin n, (if ε i then (-1 : ℤ) else 1)) •
            (∏ i : Fin n, laurentX n i (weylActWeight (ε, σ) ν i)) := by
        rw [zsmul_eq_mul, Int.cast_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases hε : ε i <;> simp [weylActWeight, hε]
      rw [hrewrite]
    rw [hprod, smul_smul]
    congr 1
    unfold weylSign
    ring
  simp_rw [Matrix.of_apply, Units.smul_def, hterm]
  unfold alternator
  rw [Fintype.sum_prod_type_right]

private theorem weylAct_alternator {n : ℕ} (ν : Fin n → ℤ) (w : Hyperoctahedral n) :
    weylAct w (alternator ν) = weylSign w • alternator ν := by
  rw [weylAct_eq_ringHom]
  unfold alternator
  rw [map_sum]
  have hterm : ∀ u : Hyperoctahedral n,
      weylActRingHom w (weylSign u • AddMonoidAlgebra.single (weylActWeight u ν) 1) =
        weylSign u • AddMonoidAlgebra.single (weylActWeight (weylMul w u) ν) 1 := by
    intro u
    rw [map_zsmul]
    congr 1
    change weylAct w (AddMonoidAlgebra.single (weylActWeight u ν) 1) = _
    unfold weylAct
    rw [AddMonoidAlgebra.mapDomain_single, weylActWeight_comp]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (weylMulEquiv (weylInv w))
      (fun u => weylSign (weylMul (weylInv w) u) •
        AddMonoidAlgebra.single (weylActWeight u ν) 1)
      (fun u => weylSign u • AddMonoidAlgebra.single (weylActWeight (weylMul w u) ν) 1)]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [weylSign_mul, weylSign_inv, mul_smul]
  · intro u
    simp only [weylMulEquiv, Equiv.coe_fn_mk, weylMul_inv_right]

/-! ### Chebyshev polynomials U_m and generalized monic Vandermonde determinant -/

private noncomputable def chebU : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * chebU (m + 1) - chebU m

private theorem chebU_monic_and_deg (m : ℕ) :
    (chebU m).Monic ∧ (chebU m).natDegree = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hXmul_monic : (Polynomial.X * chebU (k + 1)).Monic :=
        Polynomial.monic_X.mul h1.1
      have hXmul_deg : (Polynomial.X * chebU (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h1.1.ne_zero,
          Polynomial.natDegree_X, h1.2]
        omega
      have hlt : (chebU k).natDegree < (Polynomial.X * chebU (k + 1)).natDegree := by
        omega
      have hdeg : (chebU (k + 2)).natDegree = k + 2 := by
        unfold chebU
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hXmul_deg]
      have hmonic : (chebU (k + 2)).Monic := by
        unfold chebU
        exact hXmul_monic.sub_of_left (Polynomial.degree_lt_degree hlt)
      exact ⟨hmonic, hdeg⟩

private theorem chebU_eval_laurent {n : ℕ} (m : ℕ) (i : Fin n) :
    (laurentX n i 1 - laurentX n i (-1)) *
        Polynomial.aeval (laurentX n i 1 + laurentX n i (-1)) (chebU m) =
      laurentX n i (m + 1 : ℤ) - laurentX n i (-(m + 1 : ℤ)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp [chebU]
    | 1 =>
      simp only [chebU, Polynomial.aeval_X, Nat.cast_one]
      have h11 : laurentX n i 1 * laurentX n i 1 = laurentX n i 2 := laurentX_mul i 1 1
      have h1m : laurentX n i 1 * laurentX n i (-1) = 1 := by
        rw [laurentX_mul]; simpa using laurentX_zero i
      have hm1 : laurentX n i (-1) * laurentX n i 1 = 1 := by
        rw [laurentX_mul]; simpa using laurentX_zero i
      have hmm : laurentX n i (-1) * laurentX n i (-1) = laurentX n i (-2) :=
        laurentX_mul i (-1) (-1)
      calc
        (laurentX n i 1 - laurentX n i (-1)) * (laurentX n i 1 + laurentX n i (-1))
          = laurentX n i 1 * laurentX n i 1 + laurentX n i 1 * laurentX n i (-1) -
            laurentX n i (-1) * laurentX n i 1 - laurentX n i (-1) * laurentX n i (-1) := by ring
        _ = laurentX n i 2 - laurentX n i (-2) := by rw [h11, h1m, hm1, hmm]; ring
        _ = laurentX n i (1 + 1 : ℤ) - laurentX n i (-(1 + 1 : ℤ)) := by norm_num
    | k + 2 =>
      unfold chebU
      rw [map_sub, map_mul, Polynomial.aeval_X, mul_sub]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hlhs :
          (laurentX n i 1 - laurentX n i (-1)) *
            ((laurentX n i 1 + laurentX n i (-1)) *
              Polynomial.aeval (laurentX n i 1 + laurentX n i (-1)) (chebU (k + 1))) =
          (laurentX n i 1 + laurentX n i (-1)) *
            (laurentX n i ((k + 1 : ℕ) + 1 : ℤ) - laurentX n i (-((k + 1 : ℕ) + 1 : ℤ))) := by
        rw [← mul_assoc, mul_comm (laurentX n i 1 - laurentX n i (-1)), mul_assoc, h1]
      rw [hlhs, h0]
      have ha : laurentX n i 1 * laurentX n i ((k + 1 : ℕ) + 1 : ℤ) =
          laurentX n i ((k + 2 : ℕ) + 1 : ℤ) := by
        rw [laurentX_mul]; congr 1; push_cast; ring
      have hb : laurentX n i 1 * laurentX n i (-((k + 1 : ℕ) + 1 : ℤ)) =
          laurentX n i (-(k + 1 : ℤ)) := by
        rw [laurentX_mul]; congr 1
      have hc : laurentX n i (-1) * laurentX n i ((k + 1 : ℕ) + 1 : ℤ) =
          laurentX n i (k + 1 : ℤ) := by
        rw [laurentX_mul]; congr 1; push_cast; ring
      have hd : laurentX n i (-1) * laurentX n i (-((k + 1 : ℕ) + 1 : ℤ)) =
          laurentX n i (-((k + 2 : ℕ) + 1 : ℤ)) := by
        rw [laurentX_mul]; congr 1; push_cast; ring
      calc
        (laurentX n i 1 + laurentX n i (-1)) *
            (laurentX n i ((k + 1 : ℕ) + 1 : ℤ) - laurentX n i (-((k + 1 : ℕ) + 1 : ℤ))) -
            (laurentX n i (k + 1 : ℤ) - laurentX n i (-(k + 1 : ℤ)))
          = laurentX n i 1 * laurentX n i ((k + 1 : ℕ) + 1 : ℤ) -
            laurentX n i 1 * laurentX n i (-((k + 1 : ℕ) + 1 : ℤ)) +
            laurentX n i (-1) * laurentX n i ((k + 1 : ℕ) + 1 : ℤ) -
            laurentX n i (-1) * laurentX n i (-((k + 1 : ℕ) + 1 : ℤ)) -
            (laurentX n i (k + 1 : ℤ) - laurentX n i (-(k + 1 : ℤ))) := by ring
        _ = laurentX n i ((k + 2 : ℕ) + 1 : ℤ) - laurentX n i (-((k + 2 : ℕ) + 1 : ℤ)) := by
            rw [ha, hb, hc, hd]; ring

private theorem chebU_eval_neg {R : Type*} [CommRing R] [Algebra ℤ R] (m : ℕ) (z : R) :
    Polynomial.aeval (-z) (chebU m) = (-1 : R) ^ m * Polynomial.aeval z (chebU m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | k + 2 =>
      unfold chebU
      rw [map_sub, map_mul, Polynomial.aeval_X, map_sub, map_mul, Polynomial.aeval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

private theorem sign_revPerm (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) =
      ∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), (-1 : ℤ) := by
  have hdet_rev :
      (Matrix.vandermonde (fun i : Fin n => (i.1 : ℤ))).submatrix
          (Fin.revPerm (n := n)) id =
        Matrix.vandermonde (fun i : Fin n => ((Fin.rev i).1 : ℤ)) := by
    ext i j; simp [Matrix.vandermonde]
  have h1 :
      ((Matrix.vandermonde (fun i : Fin n => (i.1 : ℤ))).submatrix
          (Fin.revPerm (n := n)) id).det =
        (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
          (Matrix.vandermonde (fun i : Fin n => (i.1 : ℤ))).det := by
    rw [Matrix.det_permute]; simp
  have hmul :
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
        (Matrix.vandermonde (fun i : Fin n => (i.1 : ℤ))).det =
      (∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), (-1 : ℤ)) *
        (Matrix.vandermonde (fun i : Fin n => (i.1 : ℤ))).det := by
    rw [← h1, hdet_rev, Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hIoi : Finset.Ioi i = Finset.univ.filter (fun j : Fin n => i < j) := by
      ext j; simp
    rw [hIoi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.val_rev]
    have hi := i.2
    have hj := j.2
    omega
  have hdet_ne : (Matrix.vandermonde (fun i : Fin n => (i.1 : ℤ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have : (i.1 : ℤ) < (j.1 : ℤ) := Int.ofNat_lt.mpr hij
    omega
  exact mul_right_cancel₀ hdet_ne hmul

private theorem chebU_vandermonde {R : Type*} [CommRing R] [Algebra ℤ R] {n : ℕ} (v : Fin n → R) :
    Matrix.det (Matrix.of (fun i j : Fin n => Polynomial.aeval (v i) (chebU (n - 1 - j.1)))) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (v i - v j) := by
  -- Factor M = (vandermonde v * T).submatrix id Fin.revPerm
  let T : Matrix (Fin n) (Fin n) R :=
    Matrix.of (fun k j : Fin n => ((chebU j.1).coeff k.1 : R))
  have hmul :
      Matrix.of (fun i j : Fin n => Polynomial.aeval (v i) (chebU (n - 1 - j.1))) =
        (Matrix.vandermonde v * T).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.vandermonde_apply,
      Matrix.of_apply, T, Fin.revPerm_apply, Fin.val_rev]
    have hdeg : (chebU (n - (j.1 + 1))).natDegree < n := by
      rw [(chebU_monic_and_deg (n - (j.1 + 1))).2]; omega
    have hsub : n - 1 - j.1 = n - (j.1 + 1) := by omega
    rw [hsub, Polynomial.aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [Algebra.smul_def, mul_comm]
  have hT_ut : T.IsUpperTriangular := by
    intro k j hjk
    simp only [Matrix.of_apply, T]
    have hdeg : (chebU j.1).natDegree < k.1 := by
      rw [(chebU_monic_and_deg j.1).2]; exact hjk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, Int.cast_zero]
  have hT_det : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hT_ut]
    apply Finset.prod_eq_one
    intro j _
    simp only [Matrix.of_apply, T]
    have hm := (chebU_monic_and_deg j.1).1
    have hd := (chebU_monic_and_deg j.1).2
    have hc : (chebU j.1).coeff j.1 = 1 := by
      have hlc : (chebU j.1).coeff (chebU j.1).natDegree = 1 := hm.leadingCoeff
      rwa [hd] at hlc
    rw [hc, Int.cast_one]
  rw [hmul, Matrix.det_permute', Matrix.det_mul, hT_det, mul_one, Matrix.det_vandermonde]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) =
      ∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), (-1 : R) := by
    rw [sign_revPerm]
    push_cast
    rfl
  rw [hsign, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hIoi : Finset.Ioi i = Finset.univ.filter (fun j : Fin n => i < j) := by
    ext j; simp
  rw [hIoi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

private theorem det_mul_row {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.det (Matrix.of (fun i j => c i * M i j)) = (∏ i : Fin n, c i) * M.det := by
  have h : Matrix.of (fun i j => c i * M i j) = Matrix.diagonal c * M := by
    ext i j; simp [Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

private theorem weylDenom_eq_prod (n : ℕ) :
    weylDenom n =
      (∏ i : Fin n, (laurentX n i 1 - laurentX n i (-1))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ((laurentX n i 1 + laurentX n i (-1)) - (laurentX n j 1 + laurentX n j (-1)))) := by
  unfold weylDenom
  rw [alternator_eq_det]
  have hmat :
      Matrix.of (fun i j : Fin n => laurentX n i (rhoC n j) - laurentX n i (-rhoC n j)) =
      Matrix.of (fun i j : Fin n =>
        (laurentX n i 1 - laurentX n i (-1)) *
          Polynomial.aeval (laurentX n i 1 + laurentX n i (-1)) (chebU (n - 1 - j.1))) := by
    ext i j
    simp only [Matrix.of_apply, rhoC]
    rw [chebU_eval_laurent]
    have hnat : ((n - 1 - j.1 : ℕ) : ℤ) + 1 = ((n - j.1 : ℕ) : ℤ) := by
      have hj := j.2
      omega
    rw [hnat]
  rw [hmat]
  exact (det_mul_row (fun i => laurentX n i 1 - laurentX n i (-1))
    (Matrix.of (fun i j => Polynomial.aeval (laurentX n i 1 + laurentX n i (-1)) (chebU (n - 1 - j.1))))).trans
    (by rw [chebU_vandermonde])

/-! ## Section 3: Strict-dominance support and multiplicity / highest-weight extraction -/

private theorem orderIso_fin_eq_refl {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hmono : ∀ i j : Fin n, i < j → σ i < σ j) : σ = 1 := by
  ext i
  have hle : ∀ k : ℕ, ∀ hk : k < n, k ≤ (σ ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp)
      have h3 : (σ ⟨k, by omega⟩).1 < (σ ⟨k + 1, hk⟩).1 := h2
      omega
  have hge : ∀ k : ℕ, ∀ hk : k < n, (σ ⟨k, hk⟩).1 ≤ k := by
    intro k hk
    by_contra hlt
    push Not at hlt
    -- Sum of σ over Fin n equals sum of id over Fin n
    have hsum : (∑ j : Fin n, (σ j).1) = ∑ j : Fin n, j.1 :=
      Equiv.sum_comp σ (fun j : Fin n => j.1)
    have hstrict : (∑ j : Fin n, j.1) < ∑ j : Fin n, (σ j).1 := by
      apply Finset.sum_lt_sum
      · intro j _; exact hle j.1 j.2
      · exact ⟨⟨k, hk⟩, Finset.mem_univ _, hlt⟩
    omega
  exact le_antisymm (hge i.1 i.2) (hle i.1 i.2)

private theorem alternator_coeff_of_strictlyDominant {n : ℕ} (ν ν' : Fin n → ℤ)
    (hν : IsStrictlyDominant ν) (hν' : IsStrictlyDominant ν') :
    (alternator ν).coeff ν' = if ν' = ν then 1 else 0 := by
  unfold alternator
  rw [coeff_finset_sum]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have huniq : ∀ w : Hyperoctahedral n,
      weylActWeight w ν = ν' → w = (fun _ => false, 1) ∧ ν' = ν := by
    intro w hw
    have hbool : w.1 = fun _ => false := by
      funext i
      by_contra hne
      have ht : w.1 i = true := by cases h : w.1 i <;> simp_all
      have hi := congr_fun hw i
      simp only [weylActWeight, ht, ↓reduceIte] at hi
      have hpos1 := hν.1 (w.2.symm i)
      have hpos2 := hν'.1 i
      omega
    have hperm : w.2.symm = 1 := by
      apply orderIso_fin_eq_refl
      intro i j hij
      have hi := congr_fun hw i
      have hj := congr_fun hw j
      simp only [weylActWeight, hbool, Bool.false_eq_true, ↓reduceIte] at hi hj
      have hlt : ν (w.2.symm j) < ν (w.2.symm i) := by rw [hi, hj]; exact hν'.2 i j hij
      by_contra hnot
      have hge : w.2.symm j ≤ w.2.symm i := le_of_not_gt hnot
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact absurd (w.2.symm.injective heq) (ne_of_gt hij)
      · exact absurd hlt (not_lt_of_gt (hν.2 _ _ hgt))
    have h2 : w.2 = 1 := by
      apply Equiv.ext
      intro i
      have hi := Equiv.congr_fun hperm (w.2 i)
      simpa using hi.symm
    have hw_eq : w = (fun _ => false, 1) := Prod.ext hbool h2
    refine ⟨hw_eq, ?_⟩
    rw [← hw, hw_eq]
    have h1symm : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl
    funext i; simp [weylActWeight, h1symm]
  by_cases heq : ν' = ν
  · subst heq
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (fun _ => false, (1 : Equiv.Perm (Fin n)))]
    · have hact : weylActWeight (fun _ => false, (1 : Equiv.Perm (Fin n))) ν' = ν' := by
        have h1symm : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl
        funext i; simp [weylActWeight, h1symm]
      have hs : weylSign (fun _ => false, (1 : Equiv.Perm (Fin n))) = 1 := by
        simp [weylSign]
      simp [hact, hs]
    · intro w _ hne
      have hne_act : weylActWeight w ν' ≠ ν' := fun h => hne (huniq w h).1
      simp [hne_act]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [if_neg heq]
    apply Finset.sum_eq_zero
    intro w _
    have hne_act : weylActWeight w ν ≠ ν' := fun h => heq (huniq w h).2
    simp [hne_act]

private theorem isStrictlyDominant_add_rhoC {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominant μ) :
    IsStrictlyDominant (μ + rhoC n) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, rhoC]
    have h1 := hμ.1 i
    have h2 := i.2
    omega
  · intro i j hij
    simp only [Pi.add_apply, rhoC]
    have h1 := hμ.2 i j hij
    have hi := i.2
    have hj := j.2
    have hlt : i.1 < j.1 := hij
    omega

private theorem multiplicity_and_summand_count {n : ℕ}
    (S : Finset (Fin n → ℤ)) (m : (Fin n → ℤ) → ℤ) (χ : LaurentPoly n)
    (hS : ∀ μ ∈ S, IsDominant μ)
    (hχ : weylDenom n * χ = ∑ μ ∈ S, m μ • alternator (μ + rhoC n)) :
    (∀ μ : Fin n → ℤ, IsDominant μ →
      (weylDenom n * χ).coeff (μ + rhoC n) = if μ ∈ S then m μ else 0) ∧
    (∑ μ ∈ S, m μ) =
      ∑ ν ∈ (weylDenom n * χ).coeff.support.filter IsStrictlyDominant,
        (weylDenom n * χ).coeff ν := by
  have hmult : ∀ μ : Fin n → ℤ, IsDominant μ →
      (weylDenom n * χ).coeff (μ + rhoC n) = if μ ∈ S then m μ else 0 := by
    intro μ hμ
    rw [hχ, coeff_finset_sum]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hcongr :
        (∑ x ∈ S, m x * (alternator (x + rhoC n)).coeff (μ + rhoC n)) =
          ∑ x ∈ S, if μ = x then m x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [alternator_coeff_of_strictlyDominant (x + rhoC n) (μ + rhoC n)
        (isStrictlyDominant_add_rhoC (hS x hx)) (isStrictlyDominant_add_rhoC hμ)]
      by_cases h : μ = x
      · subst h; simp
      · have h' : μ + rhoC n ≠ x + rhoC n := fun heq => h (add_right_cancel heq)
        simp [h, h']
    rw [hcongr, Finset.sum_ite_eq]
  refine ⟨hmult, ?_⟩
  -- Every strictly dominant ν in support(Δ * χ) is of the form μ + rhoC n for some μ ∈ S
  have hsub :
      (weylDenom n * χ).coeff.support.filter IsStrictlyDominant ⊆
        S.image (fun μ => μ + rhoC n) := by
    intro ν hν
    rw [Finset.mem_filter, Finsupp.mem_support_iff] at hν
    rcases hν with ⟨hne, hsd⟩
    rw [hχ, coeff_finset_sum] at hne
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hne
    have hex : ∃ μ ∈ S, m μ * (alternator (μ + rhoC n)).coeff ν ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨μ, hμS, hμne⟩
    have hcoeff_ne : (alternator (μ + rhoC n)).coeff ν ≠ 0 := right_ne_zero_of_mul hμne
    rw [alternator_coeff_of_strictlyDominant (μ + rhoC n) ν
      (isStrictlyDominant_add_rhoC (hS μ hμS)) hsd] at hcoeff_ne
    have hν_eq : ν = μ + rhoC n := by
      by_contra hne'
      simp [hne'] at hcoeff_ne
    exact Finset.mem_image.mpr ⟨μ, hμS, hν_eq.symm⟩
  have hsum_eq :
      ∑ ν ∈ (weylDenom n * χ).coeff.support.filter IsStrictlyDominant,
        (weylDenom n * χ).coeff ν =
      ∑ ν ∈ S.image (fun μ => μ + rhoC n), (weylDenom n * χ).coeff ν := by
    apply Finset.sum_subset hsub
    intro ν hν hnot
    rcases Finset.mem_image.mp hν with ⟨μ, hμS, rfl⟩
    have hsd : IsStrictlyDominant (μ + rhoC n) := isStrictlyDominant_add_rhoC (hS μ hμS)
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hsd⟩)
  rw [hsum_eq, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  symm
  apply Finset.sum_congr rfl
  intro μ hμS
  rw [hmult μ (hS μ hμS), if_pos hμS]

/-! ## Section 4: Exterior power branching \Lambda^k(C^{2n}) -> sp_{2n} -/

private def snocZeroAddHom (n : ℕ) : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun α := Fin.snoc α 0
  map_zero' := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  map_add' α β := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private noncomputable def embedLast (n : ℕ) : LaurentPoly n →+* LaurentPoly (n + 1) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (snocZeroAddHom n)

private theorem embedLast_laurentX (n : ℕ) (i : Fin n) (k : ℤ) :
    embedLast n (laurentX n i k) = laurentX (n + 1) i.castSucc k := by
  unfold embedLast laurentX
  change AddMonoidAlgebra.mapDomain (fun α : Fin n → ℤ => Fin.snoc (α := fun _ => ℤ) α 0)
    (AddMonoidAlgebra.single (Pi.single i k) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro m
    simp only [Fin.snoc_castSucc]
    by_cases h : m = i
    · subst h; simp
    · have h' : m.castSucc ≠ i.castSucc := fun heq => h (Fin.castSucc_injective n heq)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private theorem embedLast_mul_last {n : ℕ} (f : LaurentPoly n) (e : ℤ) :
    embedLast n f * laurentX (n + 1) (Fin.last n) e =
      AddMonoidAlgebra.mapDomain (fun β : Fin n → ℤ => Fin.snoc (α := fun _ => ℤ) β e) f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of β =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    have h1 : embedLast n (AddMonoidAlgebra.single β (1 : ℤ)) =
        AddMonoidAlgebra.single (Fin.snoc (α := fun _ => ℤ) β 0) (1 : ℤ) := by
      unfold embedLast
      exact AddMonoidAlgebra.mapDomain_single
    rw [h1]
    unfold laurentX
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.mapDomain_single, mul_one]
    congr 1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro m; simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, add_mul, ih₁, ih₂, AddMonoidAlgebra.mapDomain_add]
  | smul r f ih =>
    rw [map_zsmul, smul_mul_assoc, ih]
    apply AddMonoidAlgebra.coeff_injective
    exact (Finsupp.mapDomain_smul r f.coeff).symm

private theorem embedLast_coeff_snoc {n : ℕ} (f : LaurentPoly n) (α : Fin n → ℤ) (e : ℤ) :
    (embedLast n f * laurentX (n + 1) (Fin.last n) e).coeff (Fin.snoc (α := fun _ => ℤ) α e) = f.coeff α := by
  rw [embedLast_mul_last]
  have hinj : Function.Injective (fun β : Fin n → ℤ => Fin.snoc (α := fun _ => ℤ) β e) := by
    intro β₁ β₂ h
    funext i
    have hi := congr_fun h i.castSucc
    simpa using hi
  exact Finsupp.mapDomain_apply hinj f.coeff α

private theorem embedLast_coeff_snoc_ne {n : ℕ} (f : LaurentPoly n) (α : Fin n → ℤ)
    {e₁ e₂ : ℤ} (hne : e₁ ≠ e₂) :
    (embedLast n f * laurentX (n + 1) (Fin.last n) e₁).coeff (Fin.snoc (α := fun _ => ℤ) α e₂) = 0 := by
  rw [embedLast_mul_last]
  have hnotin : Fin.snoc (α := fun _ => ℤ) α e₂ ∉
      Set.range (fun β : Fin n → ℤ => Fin.snoc (α := fun _ => ℤ) β e₁) := by
    rintro ⟨β, hβ⟩
    have hlast := congr_fun hβ (Fin.last n)
    simp only [Fin.snoc_last] at hlast
    exact hne hlast
  exact Finsupp.mapDomain_of_notMem_range f.coeff (Fin.snoc (α := fun _ => ℤ) α e₂) hnotin

private theorem prod_add_esymm {R : Type*} [CommRing R] {m : ℕ} (z : Fin m → R) (t : R) :
    (∏ i : Fin m, (1 + t * z i)) =
      ∑ k ∈ Finset.range (m + 1),
        t ^ k * MvPolynomial.eval₂ (Int.castRingHom R) z (MvPolynomial.esymm (Fin m) ℤ k) := by
  have hcomm : (∏ i : Fin m, (1 + t * z i)) = ∏ i : Fin m, (t * z i + 1) := by
    apply Finset.prod_congr rfl; intro i _; ring
  rw [hcomm, Finset.prod_add]
  have hpow :
      (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ i ∈ s, (t * z i)) * ∏ _i ∈ Finset.univ \ s, (1 : R)) =
      ∑ k ∈ Finset.range (m + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          t ^ k * ∏ i ∈ s, z i := by
    have hsplit : (Finset.univ : Finset (Fin m)).powerset =
        (Finset.range (m + 1)).biUnion (fun k => (Finset.univ : Finset (Fin m)).powersetCard k) := by
      ext s
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      refine ⟨s.card, ?_, trivial, rfl⟩
      have := Finset.card_le_univ s
      rw [Fintype.card_fin] at this
      omega
    rw [hsplit, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
        (Finset.mem_powersetCard.mp hs).2]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [hpow]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  congr 1
  change _ = MvPolynomial.eval₂Hom (Int.castRingHom R) z (MvPolynomial.esymm (Fin m) ℤ k)
  rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]
  have hsum :
      (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ s, z i) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        MvPolynomial.eval₂Hom (Int.castRingHom R) z (∏ i ∈ s, MvPolynomial.X i) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp
  rw [hsum, Finset.sum_subtype (Finset.univ.powersetCard k)
    (p := fun s : Finset (Fin m) => s.card = k)
    (fun s => by simp [Finset.mem_powersetCard])]

private theorem resGLtoSp_esymm_gen (n : ℕ) :
    (∏ i : Fin n,
      (embedLast n (laurentX n i 1 + laurentX n i (-1)) +
        laurentX (n + 1) (Fin.last n) 1 + laurentX (n + 1) (Fin.last n) (-1))) =
    laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
      ∑ k ∈ Finset.range (2 * n + 1),
        laurentX (n + 1) (Fin.last n) (k : ℤ) *
          embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k)) := by
  let t : LaurentPoly (n + 1) := laurentX (n + 1) (Fin.last n) 1
  let ti : LaurentPoly (n + 1) := laurentX (n + 1) (Fin.last n) (-1)
  have hti : t * ti = 1 := by
    change laurentX (n + 1) (Fin.last n) 1 * laurentX (n + 1) (Fin.last n) (-1) = 1
    rw [laurentX_mul]; simpa using laurentX_zero (Fin.last n)
  have hfactor : ∀ i : Fin n,
      embedLast n (laurentX n i 1 + laurentX n i (-1)) + t + ti =
        ti * ((1 + t * embedLast n (laurentX n i 1)) *
              (1 + t * embedLast n (laurentX n i (-1)))) := by
    intro i
    have hx : embedLast n (laurentX n i 1) * embedLast n (laurentX n i (-1)) = 1 := by
      rw [← map_mul, laurentX_mul]
      have : (1 : ℤ) + (-1 : ℤ) = 0 := by norm_num
      rw [this, laurentX_zero, map_one]
    calc
      embedLast n (laurentX n i 1 + laurentX n i (-1)) + t + ti
        = (embedLast n (laurentX n i 1) + embedLast n (laurentX n i (-1))) * (t * ti) +
          t * (t * ti) + ti * 1 := by rw [map_add, hti]; ring
      _ = ti * (1 + t * (embedLast n (laurentX n i 1) + embedLast n (laurentX n i (-1))) +
          t * t * (embedLast n (laurentX n i 1) * embedLast n (laurentX n i (-1)))) := by
            rw [hx]; ring
      _ = ti * ((1 + t * embedLast n (laurentX n i 1)) *
            (1 + t * embedLast n (laurentX n i (-1)))) := by ring
  have hprod :
      (∏ i : Fin n, (embedLast n (laurentX n i 1 + laurentX n i (-1)) + t + ti)) =
      ti ^ n * ∏ k : Fin (2 * n),
        (1 + t * embedLast n (resGLtoSp n (MvPolynomial.X k))) := by
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    -- Pair up Fin (2 * n) into even and odd indices
    let e2 : Fin n × Fin 2 ≃ Fin (2 * n) :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨i, r⟩ => by
          ext <;> simp <;> omega
        right_inv := fun k => by
          ext; simp; omega }
    rw [← Equiv.prod_comp e2 (fun k => 1 + t * embedLast n (resGLtoSp n (MvPolynomial.X k)))]
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_two]
    have hd1 : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simp [e2, resGLtoSp, hd1]
  rw [hprod]
  have hti_pow : ti ^ n = laurentX (n + 1) (Fin.last n) (-(n : ℤ)) := by
    change laurentX (n + 1) (Fin.last n) (-1) ^ n = _
    rw [laurentX_pow]; congr 1; ring
  rw [hti_pow]
  congr 1
  rw [prod_add_esymm (z := fun k : Fin (2 * n) => embedLast n (resGLtoSp n (MvPolynomial.X k))) t]
  apply Finset.sum_congr rfl
  intro k _
  have ht_pow : t ^ k = laurentX (n + 1) (Fin.last n) (k : ℤ) := by
    change laurentX (n + 1) (Fin.last n) 1 ^ k = _
    rw [laurentX_pow]; congr 1; ring
  rw [ht_pow]
  congr 1
  have hhom :
      MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPoly (n + 1)))
        (fun k : Fin (2 * n) => embedLast n (resGLtoSp n (MvPolynomial.X k))) =
      (embedLast n).comp (resGLtoSp n) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro k; simp
  exact RingHom.congr_fun hhom (MvPolynomial.esymm (Fin (2 * n)) ℤ k)

private theorem exterior_fundamental_diff (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    weylDenom n *
        (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) -
          if 2 ≤ k then resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ (k - 2)) else 0) =
      alternator (fundWeight n k + rhoC n) := by
  let t : LaurentPoly (n + 1) := laurentX (n + 1) (Fin.last n) 1
  let ti : LaurentPoly (n + 1) := laurentX (n + 1) (Fin.last n) (-1)
  let v : Fin (n + 1) → LaurentPoly (n + 1) :=
    Fin.snoc (fun i : Fin n => embedLast n (laurentX n i 1 + laurentX n i (-1))) (-(t + ti))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentPoly (n + 1)) :=
    Matrix.of (fun i j : Fin (n + 1) => Polynomial.aeval (v i) (chebU (n - j.1)))
  -- Compute M.det via chebU_vandermonde
  have hM_rhs :
      (t - ti) * (∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) * M.det =
        embedLast n (weylDenom n) * (t - ti) *
          laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
          ∑ r ∈ Finset.range (2 * n + 1),
            laurentX (n + 1) (Fin.last n) (r : ℤ) *
              embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) := by
    have hM_det : M.det =
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j), (v i - v j) :=
      chebU_vandermonde v
    rw [hM_det]
    -- Split the double product over Fin (n + 1) into i < j < n and i < n, j = last n
    have hsplit :
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j), (v i - v j)) =
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          embedLast n ((laurentX n i 1 + laurentX n i (-1)) -
            (laurentX n j 1 + laurentX n j (-1)))) *
        (∏ i : Fin n,
          (embedLast n (laurentX n i 1 + laurentX n i (-1)) + t + ti)) := by
      rw [Fin.prod_univ_castSucc]
      have hlast_empty :
          Finset.univ.filter (fun j : Fin (n + 1) => Fin.last n < j) = ∅ := by
        ext j; simp [not_lt_of_ge (Fin.le_last j)]
      rw [hlast_empty, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hfilt :
          Finset.univ.filter (fun j : Fin (n + 1) => i.castSucc < j) =
            insert (Fin.last n)
              ((Finset.univ.filter (fun j : Fin n => i < j)).image Fin.castSucc) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.castSucc_lt_last]
        · intro m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.castSucc_lt_castSucc_iff]
          constructor
          · intro h; right; exact ⟨m, h, rfl⟩
          · rintro (h | ⟨m', hm', heq⟩)
            · exact absurd h (Fin.castSucc_ne_last m)
            · rw [← Fin.castSucc_injective n heq]; exact hm'
      have hnotmem :
          Fin.last n ∉ (Finset.univ.filter (fun j : Fin n => i < j)).image Fin.castSucc := by
        simp [Fin.castSucc_ne_last]
      rw [hfilt, Finset.prod_insert hnotmem,
        Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective n h)]
      rw [mul_comm]
      congr 1
      · apply Finset.prod_congr rfl
        intro j _
        simp only [v, Fin.snoc_castSucc, map_sub]
      · simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
        ring
    rw [hsplit, resGLtoSp_esymm_gen]
    have hdenom :
        (∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            embedLast n ((laurentX n i 1 + laurentX n i (-1)) -
              (laurentX n j 1 + laurentX n j (-1)))) =
        embedLast n (weylDenom n) := by
      rw [weylDenom_eq_prod, map_mul, map_prod]
      congr 1
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_prod]
    calc
      (t - ti) * (∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) *
          ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            embedLast n ((laurentX n i 1 + laurentX n i (-1)) -
              (laurentX n j 1 + laurentX n j (-1)))) *
          (laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
            ∑ r ∈ Finset.range (2 * n + 1),
              laurentX (n + 1) (Fin.last n) (r : ℤ) *
                embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r))))
        = ((∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              embedLast n ((laurentX n i 1 + laurentX n i (-1)) -
                (laurentX n j 1 + laurentX n j (-1))))) *
          (t - ti) * laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
          ∑ r ∈ Finset.range (2 * n + 1),
            laurentX (n + 1) (Fin.last n) (r : ℤ) *
              embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) := by ring
      _ = _ := by rw [hdenom]
  -- Compute M.det via cofactor expansion along row Fin.last n
  have hM_lhs :
      (t - ti) * (∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) * M.det =
        ∑ j : Fin (n + 1),
          (laurentX (n + 1) (Fin.last n) ((n - j.1 + 1 : ℕ) : ℤ) -
            laurentX (n + 1) (Fin.last n) (-((n - j.1 + 1 : ℕ) : ℤ))) *
          embedLast n (alternator (fundWeight n j.1 + rhoC n)) := by
    rw [Matrix.det_succ_row M (Fin.last n), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    -- Entry (Fin.last n, j) times (t - ti)
    have hentry :
        (t - ti) * M (Fin.last n) j =
          (-1 : LaurentPoly (n + 1)) ^ (n - j.1) *
            (laurentX (n + 1) (Fin.last n) ((n - j.1 + 1 : ℕ) : ℤ) -
              laurentX (n + 1) (Fin.last n) (-((n - j.1 + 1 : ℕ) : ℤ))) := by
      simp only [M, Matrix.of_apply, v, Fin.snoc_last]
      rw [chebU_eval_neg (n - j.1) (t + ti), ← mul_assoc, mul_comm (t - ti), mul_assoc]
      congr 1
      have hcheb := chebU_eval_laurent (n := n + 1) (n - j.1) (Fin.last n)
      simpa [t, ti, Nat.cast_add, Nat.cast_one] using hcheb
    -- Cofactor times prod (x_i - x_i⁻¹) equals embedLast (alternator (fundWeight n j + rhoC n))
    have hcof :
        (∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) *
          (M.submatrix (Fin.last n).succAbove j.succAbove).det =
        embedLast n (alternator (fundWeight n j.1 + rhoC n)) := by
      rw [← det_mul_row, alternator_eq_det, RingHom.map_det]
      congr 1
      ext i m
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.succAbove_last, M, v,
        Fin.snoc_castSucc, RingHom.mapMatrix_apply, Matrix.map_apply, map_sub]
      rw [embedLast_laurentX, embedLast_laurentX, embedLast_laurentX, embedLast_laurentX,
        map_add, embedLast_laurentX, embedLast_laurentX]
      rw [chebU_eval_laurent]
      have hexp :
          ((n - (j.succAbove m).1 : ℕ) : ℤ) + 1 = (fundWeight n j.1 + rhoC n) m := by
        simp only [Pi.add_apply, fundWeight, rhoC]
        by_cases hm : m.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt j m hm]
          have h1 : m.1 < j.1 := hm
          have h2 := m.2
          simp only [h1, ↓reduceIte, Fin.val_castSucc]
          omega
        · have hle : j ≤ m.castSucc := le_of_not_gt hm
          rw [Fin.succAbove_of_le_castSucc j m hle]
          have h1 : ¬ m.1 < j.1 := by
            intro hlt; exact hm hlt
          have h2 := m.2
          simp only [h1, ↓reduceIte, Fin.val_succ]
          omega
      rw [hexp]
    have hsign_cancel :
        (-1 : LaurentPoly (n + 1)) ^ ((Fin.last n).1 + j.1) *
          (-1 : LaurentPoly (n + 1)) ^ (n - j.1) = 1 := by
      rw [← pow_add]
      have heven : (Fin.last n).1 + j.1 + (n - j.1) = 2 * n := by
        simp only [Fin.val_last]; have := j.2; omega
      rw [heven, pow_mul]
      norm_num
    calc
      (t - ti) * (∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) *
          ((-1 : LaurentPoly (n + 1)) ^ ((Fin.last n).1 + j.1) *
            M (Fin.last n) j * (M.submatrix (Fin.last n).succAbove j.succAbove).det)
        = (-1 : LaurentPoly (n + 1)) ^ ((Fin.last n).1 + j.1) *
            ((t - ti) * M (Fin.last n) j) *
            ((∏ i : Fin n, embedLast n (laurentX n i 1 - laurentX n i (-1))) *
              (M.submatrix (Fin.last n).succAbove j.succAbove).det) := by ring
      _ = ((-1 : LaurentPoly (n + 1)) ^ ((Fin.last n).1 + j.1) *
            (-1 : LaurentPoly (n + 1)) ^ (n - j.1)) *
          (laurentX (n + 1) (Fin.last n) ((n - j.1 + 1 : ℕ) : ℤ) -
            laurentX (n + 1) (Fin.last n) (-((n - j.1 + 1 : ℕ) : ℤ))) *
          embedLast n (alternator (fundWeight n j.1 + rhoC n)) := by
            rw [hentry, hcof]; ring
      _ = _ := by rw [hsign_cancel, one_mul]
  -- Equate LHS and RHS and extract the coefficient of t^{k - n - 1} at every α : Fin n → ℤ!
  have heq_both := hM_lhs.symm.trans hM_rhs
  apply AddMonoidAlgebra.coeff_injective
  ext α
  have hcoeff := congr_arg (fun F : LaurentPoly (n + 1) => F.coeff (Fin.snoc α ((k : ℤ) - n - 1)))
    heq_both
  -- Evaluate LHS coefficient at Fin.snoc α (k - n - 1)
  have hlhs_coeff :
      (∑ j : Fin (n + 1),
        (laurentX (n + 1) (Fin.last n) ((n - j.1 + 1 : ℕ) : ℤ) -
          laurentX (n + 1) (Fin.last n) (-((n - j.1 + 1 : ℕ) : ℤ))) *
        embedLast n (alternator (fundWeight n j.1 + rhoC n))).coeff
        (Fin.snoc α ((k : ℤ) - n - 1)) =
      -(alternator (fundWeight n k + rhoC n)).coeff α := by
    rw [coeff_finset_sum]
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        mul_comm (laurentX _ _ _), mul_comm (laurentX _ _ _)]
      have hne1 : ((n - k + 1 : ℕ) : ℤ) ≠ (k : ℤ) - n - 1 := by omega
      have heq2 : -((n - k + 1 : ℕ) : ℤ) = (k : ℤ) - n - 1 := by omega
      rw [embedLast_coeff_snoc_ne _ _ hne1, heq2, embedLast_coeff_snoc, zero_sub]
    · intro j _ hne
      rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        mul_comm (laurentX _ _ _), mul_comm (laurentX _ _ _)]
      have hj_ne : j.1 ≠ k := fun h => hne (Fin.ext h)
      have hne1 : ((n - j.1 + 1 : ℕ) : ℤ) ≠ (k : ℤ) - n - 1 := by omega
      have hne2 : -((n - j.1 + 1 : ℕ) : ℤ) ≠ (k : ℤ) - n - 1 := by
        have := j.2; omega
      rw [embedLast_coeff_snoc_ne _ _ hne1, embedLast_coeff_snoc_ne _ _ hne2, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Evaluate RHS coefficient at Fin.snoc α (k - n - 1)
  have hrhs_coeff :
      (embedLast n (weylDenom n) * (t - ti) *
        laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
        ∑ r ∈ Finset.range (2 * n + 1),
          laurentX (n + 1) (Fin.last n) (r : ℤ) *
            embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r))).coeff
        (Fin.snoc α ((k : ℤ) - n - 1)) =
      -(weylDenom n *
        (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) -
          if 2 ≤ k then resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ (k - 2)) else 0)).coeff α := by
    have hexpand :
        embedLast n (weylDenom n) * (t - ti) *
          laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
          ∑ r ∈ Finset.range (2 * n + 1),
            laurentX (n + 1) (Fin.last n) (r : ℤ) *
              embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) =
        ∑ r ∈ Finset.range (2 * n + 1),
          (embedLast n (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
              laurentX (n + 1) (Fin.last n) ((r : ℤ) - n + 1) -
           embedLast n (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
              laurentX (n + 1) (Fin.last n) ((r : ℤ) - n - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have h1 : t * laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
          laurentX (n + 1) (Fin.last n) (r : ℤ) =
          laurentX (n + 1) (Fin.last n) ((r : ℤ) - n + 1) := by
        change laurentX (n + 1) (Fin.last n) 1 * _ * _ = _
        rw [laurentX_mul, laurentX_mul]; congr 1; ring
      have h2 : ti * laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
          laurentX (n + 1) (Fin.last n) (r : ℤ) =
          laurentX (n + 1) (Fin.last n) ((r : ℤ) - n - 1) := by
        change laurentX (n + 1) (Fin.last n) (-1) * _ * _ = _
        rw [laurentX_mul, laurentX_mul]; congr 1; ring
      rw [map_mul]
      calc
        embedLast n (weylDenom n) * (t - ti) * laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
            (laurentX (n + 1) (Fin.last n) (r : ℤ) *
              embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)))
          = embedLast n (weylDenom n) *
              embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
              (t * laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
                laurentX (n + 1) (Fin.last n) (r : ℤ)) -
            embedLast n (weylDenom n) *
              embedLast n (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
              (ti * laurentX (n + 1) (Fin.last n) (-(n : ℤ)) *
                laurentX (n + 1) (Fin.last n) (r : ℤ)) := by ring
        _ = _ := by rw [h1, h2]
    rw [hexpand, coeff_finset_sum]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    rw [Finset.sum_sub_distrib]
    have hsum1 :
        (∑ r ∈ Finset.range (2 * n + 1),
          (embedLast n (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
            laurentX (n + 1) (Fin.last n) ((r : ℤ) - n + 1)).coeff
            (Fin.snoc α ((k : ℤ) - n - 1))) =
        (if 2 ≤ k then
          (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ (k - 2))).coeff α
        else 0) := by
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2]
        rw [Finset.sum_eq_single (k - 2)]
        · have heq1 : ((k - 2 : ℕ) : ℤ) - n + 1 = (k : ℤ) - n - 1 := by omega
          rw [heq1, embedLast_coeff_snoc]
        · intro r _ hne
          have hne1 : (r : ℤ) - n + 1 ≠ (k : ℤ) - n - 1 := by omega
          exact embedLast_coeff_snoc_ne _ _ hne1
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hk2]
        apply Finset.sum_eq_zero
        intro r _
        have hne1 : (r : ℤ) - n + 1 ≠ (k : ℤ) - n - 1 := by omega
        exact embedLast_coeff_snoc_ne _ _ hne1
    have hsum2 :
        (∑ r ∈ Finset.range (2 * n + 1),
          (embedLast n (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
            laurentX (n + 1) (Fin.last n) ((r : ℤ) - n - 1)).coeff
            (Fin.snoc α ((k : ℤ) - n - 1))) =
        (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k)).coeff α := by
      rw [Finset.sum_eq_single k]
      · exact embedLast_coeff_snoc _ _ _
      · intro r _ hne
        have hne1 : (r : ℤ) - n - 1 ≠ (k : ℤ) - n - 1 := by omega
        exact embedLast_coeff_snoc_ne _ _ hne1
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum1, hsum2, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    split_ifs with hk2
    · ring
    · simp
  rw [hlhs_coeff, hrhs_coeff] at hcoeff
  omega

private theorem exterior_branching (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) =
      ∑ j ∈ Finset.range (k / 2 + 1), alternator (fundWeight n (k - 2 * j) + rhoC n) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hdiff := exterior_fundamental_diff n k hn hk
    by_cases hk2 : 2 ≤ k
    · simp only [hk2, ↓reduceIte, mul_sub] at hdiff
      have hprev := ih (k - 2) (by omega) (by omega)
      have h1 : weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) =
          alternator (fundWeight n k + rhoC n) +
            weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ (k - 2)) := by
        rw [← hdiff]; ring
      rw [h1, hprev]
      have hdiv : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
      conv_rhs => rw [hdiv, Finset.sum_range_succ', add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hsub : k - 2 - 2 * j = k - 2 * (j + 1) := by omega
      rw [hsub]
    · simp only [hk2, ↓reduceIte, sub_zero] at hdiff
      have hdiv : k / 2 + 1 = 1 := by omega
      rw [hdiv, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero, hdiff]

private theorem isDominant_fundWeight (n r : ℕ) : IsDominant (fundWeight n r) := by
  refine ⟨?_, ?_⟩
  · intro i; unfold fundWeight; split_ifs <;> omega
  · intro i j hij
    unfold fundWeight
    have hlt : i.1 < j.1 := hij
    split_ifs <;> omega

private theorem exterior_hw_dim (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    (∑ ν ∈ (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k)).coeff.support.filter
        IsStrictlyDominant,
      (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k)).coeff ν) =
      ((k / 2 + 1 : ℕ) : ℤ) := by
  let S : Finset (Fin n → ℤ) :=
    (Finset.range (k / 2 + 1)).image (fun j => fundWeight n (k - 2 * j))
  have hinj : Set.InjOn (fun j => fundWeight n (k - 2 * j)) (Finset.range (k / 2 + 1)) := by
    intro a ha b hb hab
    have ha' : a < k / 2 + 1 := Finset.mem_range.mp ha
    have hb' : b < k / 2 + 1 := Finset.mem_range.mp hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm hb' ha' (Ne.symm hne) (by omega)
    have hidx : k - 2 * b < n := by omega
    have hval := congr_fun hab ⟨k - 2 * b, hidx⟩
    simp only [fundWeight] at hval
    have h1 : k - 2 * b < k - 2 * a := by omega
    simp [h1] at hval
  have hS_dom : ∀ μ ∈ S, IsDominant μ := by
    intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨j, _, rfl⟩
    exact isDominant_fundWeight n (k - 2 * j)
  have hχ :
      weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) =
        ∑ μ ∈ S, (1 : ℤ) • alternator (μ + rhoC n) := by
    rw [exterior_branching n k hn hk, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hcount := (multiplicity_and_summand_count S (fun _ => 1) _ hS_dom hχ).2
  rw [← hcount, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_image_of_injOn hinj, Finset.card_range]

/-! ## Section 5: Irreducibility of symmetric powers Sym^k(C^{2n}) under gl_{2n} -> sp_{2n} -/

private theorem esymm_zero_mv (m : ℕ) : MvPolynomial.esymm (Fin m) ℤ 0 = 1 := by
  rw [MvPolynomial.esymm_zero]

private theorem esymm_gt_mv (m r : ℕ) (hr : m < r) : MvPolynomial.esymm (Fin m) ℤ r = 0 := by
  rw [MvPolynomial.esymm]
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  have hle := Finset.card_le_univ s
  rw [Fintype.card_fin] at hle
  omega

private theorem esymm_succ_mv (m r : ℕ) :
    MvPolynomial.esymm (Fin (m + 1)) ℤ r =
      (if 1 ≤ r then MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ (r - 1)) else 0) +
      MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) := by
  rw [MvPolynomial.esymm]
  have hpart :
      (Finset.univ : Finset (Fin (m + 1))).powersetCard r =
        ((Finset.univ : Finset (Fin (m + 1))).powersetCard r).filter (fun s => (0 : Fin (m + 1)) ∈ s) ∪
        ((Finset.univ : Finset (Fin (m + 1))).powersetCard r).filter (fun s => (0 : Fin (m + 1)) ∉ s) := by
    ext s; simp; tauto
  rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1
  · by_cases hr : 1 ≤ r
    · rw [if_pos hr]
      symm
      rw [MvPolynomial.esymm, map_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => insert (0 : Fin (m + 1)) (t.image Fin.succ)) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have h0 : (0 : Fin (m + 1)) ∉ t.image Fin.succ := by
          simp
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ (Fin.succ_injective m), ht.2]
        omega
      · intro t₁ _ t₂ _ heq
        have h0₁ : (0 : Fin (m + 1)) ∉ t₁.image Fin.succ := by simp
        have h0₂ : (0 : Fin (m + 1)) ∉ t₂.image Fin.succ := by simp
        have himg : t₁.image Fin.succ = t₂.image Fin.succ := by
          have := congr_arg (fun s => s.erase (0 : Fin (m + 1))) heq
          simpa [Finset.erase_insert h0₁, Finset.erase_insert h0₂] using this
        exact Finset.image_injective (Fin.succ_injective m) himg
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
        refine ⟨Finset.univ.filter (fun i : Fin m => i.succ ∈ s), ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have himg : (Finset.univ.filter (fun i : Fin m => i.succ ∈ s)).image Fin.succ = s.erase 0 := by
            ext x
            refine Fin.cases ?_ ?_ x
            · simp
            · intro i; simp
          have hcard := congr_arg Finset.card himg
          rw [Finset.card_image_of_injective _ (Fin.succ_injective m), Finset.card_erase_of_mem hs.2, hs.1.2] at hcard
          exact hcard
        · ext x
          refine Fin.cases ?_ ?_ x
          · simp [hs.2]
          · intro i; simp
      · intro t _
        have h0 : (0 : Fin (m + 1)) ∉ t.image Fin.succ := by simp
        rw [map_prod, Finset.prod_insert h0, Finset.prod_image (fun a _ b _ h => Fin.succ_injective m h)]
        congr 1
        apply Finset.prod_congr rfl
        intro i _; simp
    · rw [if_neg hr]
      have hr0 : r = 0 := by omega
      subst hr0
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs.1.2
      subst hs_empty
      exact absurd hs.2 (Finset.notMem_empty _)
  · symm
    rw [MvPolynomial.esymm, map_sum]
    refine Finset.sum_bij (fun t _ => t.image Fin.succ) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp⟩
      rw [Finset.card_image_of_injective _ (Fin.succ_injective m), ht.2]
    · intro t₁ _ t₂ _ heq
      exact Finset.image_injective (Fin.succ_injective m) heq
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      refine ⟨Finset.univ.filter (fun i : Fin m => i.succ ∈ s), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have himg : (Finset.univ.filter (fun i : Fin m => i.succ ∈ s)).image Fin.succ = s := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [hs.2]
          · intro i; simp
        have hcard := congr_arg Finset.card himg
        rw [Finset.card_image_of_injective _ (Fin.succ_injective m), hs.1.2] at hcard
        exact hcard
      · ext x
        refine Fin.cases ?_ ?_ x
        · simp [hs.2]
        · intro i; simp
    · intro t _
      rw [map_prod, Finset.prod_image (fun a _ b _ h => Fin.succ_injective m h)]
      apply Finset.prod_congr rfl
      intro i _; simp

private theorem hsymm_zero_mv (m : ℕ) : hsymm m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [hsymm, ih]

private theorem hsymm_succ_recurrence (m k : ℕ) (hk : 1 ≤ k) :
    hsymm (m + 1) k =
      MvPolynomial.X 0 * hsymm (m + 1) (k - 1) + MvPolynomial.rename Fin.succ (hsymm m k) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    conv_lhs => unfold hsymm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    congr 1
    conv_rhs => unfold hsymm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', mul_assoc, Nat.add_sub_add_right]

private theorem esymm_hsymm_identity (m k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ r • (MvPolynomial.esymm (Fin m) ℤ r * hsymm m (k - r)) = 0 := by
  induction m generalizing k with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_smul, esymm_zero_mv, one_mul, Nat.sub_zero]
      cases k with
      | zero => omega
      | succ k => rfl
    · intro r _ hne
      have hr : 0 < r := Nat.pos_of_ne_zero hne
      rw [esymm_gt_mv 0 r hr, zero_mul, smul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  | succ m ih =>
    -- Expand esymm (m+1) r using esymm_succ_mv and hsymm (m+1) (k - r) using hsymm_succ_recurrence
    -- Cleanest proof: rewrite every term with esymm_succ_mv, then pair up X 0 terms!
    have hexp :
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ r • (MvPolynomial.esymm (Fin (m + 1)) ℤ r * hsymm (m + 1) (k - r)) =
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ (r + 1) • (MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - 1 - r))) +
        (∑ r ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - r))) := by
      have hsplit : ∀ r ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ r • (MvPolynomial.esymm (Fin (m + 1)) ℤ r * hsymm (m + 1) (k - r)) =
          (-1 : ℤ) ^ r • ((if 1 ≤ r then MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ (r - 1)) else 0) *
            hsymm (m + 1) (k - r)) +
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - r)) := by
        intro r _
        rw [esymm_succ_mv, add_mul, smul_add]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, zero_mul, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro r _
      have h1 : 1 ≤ r + 1 := by omega
      have h2 : r + 1 - 1 = r := by omega
      have h3 : k - (r + 1) = k - 1 - r := by omega
      simp [h1, h2, h3]
    rw [hexp]
    -- Now rewrite the second sum: separate r = k (where k - k = 0) and r < k (where k - r >= 1)
    rw [Finset.sum_range_succ]
    have hsplit2 :
        ∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - r)) =
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - 1 - r))) +
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            MvPolynomial.rename Fin.succ (hsymm m (k - r)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrk : 1 ≤ k - r := by have := Finset.mem_range.mp hr; omega
      rw [hsymm_succ_recurrence m (k - r) hrk, mul_add, smul_add]
      congr 2
      have hsub : k - r - 1 = k - 1 - r := by omega
      rw [hsub]; ring
    rw [hsplit2]
    have hcancel :
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ (r + 1) • (MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - 1 - r))) +
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - 1 - r))) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro r _
      rw [pow_succ, ← add_smul]
      have : (-1 : ℤ) ^ r * -1 + (-1 : ℤ) ^ r = 0 := by ring
      rw [this, zero_smul]
    have hrem :
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            MvPolynomial.rename Fin.succ (hsymm m (k - r)))) +
        (-1 : ℤ) ^ k • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ k) *
          hsymm (m + 1) (k - k)) =
        MvPolynomial.rename Fin.succ
          (∑ r ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ r • (MvPolynomial.esymm (Fin m) ℤ r * hsymm m (k - r))) := by
      rw [map_sum, Finset.sum_range_succ]
      have h1 : (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            MvPolynomial.rename Fin.succ (hsymm m (k - r)))) =
        ∑ r ∈ Finset.range k,
          MvPolynomial.rename Fin.succ ((-1 : ℤ) ^ r • (MvPolynomial.esymm (Fin m) ℤ r * hsymm m (k - r))) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [map_zsmul, map_mul]
      have h2 : (-1 : ℤ) ^ k • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ k) *
          hsymm (m + 1) (k - k)) =
        MvPolynomial.rename Fin.succ ((-1 : ℤ) ^ k • (MvPolynomial.esymm (Fin m) ℤ k * hsymm m (k - k))) := by
        rw [Nat.sub_self, hsymm_zero_mv, hsymm_zero_mv, mul_one, mul_one, map_zsmul]
      rw [h1, h2]
    calc
      (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ (r + 1) • (MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - 1 - r))) +
        ((∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            hsymm (m + 1) (k - 1 - r))) +
        (∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
            MvPolynomial.rename Fin.succ (hsymm m (k - r)))) +
        (-1 : ℤ) ^ k • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ k) *
          hsymm (m + 1) (k - k)))
        = ((∑ r ∈ Finset.range k,
            (-1 : ℤ) ^ (r + 1) • (MvPolynomial.X 0 *
              MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
              hsymm (m + 1) (k - 1 - r))) +
          (∑ r ∈ Finset.range k,
            (-1 : ℤ) ^ r • (MvPolynomial.X 0 *
              MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
              hsymm (m + 1) (k - 1 - r)))) +
          ((∑ r ∈ Finset.range k,
            (-1 : ℤ) ^ r • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ r) *
              MvPolynomial.rename Fin.succ (hsymm m (k - r)))) +
          (-1 : ℤ) ^ k • (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) ℤ k) *
            hsymm (m + 1) (k - k))) := by abel
      _ = 0 + MvPolynomial.rename Fin.succ 0 := by rw [hcancel, hrem, ih k hk]
      _ = 0 := by simp

private theorem prod_sub_esymm {R : Type*} [CommRing R] {m : ℕ} (z : Fin m → R) (u : R) :
    (∏ i : Fin m, (u - z i)) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ r • (MvPolynomial.eval₂ (Int.castRingHom R) z (MvPolynomial.esymm (Fin m) ℤ r) *
          u ^ (m - r)) := by
  have h1 : (∏ i : Fin m, (u - z i)) = ∏ i : Fin m, ((-z i) + u) := by
    apply Finset.prod_congr rfl; intro i _; ring
  rw [h1, Finset.prod_add]
  have hsplit : (Finset.univ : Finset (Fin m)).powerset =
      (Finset.range (m + 1)).biUnion (fun r => (Finset.univ : Finset (Fin m)).powersetCard r) := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨s.card, ?_, trivial, rfl⟩
    have := Finset.card_le_univ s
    rw [Fintype.card_fin] at this
    omega
  rw [hsplit, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    have hcard : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (∏ i ∈ s, (-z i)) * (∏ _i ∈ Finset.univ \ s, u) =
          (-1 : ℤ) ^ r • ((∏ i ∈ s, z i) * u ^ (m - r)) := by
      intro s hs
      have hsc : s.card = r := (Finset.mem_powersetCard.mp hs).2
      have hsc2 : (Finset.univ \ s).card = m - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hsc]
      rw [Finset.prod_const, hsc2, Finset.prod_neg, hsc, zsmul_eq_mul]
      push_cast; ring
    rw [Finset.sum_congr rfl hcard, ← Finset.smul_sum, ← Finset.sum_mul]
    congr 2
    change _ = MvPolynomial.eval₂Hom (Int.castRingHom R) z (MvPolynomial.esymm (Fin m) ℤ r)
    rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]
    have hsum :
        (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, ∏ i ∈ s, z i) =
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          MvPolynomial.eval₂Hom (Int.castRingHom R) z (∏ i ∈ s, MvPolynomial.X i) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _; simp
    rw [hsum, Finset.sum_subtype (Finset.univ.powersetCard r)
      (p := fun s : Finset (Fin m) => s.card = r)
      (fun s => by simp [Finset.mem_powersetCard])]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)

private theorem esymm_annihilates_laurentX (n : ℕ) (i : Fin n) (s : ℤ) (m : ℤ)
    (hs : s = 1 ∨ s = -1) :
    ∑ r ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
        laurentX n i (s * (m - r))) = 0 := by
  let z : Fin (2 * n) → LaurentPoly n := fun k => resGLtoSp n (MvPolynomial.X k)
  let u : LaurentPoly n := laurentX n i s
  have hprod0 : (∏ k : Fin (2 * n), (u - z k)) = 0 := by
    apply Finset.prod_eq_zero_iff.mpr
    rcases hs with rfl | rfl
    · refine ⟨⟨2 * i.1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hmod : (2 * i.1) % 2 = 0 := by omega
      have hdiv : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simp only [z, u, resGLtoSp, MvPolynomial.eval₂Hom_X', hmod, ↓reduceIte, hdiv, sub_self]
    · refine ⟨⟨2 * i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simp only [z, u, resGLtoSp, MvPolynomial.eval₂Hom_X', hmod, ↓reduceIte, hdiv, sub_self]
  have hmul0 : laurentX n i (s * (m - 2 * n)) * (∏ k : Fin (2 * n), (u - z k)) = 0 := by
    rw [hprod0, mul_zero]
  rw [prod_sub_esymm z u, Finset.mul_sum] at hmul0
  rw [← hmul0]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r ≤ 2 * n := by have := Finset.mem_range.mp hr; omega
  rw [mul_smul_comm]
  congr 1
  have hu : u ^ (2 * n - r) = laurentX n i (((2 * n - r : ℕ) : ℤ) * s) :=
    laurentX_pow i s (2 * n - r)
  have hev : MvPolynomial.eval₂ (Int.castRingHom (LaurentPoly n)) z
      (MvPolynomial.esymm (Fin (2 * n)) ℤ r) =
      resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) := by
    have hhom : MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPoly n)) z = resGLtoSp n := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro k; simp [z]
    exact RingHom.congr_fun hhom (MvPolynomial.esymm (Fin (2 * n)) ℤ r)
  rw [hu, hev]
  calc
    resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) * laurentX n i (s * (m - r))
      = resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
          (laurentX n i (s * (m - 2 * n)) * laurentX n i (((2 * n - r : ℕ) : ℤ) * s)) := by
        rw [laurentX_mul]
        congr 2
        have hnat : ((2 * n - r : ℕ) : ℤ) = 2 * (n : ℤ) - (r : ℤ) := by omega
        rw [hnat]; ring
    _ = laurentX n i (s * (m - 2 * n)) *
          (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
            laurentX n i (((2 * n - r : ℕ) : ℤ) * s)) := by ring

private theorem det_col0_linear {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (hn : 1 ≤ n)
    (c : ι → R) (v : ι → Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.det (Matrix.of (fun i j : Fin n =>
        if j.1 = 0 then ∑ r ∈ s, c r * v r i else M i j)) =
      ∑ r ∈ s, c r * Matrix.det (Matrix.of (fun i j : Fin n =>
        if j.1 = 0 then v r i else M i j)) := by
  let j0 : Fin n := ⟨0, hn⟩
  have hcol : ∀ (w : Fin n → R),
      Matrix.of (fun i j : Fin n => if j.1 = 0 then w i else M i j) =
        M.updateCol j0 w := by
    intro w; ext i j
    by_cases h : j = j0
    · subst h; simp [j0]
    · have hne : j.1 ≠ 0 := fun h0 => h (Fin.ext h0)
      simp [h, hne]
  rw [hcol]
  simp_rw [hcol]
  -- Use Matrix.det_apply directly: each permutation σ picks exactly one entry in column j0!
  rw [Matrix.det_apply]
  simp_rw [Matrix.det_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod :
      (∏ j : Fin n, M.updateCol j0 (fun i => ∑ r ∈ s, c r * v r i) (σ j) j) =
      ∑ r ∈ s, c r * (∏ j : Fin n, M.updateCol j0 (v r) (σ j) j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    rw [Matrix.updateCol_self, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => M.updateCol j0 (v r) (σ j) j)
      (Finset.mem_univ j0)]
    rw [Matrix.updateCol_self, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    rw [Matrix.updateCol_ne hne, Matrix.updateCol_ne hne]
  rw [hprod, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  ring

private theorem alternator_vanish_col {n : ℕ} (ν : Fin n → ℤ)
    (h : (∃ j : Fin n, ν j = 0) ∨ (∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ (ν j₁ = ν j₂ ∨ ν j₁ = -ν j₂))) :
    alternator ν = 0 := by
  rw [alternator_eq_det]
  rcases h with ⟨j, hj⟩ | ⟨j₁, j₂, hne, heq | hneg⟩
  · apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i; simp [hj]
  · apply Matrix.det_zero_of_column_eq hne
    intro i; simp [heq]
  · -- Column j₁ = - (Column j₂), so M.det = - M.det in a matrix? Wait: in ℤ, 2 * x = 0 → x = 0,
    -- or even better: swap columns j₁, j₂ via Matrix.det_swap_col or multiply column j₁ by -1!
    let M : Matrix (Fin n) (Fin n) (LaurentPoly n) :=
      Matrix.of (fun i j : Fin n => laurentX n i (ν j) - laurentX n i (-ν j))
    have hcol : ∀ i : Fin n, M i j₁ = -M i j₂ := by
      intro i
      simp only [M, Matrix.of_apply, hneg, neg_neg]
      ring
    have hM' : M = M.updateCol j₁ (fun i => (-1 : LaurentPoly n) * M i j₂) := by
      ext i j
      by_cases hj : j = j₁
      · subst hj; simp [hcol i]
      · simp [Matrix.updateCol_ne hj]
    have hdet : M.det = (-1 : LaurentPoly n) * (M.updateCol j₁ (fun i => M i j₂)).det := by
      conv_lhs => rw [hM']
      rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => M.updateCol j₁ (fun i => M i j₂) (σ j) j)
        (Finset.mem_univ j₁)]
      simp only [Matrix.updateCol_self]
      have hrest :
          (∏ j ∈ Finset.univ.erase j₁,
            M.updateCol j₁ (fun i => (-1 : LaurentPoly n) * M i j₂) (σ j) j) =
          ∏ j ∈ Finset.univ.erase j₁,
            M.updateCol j₁ (fun i => M i j₂) (σ j) j := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne' : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        simp [Matrix.updateCol_ne hne']
      rw [hrest, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      ring
    have hzero : (M.updateCol j₁ (fun i => M i j₂)).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro i
      simp [Matrix.updateCol_self, Matrix.updateCol_ne hne.symm]
    rw [hdet, hzero, mul_zero]

private theorem symmetric_power_irreducible (n k : ℕ) (hn : 1 ≤ n) :
    weylDenom n * resGLtoSp n (hsymm (2 * n) k) =
      alternator (symWeight n k + rhoC n) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [hsymm_zero_mv, map_one, mul_one]
      unfold weylDenom
      congr 1
      funext i
      simp [symWeight]
    | k + 1 =>
      have hk1 : 1 ≤ k + 1 := by omega
      -- Step 1: esymm-hsymm identity applied under resGLtoSp
      have hrec_h :
          weylDenom n * resGLtoSp n (hsymm (2 * n) (k + 1)) =
            - ∑ r ∈ Finset.Ico 1 (k + 2),
              (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
                (weylDenom n * resGLtoSp n (hsymm (2 * n) (k + 1 - r)))) := by
        have hid := congr_arg (fun P => weylDenom n * resGLtoSp n P)
          (esymm_hsymm_identity (2 * n) (k + 1) hk1)
        rw [map_zero, mul_zero, map_sum, Finset.mul_sum] at hid
        have hsplit : Finset.range (k + 2) = insert 0 (Finset.Ico 1 (k + 2)) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at hid
        simp only [pow_zero, one_smul, esymm_zero_mv, one_mul, Nat.sub_zero] at hid
        have hmove :
            weylDenom n * resGLtoSp n (hsymm (2 * n) (k + 1)) =
              - ∑ r ∈ Finset.Ico 1 (k + 2),
                weylDenom n * resGLtoSp n ((-1 : ℤ) ^ r •
                  (MvPolynomial.esymm (Fin (2 * n)) ℤ r * hsymm (2 * n) (k + 1 - r))) :=
          eq_neg_of_add_eq_zero_left hid
        rw [hmove]
        refine congr_arg Neg.neg (Finset.sum_congr rfl fun r _ => ?_)
        rw [map_zsmul, map_mul, mul_smul_comm]
        exact congr_arg (fun x => (-1 : ℤ) ^ r • x) (by
          rw [← mul_assoc, mul_comm (weylDenom n), mul_assoc])
      -- Step 2: Same recurrence for alternator (symWeight n (k+1) + rhoC n)
      have hrec_A :
          ∑ r ∈ Finset.range (2 * n + 1),
            (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
              alternator (fun j : Fin n => if j.1 = 0 then (n + (k + 1) - r : ℤ) else rhoC n j)) = 0 := by
        have hcol0 : ∀ i : Fin n,
            ∑ r ∈ Finset.range (2 * n + 1),
              ((-1 : ℤ) ^ r • resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
                (laurentX n i (n + (k + 1) - r : ℤ) - laurentX n i (-(n + (k + 1) - r : ℤ))) = 0 := by
          intro i
          have h1 := esymm_annihilates_laurentX n i 1 ((n + (k + 1) : ℕ) : ℤ) (Or.inl rfl)
          have h2 := esymm_annihilates_laurentX n i (-1) ((n + (k + 1) : ℕ) : ℤ) (Or.inr rfl)
          have hsub : (∑ r ∈ Finset.range (2 * n + 1),
              (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
                laurentX n i (1 * (((n + (k + 1) : ℕ) : ℤ) - r)))) -
            (∑ r ∈ Finset.range (2 * n + 1),
              (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
                laurentX n i (-1 * (((n + (k + 1) : ℕ) : ℤ) - r)))) = 0 := by
            rw [h1, h2, sub_self]
          rw [← hsub, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r _
          rw [smul_mul_assoc, ← smul_sub, ← mul_sub]
          congr 2
          have ha : (1 : ℤ) * (((n + (k + 1) : ℕ) : ℤ) - (r : ℤ)) = (n : ℤ) + (k + 1 : ℤ) - (r : ℤ) := by
            push_cast; ring
          have hb : (-1 : ℤ) * (((n + (k + 1) : ℕ) : ℤ) - (r : ℤ)) = -((n : ℤ) + (k + 1 : ℤ) - (r : ℤ)) := by
            push_cast; ring
          rw [ha, hb]
        have hdet0 :
            Matrix.det (Matrix.of (fun i j : Fin n =>
              if j.1 = 0 then
                ∑ r ∈ Finset.range (2 * n + 1),
                  ((-1 : ℤ) ^ r • resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r)) *
                    (laurentX n i (n + (k + 1) - r : ℤ) - laurentX n i (-(n + (k + 1) - r : ℤ)))
              else laurentX n i (rhoC n j) - laurentX n i (-rhoC n j))) = 0 := by
          apply Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩
          intro i
          simp only [Matrix.of_apply, ↓reduceIte]
          exact hcol0 i
        have hlin := det_col0_linear (s := Finset.range (2 * n + 1))
          (c := fun r => (-1 : ℤ) ^ r • resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r))
          (v := fun r i => laurentX n i (n + (k + 1) - r : ℤ) - laurentX n i (-(n + (k + 1) - r : ℤ)))
          (M := fun i j => laurentX n i (rhoC n j) - laurentX n i (-rhoC n j)) hn
        rw [hlin] at hdet0
        rw [← hdet0]
        apply Finset.sum_congr rfl
        intro r _
        rw [smul_mul_assoc, alternator_eq_det]
        refine congr_arg (fun M : Matrix (Fin n) (Fin n) (LaurentPoly n) =>
          (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) * M.det)) ?_
        ext i j
        by_cases hj : j.1 = 0 <;> simp [hj]
      -- Step 3: Terms with k + 1 < r <= 2 * n vanish!
      have hvanish : ∀ r : ℕ, k + 1 < r → r ≤ 2 * n →
          alternator (fun j : Fin n => if j.1 = 0 then (n + (k + 1) - r : ℤ) else rhoC n j) = 0 := by
        intro r hgt hle
        apply alternator_vanish_col
        set e : ℤ := (n : ℤ) + (k + 1 : ℤ) - (r : ℤ)
        by_cases he0 : e = 0
        · left; exact ⟨⟨0, hn⟩, by simp [e, he0]⟩
        · by_cases hpos : 0 < e
          · right
            -- 1 <= e <= n - 1, so e = rhoC n j₂ where j₂ = n - e
            have he_lt : e < n := by omega
            let j₂ : Fin n := ⟨(n - e).toNat, by omega⟩
            refine ⟨⟨0, hn⟩, j₂, ?_, Or.inl ?_⟩
            · intro heq
              have hval := congr_arg Fin.val heq
              simp only [j₂] at hval; omega
            · have hne0 : j₂.1 ≠ 0 := by simp [j₂]; omega
              simp only [↓reduceIte, hne0, rhoC, j₂]
              omega
          · right
            -- -(n - 1) <= e <= -1, so -e = rhoC n j₂ where j₂ = n + e
            have hneg_pos : 0 < -e := by omega
            have hneg_lt : -e < n := by omega
            let j₂ : Fin n := ⟨(n + e).toNat, by omega⟩
            refine ⟨⟨0, hn⟩, j₂, ?_, Or.inr ?_⟩
            · intro heq
              have hval := congr_arg Fin.val heq
              simp only [j₂] at hval; omega
            · have hne0 : j₂.1 ≠ 0 := by simp [j₂]; omega
              simp only [↓reduceIte, hne0, rhoC, j₂]
              omega
      -- Step 4: Compare the two sums over r ∈ Ico 1 (k + 2)!
      rw [hrec_h]
      have hsum_Ico :
          (∑ r ∈ Finset.Ico 1 (k + 2),
            (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
              (weylDenom n * resGLtoSp n (hsymm (2 * n) (k + 1 - r))))) =
          ∑ r ∈ Finset.Ico 1 (2 * n + 1),
            (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
              alternator (fun j : Fin n => if j.1 = 0 then (n + (k + 1) - r : ℤ) else rhoC n j)) := by
        have hstep1 :
            (∑ r ∈ Finset.Ico 1 (k + 2),
              (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
                (weylDenom n * resGLtoSp n (hsymm (2 * n) (k + 1 - r))))) =
            ∑ r ∈ Finset.Ico 1 (min (k + 2) (2 * n + 1)),
              (-1 : ℤ) ^ r • (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ r) *
                alternator (fun j : Fin n => if j.1 = 0 then (n + (k + 1) - r : ℤ) else rhoC n j)) := by
          symm
          apply Finset.sum_subset_zero_on_sdiff
          · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
          · intro r hr
            rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hr
            have hgt : 2 * n < r := by omega
            rw [esymm_gt_mv (2 * n) r hgt, map_zero, zero_mul, smul_zero]
          · intro r hr
            rw [Finset.mem_Ico] at hr
            rw [ih (k + 1 - r) (by omega)]
            congr 3
            funext j
            by_cases hj : j.1 = 0
            · simp only [Pi.add_apply, symWeight, rhoC, hj, ↓reduceIte, Nat.sub_zero]
              omega
            · simp [symWeight, hj]
        rw [hstep1]
        apply Finset.sum_subset
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro r hr hnot
          rw [Finset.mem_Ico] at hr hnot
          have hgt : k + 1 < r := by omega
          have hle : r ≤ 2 * n := by omega
          rw [hvanish r hgt hle, mul_zero, smul_zero]
      rw [hsum_Ico]
      have hsplit2 : Finset.range (2 * n + 1) = insert 0 (Finset.Ico 1 (2 * n + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit2, Finset.sum_insert (by simp)] at hrec_A
      simp only [pow_zero, one_smul, esymm_zero_mv, map_one, one_mul, Nat.cast_zero, sub_zero] at hrec_A
      have h0eq :
          (fun j : Fin n => if j.1 = 0 then ((n : ℤ) + (k + 1 : ℤ)) else rhoC n j) =
            symWeight n (k + 1) + rhoC n := by
        funext j
        by_cases hj : j.1 = 0
        · simp only [Pi.add_apply, symWeight, rhoC, hj, ↓reduceIte, Nat.sub_zero]
          push_cast; ring
        · simp [symWeight, hj]
      rw [h0eq] at hrec_A
      exact (eq_neg_of_add_eq_zero_left hrec_A).symm

private theorem isDominant_symWeight (n k : ℕ) : IsDominant (symWeight n k) := by
  refine ⟨?_, ?_⟩
  · intro i; unfold symWeight; split_ifs <;> omega
  · intro i j hij
    unfold symWeight
    have hlt : i.1 < j.1 := hij
    have hj0 : j.1 ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    split_ifs <;> omega

private theorem symmetric_power_hw_dim (n k : ℕ) (hn : 1 ≤ n) :
    (∑ ν ∈ (weylDenom n * resGLtoSp n (hsymm (2 * n) k)).coeff.support.filter
        IsStrictlyDominant,
      (weylDenom n * resGLtoSp n (hsymm (2 * n) k)).coeff ν) = 1 := by
  let S : Finset (Fin n → ℤ) := {symWeight n k}
  have hS_dom : ∀ μ ∈ S, IsDominant μ := by
    intro μ hμ
    rw [Finset.mem_singleton.mp hμ]
    exact isDominant_symWeight n k
  have hχ :
      weylDenom n * resGLtoSp n (hsymm (2 * n) k) =
        ∑ μ ∈ S, (1 : ℤ) • alternator (μ + rhoC n) := by
    rw [Finset.sum_singleton, one_smul, symmetric_power_irreducible n k hn]
  have hcount := (multiplicity_and_summand_count S (fun _ => 1) _ hS_dom hχ).2
  rw [← hcount, Finset.sum_singleton]

end OMA.S_mo_50729

theorem OMA.solution : type_of% @OMA.S_mo_50729.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n f hf
    exact OMA.S_mo_50729.resGLtoSp_isWeylInvariant f hf
  · intro n ν
    exact ⟨OMA.S_mo_50729.alternator_eq_det ν,
      OMA.S_mo_50729.weylDenom_eq_prod n,
      OMA.S_mo_50729.weylAct_alternator ν⟩
  · intro n
    exact ⟨OMA.S_mo_50729.alternator_coeff_of_strictlyDominant,
      fun S m χ hS hχ => OMA.S_mo_50729.multiplicity_and_summand_count S m χ hS hχ⟩
  · intro n k hn hk
    exact ⟨OMA.S_mo_50729.exterior_fundamental_diff n k hn hk,
      OMA.S_mo_50729.exterior_branching n k hn hk,
      OMA.S_mo_50729.exterior_hw_dim n k hn hk⟩
  · intro n k hn
    exact ⟨OMA.S_mo_50729.symmetric_power_irreducible n k hn,
      OMA.S_mo_50729.symmetric_power_hw_dim n k hn⟩
