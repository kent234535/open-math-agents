import OMAStatements.S_mo_513380

open OMA.S_mo_513380

namespace OMA.P_mo_513380

/-! ## 1. Auxiliary Matrix & Determinant Lemmas -/

private lemma det_one_add_mul_eq_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] {R : Type*} [CommRing R]
    (A : Matrix m n R) (B : Matrix n m R) (hBA : B * A = 0) :
    (1 + A * B).det = 1 := by
  let U₁ : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 (-A) 0 1
  let M : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks (1 + A * B) 0 B 1
  let U₂ : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 A 0 1
  have hprod : U₁ * M * U₂ = Matrix.fromBlocks (1 : Matrix m m R) 0 B (1 : Matrix n n R) := by
    change Matrix.fromBlocks 1 (-A) 0 1 * Matrix.fromBlocks (1 + A * B) 0 B 1 *
        Matrix.fromBlocks 1 A 0 1 = _
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [hBA, add_assoc]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one] at hdet
  simpa using hdet

private lemma det_submatrix_perm_right {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] (M : Matrix n n R) (σ : Equiv.Perm n) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ (M.submatrix id σ).det = ε * M.det := by
  have htr : (M.submatrix id σ).det = (M.transpose.submatrix σ id).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [htr, Matrix.det_permute, Matrix.det_transpose]
  refine ⟨((Equiv.Perm.sign σ : ℤ) : R), ?_, rfl⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; simp [h]
  · right; simp [h]

private lemma det_submatrix_equiv_pair {m n : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] {R : Type*} [CommRing R]
    (M : Matrix m m R) (e₁ e₂ : n ≃ m) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ (M.submatrix e₁ e₂).det = ε * M.det := by
  let σ : Equiv.Perm n := e₂.trans e₁.symm
  have hsub : M.submatrix e₁ e₂ = (M.submatrix e₁ e₁).submatrix id σ := by
    ext i j
    simp [Matrix.submatrix_apply, σ]
  rw [hsub]
  rcases det_submatrix_perm_right (M.submatrix e₁ e₁) σ with ⟨ε, hε, hdet⟩
  rw [Matrix.det_submatrix_equiv_self] at hdet
  exact ⟨ε, hε, hdet⟩

private lemma reindex_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Zero R] [One R] (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma toBlocks₁₁_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Zero R] [One R] :
    (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

private lemma toBlocks₂₁_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Zero R] [One R] :
    (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
  ext i j
  simp [Matrix.toBlocks₂₁]

private lemma mul_of_const_one {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) :
    Matrix.of (fun (_ _ : Fin 1) => a) * Matrix.of (fun (_ _ : Fin 1) => b) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, hab]

/-! ## 2. Part 1: Contraction Independence and Invertibility -/

private def evenMatrix {R : Type*} [CommRing R] (C : BasedComplex4 R)
    (Γ : ChainContraction C) :
    Matrix (Fin C.n₀ ⊕ Fin C.n₂) (Fin C.n₀ ⊕ Fin C.n₂) R :=
  (Matrix.fromBlocks Γ.Γ₀ C.d₂ 0 Γ.Γ₂).submatrix (evenToOddEquiv C) id

private theorem torsionMatrix_mul_evenMatrix_det {R : Type*} [CommRing R]
    (C : BasedComplex4 R) (Γ Γ' : ChainContraction C) :
    reidemeisterTorsion C Γ' * (evenMatrix C Γ).det = 1 := by
  unfold reidemeisterTorsion torsionMatrix evenMatrix
  rw [← Matrix.det_mul, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have h22 : Γ'.Γ₁ * C.d₂ + C.d₃ * Γ.Γ₂ = 1 + C.d₃ * (Γ.Γ₂ - Γ'.Γ₂) := by
    rw [Matrix.mul_sub, ← Γ'.h₂, add_assoc, add_comm (C.d₃ * Γ'.Γ₂), sub_add_cancel]
  have hBA : (Γ.Γ₂ - Γ'.Γ₂) * C.d₃ = 0 := by
    rw [Matrix.sub_mul, Γ.h₃, Γ'.h₃, sub_self]
  rw [Γ.h₀, C.d₁₂, h22, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, add_zero, add_zero, Matrix.submatrix_id_id,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    det_one_add_mul_eq_one C.d₃ (Γ.Γ₂ - Γ'.Γ₂) hBA, one_mul]

private theorem part1_well_defined (R : Type) [CommRing R]
    (C : BasedComplex4 R) (Γ Γ' : ChainContraction C) :
    IsUnit (reidemeisterTorsion C Γ) ∧
    reidemeisterTorsion C Γ' = reidemeisterTorsion C Γ := by
  have hself : reidemeisterTorsion C Γ * (evenMatrix C Γ).det = 1 :=
    torsionMatrix_mul_evenMatrix_det C Γ Γ
  have hother : reidemeisterTorsion C Γ' * (evenMatrix C Γ).det = 1 :=
    torsionMatrix_mul_evenMatrix_det C Γ Γ'
  refine ⟨⟨⟨reidemeisterTorsion C Γ, (evenMatrix C Γ).det, hself, by rw [mul_comm, hself]⟩, rfl⟩, ?_⟩
  calc reidemeisterTorsion C Γ'
      = reidemeisterTorsion C Γ' * 1 := (mul_one _).symm
    _ = reidemeisterTorsion C Γ' * ((evenMatrix C Γ).det * reidemeisterTorsion C Γ) := by
        rw [mul_comm (evenMatrix C Γ).det, hself]
    _ = (reidemeisterTorsion C Γ' * (evenMatrix C Γ).det) * reidemeisterTorsion C Γ :=
        (mul_assoc _ _ _).symm
    _ = 1 * reidemeisterTorsion C Γ := by rw [hother]
    _ = reidemeisterTorsion C Γ := one_mul _

/-! ## 3. Part 2: Whitehead-Milnor Multiplicativity in Based Short Exact Sequences -/

private def totalContraction {R : Type*} [CommRing R] {C' C'' : BasedComplex4 R}
    (S : BasedSES C' C'') (Γ' : ChainContraction C') (Γ'' : ChainContraction C'') :
    ChainContraction S.total where
  Γ₀ := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks Γ'.Γ₀ (-(Γ'.Γ₀ * S.φ₁ * Γ''.Γ₀)) 0 Γ''.Γ₀)
  Γ₁ := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁)
  Γ₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks Γ'.Γ₂ (-(Γ'.Γ₂ * S.φ₃ * Γ''.Γ₂)) 0 Γ''.Γ₂)
  h₀ := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Γ'.Γ₀ (-(Γ'.Γ₀ * S.φ₁ * Γ''.Γ₀)) 0 Γ''.Γ₀) = 1
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    have h12 : C'.d₁ * -(Γ'.Γ₀ * S.φ₁ * Γ''.Γ₀) + S.φ₁ * Γ''.Γ₀ = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Γ'.h₀, Matrix.one_mul,
        neg_add_cancel]
    rw [Γ'.h₀, Γ''.h₀, h12, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext i j
    simp [Matrix.fromBlocks_one, Matrix.submatrix_apply, Matrix.one_apply]
  h₁ := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Γ'.Γ₀ (-(Γ'.Γ₀ * S.φ₁ * Γ''.Γ₀)) 0 Γ''.Γ₀) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁) +
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁) = 1
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hadd : ∀ (X Y : Matrix (Fin C'.n₁ ⊕ Fin C''.n₁) (Fin C'.n₁ ⊕ Fin C''.n₁) R),
        X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm +
          Y.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (X + Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := fun _ _ => rfl
    rw [hadd, Matrix.fromBlocks_add]
    have hd₂Γ₁ : C'.d₂ * Γ'.Γ₁ = 1 - Γ'.Γ₀ * C'.d₁ := eq_sub_of_add_eq' Γ'.h₁
    have hφ₁₂ : C'.d₁ * S.φ₂ = -(S.φ₁ * C''.d₂) := eq_neg_of_add_eq_zero_left S.h₁₂
    have h12 : Γ'.Γ₀ * S.φ₁ + -(Γ'.Γ₀ * S.φ₁ * Γ''.Γ₀) * C''.d₁ +
        (C'.d₂ * -(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁) + S.φ₂ * Γ''.Γ₁) = 0 := by
      calc Γ'.Γ₀ * S.φ₁ + -(Γ'.Γ₀ * S.φ₁ * Γ''.Γ₀) * C''.d₁ +
            (C'.d₂ * -(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁) + S.φ₂ * Γ''.Γ₁)
          = Γ'.Γ₀ * S.φ₁ - Γ'.Γ₀ * S.φ₁ * (Γ''.Γ₀ * C''.d₁) +
            (-((C'.d₂ * Γ'.Γ₁) * S.φ₂ * Γ''.Γ₁) + S.φ₂ * Γ''.Γ₁) := by
              simp [Matrix.mul_assoc, sub_eq_add_neg]
        _ = Γ'.Γ₀ * S.φ₁ - Γ'.Γ₀ * S.φ₁ * (Γ''.Γ₀ * C''.d₁) +
            (-((1 - Γ'.Γ₀ * C'.d₁) * S.φ₂ * Γ''.Γ₁) + S.φ₂ * Γ''.Γ₁) := by rw [hd₂Γ₁]
        _ = Γ'.Γ₀ * S.φ₁ - Γ'.Γ₀ * S.φ₁ * (Γ''.Γ₀ * C''.d₁) +
            Γ'.Γ₀ * (C'.d₁ * S.φ₂) * Γ''.Γ₁ := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, neg_sub,
                sub_add_cancel, Matrix.mul_assoc Γ'.Γ₀ C'.d₁ S.φ₂]
        _ = Γ'.Γ₀ * S.φ₁ - Γ'.Γ₀ * S.φ₁ * (Γ''.Γ₀ * C''.d₁) -
            Γ'.Γ₀ * S.φ₁ * (C''.d₂ * Γ''.Γ₁) := by
              rw [hφ₁₂, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
              simp only [Matrix.mul_assoc]
        _ = Γ'.Γ₀ * S.φ₁ * (1 - (Γ''.Γ₀ * C''.d₁ + C''.d₂ * Γ''.Γ₁)) := by
              rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, sub_sub]
        _ = 0 := by rw [Γ''.h₁, sub_self, Matrix.mul_zero]
    rw [h12]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Γ'.h₁, Γ''.h₁]
    ext i j
    simp [Matrix.fromBlocks_one, Matrix.submatrix_apply, Matrix.one_apply]
  h₂ := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂) +
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Γ'.Γ₂ (-(Γ'.Γ₂ * S.φ₃ * Γ''.Γ₂)) 0 Γ''.Γ₂) = 1
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hadd : ∀ (X Y : Matrix (Fin C'.n₂ ⊕ Fin C''.n₂) (Fin C'.n₂ ⊕ Fin C''.n₂) R),
        X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm +
          Y.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (X + Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := fun _ _ => rfl
    rw [hadd, Matrix.fromBlocks_add]
    have hd₃Γ₂ : C'.d₃ * Γ'.Γ₂ = 1 - Γ'.Γ₁ * C'.d₂ := eq_sub_of_add_eq' Γ'.h₂
    have hφ₂₃ : C'.d₂ * S.φ₃ = -(S.φ₂ * C''.d₃) := eq_neg_of_add_eq_zero_left S.h₂₃
    have h12 : Γ'.Γ₁ * S.φ₂ + -(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁) * C''.d₂ +
        (C'.d₃ * -(Γ'.Γ₂ * S.φ₃ * Γ''.Γ₂) + S.φ₃ * Γ''.Γ₂) = 0 := by
      calc Γ'.Γ₁ * S.φ₂ + -(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁) * C''.d₂ +
            (C'.d₃ * -(Γ'.Γ₂ * S.φ₃ * Γ''.Γ₂) + S.φ₃ * Γ''.Γ₂)
          = Γ'.Γ₁ * S.φ₂ - Γ'.Γ₁ * S.φ₂ * (Γ''.Γ₁ * C''.d₂) +
            (-((C'.d₃ * Γ'.Γ₂) * S.φ₃ * Γ''.Γ₂) + S.φ₃ * Γ''.Γ₂) := by
              simp [Matrix.mul_assoc, sub_eq_add_neg]
        _ = Γ'.Γ₁ * S.φ₂ - Γ'.Γ₁ * S.φ₂ * (Γ''.Γ₁ * C''.d₂) +
            (-((1 - Γ'.Γ₁ * C'.d₂) * S.φ₃ * Γ''.Γ₂) + S.φ₃ * Γ''.Γ₂) := by rw [hd₃Γ₂]
        _ = Γ'.Γ₁ * S.φ₂ - Γ'.Γ₁ * S.φ₂ * (Γ''.Γ₁ * C''.d₂) +
            Γ'.Γ₁ * (C'.d₂ * S.φ₃) * Γ''.Γ₂ := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, neg_sub,
                sub_add_cancel, Matrix.mul_assoc Γ'.Γ₁ C'.d₂ S.φ₃]
        _ = Γ'.Γ₁ * S.φ₂ - Γ'.Γ₁ * S.φ₂ * (Γ''.Γ₁ * C''.d₂) -
            Γ'.Γ₁ * S.φ₂ * (C''.d₃ * Γ''.Γ₂) := by
              rw [hφ₂₃, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
              simp only [Matrix.mul_assoc]
        _ = Γ'.Γ₁ * S.φ₂ * (1 - (Γ''.Γ₁ * C''.d₂ + C''.d₃ * Γ''.Γ₂)) := by
              rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, sub_sub]
        _ = 0 := by rw [Γ''.h₂, sub_self, Matrix.mul_zero]
    rw [h12]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Γ'.h₂, Γ''.h₂]
    ext i j
    simp [Matrix.fromBlocks_one, Matrix.submatrix_apply, Matrix.one_apply]
  h₃ := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Γ'.Γ₂ (-(Γ'.Γ₂ * S.φ₃ * Γ''.Γ₂)) 0 Γ''.Γ₂) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃) = 1
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    have h12 : Γ'.Γ₂ * S.φ₃ + -(Γ'.Γ₂ * S.φ₃ * Γ''.Γ₂) * C''.d₃ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc (Γ'.Γ₂ * S.φ₃), Γ''.h₃, Matrix.mul_one,
        add_neg_cancel]
    rw [Γ'.h₃, Γ''.h₃, h12, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext i j
    simp [Matrix.fromBlocks_one, Matrix.submatrix_apply, Matrix.one_apply]

/-- Explicit shuffle equivalence `(A₁ ⊕ B₁) ⊕ (A₂ ⊕ B₂) ≃ (A₁ ⊕ A₂) ⊕ (B₁ ⊕ B₂)`. -/
private def sumShuffle {A₁ B₁ A₂ B₂ : Type*} :
    (A₁ ⊕ B₁) ⊕ (A₂ ⊕ B₂) ≃ (A₁ ⊕ A₂) ⊕ (B₁ ⊕ B₂) where
  toFun
    | Sum.inl (Sum.inl a₁) => Sum.inl (Sum.inl a₁)
    | Sum.inl (Sum.inr b₁) => Sum.inr (Sum.inl b₁)
    | Sum.inr (Sum.inl a₂) => Sum.inl (Sum.inr a₂)
    | Sum.inr (Sum.inr b₂) => Sum.inr (Sum.inr b₂)
  invFun
    | Sum.inl (Sum.inl a₁) => Sum.inl (Sum.inl a₁)
    | Sum.inl (Sum.inr a₂) => Sum.inr (Sum.inl a₂)
    | Sum.inr (Sum.inl b₁) => Sum.inl (Sum.inr b₁)
    | Sum.inr (Sum.inr b₂) => Sum.inr (Sum.inr b₂)
  left_inv := by rintro ((a₁ | b₁) | (a₂ | b₂)) <;> rfl
  right_inv := by rintro ((a₁ | a₂) | (b₁ | b₂)) <;> rfl

private theorem part2_multiplicativity (R : Type) [CommRing R]
    (C' C'' : BasedComplex4 R) (S : BasedSES C' C'')
    (Γ' : ChainContraction C') (Γ'' : ChainContraction C'') :
    Nonempty (ChainContraction S.total) ∧
    ∀ (Γ_tot : ChainContraction S.total),
      ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
        reidemeisterTorsion S.total Γ_tot =
          ε * reidemeisterTorsion C' Γ' * reidemeisterTorsion C'' Γ'' := by
  let Γ₀ := totalContraction S Γ' Γ''
  refine ⟨⟨Γ₀⟩, ?_⟩
  intro Γ_tot
  rw [(part1_well_defined R S.total Γ₀ Γ_tot).2]
  let eEven : (Fin (C'.n₀ + C''.n₀) ⊕ Fin (C'.n₂ + C''.n₂)) ≃
      ((Fin C'.n₀ ⊕ Fin C'.n₂) ⊕ (Fin C''.n₀ ⊕ Fin C''.n₂)) :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans sumShuffle
  let eOdd : (Fin (C'.n₁ + C''.n₁) ⊕ Fin (C'.n₃ + C''.n₃)) ≃
      ((Fin C'.n₁ ⊕ Fin C'.n₃) ⊕ (Fin C''.n₁ ⊕ Fin C''.n₃)) :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans sumShuffle
  let eBlock : ((Fin C'.n₀ ⊕ Fin C'.n₂) ⊕ (Fin C''.n₀ ⊕ Fin C''.n₂)) ≃
      ((Fin C'.n₁ ⊕ Fin C'.n₃) ⊕ (Fin C''.n₁ ⊕ Fin C''.n₃)) :=
    Equiv.sumCongr (evenToOddEquiv C') (evenToOddEquiv C'')
  let B : Matrix (Fin C'.n₀ ⊕ Fin C'.n₂) (Fin C''.n₀ ⊕ Fin C''.n₂) R :=
    (Matrix.fromBlocks S.φ₁ 0 (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) S.φ₃).submatrix id (evenToOddEquiv C'')
  let Mblock : Matrix ((Fin C'.n₀ ⊕ Fin C'.n₂) ⊕ (Fin C''.n₀ ⊕ Fin C''.n₂))
      ((Fin C'.n₀ ⊕ Fin C'.n₂) ⊕ (Fin C''.n₀ ⊕ Fin C''.n₂)) R :=
    Matrix.fromBlocks (torsionMatrix C' Γ') B 0 (torsionMatrix C'' Γ'')
  let eCol : (Fin (C'.n₀ + C''.n₀) ⊕ Fin (C'.n₂ + C''.n₂)) ≃
      ((Fin C'.n₀ ⊕ Fin C'.n₂) ⊕ (Fin C''.n₀ ⊕ Fin C''.n₂)) :=
    ((evenToOddEquiv S.total).trans eOdd).trans eBlock.symm
  have hmat : torsionMatrix S.total Γ₀ = Mblock.submatrix eEven eCol := by
    ext i j
    change (Matrix.fromBlocks S.total.d₁ 0 Γ₀.Γ₁ S.total.d₃) i (evenToOddEquiv S.total j) =
      Mblock (eEven i) (eCol j)
    have hcol : eBlock (eCol j) = eOdd (evenToOddEquiv S.total j) := by
      dsimp [eCol]; exact eBlock.apply_symm_apply _
    rcases i with i₀ | i₂
    · rcases hi : finSumFinEquiv.symm i₀ with a₀ | b₀
      · have h1 : eEven (Sum.inl i₀) = Sum.inl (Sum.inl a₀) := by
          change sumShuffle (Sum.inl (finSumFinEquiv.symm i₀)) = _; rw [hi]; rfl
        rcases hj : evenToOddEquiv S.total j with j₁ | j₃
        · rcases hj' : finSumFinEquiv.symm j₁ with a₁ | b₁
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inl a₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inl a₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ (finSumFinEquiv.symm i₀)
              (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock, torsionMatrix]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inl b₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inl b₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ (finSumFinEquiv.symm i₀)
              (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock, B]
        · rcases hj' : finSumFinEquiv.symm j₃ with a₃ | b₃
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inr a₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inr a₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change (0 : R) = _; simp [Mblock, torsionMatrix]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inr b₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inr b₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change (0 : R) = _; simp [Mblock, B]
      · have h1 : eEven (Sum.inl i₀) = Sum.inr (Sum.inl b₀) := by
          change sumShuffle (Sum.inl (finSumFinEquiv.symm i₀)) = _; rw [hi]; rfl
        rcases hj : evenToOddEquiv S.total j with j₁ | j₃
        · rcases hj' : finSumFinEquiv.symm j₁ with a₁ | b₁
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inl a₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inl a₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ (finSumFinEquiv.symm i₀)
              (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inl b₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inl b₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ (finSumFinEquiv.symm i₀)
              (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock, torsionMatrix]
        · rcases hj' : finSumFinEquiv.symm j₃ with a₃ | b₃
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inr a₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inr a₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change (0 : R) = _; simp [Mblock]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inr b₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inr b₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change (0 : R) = _; simp [Mblock, torsionMatrix]
    · rcases hi : finSumFinEquiv.symm i₂ with a₂ | b₂
      · have h1 : eEven (Sum.inr i₂) = Sum.inl (Sum.inr a₂) := by
          change sumShuffle (Sum.inr (finSumFinEquiv.symm i₂)) = _; rw [hi]; rfl
        rcases hj : evenToOddEquiv S.total j with j₁ | j₃
        · rcases hj' : finSumFinEquiv.symm j₁ with a₁ | b₁
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inl a₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inl a₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁
              (finSumFinEquiv.symm i₂) (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock, torsionMatrix]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inl b₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inl b₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁
              (finSumFinEquiv.symm i₂) (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock, B]
        · rcases hj' : finSumFinEquiv.symm j₃ with a₃ | b₃
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inr a₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inr a₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ (finSumFinEquiv.symm i₂)
              (finSumFinEquiv.symm j₃) = _
            rw [hi, hj']; simp [Mblock, torsionMatrix]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inr b₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inr b₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ (finSumFinEquiv.symm i₂)
              (finSumFinEquiv.symm j₃) = _
            rw [hi, hj']; simp [Mblock, B]
      · have h1 : eEven (Sum.inr i₂) = Sum.inr (Sum.inr b₂) := by
          change sumShuffle (Sum.inr (finSumFinEquiv.symm i₂)) = _; rw [hi]; rfl
        rcases hj : evenToOddEquiv S.total j with j₁ | j₃
        · rcases hj' : finSumFinEquiv.symm j₁ with a₁ | b₁
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inl a₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inl a₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁
              (finSumFinEquiv.symm i₂) (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inl b₁)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inl (finSumFinEquiv.symm j₁)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inl b₁)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks Γ'.Γ₁ (-(Γ'.Γ₁ * S.φ₂ * Γ''.Γ₁)) 0 Γ''.Γ₁
              (finSumFinEquiv.symm i₂) (finSumFinEquiv.symm j₁) = _
            rw [hi, hj']; simp [Mblock, torsionMatrix]
        · rcases hj' : finSumFinEquiv.symm j₃ with a₃ | b₃
          · have h2 : eCol j = Sum.inl ((evenToOddEquiv C').symm (Sum.inr a₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inl ((evenToOddEquiv C') ((evenToOddEquiv C').symm (Sum.inr a₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ (finSumFinEquiv.symm i₂)
              (finSumFinEquiv.symm j₃) = _
            rw [hi, hj']; simp [Mblock]
          · have h2 : eCol j = Sum.inr ((evenToOddEquiv C'').symm (Sum.inr b₃)) := by
              apply eBlock.injective; rw [hcol, hj]
              change sumShuffle (Sum.inr (finSumFinEquiv.symm j₃)) =
                Sum.inr ((evenToOddEquiv C'') ((evenToOddEquiv C'').symm (Sum.inr b₃)))
              rw [hj', Equiv.apply_symm_apply]; rfl
            erw [h1, h2]
            change Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ (finSumFinEquiv.symm i₂)
              (finSumFinEquiv.symm j₃) = _
            rw [hi, hj']; simp [Mblock, torsionMatrix]
  rcases det_submatrix_equiv_pair Mblock eEven eCol with ⟨ε, hε, hdet⟩
  refine ⟨ε, hε, ?_⟩
  unfold reidemeisterTorsion
  rw [hmat]
  erw [hdet]
  dsimp only [Mblock]
  rw [Matrix.det_fromBlocks_zero₂₁, mul_assoc]

/-! ## 4. Part 3: Simple Homotopy Invariance & Relative CW-Pair Reduction -/

/-- Explicit contraction of the subcomplex `C'` extracted from a contraction of
`S.total` and a contraction of the quotient `C''`. -/
private def subContraction {R : Type*} [CommRing R] {C' C'' : BasedComplex4 R}
    (S : BasedSES C' C'') (Γ : ChainContraction S.total) (Γ'' : ChainContraction C'') :
    ChainContraction C' := by
  let G₀ := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Γ.Γ₀
  let G₁ := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Γ.Γ₁
  let G₂ := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Γ.Γ₂
  let A₀ : Matrix (Fin C'.n₁) (Fin C'.n₀) R := G₀.toBlocks₁₁
  let C₀ : Matrix (Fin C''.n₁) (Fin C'.n₀) R := G₀.toBlocks₂₁
  let A₁ : Matrix (Fin C'.n₂) (Fin C'.n₁) R := G₁.toBlocks₁₁
  let C₁ : Matrix (Fin C''.n₂) (Fin C'.n₁) R := G₁.toBlocks₂₁
  let A₂ : Matrix (Fin C'.n₃) (Fin C'.n₂) R := G₂.toBlocks₁₁
  let C₂ : Matrix (Fin C''.n₃) (Fin C'.n₂) R := G₂.toBlocks₂₁
  have hG₀ : Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ * G₀ = 1 := by
    have h : (S.total.d₁ * Γ.Γ₀).submatrix finSumFinEquiv finSumFinEquiv = 1 := by
      have h' := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) Γ.h₀
      exact h'.trans (reindex_one finSumFinEquiv.symm)
    erw [← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv] at h
    simpa [G₀, BasedSES.total, Matrix.reindex_apply, Matrix.submatrix_submatrix] using h
  have hG₁ : G₀ * Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ +
      Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂ * G₁ = 1 := by
    have h : (Γ.Γ₀ * S.total.d₁).submatrix finSumFinEquiv finSumFinEquiv +
        (S.total.d₂ * Γ.Γ₁).submatrix finSumFinEquiv finSumFinEquiv = 1 := by
      have h' := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) Γ.h₁
      exact h'.trans (reindex_one finSumFinEquiv.symm)
    erw [← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv,
      ← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv] at h
    simpa [G₀, G₁, BasedSES.total, Matrix.reindex_apply, Matrix.submatrix_submatrix] using h
  have hG₂ : G₁ * Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂ +
      Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ * G₂ = 1 := by
    have h : (Γ.Γ₁ * S.total.d₂).submatrix finSumFinEquiv finSumFinEquiv +
        (S.total.d₃ * Γ.Γ₂).submatrix finSumFinEquiv finSumFinEquiv = 1 := by
      have h' := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) Γ.h₂
      exact h'.trans (reindex_one finSumFinEquiv.symm)
    erw [← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv,
      ← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv] at h
    simpa [G₁, G₂, BasedSES.total, Matrix.reindex_apply, Matrix.submatrix_submatrix] using h
  have hG₃ : G₂ * Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ = 1 := by
    have h : (Γ.Γ₂ * S.total.d₃).submatrix finSumFinEquiv finSumFinEquiv = 1 := by
      have h' := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) Γ.h₃
      exact h'.trans (reindex_one finSumFinEquiv.symm)
    erw [← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv] at h
    simpa [G₂, BasedSES.total, Matrix.reindex_apply, Matrix.submatrix_submatrix] using h
  have hG₀_bl : Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ *
      Matrix.fromBlocks G₀.toBlocks₁₁ G₀.toBlocks₁₂ G₀.toBlocks₂₁ G₀.toBlocks₂₂ = 1 := by
    simpa [Matrix.fromBlocks_toBlocks] using hG₀
  have hG₁_bl : Matrix.fromBlocks G₀.toBlocks₁₁ G₀.toBlocks₁₂ G₀.toBlocks₂₁ G₀.toBlocks₂₂ *
        Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁ +
      Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂ *
        Matrix.fromBlocks G₁.toBlocks₁₁ G₁.toBlocks₁₂ G₁.toBlocks₂₁ G₁.toBlocks₂₂ = 1 := by
    simpa [Matrix.fromBlocks_toBlocks] using hG₁
  have hG₂_bl : Matrix.fromBlocks G₁.toBlocks₁₁ G₁.toBlocks₁₂ G₁.toBlocks₂₁ G₁.toBlocks₂₂ *
        Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂ +
      Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ *
        Matrix.fromBlocks G₂.toBlocks₁₁ G₂.toBlocks₁₂ G₂.toBlocks₂₁ G₂.toBlocks₂₂ = 1 := by
    simpa [Matrix.fromBlocks_toBlocks] using hG₂
  have hG₃_bl : Matrix.fromBlocks G₂.toBlocks₁₁ G₂.toBlocks₁₂ G₂.toBlocks₂₁ G₂.toBlocks₂₂ *
      Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃ = 1 := by
    simpa [Matrix.fromBlocks_toBlocks] using hG₃
  rw [Matrix.fromBlocks_multiply] at hG₀_bl hG₃_bl
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add] at hG₁_bl hG₂_bl
  have h0_11 : C'.d₁ * A₀ + S.φ₁ * C₀ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ hG₀_bl
    simpa [A₀, C₀, toBlocks₁₁_one] using this
  have h0_21 : C''.d₁ * C₀ = 0 := by
    have := congrArg Matrix.toBlocks₂₁ hG₀_bl
    simpa [C₀, toBlocks₂₁_one] using this
  have h1_11 : A₀ * C'.d₁ + C'.d₂ * A₁ + S.φ₂ * C₁ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ hG₁_bl
    simpa [A₀, A₁, C₁, add_assoc, toBlocks₁₁_one] using this
  have h1_21 : C₀ * C'.d₁ + C''.d₂ * C₁ = 0 := by
    have := congrArg Matrix.toBlocks₂₁ hG₁_bl
    simpa [C₀, C₁, toBlocks₂₁_one] using this
  have h2_11 : A₁ * C'.d₂ + C'.d₃ * A₂ + S.φ₃ * C₂ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ hG₂_bl
    simpa [A₁, A₂, C₂, add_assoc, toBlocks₁₁_one] using this
  have h2_21 : C₁ * C'.d₂ + C''.d₃ * C₂ = 0 := by
    have := congrArg Matrix.toBlocks₂₁ hG₂_bl
    simpa [C₁, C₂, toBlocks₂₁_one] using this
  have h3_11 : A₂ * C'.d₃ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ hG₃_bl
    simpa [A₂, toBlocks₁₁_one] using this
  have hφ₁₂ : C'.d₁ * S.φ₂ = -(S.φ₁ * C''.d₂) := eq_neg_of_add_eq_zero_left S.h₁₂
  have hφ₂₃ : C'.d₂ * S.φ₃ = -(S.φ₂ * C''.d₃) := eq_neg_of_add_eq_zero_left S.h₂₃
  have hC₀d₁ : C₀ * C'.d₁ = -(C''.d₂ * C₁) := eq_neg_of_add_eq_zero_left h1_21
  have hC₁d₂ : C₁ * C'.d₂ = -(C''.d₃ * C₂) := eq_neg_of_add_eq_zero_left h2_21
  refine
    { Γ₀ := A₀ - S.φ₂ * Γ''.Γ₁ * C₀
      Γ₁ := A₁ - S.φ₃ * Γ''.Γ₂ * C₁
      Γ₂ := A₂
      h₀ := ?_
      h₁ := ?_
      h₂ := ?_
      h₃ := h3_11 }
  · calc C'.d₁ * (A₀ - S.φ₂ * Γ''.Γ₁ * C₀)
        = C'.d₁ * A₀ - (C'.d₁ * S.φ₂) * (Γ''.Γ₁ * C₀) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = C'.d₁ * A₀ + S.φ₁ * (C''.d₂ * Γ''.Γ₁) * C₀ := by
            rw [hφ₁₂, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_assoc]
      _ = C'.d₁ * A₀ + S.φ₁ * (1 - Γ''.Γ₀ * C''.d₁) * C₀ := by
            rw [eq_sub_of_add_eq' Γ''.h₁]
      _ = C'.d₁ * A₀ + S.φ₁ * C₀ - S.φ₁ * Γ''.Γ₀ * (C''.d₁ * C₀) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← add_sub_assoc]
            simp only [Matrix.mul_assoc]
      _ = C'.d₁ * A₀ + S.φ₁ * C₀ := by rw [h0_21, Matrix.mul_zero, sub_zero]
      _ = 1 := h0_11
  · calc (A₀ - S.φ₂ * Γ''.Γ₁ * C₀) * C'.d₁ + C'.d₂ * (A₁ - S.φ₃ * Γ''.Γ₂ * C₁)
        = A₀ * C'.d₁ - S.φ₂ * Γ''.Γ₁ * (C₀ * C'.d₁) +
          (C'.d₂ * A₁ - (C'.d₂ * S.φ₃) * (Γ''.Γ₂ * C₁)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_assoc, Matrix.mul_assoc]
      _ = A₀ * C'.d₁ + S.φ₂ * (Γ''.Γ₁ * C''.d₂) * C₁ +
          (C'.d₂ * A₁ + S.φ₂ * (C''.d₃ * Γ''.Γ₂) * C₁) := by
            rw [hC₀d₁, hφ₂₃, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, sub_neg_eq_add]
            simp [Matrix.mul_assoc]
      _ = A₀ * C'.d₁ + C'.d₂ * A₁ + S.φ₂ * (Γ''.Γ₁ * C''.d₂ + C''.d₃ * Γ''.Γ₂) * C₁ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            abel
      _ = A₀ * C'.d₁ + C'.d₂ * A₁ + S.φ₂ * C₁ := by rw [Γ''.h₂, Matrix.mul_one]
      _ = 1 := h1_11
  · calc (A₁ - S.φ₃ * Γ''.Γ₂ * C₁) * C'.d₂ + C'.d₃ * A₂
        = A₁ * C'.d₂ - S.φ₃ * Γ''.Γ₂ * (C₁ * C'.d₂) + C'.d₃ * A₂ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = A₁ * C'.d₂ + S.φ₃ * (Γ''.Γ₂ * C''.d₃) * C₂ + C'.d₃ * A₂ := by
            rw [hC₁d₂, Matrix.mul_neg, sub_neg_eq_add]
            simp [Matrix.mul_assoc]
      _ = A₁ * C'.d₂ + C'.d₃ * A₂ + S.φ₃ * C₂ := by
            rw [Γ''.h₃, Matrix.mul_one]
            abel
      _ = 1 := h2_11

private def elemContraction (R : Type*) [CommRing R] (k : Fin 3) (u : Rˣ) :
    ChainContraction (elemComplex R k u) :=
  match k with
  | ⟨0, _⟩ =>
    { Γ₀ := Matrix.of (fun _ _ => u⁻¹.1)
      Γ₁ := 0
      Γ₂ := 0
      h₀ := mul_of_const_one u.1 u⁻¹.1 u.mul_inv
      h₁ := by
        rw [Matrix.mul_zero, add_zero]
        exact mul_of_const_one u⁻¹.1 u.1 u.inv_mul
      h₂ := by ext i; exact Fin.elim0 i
      h₃ := by ext i; exact Fin.elim0 i }
  | ⟨1, _⟩ =>
    { Γ₀ := 0
      Γ₁ := Matrix.of (fun _ _ => u⁻¹.1)
      Γ₂ := 0
      h₀ := by ext i; exact Fin.elim0 i
      h₁ := by
        rw [Matrix.zero_mul, zero_add]
        exact mul_of_const_one u.1 u⁻¹.1 u.mul_inv
      h₂ := by
        rw [Matrix.mul_zero, add_zero]
        exact mul_of_const_one u⁻¹.1 u.1 u.inv_mul
      h₃ := by ext i; exact Fin.elim0 i }
  | ⟨2, _⟩ =>
    { Γ₀ := 0
      Γ₁ := 0
      Γ₂ := Matrix.of (fun _ _ => u⁻¹.1)
      h₀ := by ext i; exact Fin.elim0 i
      h₁ := by ext i; exact Fin.elim0 i
      h₂ := by
        rw [Matrix.zero_mul, zero_add]
        exact mul_of_const_one u.1 u⁻¹.1 u.mul_inv
      h₃ := mul_of_const_one u⁻¹.1 u.1 u.inv_mul }

private lemma elemComplex_torsion_mem {R : Type*} [CommRing R] (U : TrivialUnits R)
    (k : Fin 3) (u : Rˣ) (hu : U.mem u.1) :
    U.mem (reidemeisterTorsion (elemComplex R k u) (elemContraction R k u)) := by
  match k with
  | ⟨0, _⟩ =>
    have hdet : reidemeisterTorsion (elemComplex R ⟨0, by decide⟩ u)
        (elemContraction R ⟨0, by decide⟩ u) = u.1 := by
      unfold reidemeisterTorsion torsionMatrix
      have he : evenToOddEquiv (elemComplex R ⟨0, by decide⟩ u) = Equiv.refl _ := by
        ext x
        rcases x with x | x
        · fin_cases x; rfl
        · exact Fin.elim0 x
      rw [he]
      dsimp only [elemComplex, elemContraction]
      erw [Matrix.submatrix_id_id, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
      erw [Matrix.det_isEmpty]
      rw [mul_one]
      rfl
    rw [hdet]
    exact hu
  | ⟨1, _⟩ =>
    have hdet : reidemeisterTorsion (elemComplex R ⟨1, by decide⟩ u)
        (elemContraction R ⟨1, by decide⟩ u) = u⁻¹.1 := by
      unfold reidemeisterTorsion torsionMatrix
      let e : Fin 1 ≃ (Fin 0 ⊕ Fin 1) :=
        { toFun := Sum.inr
          invFun := fun x => match x with | Sum.inl a => Fin.elim0 a | Sum.inr b => b
          left_inv := fun _ => rfl
          right_inv := fun x => match x with | Sum.inl a => Fin.elim0 a | Sum.inr _ => rfl }
      dsimp only [elemComplex, elemContraction]
      erw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
      rfl
    rw [hdet]
    exact U.inv_mem u hu
  | ⟨2, _⟩ =>
    have hdet : reidemeisterTorsion (elemComplex R ⟨2, by decide⟩ u)
        (elemContraction R ⟨2, by decide⟩ u) = u.1 := by
      unfold reidemeisterTorsion torsionMatrix
      have he : evenToOddEquiv (elemComplex R ⟨2, by decide⟩ u) = Equiv.refl _ := by
        ext x
        rcases x with x | x
        · exact Fin.elim0 x
        · fin_cases x; rfl
      rw [he]
      dsimp only [elemComplex, elemContraction]
      erw [Matrix.submatrix_id_id, Matrix.det_fromBlocks_zero₂₁, Matrix.det_isEmpty, one_mul,
        Matrix.det_unique]
      rfl
    rw [hdet]
    exact hu

private lemma simpleHomotopyEquiv_nonempty {R : Type*} [CommRing R] (U : TrivialUnits R)
    {C₁ C₂ : BasedComplex4 R} (h : SimpleHomotopyEquiv U C₁ C₂) :
    Nonempty (ChainContraction C₁) ↔ Nonempty (ChainContraction C₂) := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | expand C k u _ S =>
    constructor
    · rintro ⟨Γ⟩
      exact ⟨totalContraction S Γ (elemContraction R k u)⟩
    · rintro ⟨Γ⟩
      exact ⟨subContraction S Γ (elemContraction R k u)⟩

private theorem part3_simple_homotopy (R : Type) [CommRing R] (U : TrivialUnits R)
    (C₁ C₂ : BasedComplex4 R) (h : SimpleHomotopyEquiv U C₁ C₂) :
    ∀ (Γ₁ : ChainContraction C₁) (Γ₂ : ChainContraction C₂),
      ∃ u : R, U.mem u ∧ reidemeisterTorsion C₂ Γ₂ = u * reidemeisterTorsion C₁ Γ₁ := by
  induction h with
  | refl C =>
    intro Γ₁ Γ₂
    refine ⟨1, U.one_mem, ?_⟩
    rw [one_mul, (part1_well_defined R C Γ₁ Γ₂).2]
  | @symm C₁ C₂ _ ih =>
    intro Γ₂ Γ₁
    rcases ih Γ₁ Γ₂ with ⟨u, hu, heq⟩
    rcases (part1_well_defined R C₁ Γ₁ Γ₁).1 with ⟨t₁, ht₁⟩
    rcases (part1_well_defined R C₂ Γ₂ Γ₂).1 with ⟨t₂, ht₂⟩
    have hu_unit : IsUnit u := by
      refine ⟨⟨u, t₂⁻¹.1 * t₁.1, ?_, ?_⟩, rfl⟩
      · calc u * (t₂⁻¹.1 * t₁.1) = t₂⁻¹.1 * (u * t₁.1) := by ring
          _ = t₂⁻¹.1 * t₂.1 := by rw [ht₁, ← heq, ht₂]
          _ = 1 := t₂.inv_mul
      · calc (t₂⁻¹.1 * t₁.1) * u = t₂⁻¹.1 * (u * t₁.1) := by ring
          _ = t₂⁻¹.1 * t₂.1 := by rw [ht₁, ← heq, ht₂]
          _ = 1 := t₂.inv_mul
    rcases hu_unit with ⟨u', rfl⟩
    refine ⟨u'⁻¹.1, U.inv_mem u' hu, ?_⟩
    calc reidemeisterTorsion C₁ Γ₁
        = 1 * reidemeisterTorsion C₁ Γ₁ := (one_mul _).symm
      _ = (u'⁻¹.1 * u'.1) * reidemeisterTorsion C₁ Γ₁ := by rw [u'.inv_mul]
      _ = u'⁻¹.1 * (u'.1 * reidemeisterTorsion C₁ Γ₁) := mul_assoc _ _ _
      _ = u'⁻¹.1 * reidemeisterTorsion C₂ Γ₂ := by rw [← heq]
  | @trans C₁ C₂ C₃ h₁₂ _ ih₁ ih₂ =>
    intro Γ₁ Γ₃
    rcases (simpleHomotopyEquiv_nonempty U h₁₂).mp ⟨Γ₁⟩ with ⟨Γ₂⟩
    rcases ih₁ Γ₁ Γ₂ with ⟨u₁, hu₁, heq₁⟩
    rcases ih₂ Γ₂ Γ₃ with ⟨u₂, hu₂, heq₂⟩
    refine ⟨u₂ * u₁, U.mul_mem hu₂ hu₁, ?_⟩
    rw [heq₂, heq₁, mul_assoc]
  | expand C k u hu S =>
    intro Γ₁ Γ₂
    rcases (part2_multiplicativity R C (elemComplex R k u) S Γ₁ (elemContraction R k u)).2 Γ₂ with
      ⟨ε, hε, hmul⟩
    have hε_mem : U.mem ε := by
      rcases hε with rfl | rfl
      · exact U.one_mem
      · exact U.neg_one_mem
    have helem_mem : U.mem (reidemeisterTorsion (elemComplex R k u) (elemContraction R k u)) :=
      elemComplex_torsion_mem U k u hu
    refine ⟨ε * reidemeisterTorsion (elemComplex R k u) (elemContraction R k u),
      U.mul_mem hε_mem helem_mem, ?_⟩
    rw [hmul]
    ring

private theorem part3_relative_pair (R : Type) [CommRing R] (U : TrivialUnits R)
    (L₁ Q₁ L₂ Q₂ : BasedComplex4 R)
    (S₁ : BasedSES L₁ Q₁) (S₂ : BasedSES L₂ Q₂)
    (hL : SimpleHomotopyEquiv U L₁ L₂)
    (hK : SimpleHomotopyEquiv U S₁.total S₂.total)
    (ΓL₁ : ChainContraction L₁) (ΓL₂ : ChainContraction L₂)
    (ΓQ₁ : ChainContraction Q₁) (ΓQ₂ : ChainContraction Q₂) :
    ∃ u : R, U.mem u ∧ reidemeisterTorsion Q₂ ΓQ₂ = u * reidemeisterTorsion Q₁ ΓQ₁ := by
  let ΓK₁ := totalContraction S₁ ΓL₁ ΓQ₁
  let ΓK₂ := totalContraction S₂ ΓL₂ ΓQ₂
  rcases (part2_multiplicativity R L₁ Q₁ S₁ ΓL₁ ΓQ₁).2 ΓK₁ with ⟨ε₁, hε₁, hm₁⟩
  rcases (part2_multiplicativity R L₂ Q₂ S₂ ΓL₂ ΓQ₂).2 ΓK₂ with ⟨ε₂, hε₂, hm₂⟩
  rcases part3_simple_homotopy R U L₁ L₂ hL ΓL₁ ΓL₂ with ⟨uL, huL, heqL⟩
  rcases part3_simple_homotopy R U S₁.total S₂.total hK ΓK₁ ΓK₂ with ⟨uK, huK, heqK⟩
  rcases (part1_well_defined R L₁ ΓL₁ ΓL₁).1 with ⟨tL₁, htL₁⟩
  rcases (part1_well_defined R L₂ ΓL₂ ΓL₂).1 with ⟨tL₂, htL₂⟩
  have huL_unit : IsUnit uL := by
    refine ⟨⟨uL, tL₂⁻¹.1 * tL₁.1, ?_, ?_⟩, rfl⟩
    · calc uL * (tL₂⁻¹.1 * tL₁.1) = tL₂⁻¹.1 * (uL * tL₁.1) := by ring
        _ = tL₂⁻¹.1 * tL₂.1 := by rw [htL₁, ← heqL, htL₂]
        _ = 1 := tL₂.inv_mul
    · calc (tL₂⁻¹.1 * tL₁.1) * uL = tL₂⁻¹.1 * (uL * tL₁.1) := by ring
        _ = tL₂⁻¹.1 * tL₂.1 := by rw [htL₁, ← heqL, htL₂]
        _ = 1 := tL₂.inv_mul
  rcases huL_unit with ⟨uL', rfl⟩
  have hε₁_mem : U.mem ε₁ := hε₁.elim (fun h => h ▸ U.one_mem) (fun h => h ▸ U.neg_one_mem)
  have hε₂_mem : U.mem ε₂ := hε₂.elim (fun h => h ▸ U.one_mem) (fun h => h ▸ U.neg_one_mem)
  have hε₂_sq : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> ring
  refine ⟨ε₂ * uL'⁻¹.1 * uK * ε₁,
    U.mul_mem (U.mul_mem (U.mul_mem hε₂_mem (U.inv_mem uL' huL)) huK) hε₁_mem, ?_⟩
  have hkey : ε₂ * uL'.1 * tL₁.1 * reidemeisterTorsion Q₂ ΓQ₂ =
      uK * ε₁ * tL₁.1 * reidemeisterTorsion Q₁ ΓQ₁ := by
    calc ε₂ * uL'.1 * tL₁.1 * reidemeisterTorsion Q₂ ΓQ₂
        = ε₂ * (uL'.1 * reidemeisterTorsion L₁ ΓL₁) * reidemeisterTorsion Q₂ ΓQ₂ := by
            rw [htL₁]; ring
      _ = ε₂ * reidemeisterTorsion L₂ ΓL₂ * reidemeisterTorsion Q₂ ΓQ₂ := by rw [← heqL]
      _ = reidemeisterTorsion S₂.total ΓK₂ := hm₂.symm
      _ = uK * reidemeisterTorsion S₁.total ΓK₁ := heqK
      _ = uK * (ε₁ * reidemeisterTorsion L₁ ΓL₁ * reidemeisterTorsion Q₁ ΓQ₁) := by rw [hm₁]
      _ = uK * ε₁ * tL₁.1 * reidemeisterTorsion Q₁ ΓQ₁ := by rw [htL₁]; ring
  calc reidemeisterTorsion Q₂ ΓQ₂
      = (ε₂ * ε₂) * (uL'⁻¹.1 * uL'.1) * (tL₁⁻¹.1 * tL₁.1) * reidemeisterTorsion Q₂ ΓQ₂ := by
          rw [hε₂_sq, uL'.inv_mul, tL₁.inv_mul]; ring
    _ = ε₂ * uL'⁻¹.1 * tL₁⁻¹.1 * (ε₂ * uL'.1 * tL₁.1 * reidemeisterTorsion Q₂ ΓQ₂) := by ring
    _ = ε₂ * uL'⁻¹.1 * tL₁⁻¹.1 * (uK * ε₁ * tL₁.1 * reidemeisterTorsion Q₁ ΓQ₁) := by rw [hkey]
    _ = (ε₂ * uL'⁻¹.1 * uK * ε₁) * (tL₁⁻¹.1 * tL₁.1) * reidemeisterTorsion Q₁ ΓQ₁ := by ring
    _ = (ε₂ * uL'⁻¹.1 * uK * ε₁) * reidemeisterTorsion Q₁ ΓQ₁ := by rw [tL₁.inv_mul, mul_one]

/-! ## 5. Part 4: Milnor Lens Space Separation `L(7, 1)` vs `L(7, 2)` -/

private def lensContraction71 : ChainContraction (lensComplex 1) where
  Γ₀ := Matrix.of (fun _ _ => (5 : ZMod 29))
  Γ₁ := 0
  Γ₂ := Matrix.of (fun _ _ => (5 : ZMod 29))
  h₀ := by ext i j; fin_cases i; fin_cases j; decide
  h₁ := by ext i j; fin_cases i; fin_cases j; decide
  h₂ := by ext i j; fin_cases i; fin_cases j; decide
  h₃ := by ext i j; fin_cases i; fin_cases j; decide

private def lensContraction72 : ChainContraction (lensComplex 2) where
  Γ₀ := Matrix.of (fun _ _ => (26 : ZMod 29))
  Γ₁ := 0
  Γ₂ := Matrix.of (fun _ _ => (5 : ZMod 29))
  h₀ := by ext i j; fin_cases i; fin_cases j; decide
  h₁ := by ext i j; fin_cases i; fin_cases j; decide
  h₂ := by ext i j; fin_cases i; fin_cases j; decide
  h₃ := by ext i j; fin_cases i; fin_cases j; decide

private lemma lensComplex_torsion (q : Nat) (Γ : ChainContraction (lensComplex q))
    (hΓ₁ : Γ.Γ₁ = 0) :
    reidemeisterTorsion (lensComplex q) Γ = ((7 : ZMod 29) ^ q - 1) * ((7 : ZMod 29) - 1) := by
  unfold reidemeisterTorsion torsionMatrix
  have he : evenToOddEquiv (lensComplex q) = Equiv.refl _ := by
    ext x
    rcases x with x | x <;> fin_cases x <;> rfl
  rw [he, hΓ₁]
  change (Matrix.fromBlocks (Matrix.of (fun (_ _ : Fin 1) => (7 : ZMod 29) ^ q - 1)) 0 0
    (Matrix.of (fun (_ _ : Fin 1) => (7 : ZMod 29) - 1))).det = _
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.det_unique]
  rfl

private theorem part4_lens_separation :
    (∃ Γ₁ : ChainContraction (lensComplex 1), reidemeisterTorsion (lensComplex 1) Γ₁ = 7) ∧
    (∃ Γ₂ : ChainContraction (lensComplex 2), reidemeisterTorsion (lensComplex 2) Γ₂ = 27) ∧
    ¬ SimpleHomotopyEquiv lensTrivialUnits (lensComplex 1) (lensComplex 2) := by
  have hτ₁ : reidemeisterTorsion (lensComplex 1) lensContraction71 = 7 := by
    rw [lensComplex_torsion 1 lensContraction71 rfl]
    decide
  have hτ₂ : reidemeisterTorsion (lensComplex 2) lensContraction72 = 27 := by
    rw [lensComplex_torsion 2 lensContraction72 rfl]
    decide
  refine ⟨⟨lensContraction71, hτ₁⟩, ⟨lensContraction72, hτ₂⟩, ?_⟩
  intro hsim
  rcases part3_simple_homotopy (ZMod 29) lensTrivialUnits (lensComplex 1) (lensComplex 2)
      hsim lensContraction71 lensContraction72 with ⟨u, ⟨k, hk⟩, heq⟩
  rw [hτ₁, hτ₂] at heq
  have hno : ∀ m : Fin 7,
      (27 : ZMod 29) ≠ (7 : ZMod 29) ^ m.val * 7 ∧
      (27 : ZMod 29) ≠ -((7 : ZMod 29) ^ m.val) * 7 := by
    decide
  rcases hk with rfl | rfl
  · exact (hno k).1 heq
  · exact (hno k).2 heq

end OMA.P_mo_513380

theorem OMA.solution : type_of% @OMA.S_mo_513380.main :=
  ⟨OMA.P_mo_513380.part1_well_defined,
   OMA.P_mo_513380.part2_multiplicativity,
   OMA.P_mo_513380.part3_simple_homotopy,
   OMA.P_mo_513380.part3_relative_pair,
   OMA.P_mo_513380.part4_lens_separation⟩
