import OMAStatements.S_mo_188

namespace OMA.P_mo_188

open OMA.S_mo_188

/-! ### Part 1: Finite-dimensional pairing determinant -/

private lemma det_congruence (n : ℕ) (R : Type) [CommRing R]
    (P G : Matrix (Fin n) (Fin n) R) :
    Matrix.det (P * G * P.transpose) = Matrix.det P ^ 2 * Matrix.det G := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq, mul_right_comm]

private lemma det_conjugate (n : ℕ) (R : Type) [CommRing R]
    (P PInv T : Matrix (Fin n) (Fin n) R) (hP : P * PInv = 1) :
    Matrix.det (P * T * PInv) = Matrix.det T := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hP, Matrix.det_one, one_mul]

private lemma det_reference_ratio (n : ℕ) (R : Type) [CommRing R]
    (P PInv G G₀ G₀Inv : Matrix (Fin n) (Fin n) R)
    (hP : P * PInv = 1) (hP' : PInv * P = 1) (hG₀ : G₀ * G₀Inv = 1) :
    Matrix.det ((P * G * P.transpose) * (PInv.transpose * G₀Inv * PInv)) =
      Matrix.det (G * G₀Inv) ∧
    Matrix.det (G * G₀Inv) * Matrix.det G₀ = Matrix.det G := by
  constructor
  · have hT : P.transpose * PInv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hP', Matrix.transpose_one]
    have hmat : (P * G * P.transpose) * (PInv.transpose * G₀Inv * PInv) =
        P * (G * G₀Inv) * PInv := by
      calc
        P * G * P.transpose * (PInv.transpose * G₀Inv * PInv) =
            P * G * (P.transpose * PInv.transpose) * G₀Inv * PInv := by
            simp only [Matrix.mul_assoc]
        _ = P * (G * G₀Inv) * PInv := by
            rw [hT, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hmat]
    exact det_conjugate n R P PInv (G * G₀Inv) hP
  · rw [Matrix.det_mul, mul_assoc, mul_comm (Matrix.det G₀Inv), ← Matrix.det_mul,
      hG₀, Matrix.det_one, mul_one]

private lemma det_cocycle (n : ℕ) (R : Type) [CommRing R]
    (G₀Inv G₁ G₁Inv G₂ : Matrix (Fin n) (Fin n) R) (hG₁ : G₁ * G₁Inv = 1) :
    Matrix.det (G₂ * G₀Inv) = Matrix.det (G₂ * G₁Inv) * Matrix.det (G₁ * G₀Inv) := by
  have h1 : Matrix.det G₁Inv * Matrix.det G₁ = 1 := by
    rw [mul_comm, ← Matrix.det_mul, hG₁, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  calc
    Matrix.det G₂ * Matrix.det G₀Inv = Matrix.det G₂ * 1 * Matrix.det G₀Inv := by rw [mul_one]
    _ = Matrix.det G₂ * (Matrix.det G₁Inv * Matrix.det G₁) * Matrix.det G₀Inv := by rw [h1]
    _ = (Matrix.det G₂ * Matrix.det G₁Inv) * (Matrix.det G₁ * Matrix.det G₀Inv) := by
        simp only [mul_assoc]

private lemma no_gl_invariant_pairing_det (n : ℕ) (hn : 1 ≤ n)
    (D : Matrix (Fin n) (Fin n) ℚ → ℚ)
    (hscale : ∀ P G : Matrix (Fin n) (Fin n) ℚ, D (P * G * P.transpose) = Matrix.det P ^ 2 * D G)
    (hinv : ∀ P PInv G : Matrix (Fin n) (Fin n) ℚ,
      P * PInv = 1 → PInv * P = 1 → D (P * G * P.transpose) = D G)
    (G : Matrix (Fin n) (Fin n) ℚ) : D G = 0 := by
  let P : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun _ => (2 : ℚ))
  let PInv : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun _ => (2⁻¹ : ℚ))
  have hP : P * PInv = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (by norm_num)
    · rfl
  have hP' : PInv * P = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (by norm_num)
    · rfl
  have hdet : Matrix.det P = (2 : ℚ) ^ n := by
    simp [P, Matrix.det_diagonal]
  have heq : ((2 : ℚ) ^ n) ^ 2 * D G = D G := by
    have h1 := hscale P G
    have h2 := hinv P PInv G hP hP'
    rw [h2, hdet] at h1
    exact h1.symm
  have hgt : (1 : ℚ) < ((2 : ℚ) ^ n) ^ 2 := by
    have h2ge : (2 : ℚ) ≤ (2 : ℚ) ^ n := by
      have h1 : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ n :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hn
      simpa using h1
    have hsq : (4 : ℚ) ≤ ((2 : ℚ) ^ n) ^ 2 := by
      have hnonneg : (0 : ℚ) ≤ 2 := by norm_num
      have hmul := mul_le_mul h2ge h2ge hnonneg (le_trans hnonneg h2ge)
      rw [← sq, ← sq] at hmul
      have h4 : (2 : ℚ) ^ 2 = 4 := by norm_num
      rw [h4] at hmul
      exact hmul
    exact lt_of_lt_of_le (by norm_num : (1 : ℚ) < 4) hsq
  have hne : ((2 : ℚ) ^ n) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
  have hmul0 : (((2 : ℚ) ^ n) ^ 2 - 1) * D G = 0 := by
    rw [sub_mul, one_mul, heq, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left hne

/-! ### Part 2: Sylvester / Weinstein-Aronszajn determinant identity -/

private lemma sylvester_det (m r : ℕ) (R : Type) [CommRing R]
    (P : Matrix (Fin m) (Fin r) R) (Q : Matrix (Fin r) (Fin m) R) :
    Matrix.det (1 + P * Q) = Matrix.det (1 + Q * P) := by
  let M : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) R :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) (-P) Q (1 : Matrix (Fin r) (Fin r) R)
  let L₁ : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) R :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 (-Q) (1 : Matrix (Fin r) (Fin r) R)
  let L₂ : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) R :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) P 0 (1 : Matrix (Fin r) (Fin r) R)
  have hL₁ : Matrix.det L₁ = 1 := by
    dsimp only [L₁]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hL₂ : Matrix.det L₂ = 1 := by
    dsimp only [L₂]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hprod₁ : L₁ * M = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) (-P) 0 (1 + Q * P) := by
    dsimp only [L₁, M]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [add_comm]
  have hprod₂ : L₂ * M = Matrix.fromBlocks (1 + P * Q) 0 Q (1 : Matrix (Fin r) (Fin r) R) := by
    dsimp only [L₂, M]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp
  have hdet₁ : Matrix.det M = Matrix.det (1 + Q * P) := by
    have h := congrArg Matrix.det hprod₁
    rw [Matrix.det_mul, hL₁, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h
    exact h
  have hdet₂ : Matrix.det M = Matrix.det (1 + P * Q) := by
    have h := congrArg Matrix.det hprod₂
    rw [Matrix.det_mul, hL₂, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h
    exact h
  exact hdet₂.symm.trans hdet₁

/-! ### Part 3: Infinite-dimensional relative Fredholm determinant -/

private lemma fredholmDet_eq_fin_det (n m : ℕ) (R : Type) [CommRing R]
    (d : FiniteRankData (Fin n → R) R m) :
    fredholmDet d = Matrix.det (1 + d.toMatrix) := by
  let P : Matrix (Fin m) (Fin n) R := Matrix.of fun i b => d.φ i (Pi.single b 1)
  let Q : Matrix (Fin n) (Fin m) R := Matrix.of fun a j => d.u j a
  have hPQ : d.gramMatrix = P * Q := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [FiniteRankData.gramMatrix, P, Q, Matrix.of_apply]
    have hdecomp : d.u j = ∑ b : Fin n, d.u j b • Pi.single b (1 : R) := by
      funext a
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [Ne.symm hba]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hQP : d.toMatrix = Q * P := by
    ext a b
    rw [Matrix.mul_apply]
    simp [FiniteRankData.toMatrix, P, Q]
  unfold fredholmDet
  rw [hPQ, hQP]
  exact sylvester_det m n R P Q

private lemma fredholmDet_conj (V R : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (m : ℕ) (g : V ≃ₗ[R] V) (d : FiniteRankData V R m) :
    (∀ v : V, (d.conj g).op v = g.symm (d.op (g v))) ∧
    fredholmDet (d.conj g) = fredholmDet d := by
  constructor
  · intro v
    simp only [FiniteRankData.op, FiniteRankData.conj, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum, map_smul]
  · unfold fredholmDet
    congr 2
    ext i j
    simp [FiniteRankData.gramMatrix, FiniteRankData.conj]

private lemma fredholmDet_append (V R : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (m₁ m₂ : ℕ) (d₁ : FiniteRankData V R m₁) (d₂ : FiniteRankData V R m₂)
    (horth : ∀ (i : Fin m₁) (j : Fin m₂), d₁.φ i (d₂.u j) = 0) :
    (∀ v : V, (d₁.append d₂).op v = d₁.op v + d₂.op v) ∧
    fredholmDet (d₁.append d₂) = fredholmDet d₁ * fredholmDet d₂ := by
  constructor
  · intro v
    simp only [FiniteRankData.op, FiniteRankData.append, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smulRight_apply]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.addCases_right]
  · unfold fredholmDet
    have hreidx :
        Matrix.det (1 + (d₁.append d₂).gramMatrix) =
          Matrix.det (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
            (1 + (d₁.append d₂).gramMatrix)) :=
      (Matrix.det_reindex_self finSumFinEquiv.symm _).symm
    rw [hreidx]
    let B : Matrix (Fin m₂) (Fin m₁) R := Matrix.of fun j i => d₂.φ j (d₁.u i)
    have hblocks :
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (1 + (d₁.append d₂).gramMatrix) =
          Matrix.fromBlocks (1 + d₁.gramMatrix) 0 B (1 + d₂.gramMatrix) := by
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, Matrix.add_apply, Matrix.one_apply,
          FiniteRankData.gramMatrix, FiniteRankData.append, Matrix.of_apply,
          Fin.addCases_left, Matrix.fromBlocks_apply₁₁]
        have hcast : (Fin.castAdd m₂ i = Fin.castAdd m₂ j) ↔ (i = j) :=
          (Fin.castAdd_injective m₁ m₂).eq_iff
        simp [hcast]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.add_apply,
          Matrix.one_apply, FiniteRankData.gramMatrix, FiniteRankData.append,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        have hne : Fin.castAdd m₂ i ≠ Fin.natAdd m₁ j := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        simp [hne, horth i j]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.add_apply,
          Matrix.one_apply, FiniteRankData.gramMatrix, FiniteRankData.append,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Matrix.fromBlocks_apply₂₁,
          B]
        have hne : Fin.natAdd m₁ i ≠ Fin.castAdd m₂ j := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        simp [hne]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_right, Matrix.add_apply, Matrix.one_apply,
          FiniteRankData.gramMatrix, FiniteRankData.append, Matrix.of_apply,
          Fin.addCases_right, Matrix.fromBlocks_apply₂₂]
        have hcast : (Fin.natAdd m₁ i = Fin.natAdd m₁ j) ↔ (i = j) :=
          (Fin.natAdd_injective m₂ m₁).eq_iff
        simp [hcast]
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂]

private lemma inf_dim_witness (c : ℚ) :
    ∃ d : FiniteRankData (ℕ → ℚ) ℚ 1, fredholmDet d = 1 + c := by
  let d : FiniteRankData (ℕ → ℚ) ℚ 1 := {
    u := fun _ => fun n => if n = 0 then c else 0
    φ := fun _ => LinearMap.proj 0
  }
  refine ⟨d, ?_⟩
  unfold fredholmDet
  rw [Matrix.det_fin_one]
  simp [d, FiniteRankData.gramMatrix]

end OMA.P_mo_188

theorem OMA.solution : type_of% @OMA.S_mo_188.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n R _ P G
    exact OMA.P_mo_188.det_congruence n R P G
  · intro n R _ P PInv T hP
    exact OMA.P_mo_188.det_conjugate n R P PInv T hP
  · intro n R _ P PInv G G₀ G₀Inv hP hP' hG₀
    exact OMA.P_mo_188.det_reference_ratio n R P PInv G G₀ G₀Inv hP hP' hG₀
  · intro n R _ _ G₀Inv G₁ G₁Inv G₂ hG₁
    exact OMA.P_mo_188.det_cocycle n R G₀Inv G₁ G₁Inv G₂ hG₁
  · intro n hn D hscale hinv G
    exact OMA.P_mo_188.no_gl_invariant_pairing_det n hn D hscale hinv G
  · intro m r R _ P Q
    exact OMA.P_mo_188.sylvester_det m r R P Q
  · intro n m R _ d
    exact OMA.P_mo_188.fredholmDet_eq_fin_det n m R d
  · intro V R _ _ _ m g d
    exact OMA.P_mo_188.fredholmDet_conj V R m g d
  · intro V R _ _ _ m₁ m₂ d₁ d₂ horth
    exact OMA.P_mo_188.fredholmDet_append V R m₁ m₂ d₁ d₂ horth
  · exact OMA.P_mo_188.inf_dim_witness
