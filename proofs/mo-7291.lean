import OMAStatements.S_mo_7291

namespace OMA.P_mo_7291

section Helpers

private def finSplitEquiv {n m : ℕ} (hnm : n ≤ m) : Fin m ≃ Fin n ⊕ Fin (m - n) where
  toFun i :=
    if h : i.val < n then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - n, by omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr k => ⟨n + k.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega
  right_inv s := by
    cases s with
    | inl j =>
      simp [j.isLt]
    | inr k =>
      have h : ¬ (n + k.val < n) := by omega
      simp [h]

private def blockUpperMat {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

private lemma blockUpperMat_eq_reindex {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin n) (Fin n) R) :
    blockUpperMat (m := m) A =
      Matrix.reindex (finSplitEquiv hnm).symm (finSplitEquiv hnm).symm
        (Matrix.fromBlocks A 0 0 1) := by
  ext i j
  simp only [blockUpperMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    finSplitEquiv, Equiv.coe_fn_mk]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · simp [hi, hj]
  · have hne : i ≠ j := by intro h; subst h; exact hi hj
    simp [hi, hj, hne]
  · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    have hiff : (⟨i.val - n, by omega⟩ : Fin (m - n)) = ⟨j.val - n, by omega⟩ ↔ i = j := by
      constructor
      · intro h
        have h' : i.val - n = j.val - n := congrArg Fin.val h
        ext
        omega
      · intro h
        subst h
        rfl
    simp [hiff]

private lemma det_blockUpperMat {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin n) (Fin n) R) :
    (blockUpperMat (m := m) A).det = A.det := by
  rw [blockUpperMat_eq_reindex hnm A, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]

private lemma blockUpperMat_one {R : Type*} [CommRing R] {n m : ℕ} :
    blockUpperMat (m := m) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [blockUpperMat, Matrix.one_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte]
    have hiff : (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ ↔ i = j := by
      constructor
      · intro h
        have h' : i.val = j.val := congrArg (fun x : Fin n => x.val) h
        exact Fin.ext h'
      · intro h; subst h; rfl
    simp [hiff]
  · have hne : i ≠ j := by intro h; subst h; exact hj hi
    simp [hi, hj, hne]
  · have hne : i ≠ j := by intro h; subst h; exact hi hj
    simp [hi, hne]
  · simp [hi]

private lemma blockUpperMat_mul {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m)
    (A B : Matrix (Fin n) (Fin n) R) :
    blockUpperMat (m := m) A * blockUpperMat (m := m) B = blockUpperMat (m := m) (A * B) := by
  rw [blockUpperMat_eq_reindex hnm A, blockUpperMat_eq_reindex hnm B,
    blockUpperMat_eq_reindex hnm (A * B)]
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv _ _ _ (finSplitEquiv hnm), Matrix.fromBlocks_multiply]
  simp

private def blockUpperSL {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m) :
    Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin m) R where
  toFun A := ⟨blockUpperMat (m := m) A.val, by rw [det_blockUpperMat hnm, A.prop]⟩
  map_one' := by
    ext i j
    exact congrFun (congrFun (blockUpperMat_one (R := R) (n := n) (m := m)) i) j
  map_mul' A B := by
    ext i j
    exact congrFun (congrFun (blockUpperMat_mul hnm A.val B.val).symm i) j

private lemma blockUpperSL_injective {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m) :
    Function.Injective (blockUpperSL (R := R) hnm) := by
  intro A B hAB
  ext i j
  have h := congrFun (congrFun (congrArg Subtype.val hAB) ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  change blockUpperMat (m := m) A.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
    blockUpperMat (m := m) B.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ at h
  simpa [blockUpperMat, i.isLt, j.isLt] using h

private lemma blockUpperSL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n m : ℕ} (hnm : n ≤ m) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    blockUpperSL hnm (Matrix.SpecialLinearGroup.map f A) =
      Matrix.SpecialLinearGroup.map f (blockUpperSL hnm A) := by
  ext i j
  change blockUpperMat (m := m) (Matrix.map A.val f) i j = f (blockUpperMat (m := m) A.val i j)
  simp only [blockUpperMat, Matrix.map_apply]
  split_ifs <;> simp

private def contragredientSL {R : Type*} [CommRing R] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin n) R where
  toFun A := Matrix.SpecialLinearGroup.transpose A⁻¹
  map_one' := by
    ext i j
    simp [Matrix.SpecialLinearGroup.coe_transpose, Matrix.one_apply, eq_comm]
  map_mul' A B := by
    ext i j
    change Matrix.transpose (((A * B)⁻¹ : Matrix.SpecialLinearGroup (Fin n) R).val) i j =
      (Matrix.transpose ((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) R).val) *
        Matrix.transpose ((B⁻¹ : Matrix.SpecialLinearGroup (Fin n) R).val)) i j
    rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]

private lemma contragredientSL_injective {R : Type*} [CommRing R] (n : ℕ) :
    Function.Injective (contragredientSL (R := R) n) := by
  intro A B hAB
  have hinv : A⁻¹ = B⁻¹ := by
    ext i j
    exact congrFun (congrFun (congrArg Subtype.val hAB) j) i
  exact inv_injective hinv

private lemma contragredientSL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    contragredientSL n (Matrix.SpecialLinearGroup.map f A) =
      Matrix.SpecialLinearGroup.map f (contragredientSL n A) := by
  ext i j
  change (((Matrix.SpecialLinearGroup.map f A)⁻¹ : Matrix.SpecialLinearGroup (Fin n) S) :
      Matrix (Fin n) (Fin n) S) j i =
    f (((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) j i)
  rw [← map_inv]
  rfl

private def matTrace {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) : R :=
  ∑ i : Fin m, M i i

private lemma matTrace_mul_comm {R : Type*} [CommRing R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    matTrace (A * B) = matTrace (B * A) := by
  simp only [matTrace, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm (A j i) (B i j)

private lemma matTrace_conj {R : Type*} [CommRing R] {m : ℕ}
    (g : (Matrix (Fin m) (Fin m) R)ˣ) (M : Matrix (Fin m) (Fin m) R) :
    matTrace ((g : Matrix (Fin m) (Fin m) R) * M *
      ((g⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ) : Matrix (Fin m) (Fin m) R)) = matTrace M := by
  rw [matTrace_mul_comm, ← mul_assoc]
  have hinv : ((g⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ) : Matrix (Fin m) (Fin m) R) *
      (g : Matrix (Fin m) (Fin m) R) = 1 := Units.inv_mul g
  rw [hinv, one_mul]

private lemma matTrace_blockUpperMat {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin n) (Fin n) R) :
    matTrace (blockUpperMat (m := m) A) = matTrace A + ((m - n : ℕ) : R) := by
  simp only [matTrace]
  rw [← Equiv.sum_comp (finSplitEquiv hnm).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finSplitEquiv, blockUpperMat, i.isLt]
  · have hconst : ∀ k : Fin (m - n),
        blockUpperMat (m := m) A ((finSplitEquiv hnm).symm (Sum.inr k))
          ((finSplitEquiv hnm).symm (Sum.inr k)) = 1 := by
      intro k
      have hge : ¬ (n + k.val < n) := by omega
      simp [finSplitEquiv, blockUpperMat, hge]
    simp [hconst]

private def C3Mat : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 0, 1], ![1, 0, 0], ![0, 1, 1]]

private def C3InvMat : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 1, 0], ![-1, 0, 1], ![1, 0, 0]]

private lemma C3Mat_det : C3Mat.det = 1 := by decide

private def C3SL : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨C3Mat, C3Mat_det⟩

private lemma C3SL_inv_val : (C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val = C3InvMat := by
  have hmul : C3SL.val * (C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h1 : C3InvMat * C3Mat = 1 := by decide
  calc
    (C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val
        = 1 * (C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val := (one_mul _).symm
    _ = (C3InvMat * C3Mat) * (C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val := by rw [h1]
    _ = C3InvMat * (C3SL.val * (C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val) := by
      rw [mul_assoc]; rfl
    _ = C3InvMat := by rw [hmul, mul_one]

private def J2Mat : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![0, -1], ![1, 0]]

private lemma J2Mat_det : J2Mat.det = 1 := by decide

private def J2SL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨J2Mat, J2Mat_det⟩

private lemma conj_J2_eq_contragredient {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL * A *
      (Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL)⁻¹ = contragredientSL 2 A := by
  apply eq_of_mul_inv_eq_one
  ext i j
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.prop
  have hJinv : (Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL)⁻¹ =
      Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL⁻¹ := by
    rw [map_inv]
  let J2InvMat : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![-1, 0]]
  have hJ2inv : (J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val = J2InvMat := by
    have hmul : J2SL.val * (J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h1 : J2InvMat * J2Mat = 1 := by decide
    calc
      (J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val
          = 1 * (J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val := (one_mul _).symm
      _ = (J2InvMat * J2Mat) * (J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val := by rw [h1]
      _ = J2InvMat * (J2SL.val * (J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val) := by
        rw [mul_assoc]; rfl
      _ = J2InvMat := by rw [hmul, mul_one]
  have hcontra_inv : ((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val =
      Matrix.transpose A.val := by
    have hmul : (contragredientSL 2 A).val * Matrix.transpose A.val = 1 := by
      change Matrix.transpose ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val) *
          Matrix.transpose A.val = 1
      rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
    have hmul2 : ((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val *
        (contragredientSL 2 A).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc
      ((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val
          = ((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val * 1 :=
            (mul_one _).symm
      _ = ((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val *
            ((contragredientSL 2 A).val * Matrix.transpose A.val) := by rw [hmul]
      _ = (((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val *
            (contragredientSL 2 A).val) * Matrix.transpose A.val := (mul_assoc _ _ _).symm
      _ = Matrix.transpose A.val := by rw [hmul2, one_mul]
  let JR : Matrix (Fin 2) (Fin 2) R := ![![0, -1], ![1, 0]]
  let JInvR : Matrix (Fin 2) (Fin 2) R := ![![0, 1], ![-1, 0]]
  have hJ : (Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL).val = JR := by
    ext a b
    change (Int.castRingHom R) (J2Mat a b) = JR a b
    fin_cases a <;> fin_cases b <;> simp [J2Mat, JR]
  have hJ' : ((Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL)⁻¹).val = JInvR := by
    rw [hJinv]
    ext a b
    change (Int.castRingHom R) ((J2SL⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).val a b) = JInvR a b
    rw [hJ2inv]
    fin_cases a <;> fin_cases b <;> simp [J2InvMat, JInvR]
  change (((Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL).val * A.val) *
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom R) J2SL)⁻¹).val *
      ((contragredientSL 2 A)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val) i j =
    (1 : Matrix (Fin 2) (Fin 2) R) i j
  rw [hJ, hJ', hcontra_inv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [JR, JInvR] <;>
    first | linear_combination hdet | ring

private def D2Mat : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-1, 0], ![0, -1]]

private lemma D2Mat_det : D2Mat.det = 1 := by decide

private def D2SL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨D2Mat, D2Mat_det⟩

private def blockDouble2Mat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : n ≤ j.val then A ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩ else 0

private def finDoubleEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun i :=
    if h : i.val < n then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - n, by omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr k => ⟨n + k.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega
  right_inv s := by
    cases s with
    | inl j => simp [j.isLt]
    | inr k =>
      have h : ¬ (n + k.val < n) := by omega
      simp [h]

private lemma blockDouble2Mat_eq_reindex {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    blockDouble2Mat A =
      Matrix.reindex (finDoubleEquiv n).symm (finDoubleEquiv n).symm
        (Matrix.fromBlocks A 0 0 A) := by
  ext i j
  simp only [blockDouble2Mat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    finDoubleEquiv, Equiv.coe_fn_mk]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · simp [hi, hj]
  · have hge : ¬ (n ≤ j.val) := by omega
    simp [hi, hj, hge]
  · have hge : n ≤ j.val := by omega
    simp [hi, hj, hge]

private lemma det_blockDouble2Mat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (blockDouble2Mat A).det = A.det * A.det := by
  rw [blockDouble2Mat_eq_reindex A, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

private lemma blockDouble2Mat_one {R : Type*} [CommRing R] {n : ℕ} :
    blockDouble2Mat (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [blockDouble2Mat, Matrix.one_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte]
    have hiff : (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ ↔ i = j := by
      constructor
      · intro h
        have h' : i.val = j.val := congrArg (fun x : Fin n => x.val) h
        exact Fin.ext h'
      · intro h; subst h; rfl
    simp [hiff]
  · have hne : i ≠ j := by intro h; subst h; exact hj hi
    simp [hi, hj, hne]
  · have hge : ¬ (n ≤ j.val) := by omega
    have hne : i ≠ j := by intro h; subst h; exact hi hj
    simp [hi, hge, hne]
  · have hge : n ≤ j.val := by omega
    simp only [hi, hge, ↓reduceDIte]
    have hiff : (⟨i.val - n, by omega⟩ : Fin n) = ⟨j.val - n, by omega⟩ ↔ i = j := by
      constructor
      · intro h
        have h' : i.val - n = j.val - n := congrArg Fin.val h
        ext
        omega
      · intro h; subst h; rfl
    simp [hiff]

private lemma blockDouble2Mat_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    blockDouble2Mat A * blockDouble2Mat B = blockDouble2Mat (A * B) := by
  rw [blockDouble2Mat_eq_reindex A, blockDouble2Mat_eq_reindex B,
    blockDouble2Mat_eq_reindex (A * B)]
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv _ _ _ (finDoubleEquiv n), Matrix.fromBlocks_multiply]
  simp

private def blockDouble2SL {R : Type*} [CommRing R] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (2 * n)) R where
  toFun A := ⟨blockDouble2Mat A.val, by rw [det_blockDouble2Mat, A.prop, mul_one]⟩
  map_one' := by
    ext i j
    exact congrFun (congrFun (blockDouble2Mat_one (R := R) (n := n)) i) j
  map_mul' A B := by
    ext i j
    exact congrFun (congrFun (blockDouble2Mat_mul A.val B.val).symm i) j

private lemma blockDouble2SL_injective {R : Type*} [CommRing R] (n : ℕ) :
    Function.Injective (blockDouble2SL (R := R) n) := by
  intro A B hAB
  ext i j
  have h := congrFun (congrFun (congrArg Subtype.val hAB) ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  change blockDouble2Mat A.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
    blockDouble2Mat B.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ at h
  simpa [blockDouble2Mat, i.isLt, j.isLt] using h

private lemma blockDouble2SL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    blockDouble2SL n (Matrix.SpecialLinearGroup.map f A) =
      Matrix.SpecialLinearGroup.map f (blockDouble2SL n A) := by
  ext i j
  change blockDouble2Mat (Matrix.map A.val f) i j = f (blockDouble2Mat A.val i j)
  simp only [blockDouble2Mat, Matrix.map_apply]
  split_ifs <;> simp

private lemma matTrace_blockDouble2Mat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matTrace (blockDouble2Mat A) = matTrace A + matTrace A := by
  simp only [matTrace]
  rw [← Equiv.sum_comp (finDoubleEquiv n).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finDoubleEquiv, blockDouble2Mat, i.isLt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ (n + i.val < n) := by omega
    have hle : n ≤ n + i.val := by omega
    simp [finDoubleEquiv, blockDouble2Mat, hge, hle]

end Helpers

section Parts

private lemma part1 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective
      (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℤ_[p])) := by
  intro A B hAB
  ext i j
  have h := congrFun (congrFun (congrArg Subtype.val hAB) i) j
  exact Int.cast_injective h

private lemma part2 (p : ℕ) [Fact p.Prime] (n m : ℕ) (hnm : n < m) :
    ∃ (φ φ_dual : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →*
          Matrix.SpecialLinearGroup (Fin m) ℤ_[p]),
      Function.Injective φ ∧
      Function.Injective φ_dual ∧
      (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
        (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
          if hi : i.val < n then
            if hj : j.val < n then
              (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val, hi⟩ ⟨j.val, hj⟩
            else 0
          else if i = j then 1 else 0) ∧
      (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
        (φ_dual A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
          if hi : i.val < n then
            if hj : j.val < n then
              (A⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) ⟨j.val, hj⟩ ⟨i.val, hi⟩
            else 0
          else if i = j then 1 else 0) ∧
      (∃ φZ : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ,
        Function.Injective φZ ∧
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
          φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
            Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ A)) ∧
      (∃ φZ_dual : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ,
        Function.Injective φZ_dual ∧
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
          φ_dual (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
            Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ_dual A)) ∧
      (3 ≤ n → ¬ ∃ g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ,
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
          (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
            ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) =
              (φ_dual A : Matrix (Fin m) (Fin m) ℤ_[p])) ∧
      (n = 2 → ∃ g : Matrix.SpecialLinearGroup (Fin m) ℤ,
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g * φ A *
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)⁻¹ = φ_dual A) := by
  have hle : n ≤ m := Nat.le_of_lt hnm
  let φ := blockUpperSL (R := ℤ_[p]) hle
  let φ_dual := φ.comp (contragredientSL (R := ℤ_[p]) n)
  refine ⟨φ, φ_dual, blockUpperSL_injective hle,
    (blockUpperSL_injective hle).comp (contragredientSL_injective n),
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨blockUpperSL (R := ℤ) hle, blockUpperSL_injective hle, fun A => ?_⟩
    exact blockUpperSL_map (Int.castRingHom ℤ_[p]) hle A
  · refine ⟨(blockUpperSL (R := ℤ) hle).comp (contragredientSL (R := ℤ) n),
      (blockUpperSL_injective hle).comp (contragredientSL_injective n), fun A => ?_⟩
    simp only [φ_dual, φ, MonoidHom.comp_apply]
    rw [contragredientSL_map, blockUpperSL_map]
  · intro hn3 ⟨g, hg⟩
    let AZ : Matrix.SpecialLinearGroup (Fin n) ℤ := blockUpperSL (R := ℤ) hn3 C3SL
    let A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) AZ
    have htr := congrArg matTrace (hg A)
    rw [matTrace_conj] at htr
    have htr_phi : matTrace (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) =
        matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) + ((m - n : ℕ) : ℤ_[p]) :=
      matTrace_blockUpperMat hle A.val
    have htr_dual : matTrace (φ_dual A : Matrix (Fin m) (Fin m) ℤ_[p]) =
        matTrace ((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) : Matrix (Fin n) (Fin n) ℤ_[p]) +
          ((m - n : ℕ) : ℤ_[p]) := by
      have h1 := matTrace_blockUpperMat hle (contragredientSL n A).val
      have h2 : matTrace ((contragredientSL n A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
          Matrix (Fin n) (Fin n) ℤ_[p]) =
        matTrace ((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
          Matrix (Fin n) (Fin n) ℤ_[p]) := rfl
      rw [h2] at h1
      exact h1
    rw [htr_phi, htr_dual] at htr
    have htrA_eq : matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) =
        matTrace ((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
          Matrix (Fin n) (Fin n) ℤ_[p]) := add_right_cancel htr
    have htrA : matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) =
        (1 : ℤ_[p]) + ((n - 3 : ℕ) : ℤ_[p]) := by
      have hA_eq : A = blockUpperSL (R := ℤ_[p]) hn3
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) C3SL) :=
        (blockUpperSL_map (Int.castRingHom ℤ_[p]) hn3 C3SL).symm
      rw [hA_eq]
      change matTrace (blockUpperMat (m := n)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) C3SL).val) = _
      rw [matTrace_blockUpperMat hn3]
      congr 1
      change ∑ i : Fin 3, (Int.castRingHom ℤ_[p]) (C3Mat i i) = 1
      simp [Fin.sum_univ_three, C3Mat]
    have htrAinv : matTrace ((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :
        Matrix (Fin n) (Fin n) ℤ_[p]) = (0 : ℤ_[p]) + ((n - 3 : ℕ) : ℤ_[p]) := by
      have hAinv_eq : A⁻¹ = blockUpperSL (R := ℤ_[p]) hn3
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) C3SL⁻¹) := by
        simp [A, AZ, ← blockUpperSL_map]
      rw [hAinv_eq]
      change matTrace (blockUpperMat (m := n)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) C3SL⁻¹).val) = _
      rw [matTrace_blockUpperMat hn3]
      congr 1
      change ∑ i : Fin 3,
          (Int.castRingHom ℤ_[p]) ((C3SL⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ).val i i) = 0
      rw [C3SL_inv_val]
      simp [Fin.sum_univ_three, C3InvMat]
    rw [htrA, htrAinv] at htrA_eq
    have h10 : (1 : ℤ_[p]) = 0 := add_right_cancel htrA_eq
    exact one_ne_zero h10
  · intro hn2
    subst hn2
    refine ⟨blockUpperSL (R := ℤ) hle J2SL, fun A => ?_⟩
    rw [← blockUpperSL_map (Int.castRingHom ℤ_[p]) hle J2SL]
    change φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) J2SL) * φ A *
        (φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) J2SL))⁻¹ =
      φ (contragredientSL 2 A)
    rw [← map_inv, ← map_mul, ← map_mul, conj_J2_eq_contragredient]

private lemma part3 (p : ℕ) [Fact p.Prime] (n m : ℕ)
    (φ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin m) ℤ_[p])
    (hφ : Function.Injective φ) :
    (∀ g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ,
      ∃ φ' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin m) ℤ_[p],
        Function.Injective φ' ∧
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
          (φ' A : Matrix (Fin m) (Fin m) ℤ_[p]) =
            (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
              ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p])) ∧
    (∀ (φZ : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ),
      (∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
        φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ A)) →
      ∀ g : Matrix.SpecialLinearGroup (Fin m) ℤ,
        ∃ (φ' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →*
            Matrix.SpecialLinearGroup (Fin m) ℤ_[p])
          (φZ' : Matrix.SpecialLinearGroup (Fin n) ℤ →*
            Matrix.SpecialLinearGroup (Fin m) ℤ),
          Function.Injective φ' ∧
          (∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
            φ' A = Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g * φ A *
              (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)⁻¹) ∧
          (∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
            φ' (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
              Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ' A))) := by
  refine ⟨?_, ?_⟩
  · intro g
    let φ' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin m) ℤ_[p] :=
      { toFun := fun A =>
          ⟨(g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
            ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]), by
            rw [Matrix.det_mul, Matrix.det_mul, (φ A).prop, mul_one, ← Matrix.det_mul,
              Units.mul_inv, Matrix.det_one]⟩
        map_one' := by
          ext i j
          simp [Units.mul_inv]
        map_mul' := fun A B => by
          ext i j
          simp only [Matrix.SpecialLinearGroup.coe_mul, map_mul]
          have h : ((g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
              ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p])) *
              ((g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ B : Matrix (Fin m) (Fin m) ℤ_[p]) *
              ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p])) =
              (g : Matrix (Fin m) (Fin m) ℤ_[p]) *
                ((φ A : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ B : Matrix (Fin m) (Fin m) ℤ_[p])) *
                ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) := by
            have hinv : ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
                (g : Matrix (Fin m) (Fin m) ℤ_[p]) = 1 := Units.inv_mul g
            calc
              ((g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
                  ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p])) *
                  ((g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ B : Matrix (Fin m) (Fin m) ℤ_[p]) *
                  ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]))
                  = (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
                    ((((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
                      (g : Matrix (Fin m) (Fin m) ℤ_[p])) *
                      (φ B : Matrix (Fin m) (Fin m) ℤ_[p])) *
                    ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) := by
                simp only [mul_assoc]
              _ = _ := by rw [hinv, one_mul]; simp only [mul_assoc]
          exact congrFun (congrFun h.symm i) j }
    refine ⟨φ', ?_, fun _ => rfl⟩
    intro A B hAB
    have hmat : (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
        ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) =
        (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ B : Matrix (Fin m) (Fin m) ℤ_[p]) *
        ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) :=
      congrArg Subtype.val hAB
    have hmul : (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) = (φ B : Matrix (Fin m) (Fin m) ℤ_[p]) := by
      have h1 := congrArg (fun M =>
        ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) * M *
          (g : Matrix (Fin m) (Fin m) ℤ_[p])) hmat
      simp only [← mul_assoc] at h1
      have hl : ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
          (g : Matrix (Fin m) (Fin m) ℤ_[p]) = 1 := Units.inv_mul g
      have hr : ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
          (g : Matrix (Fin m) (Fin m) ℤ_[p]) = 1 := Units.inv_mul g
      calc
        (φ A : Matrix (Fin m) (Fin m) ℤ_[p])
            = 1 * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) * 1 := by rw [one_mul, mul_one]
        _ = ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
              (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
              (((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
                (g : Matrix (Fin m) (Fin m) ℤ_[p])) := by rw [hl]
        _ = ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
              (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ B : Matrix (Fin m) (Fin m) ℤ_[p]) *
              (((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) *
                (g : Matrix (Fin m) (Fin m) ℤ_[p])) := by
          simpa only [mul_assoc] using h1
        _ = (φ B : Matrix (Fin m) (Fin m) ℤ_[p]) := by rw [hr, one_mul, mul_one]
    exact hφ (Subtype.ext hmul)
  · intro φZ hφZ g
    let gp := Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g
    let φ' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin m) ℤ_[p] :=
      { toFun := fun A => gp * φ A * gp⁻¹
        map_one' := by simp
        map_mul' := fun A B => by simp [mul_assoc] }
    let φZ' : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ :=
      { toFun := fun A => g * φZ A * g⁻¹
        map_one' := by simp
        map_mul' := fun A B => by simp [mul_assoc] }
    refine ⟨φ', φZ', ?_, fun _ => rfl, fun A => ?_⟩
    · intro A B hAB
      have h : φ A = φ B := mul_left_cancel (mul_right_cancel hAB)
      exact hφ h
    · simp only [φ', φZ', gp, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, hφZ]

private lemma part4 (p : ℕ) [Fact p.Prime] (n m : ℕ) (hn2 : 2 ≤ n) (h2nm : 2 * n ≤ m) :
    ∃ (φ ψ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →*
          Matrix.SpecialLinearGroup (Fin m) ℤ_[p]),
      Function.Injective φ ∧
      Function.Injective ψ ∧
      (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
        (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
          if hi : i.val < n then
            if hj : j.val < n then
              (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val, hi⟩ ⟨j.val, hj⟩
            else 0
          else if i = j then 1 else 0) ∧
      (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
        (ψ A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
          if hi1 : i.val < n then
            if hj1 : j.val < n then
              (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
            else 0
          else if hi2 : i.val < 2 * n then
            if hj2 : n ≤ j.val ∧ j.val < 2 * n then
              (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩
            else 0
          else if i = j then 1 else 0) ∧
      (∃ ψZ : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ,
        Function.Injective ψZ ∧
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
          ψ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
            Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (ψZ A)) ∧
      (¬ ∃ g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ,
        ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
          (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
            ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) =
              (ψ A : Matrix (Fin m) (Fin m) ℤ_[p])) := by
  have hnm : n ≤ m := by omega
  let φ := blockUpperSL (R := ℤ_[p]) hnm
  let ψ := (blockUpperSL (R := ℤ_[p]) h2nm).comp (blockDouble2SL (R := ℤ_[p]) n)
  refine ⟨φ, ψ, blockUpperSL_injective hnm,
    (blockUpperSL_injective h2nm).comp (blockDouble2SL_injective n),
    fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro A i j
    change blockUpperMat (m := m) (blockDouble2Mat A.val) i j = _
    simp only [blockUpperMat, blockDouble2Mat]
    by_cases hi1 : i.val < n
    · have hi2 : i.val < 2 * n := by omega
      by_cases hj1 : j.val < n
      · have hj2 : j.val < 2 * n := by omega
        simp [hi1, hi2, hj1, hj2]
      · by_cases hj2 : j.val < 2 * n <;> simp [hi1, hi2, hj1, hj2]
    · by_cases hi2 : i.val < 2 * n
      · by_cases hj2 : j.val < 2 * n
        · by_cases hjn : n ≤ j.val <;> simp [hi1, hi2, hj2, hjn]
        · simp [hi1, hi2, hj2]
      · simp [hi1, hi2]
  · refine ⟨(blockUpperSL (R := ℤ) h2nm).comp (blockDouble2SL (R := ℤ) n),
      (blockUpperSL_injective h2nm).comp (blockDouble2SL_injective n), fun A => ?_⟩
    simp only [ψ, MonoidHom.comp_apply]
    rw [blockDouble2SL_map, blockUpperSL_map]
  · rintro ⟨g, hg⟩
    let AZ : Matrix.SpecialLinearGroup (Fin n) ℤ := blockUpperSL (R := ℤ) hn2 D2SL
    let A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) AZ
    have htr := congrArg matTrace (hg A)
    rw [matTrace_conj] at htr
    have hA_eq : A = blockUpperSL (R := ℤ_[p]) hn2
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) D2SL) :=
      (blockUpperSL_map (Int.castRingHom ℤ_[p]) hn2 D2SL).symm
    have htrA : matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) =
        (-2 : ℤ_[p]) + ((n - 2 : ℕ) : ℤ_[p]) := by
      rw [hA_eq]
      change matTrace (blockUpperMat (m := n)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) D2SL).val) = _
      rw [matTrace_blockUpperMat hn2]
      congr 1
      change ∑ i : Fin 2, (Int.castRingHom ℤ_[p]) (D2Mat i i) = -2
      simp [Fin.sum_univ_two, D2Mat]
      ring
    have htr_phi : matTrace (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) =
        matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) + ((m - n : ℕ) : ℤ_[p]) :=
      matTrace_blockUpperMat hnm A.val
    have htr_psi : matTrace (ψ A : Matrix (Fin m) (Fin m) ℤ_[p]) =
        matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) +
          matTrace (A : Matrix (Fin n) (Fin n) ℤ_[p]) + ((m - 2 * n : ℕ) : ℤ_[p]) := by
      change matTrace (blockUpperMat (m := m) (blockDouble2Mat A.val)) = _
      rw [matTrace_blockUpperMat h2nm, matTrace_blockDouble2Mat]
    rw [htr_phi, htr_psi, htrA] at htr
    have hnat : (m - n : ℕ) = (n - 2 : ℕ) + (m - 2 * n : ℕ) + 2 := by omega
    have hcast : ((m - n : ℕ) : ℤ_[p]) =
        ((n - 2 : ℕ) : ℤ_[p]) + ((m - 2 * n : ℕ) : ℤ_[p]) + (2 : ℤ_[p]) := by
      exact_mod_cast hnat
    rw [hcast] at htr
    have h4 : (4 : ℤ_[p]) = 0 := by
      linear_combination htr
    have h4ne : (4 : ℤ_[p]) ≠ 0 := by
      exact_mod_cast (by decide : (4 : ℕ) ≠ 0)
    exact h4ne h4

end Parts

end OMA.P_mo_7291

theorem OMA.solution : type_of% @OMA.S_mo_7291.main :=
  ⟨fun p _ n => OMA.P_mo_7291.part1 p n,
   fun p _ n m hnm => OMA.P_mo_7291.part2 p n m hnm,
   fun p _ n m φ hφ => OMA.P_mo_7291.part3 p n m φ hφ,
   fun p _ n m hn2 h2nm => OMA.P_mo_7291.part4 p n m hn2 h2nm⟩
