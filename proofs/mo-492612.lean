import OMAStatements.S_mo_492612

open OMA.S_mo_492612

private theorem neg_one_pow_sq (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    calc (-1 : ℤ) ^ k * -1 * ((-1 : ℤ) ^ k * -1)
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (-1 * -1) := by
            rw [mul_mul_mul_comm]
      _ = 1 := by rw [ih]; decide

private theorem c_mul_nakayama {ι : Type} [Fintype ι] [DecidableEq ι] (D : CartanDatum ι) :
    D.C * nakayama D = D.C.transpose := by
  unfold nakayama
  rw [← Matrix.mul_assoc, D.mul_inv, Matrix.one_mul]

private theorem tauN_pow_mul_transpose {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CartanDatum ι) (n l : ℕ) :
    (tauN n D) ^ l * D.C.transpose =
      ((-1 : ℤ) ^ (n * l)) • (D.C * (nakayama D) ^ (l + 1)) := by
  induction l with
  | zero =>
    simp [c_mul_nakayama]
  | succ l ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    unfold tauN
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
    have hexp : n + n * l = n * (l + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [hexp]
    congr 1
    calc (D.C.transpose * D.Cinv) * (D.C * (nakayama D) ^ (l + 1))
        = D.C.transpose * (D.Cinv * D.C) * (nakayama D) ^ (l + 1) := by
            simp only [Matrix.mul_assoc]
      _ = D.C.transpose * (nakayama D) ^ (l + 1) := by
            rw [D.inv_mul, Matrix.mul_one]
      _ = (D.C * nakayama D) * (nakayama D) ^ (l + 1) := by
            rw [c_mul_nakayama]
      _ = D.C * (nakayama D * (nakayama D) ^ (l + 1)) := by
            rw [Matrix.mul_assoc]
      _ = D.C * (nakayama D) ^ (l + 1 + 1) := by
            rw [← pow_succ']

private theorem herschend_iyama_equiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) :
    IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ := by
  unfold IsNHomogeneous IsTwistedFracCY
  rw [tauN_pow_mul_transpose]
  constructor
  · intro h
    have h1 := congrArg (fun M => D.Cinv * M) h
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, D.inv_mul, Matrix.one_mul] at h1
    have h2 := congrArg (fun M => ((-1 : ℤ) ^ (n * l)) • M) h1
    simp only [smul_smul, neg_one_pow_sq, one_smul] at h2
    exact h2
  · intro h
    rw [h, Matrix.mul_smul, smul_smul, neg_one_pow_sq, one_smul]

private theorem kron_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (A₁ A₂ : Matrix ι ι ℤ) (B₁ B₂ : Matrix κ κ ℤ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kron, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact mul_mul_mul_comm (A₁ i₁ x) (B₁ j₁ y) (A₂ x i₂) (B₂ y j₂)

private theorem kron_one {ι κ : Type} [DecidableEq ι] [DecidableEq κ] :
    kron (1 : Matrix ι ι ℤ) (1 : Matrix κ κ ℤ) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem kron_transpose {ι κ : Type} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (kron A B).transpose = kron A.transpose B.transpose := rfl

private theorem kron_pow {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (k : ℕ) :
    (kron A B) ^ k = kron (A ^ k) (B ^ k) := by
  induction k with
  | zero => exact kron_one.symm
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, kron_mul]

private theorem kron_smul {ι κ : Type} (c₁ c₂ : ℤ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    kron (c₁ • A) (c₂ • B) = (c₁ * c₂) • kron A B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_mul_mul_comm c₁ (A i₁ i₂) c₂ (B j₁ j₂)

private theorem kron_permMatrix {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ) :
    kron (permMatrix σ₁) (permMatrix σ₂) = permMatrix (Equiv.prodCongr σ₁ σ₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kron, permMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

private def tensorDatum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D₁ : CartanDatum ι) (D₂ : CartanDatum κ) : CartanDatum (ι × κ) where
  C := kron D₁.C D₂.C
  Cinv := kron D₁.Cinv D₂.Cinv
  mul_inv := by rw [kron_mul, D₁.mul_inv, D₂.mul_inv, kron_one]
  inv_mul := by rw [kron_mul, D₁.inv_mul, D₂.inv_mul, kron_one]

private theorem nakayama_tensor {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (D₁ : CartanDatum ι) (D₂ : CartanDatum κ) :
    nakayama (tensorDatum D₁ D₂) = kron (nakayama D₁) (nakayama D₂) := by
  unfold nakayama tensorDatum
  rw [kron_transpose, kron_mul]

private theorem tensor_homogeneous {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (D₁ : CartanDatum ι) (D₂ : CartanDatum κ)
    (n₁ n₂ l : ℕ) (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ)
    (h₁ : IsNHomogeneous D₁ n₁ l σ₁) (h₂ : IsNHomogeneous D₂ n₂ l σ₂) :
    IsNHomogeneous (tensorDatum D₁ D₂) (n₁ + n₂) l (Equiv.prodCongr σ₁ σ₂) := by
  rw [herschend_iyama_equiv] at h₁ h₂ ⊢
  unfold IsTwistedFracCY at h₁ h₂ ⊢
  rw [nakayama_tensor, kron_pow, h₁, h₂, kron_smul, kron_permMatrix, ← pow_add,
    ← Nat.add_mul]

private theorem prodCongr_refl {ι κ : Type} :
    Equiv.prodCongr (Equiv.refl ι) (Equiv.refl κ) = Equiv.refl (ι × κ) := by
  ext ⟨x, y⟩ <;> rfl

private theorem iter_tensor_exists {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    (D₀ : CartanDatum ι₀) (l : ℕ) (σ₀ : Equiv.Perm ι₀)
    (h₀ : IsNHomogeneous D₀ 1 l σ₀) :
    ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (D : CartanDatum ι) (σ : Equiv.Perm ι),
      Fintype.card ι = (Fintype.card ι₀) ^ (k + 1) ∧ IsNHomogeneous D (k + 1) l σ := by
  intro k
  induction k with
  | zero =>
    exact ⟨ι₀, inferInstance, inferInstance, D₀, σ₀, by simp, h₀⟩
  | succ k ih =>
    rcases ih with ⟨ι, instF, instD, D, σ, hcard, hhom⟩
    refine ⟨ι × ι₀, inferInstance, inferInstance, tensorDatum D D₀,
      Equiv.prodCongr σ σ₀, ?_, ?_⟩
    · rw [Fintype.card_prod, hcard, ← pow_succ]
    · exact tensor_homogeneous D D₀ (k + 1) 1 l σ σ₀ hhom h₀

private theorem iter_tensor_refl_exists {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    (D₀ : CartanDatum ι₀) (l : ℕ)
    (h₀ : IsNHomogeneous D₀ 1 l (Equiv.refl ι₀)) :
    ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (D : CartanDatum ι),
      Fintype.card ι = (Fintype.card ι₀) ^ (k + 1) ∧ IsNHomogeneous D (k + 1) l (Equiv.refl ι) := by
  intro k
  induction k with
  | zero =>
    exact ⟨ι₀, inferInstance, inferInstance, D₀, by simp, h₀⟩
  | succ k ih =>
    rcases ih with ⟨ι, instF, instD, D, hcard, hhom⟩
    refine ⟨ι × ι₀, inferInstance, inferInstance, tensorDatum D D₀, ?_, ?_⟩
    · rw [Fintype.card_prod, hcard, ← pow_succ]
    · have h := tensor_homogeneous D D₀ (k + 1) 1 l (Equiv.refl ι) (Equiv.refl ι₀) hhom h₀
      rwa [prodCongr_refl] at h

private theorem mat_eq_of_bool {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ((List.finRange r).all fun i =>
      (List.finRange r).all fun j => decide (A i j = B i j)) = true) : A = B := by
  ext i j
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact of_decide_eq_true hj

private theorem noProjInj_of_bool {r : ℕ} (D : CartanDatum (Fin r))
    (h : ((List.finRange r).all fun j =>
      (List.finRange r).all fun k =>
        (List.finRange r).any fun i => decide (D.C j i ≠ D.C i k)) = true) :
    IsNoProjInj D := by
  intro j k heq
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  have hk := List.all_eq_true.mp hj k (List.mem_finRange k)
  rcases List.any_eq_true.mp hk with ⟨i, _, hi⟩
  exact of_decide_eq_true hi (congrFun heq i)

-- Concrete inverses and Cartan data for the 7 explicit families

private def cinvA3Alt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 2 => 1
    | _, _ => 0

private def datumA3Alt : CartanDatum (Fin 3) where
  C := cartanA3Alt
  Cinv := cinvA3Alt
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private def rev3 : Equiv.Perm (Fin 3) where
  toFun i := ⟨2 - i.1, by omega⟩
  invFun i := ⟨2 - i.1, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

private theorem a3Alt_homogeneous : IsNHomogeneous datumA3Alt 1 1 rev3 := by
  rw [herschend_iyama_equiv]
  exact mat_eq_of_bool (by decide)

private theorem a3Alt_noProjInj : IsNoProjInj datumA3Alt :=
  noProjInj_of_bool datumA3Alt (by decide)

private def cinvA5Sym : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 1 => -1
    | 2, 2 => 1
    | 2, 3 => -1
    | 3, 3 => 1
    | 3, 4 => -1
    | 4, 4 => 1
    | _, _ => 0

private def datumA5Sym : CartanDatum (Fin 5) where
  C := cartanA5Sym
  Cinv := cinvA5Sym
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private def rev5 : Equiv.Perm (Fin 5) where
  toFun i := ⟨4 - i.1, by omega⟩
  invFun i := ⟨4 - i.1, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

private theorem a5Sym_homogeneous : IsNHomogeneous datumA5Sym 1 2 rev5 := by
  rw [herschend_iyama_equiv]
  exact mat_eq_of_bool (by decide)

private theorem a5Sym_noProjInj : IsNoProjInj datumA5Sym :=
  noProjInj_of_bool datumA5Sym (by decide)

private def cinvD4Star : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 0 => -1
    | 3, 1 => -1
    | 3, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

private def datumD4Star : CartanDatum (Fin 4) where
  C := cartanD4Star
  Cinv := cinvD4Star
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private theorem d4Star_homogeneous : IsNHomogeneous datumD4Star 1 2 (Equiv.refl (Fin 4)) := by
  rw [herschend_iyama_equiv]
  exact mat_eq_of_bool (by decide)

private theorem d4Star_noProjInj : IsNoProjInj datumD4Star :=
  noProjInj_of_bool datumD4Star (by decide)

private def cinvCan2222 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 2 => 1
    | 3, 0 => -1
    | 3, 3 => 1
    | 4, 0 => -1
    | 4, 4 => 1
    | 5, 0 => 2
    | 5, 1 => -1
    | 5, 2 => -1
    | 5, 3 => -1
    | 5, 4 => -1
    | 5, 5 => 1
    | _, _ => 0

private def datumCan2222 : CartanDatum (Fin 6) where
  C := cartanCan2222
  Cinv := cinvCan2222
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private theorem can2222_homogeneous : IsNHomogeneous datumCan2222 2 1 (Equiv.refl (Fin 6)) := by
  rw [herschend_iyama_equiv]
  exact mat_eq_of_bool (by decide)

private theorem can2222_noProjInj : IsNoProjInj datumCan2222 :=
  noProjInj_of_bool datumCan2222 (by decide)

-- All-l, all-sigma impossibility machinery for periodic Nakayama matrices

private def isSignedPermColsBool {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (s : ℤ) : Bool :=
  ((List.finRange r).all fun i =>
    (List.finRange r).all fun j => decide (M i j = 0 ∨ M i j = s)) &&
  ((List.finRange r).all fun j =>
    (List.finRange r).any fun i => decide (M i j = s))

private theorem isSignedPermColsBool_smul_perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : ℤ) :
    isSignedPermColsBool (s • permMatrix σ) s = true := by
  unfold isSignedPermColsBool
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro j _
    rw [decide_eq_true_iff]
    simp only [Matrix.smul_apply, permMatrix, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  · rw [List.all_eq_true]
    intro j _
    rw [List.any_eq_true]
    refine ⟨σ j, List.mem_finRange (σ j), ?_⟩
    rw [decide_eq_true_iff]
    simp [permMatrix]

private theorem pow_mod_of_pow_eq_one {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (m : ℕ) (hm : M ^ m = 1) (k : ℕ) :
    M ^ k = M ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hm, one_pow, one_mul]

private theorem neg_one_pow_mod_even (m : ℕ) (hm : m % 2 = 0) (l : ℕ) :
    (-1 : ℤ) ^ l = (-1 : ℤ) ^ (l % m) := by
  have h1 : (-1 : ℤ) ^ m = 1 := by
    have h2 : m = 2 * (m / 2) := by omega
    rw [h2, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by decide
    rw [hsq, one_pow]
  conv_lhs => rw [← Nat.div_add_mod l m]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

private theorem not_homogeneous_of_periodic {r : ℕ} (D : CartanDatum (Fin r))
    (m : ℕ) (hm_pos : 0 < m) (hm_even : m % 2 = 0)
    (hper : (nakayama D) ^ m = 1)
    (hcheck : ((List.finRange m).all fun t =>
      !isSignedPermColsBool ((nakayama D) ^ ((t.1 + 1) % m)) ((-1 : ℤ) ^ t.1)) = true) :
    ∀ (l : ℕ) (σ : Equiv.Perm (Fin r)), ¬ IsNHomogeneous D 1 l σ := by
  intro l σ hhom
  rw [herschend_iyama_equiv] at hhom
  unfold IsTwistedFracCY at hhom
  rw [one_mul] at hhom
  have hsp : isSignedPermColsBool ((nakayama D) ^ (l + 1)) ((-1 : ℤ) ^ l) = true := by
    rw [hhom]
    exact isSignedPermColsBool_smul_perm σ ((-1 : ℤ) ^ l)
  rw [pow_mod_of_pow_eq_one (nakayama D) m hper (l + 1),
    neg_one_pow_mod_even m hm_even l] at hsp
  have hmod : (l + 1) % m = (l % m + 1) % m := by
    calc (l + 1) % m = (l % m + 1 % m) % m := Nat.add_mod l 1 m
      _ = (l % m % m + 1 % m) % m := by rw [Nat.mod_mod]
      _ = (l % m + 1) % m := (Nat.add_mod (l % m) 1 m).symm
  rw [hmod] at hsp
  have ht := List.all_eq_true.mp hcheck ⟨l % m, Nat.mod_lt l hm_pos⟩
    (List.mem_finRange ⟨l % m, Nat.mod_lt l hm_pos⟩)
  rw [hsp] at ht
  exact Bool.false_ne_true ht

private def cinvA2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | _, _ => 0

private def datumA2 : CartanDatum (Fin 2) where
  C := cartanA2
  Cinv := cinvA2
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private theorem a2_not_homogeneous :
    ∀ (l : ℕ) (σ : Equiv.Perm (Fin 2)), ¬ IsNHomogeneous datumA2 1 l σ :=
  not_homogeneous_of_periodic datumA2 6 (by decide) (by decide)
    (mat_eq_of_bool (by decide)) (by decide)

private def cinvA3Lin : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 1 => -1
    | 2, 2 => 1
    | _, _ => 0

private def datumA3Lin : CartanDatum (Fin 3) where
  C := cartanA3Lin
  Cinv := cinvA3Lin
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private theorem a3Lin_not_homogeneous :
    ∀ (l : ℕ) (σ : Equiv.Perm (Fin 3)), ¬ IsNHomogeneous datumA3Lin 1 l σ :=
  not_homogeneous_of_periodic datumA3Lin 4 (by decide) (by decide)
    (mat_eq_of_bool (by decide)) (by decide)

private def cinvA4Alt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 2 => 1
    | 3, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

private def datumA4Alt : CartanDatum (Fin 4) where
  C := cartanA4Alt
  Cinv := cinvA4Alt
  mul_inv := mat_eq_of_bool (by decide)
  inv_mul := mat_eq_of_bool (by decide)

private theorem a4Alt_not_homogeneous :
    ∀ (l : ℕ) (σ : Equiv.Perm (Fin 4)), ¬ IsNHomogeneous datumA4Alt 1 l σ :=
  not_homogeneous_of_periodic datumA4Alt 10 (by decide) (by decide)
    (mat_eq_of_bool (by decide)) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_492612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ _ D n l σ
    exact ⟨c_mul_nakayama D, herschend_iyama_equiv D n l σ⟩
  · intro ι κ _ _ _ _ D₁ D₂
    exact ⟨tensorDatum D₁ D₂, rfl, rfl, nakayama_tensor D₁ D₂,
      fun n₁ n₂ l σ₁ σ₂ h₁ h₂ => tensor_homogeneous D₁ D₂ n₁ n₂ l σ₁ σ₂ h₁ h₂⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    constructor
    · rcases iter_tensor_exists datumA3Alt 1 rev3 a3Alt_homogeneous k with
        ⟨ι, instF, instD, D, σ, hcard, hhom⟩
      refine ⟨ι, instF, instD, D, σ, ?_, hhom⟩
      simpa [Fintype.card_fin] using hcard
    · rcases iter_tensor_refl_exists datumD4Star 2 d4Star_homogeneous k with
        ⟨κ, instF, instD, D, hcard, hhom⟩
      refine ⟨κ, instF, instD, D, ?_, hhom⟩
      simpa [Fintype.card_fin] using hcard
  · exact ⟨⟨datumA3Alt, rev3, rfl, a3Alt_homogeneous, a3Alt_noProjInj⟩,
      ⟨datumA5Sym, rev5, rfl, a5Sym_homogeneous, a5Sym_noProjInj⟩,
      ⟨datumD4Star, rfl, d4Star_homogeneous, d4Star_noProjInj⟩,
      ⟨datumCan2222, rfl, can2222_homogeneous, can2222_noProjInj⟩⟩
  · exact ⟨⟨datumA2, rfl, a2_not_homogeneous⟩,
      ⟨datumA3Lin, rfl, a3Lin_not_homogeneous⟩,
      ⟨datumA4Alt, rfl, a4Alt_not_homogeneous⟩⟩
