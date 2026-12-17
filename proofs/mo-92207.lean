import OMAStatements.S_mo_92207

namespace OMA.P_mo_92207

open OMA.S_mo_92207

section Helpers

private lemma slIntToGL_val {m : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) :
    (slIntToGL m F A).val = A.1.map (Int.cast : ℤ → F) := rfl

private lemma slIntToGL_inv_val {m : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) :
    (slIntToGL m F A).inv = (A⁻¹).1.map (Int.cast : ℤ → F) := rfl

private lemma slIntToGL_injective {m : ℕ} {F : Type*} [CommRing F] [CharZero F] :
    Function.Injective (slIntToGL m F) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hval : (slIntToGL m F A).val = (slIntToGL m F B).val := congrArg (fun g => g.val) h
  have hij : (A.1 i j : F) = (B.1 i j : F) := congrFun (congrFun hval i) j
  exact Int.cast_injective hij

private lemma contragredientGL_mul {m : ℕ} {F : Type*} [CommRing F]
    (g h : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F (g * h) = contragredientGL m F g * contragredientGL m F h := by
  apply Units.ext
  change (h.inv * g.inv).transpose = g.inv.transpose * h.inv.transpose
  rw [Matrix.transpose_mul]

private lemma contragredientGL_invol {m : ℕ} {F : Type*} [CommRing F]
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F (contragredientGL m F g) = g := by
  apply Units.ext
  change g.val.transpose.transpose = g.val
  rw [Matrix.transpose_transpose]

private lemma contragredientGL_diag {m N : ℕ} {F : Type*} [Field F] (hN : (N : F) ≠ 0) :
    contragredientGL m F (atkinLehnerDiagGL m N F hN) = (atkinLehnerDiagGL m N F hN)⁻¹ := by
  apply Units.ext
  change (atkinLehnerDiagInv m N F).transpose = atkinLehnerDiagInv m N F
  rw [atkinLehnerDiagInv, Matrix.diagonal_transpose]

private lemma contragredientGL_diag_inv {m N : ℕ} {F : Type*} [Field F] (hN : (N : F) ≠ 0) :
    contragredientGL m F (atkinLehnerDiagGL m N F hN)⁻¹ = atkinLehnerDiagGL m N F hN := by
  apply Units.ext
  change (atkinLehnerDiag m N F).transpose = atkinLehnerDiag m N F
  rw [atkinLehnerDiag, Matrix.diagonal_transpose]

private lemma atkinLehnerConj_mul {m N : ℕ} {F : Type*} [Field F] (hN : (N : F) ≠ 0)
    (g h : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerConj m N F hN (g * h) =
      atkinLehnerConj m N F hN g * atkinLehnerConj m N F hN h := by
  unfold atkinLehnerConj
  rw [contragredientGL_mul]
  group

private lemma atkinLehnerConj_invol {m N : ℕ} {F : Type*} [Field F] (hN : (N : F) ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerConj m N F hN (atkinLehnerConj m N F hN g) = g := by
  unfold atkinLehnerConj
  rw [contragredientGL_mul, contragredientGL_mul, contragredientGL_diag,
    contragredientGL_diag_inv, contragredientGL_invol]
  group

end Helpers

section Part1

private lemma gamma0Mem_one (m N : ℕ) : gamma0Mem m N 1 := by
  intro j hj
  change (N : ℤ) ∣ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (Fin.last m) j
  rw [Matrix.one_apply_ne (Ne.symm hj)]
  exact dvd_zero _

private lemma gamma0Mem_mul {m N : ℕ}
    {A B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ}
    (hA : gamma0Mem m N A) (hB : gamma0Mem m N B) :
    gamma0Mem m N (A * B) := by
  intro j hj
  change (N : ℤ) ∣ ∑ k : Fin (m + 1), A.1 (Fin.last m) k * B.1 k j
  apply Finset.dvd_sum
  intro k _
  by_cases hk : k = Fin.last m
  · subst hk
    exact dvd_mul_of_dvd_right (hB j hj) _
  · exact dvd_mul_of_dvd_left (hA k hk) _

private lemma gamma0Mem_inv {m N : ℕ}
    {A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ}
    (hA : gamma0Mem m N A) :
    gamma0Mem m N A⁻¹ := by
  have hmul : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hdiag : (N : ℤ) ∣ A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) (Fin.last m) - 1 := by
    have h1 := congrFun (congrFun hmul (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hsplit : ∑ k : Fin (m + 1), A.1 (Fin.last m) k * (A⁻¹).1 k (Fin.last m) =
        A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) (Fin.last m) +
        ∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * (A⁻¹).1 k (Fin.last m) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m))).symm
    have hsum_dvd : (N : ℤ) ∣
        ∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * (A⁻¹).1 k (Fin.last m) := by
      apply Finset.dvd_sum
      intro k hk
      exact dvd_mul_of_dvd_left (hA k (Finset.ne_of_mem_erase hk)) _
    have heq : A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) (Fin.last m) - 1 =
        -(∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * (A⁻¹).1 k (Fin.last m)) := by
      omega
    rw [heq]
    exact dvd_neg.mpr hsum_dvd
  intro j hj
  have h0 := congrFun (congrFun hmul (Fin.last m)) j
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hj)] at h0
  have hsplit : ∑ k : Fin (m + 1), A.1 (Fin.last m) k * (A⁻¹).1 k j =
      A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) j +
      ∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * (A⁻¹).1 k j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m))).symm
  have hsum_dvd : (N : ℤ) ∣
      ∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * (A⁻¹).1 k j := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (hA k (Finset.ne_of_mem_erase hk)) _
  have hprod_dvd : (N : ℤ) ∣ A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) j := by
    have heq : A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) j =
        -(∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * (A⁻¹).1 k j) := by
      omega
    rw [heq]
    exact dvd_neg.mpr hsum_dvd
  have hlin : (A⁻¹).1 (Fin.last m) j =
      (A⁻¹).1 (Fin.last m) (Fin.last m) * (A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) j) -
      (A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) (Fin.last m) - 1) * (A⁻¹).1 (Fin.last m) j := by
    ring
  rw [hlin]
  exact dvd_sub (dvd_mul_of_dvd_right hprod_dvd _) (dvd_mul_of_dvd_left hdiag _)

private lemma atkinLehnerConj_entry {m N : ℕ} {F : Type*} [Field F] (hN : (N : F) ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) (i j : Fin (m + 1)) :
    (atkinLehnerConj m N F hN g).val i j =
      (if i = Fin.last m then (N : F) else 1) * g.inv j i *
        (if j = Fin.last m then (N : F)⁻¹ else 1) := by
  change (atkinLehnerDiag m N F * g.inv.transpose * atkinLehnerDiagInv m N F) i j = _
  rw [atkinLehnerDiag, atkinLehnerDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

private lemma atkinLehnerConj_gamma0 {m N : ℕ} (hN_pos : 0 < N)
    {F : Type*} [Field F] [CharZero F]
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) (hA : gamma0Mem m N A) :
    let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
    ∃! B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
      gamma0Mem m N B ∧ slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A) := by
  intro hN
  have hAinv : gamma0Mem m N A⁻¹ := gamma0Mem_inv hA
  let B_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j =>
    if i = Fin.last m ∧ j ≠ Fin.last m then (N : ℤ) * (A⁻¹).1 j (Fin.last m)
    else if i ≠ Fin.last m ∧ j = Fin.last m then (A⁻¹).1 (Fin.last m) i / (N : ℤ)
    else (A⁻¹).1 j i
  have hcast : B_mat.map (Int.cast : ℤ → F) =
      (atkinLehnerConj m N F hN (slIntToGL m F A)).val := by
    ext i j
    rw [Matrix.map_apply, atkinLehnerConj_entry, slIntToGL_inv_val, Matrix.map_apply]
    by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m
    · subst hi; subst hj
      simp only [B_mat, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]
      rw [mul_comm (N : F), mul_assoc, mul_inv_cancel₀ hN, mul_one]
    · subst hi
      simp [B_mat, hj]
    · subst hj
      have hdvd : (N : ℤ) ∣ (A⁻¹).1 (Fin.last m) i := hAinv i hi
      have hdiv : ((A⁻¹).1 (Fin.last m) i / (N : ℤ) : ℤ) * (N : ℤ) = (A⁻¹).1 (Fin.last m) i :=
        Int.ediv_mul_cancel hdvd
      have hdivF : (((A⁻¹).1 (Fin.last m) i / (N : ℤ) : ℤ) : F) * (N : F) =
          (((A⁻¹).1 (Fin.last m) i : ℤ) : F) := by
        exact_mod_cast hdiv
      simp [B_mat, hi]
      exact (eq_mul_inv_iff_mul_eq₀ hN).mpr hdivF
    · simp [B_mat, hi, hj]
  have hdetF : (B_mat.det : F) = 1 := by
    have h1 : (B_mat.det : F) = (B_mat.map (Int.cast : ℤ → F)).det :=
      RingHom.map_det (Int.castRingHom F) B_mat
    rw [h1, hcast]
    change (atkinLehnerDiag m N F * ((A⁻¹).1.map (Int.cast : ℤ → F)).transpose *
      atkinLehnerDiagInv m N F).det = 1
    have hdiag_inv : atkinLehnerDiag m N F * atkinLehnerDiagInv m N F = 1 :=
      (atkinLehnerDiagGL m N F hN).val_inv
    have hdet_diag : (atkinLehnerDiag m N F).det * (atkinLehnerDiagInv m N F).det = 1 := by
      rw [← Matrix.det_mul, hdiag_inv, Matrix.det_one]
    have hdet_Ainv : ((A⁻¹).1.map (Int.cast : ℤ → F)).det = 1 := by
      have h := RingHom.map_det (Int.castRingHom F) (A⁻¹).1
      rw [(A⁻¹).2] at h
      simpa using h.symm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_Ainv, mul_one, hdet_diag]
  have hdet : B_mat.det = 1 := Int.cast_injective (α := F) (by simpa using hdetF)
  let B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ := ⟨B_mat, hdet⟩
  have hB_mem : gamma0Mem m N B := by
    intro j hj
    change (N : ℤ) ∣ B_mat (Fin.last m) j
    simp only [B_mat, if_pos (⟨rfl, hj⟩ : Fin.last m = Fin.last m ∧ j ≠ Fin.last m)]
    exact dvd_mul_right _ _
  have hB_eq : slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A) :=
    Units.ext hcast
  refine ⟨B, ⟨hB_mem, hB_eq⟩, ?_⟩
  intro B' ⟨_, hB'_eq⟩
  exact slIntToGL_injective (hB'_eq.trans hB_eq.symm)

private lemma part1_mirabolic :
    ∀ (m N : ℕ) (hN_pos : 0 < N),
      gamma0Mem m N 1 ∧
      (∀ A B, gamma0Mem m N A → gamma0Mem m N B → gamma0Mem m N (A * B)) ∧
      (∀ A, gamma0Mem m N A → gamma0Mem m N A⁻¹) ∧
      (∀ (F : Type) [Field F] [CharZero F],
        let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
        (∀ g h, atkinLehnerConj m N F hN (g * h) =
          atkinLehnerConj m N F hN g * atkinLehnerConj m N F hN h) ∧
        (∀ g, atkinLehnerConj m N F hN (atkinLehnerConj m N F hN g) = g) ∧
        (∀ A, gamma0Mem m N A →
          ∃! B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
            gamma0Mem m N B ∧ slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A))) := by
  intro m N hN_pos
  refine ⟨gamma0Mem_one m N, fun _ _ => gamma0Mem_mul, fun _ => gamma0Mem_inv, ?_⟩
  intro F _ _
  exact ⟨atkinLehnerConj_mul _, atkinLehnerConj_invol _, fun A hA => atkinLehnerConj_gamma0 hN_pos A hA⟩

end Part1

section Part2

private lemma part2_operator :
    ∀ (m N : ℕ) (hN_pos : 0 < N) (F : Type) [Field F] [CharZero F]
        (V : Type) [AddCommGroup V] [Module ℚ V],
      let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      (∀ f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V,
        atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) = f) ∧
      (∀ f, IsLeftGamma0Inv m N F V f → IsLeftGamma0Inv m N F V (atkinLehnerOp m N F hN V f)) ∧
      (∀ f, IsRightOrthInv m F V f → IsRightOrthInv m F V (atkinLehnerOp m N F hN V f)) ∧
      (∀ (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) (χ : Fˣ → ℚ),
        (∀ (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
          f (scalarGL m F c * g) = χ c • f g) →
        ∀ (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
          atkinLehnerOp m N F hN V f (scalarGL m F c * g) =
            χ c⁻¹ • atkinLehnerOp m N F hN V f g) ∧
      (∀ f, IsLeftGamma0Inv m N F V f → IsRightOrthInv m F V f →
        ∃ f_plus f_minus,
          IsLeftGamma0Inv m N F V f_plus ∧ IsRightOrthInv m F V f_plus ∧
          IsLeftGamma0Inv m N F V f_minus ∧ IsRightOrthInv m F V f_minus ∧
          atkinLehnerOp m N F hN V f_plus = f_plus ∧
          atkinLehnerOp m N F hN V f_minus = -f_minus ∧
          f = f_plus + f_minus) := by
  intro m N hN_pos F _ _ V _ _ hN
  have hinvol : ∀ f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V,
      atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) = f := by
    intro f
    funext g
    unfold atkinLehnerOp
    rw [contragredientGL_mul, contragredientGL_diag, contragredientGL_invol,
      ← mul_assoc, mul_inv_cancel, one_mul]
  have hgamma : ∀ f, IsLeftGamma0Inv m N F V f →
      IsLeftGamma0Inv m N F V (atkinLehnerOp m N F hN V f) := by
    intro f hf γ hγ g
    obtain ⟨γ', ⟨hγ', hγ'_eq⟩, _⟩ := atkinLehnerConj_gamma0 (F := F) hN_pos γ hγ
    unfold atkinLehnerOp
    have hstep : atkinLehnerDiagGL m N F hN * contragredientGL m F (slIntToGL m F γ * g) =
        slIntToGL m F γ' * (atkinLehnerDiagGL m N F hN * contragredientGL m F g) := by
      rw [hγ'_eq, atkinLehnerConj, contragredientGL_mul]
      group
    rw [hstep, hf γ' hγ']
  have horth : ∀ f, IsRightOrthInv m F V f →
      IsRightOrthInv m F V (atkinLehnerOp m N F hN V f) := by
    intro f hf g k hk
    have hk_eq : contragredientGL m F k = k := by
      apply Units.ext
      have hk_inv : k.inv = k.val.transpose := by
        calc k.inv = 1 * k.inv := (one_mul _).symm
          _ = (k.val.transpose * k.val) * k.inv := by rw [hk]
          _ = k.val.transpose * (k.val * k.inv) := Matrix.mul_assoc _ _ _
          _ = k.val.transpose * 1 := by rw [k.val_inv]
          _ = k.val.transpose := mul_one _
      change k.inv.transpose = k.val
      rw [hk_inv, Matrix.transpose_transpose]
    unfold atkinLehnerOp
    rw [contragredientGL_mul, hk_eq, ← mul_assoc]
    exact hf _ k hk
  have hcentral : ∀ (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) (χ : Fˣ → ℚ),
      (∀ (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
        f (scalarGL m F c * g) = χ c • f g) →
      ∀ (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
        atkinLehnerOp m N F hN V f (scalarGL m F c * g) =
          χ c⁻¹ • atkinLehnerOp m N F hN V f g := by
    intro f χ hχ c g
    have hsc : contragredientGL m F (scalarGL m F c) = scalarGL m F c⁻¹ := by
      apply Units.ext
      change (Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F)).transpose =
        Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F)
      rw [Matrix.scalar_apply, Matrix.diagonal_transpose]
    have hcomm : atkinLehnerDiagGL m N F hN * scalarGL m F c⁻¹ =
        scalarGL m F c⁻¹ * atkinLehnerDiagGL m N F hN := by
      apply Units.ext
      change atkinLehnerDiag m N F * Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F) =
        Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F) * atkinLehnerDiag m N F
      ext i j
      simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    unfold atkinLehnerOp
    rw [contragredientGL_mul, hsc, ← mul_assoc, hcomm, mul_assoc, hχ]
  refine ⟨hinvol, hgamma, horth, hcentral, ?_⟩
  intro f hfg hfo
  let f_plus : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V :=
    fun g => (1 / 2 : ℚ) • (f g + atkinLehnerOp m N F hN V f g)
  let f_minus : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V :=
    fun g => (1 / 2 : ℚ) • (f g - atkinLehnerOp m N F hN V f g)
  have hfg' := hgamma f hfg
  have hfo' := horth f hfo
  refine ⟨f_plus, f_minus, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ g
    simp only [f_plus, hfg γ hγ g, hfg' γ hγ g]
  · intro g k hk
    simp only [f_plus, hfo g k hk, hfo' g k hk]
  · intro γ hγ g
    simp only [f_minus, hfg γ hγ g, hfg' γ hγ g]
  · intro g k hk
    simp only [f_minus, hfo g k hk, hfo' g k hk]
  · funext g
    have h2 : atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) g = f g :=
      congrFun (hinvol f) g
    change (1 / 2 : ℚ) • (atkinLehnerOp m N F hN V f g +
        atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) g) =
      (1 / 2 : ℚ) • (f g + atkinLehnerOp m N F hN V f g)
    rw [h2, add_comm]
  · funext g
    have h2 : atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) g = f g :=
      congrFun (hinvol f) g
    change (1 / 2 : ℚ) • (atkinLehnerOp m N F hN V f g -
        atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) g) =
      -((1 / 2 : ℚ) • (f g - atkinLehnerOp m N F hN V f g))
    rw [h2, ← smul_neg, neg_sub]
  · funext g
    change f g = (1 / 2 : ℚ) • (f g + atkinLehnerOp m N F hN V f g) +
      (1 / 2 : ℚ) • (f g - atkinLehnerOp m N F hN V f g)
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℚ, smul_smul]
    norm_num

end Part2

section Part3

private def j2GL (F : Type*) [Field F] : Matrix.GeneralLinearGroup (Fin 2) F :=
  ⟨!![(0 : F), (-1 : F); (1 : F), (0 : F)],
   !![(0 : F), (1 : F); (-1 : F), (0 : F)],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma part3_gl2 :
    ∀ (N : ℕ) (hN_pos : 0 < N) (F : Type) [Field F] [CharZero F] (V : Type),
      let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      (∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
        atkinLehnerConj 1 N F hN g = frickeGL2 N F hN * g * (frickeGL2 N F hN)⁻¹) ∧
      (∀ f : Matrix.GeneralLinearGroup (Fin 2) F → V, IsRightOrthInv 1 F V f →
        ∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
          atkinLehnerOp 1 N F hN V f g = f (frickeGL2 N F hN * g)) := by
  intro N hN_pos F _ _ V hN
  have hfricke : atkinLehnerDiagGL 1 N F hN * j2GL F = frickeGL2 N F hN := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [atkinLehnerDiagGL, atkinLehnerDiag, j2GL, frickeGL2, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ2_inv_orth : (j2GL F)⁻¹.val.transpose * (j2GL F)⁻¹.val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [j2GL, Matrix.mul_apply, Fin.sum_univ_two]
  have hcontra : ∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
      contragredientGL 1 F g = j2GL F * g * (j2GL F)⁻¹ := by
    intro g hdet
    have hmul : g.val.transpose * (j2GL F).val * g.val = (j2GL F).val := by
      have hdet' : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hdet
      ext i j
      fin_cases i <;> fin_cases j <;> simp [j2GL, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [mul_comm (g.val 1 0)]; exact add_neg_cancel _
      · calc g.val 1 0 * g.val 0 1 + -(g.val 0 0 * g.val 1 1)
            = -(g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) := by
                rw [sub_eq_add_neg, neg_add, neg_neg, mul_comm (g.val 0 1), add_comm]
          _ = -1 := by rw [hdet']
      · calc g.val 1 1 * g.val 0 0 + -(g.val 0 1 * g.val 1 0)
            = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := by
                rw [sub_eq_add_neg, mul_comm (g.val 1 1)]
          _ = 1 := hdet'
      · rw [mul_comm (g.val 1 1)]; exact add_neg_cancel _
    have hstep : g.inv.transpose * (j2GL F).val = (j2GL F).val * g.val := by
      calc g.inv.transpose * (j2GL F).val
          = g.inv.transpose * (g.val.transpose * (j2GL F).val * g.val) := by rw [hmul]
        _ = (g.inv.transpose * g.val.transpose) * (j2GL F).val * g.val := by
            simp only [Matrix.mul_assoc]
        _ = (g.val * g.inv).transpose * (j2GL F).val * g.val := by rw [← Matrix.transpose_mul]
        _ = (j2GL F).val * g.val := by rw [g.val_inv, Matrix.transpose_one, one_mul]
    apply Units.ext
    change g.inv.transpose = (j2GL F).val * g.val * (j2GL F).inv
    calc g.inv.transpose = g.inv.transpose * 1 := (mul_one _).symm
      _ = g.inv.transpose * ((j2GL F).val * (j2GL F).inv) := by rw [(j2GL F).val_inv]
      _ = (g.inv.transpose * (j2GL F).val) * (j2GL F).inv := (Matrix.mul_assoc _ _ _).symm
      _ = (j2GL F).val * g.val * (j2GL F).inv := by rw [hstep]
  constructor
  · intro g hdet
    unfold atkinLehnerConj
    rw [hcontra g hdet, ← hfricke]
    group
  · intro f hf g hdet
    unfold atkinLehnerOp
    rw [hcontra g hdet, ← mul_assoc, ← mul_assoc, hfricke]
    exact hf (frickeGL2 N F hN * g) (j2GL F)⁻¹ hJ2_inv_orth

end Part3

section Part4

private lemma single_mul_single_ne {n : ℕ} {i j k l : Fin n} (h : j ≠ k) (a b : ℤ) :
    Matrix.single i j a * Matrix.single k l b = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h1 : j = x
  · subst h1; simp [h.symm]
  · simp [h1]

private lemma det_one_add_single {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : ℤ) :
    ((1 : Matrix (Fin n) (Fin n) ℤ) + Matrix.single a b c).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    apply Finset.prod_eq_one
    intro i _
    have hne : ¬ (a = i ∧ b = i) := by rintro ⟨rfl, rfl⟩; exact hab rfl
    simp [hne]
  · intro σ _ hσ
    have hzero : ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℤ) + Matrix.single a b c) (σ i) i = 0 := by
      apply Finset.prod_eq_zero_iff.mpr
      by_contra h
      push Not at h
      have hfix : ∀ i : Fin n, i ≠ b → σ i = i := by
        intro i hi
        have hne0 := h i (Finset.mem_univ i)
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at hne0
        by_contra hσi
        have h1 : (if σ i = i then (1 : ℤ) else 0) = 0 := if_neg hσi
        have h2 : (if a = σ i ∧ b = i then c else 0) = 0 := if_neg (fun h' => hi h'.2.symm)
        rw [h1, h2, add_zero] at hne0
        exact hne0 rfl
      have hσb : σ b = b := by
        by_contra hne
        have := hfix (σ b) hne
        exact hne (σ.injective this)
      apply hσ
      apply Equiv.ext
      intro i
      by_cases hi : i = b
      · subst hi; exact hσb
      · exact hfix i hi
    rw [hzero, smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma part4_no_linear_conj :
    ∀ (m N : ℕ), 2 ≤ m → ∀ (hN_pos : 0 < N) (F : Type) [Field F] [CharZero F],
      let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      (∃ A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
        gamma0Mem m N A ∧
        (slIntToGL m F A).val.trace = ((m + 1 : ℕ) : F) ∧
        (atkinLehnerConj m N F hN (slIntToGL m F A)).val.trace = ((m + 1 : ℕ) : F) - (N : F) ∧
        (atkinLehnerConj m N F hN (slIntToGL m F A)).val.trace ≠ (slIntToGL m F A).val.trace) ∧
      (¬ ∃ W : Matrix.GeneralLinearGroup (Fin (m + 1)) F,
        ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ, gamma0Mem m N A →
          W * slIntToGL m F A * W⁻¹ = atkinLehnerConj m N F hN (slIntToGL m F A)) := by
  intro m N hm hN_pos F _ _ hN
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let il : Fin (m + 1) := Fin.last m
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h0l : i0 ≠ il := by intro h; have := congrArg Fin.val h; simp [i0, il] at this; omega
  have h1l : i1 ≠ il := by intro h; have := congrArg Fin.val h; simp [i1, il] at this; omega
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) + Matrix.single i0 i1 1 + Matrix.single i1 il 1
  let Uinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) - Matrix.single i0 i1 1 - Matrix.single i1 il 1 +
      Matrix.single i0 il 1
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) + Matrix.single il i0 (N : ℤ)
  let Linv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) - Matrix.single il i0 (N : ℤ)
  have hU_fac : U = ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) + Matrix.single i1 il 1) *
      ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) + Matrix.single i0 i1 1) := by
    simp only [U, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
      single_mul_single_ne h0l.symm, add_zero]
    abel
  have hU_det : U.det = 1 := by
    rw [hU_fac, Matrix.det_mul, det_one_add_single h1l 1, det_one_add_single h01 1, mul_one]
  have hL_det : L.det = 1 := det_one_add_single h0l.symm (N : ℤ)
  have hU_inv : Uinv * U = 1 := by
    simp only [U, Uinv, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      one_mul, mul_one, Matrix.single_mul_single_same,
      single_mul_single_ne h01.symm, single_mul_single_ne h0l.symm,
      single_mul_single_ne h1l.symm]
    abel
  have hL_inv : Linv * L = 1 := by
    simp only [L, Linv, Matrix.mul_add, Matrix.sub_mul,
      one_mul, mul_one, single_mul_single_ne h0l]
    abel
  let A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ := ⟨U * L, by rw [Matrix.det_mul, hU_det, hL_det, mul_one]⟩
  have hA_inv : (A⁻¹).1 = Linv * Uinv := by
    have hmul : (Linv * Uinv) * A.1 = 1 := by
      calc (Linv * Uinv) * (U * L) = Linv * (Uinv * U) * L := by simp only [Matrix.mul_assoc]
        _ = Linv * L := by rw [hU_inv, mul_one]
        _ = 1 := hL_inv
    calc (A⁻¹).1 = 1 * (A⁻¹).1 := (one_mul _).symm
      _ = ((Linv * Uinv) * A.1) * (A⁻¹).1 := by rw [hmul]
      _ = (Linv * Uinv) * (A.1 * (A⁻¹).1) := Matrix.mul_assoc _ _ _
      _ = Linv * Uinv := by
          have h : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
          rw [h, mul_one]
  have hA_mem : gamma0Mem m N A := by
    intro j hj
    change (N : ℤ) ∣ (U * L) il j
    have hU_row : ∀ k, U il k = if il = k then 1 else 0 := by
      intro k
      simp [U, Matrix.one_apply, h0l, h1l]
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin (m + 1), U il k * L k j = L il j := by
      simp [hU_row]
    rw [hsum]
    simp only [L, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, true_and]
    rw [if_neg (Ne.symm hj), zero_add]
    split_ifs
    · exact dvd_refl _
    · exact dvd_zero _
  have hA_tr_int : A.1.trace = (m + 1 : ℤ) := by
    change ∑ i : Fin (m + 1), (U * L) i i = (m + 1 : ℤ)
    have hdiag : ∀ i : Fin (m + 1), (U * L) i i = 1 := by
      intro i
      simp only [U, L, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
        single_mul_single_ne h1l, Matrix.single_mul_single_same, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.single_apply]
      have hne01 : ¬ (i0 = i ∧ i1 = i) := by rintro ⟨rfl, h⟩; exact h01 h.symm
      have hne1l : ¬ (i1 = i ∧ il = i) := by rintro ⟨rfl, h⟩; exact h1l h.symm
      have hnel0 : ¬ (il = i ∧ i0 = i) := by rintro ⟨rfl, h⟩; exact h0l h
      have hne10 : ¬ (i1 = i ∧ i0 = i) := by rintro ⟨rfl, h⟩; exact h01 h
      simp [hne01, hne1l, hnel0, hne10]
    simp [hdiag]
  have hAinv_tr_int : (A⁻¹).1.trace = (m + 1 : ℤ) - (N : ℤ) := by
    rw [hA_inv]
    change ∑ i : Fin (m + 1), (Linv * Uinv) i i = (m + 1 : ℤ) - (N : ℤ)
    have hdiag : ∀ i : Fin (m + 1), (Linv * Uinv) i i = if i = il then 1 - (N : ℤ) else 1 := by
      intro i
      simp only [Linv, Uinv, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
        one_mul, mul_one, Matrix.single_mul_single_same, single_mul_single_ne h01,
        Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      have hne01 : ¬ (i0 = i ∧ i1 = i) := by rintro ⟨rfl, h⟩; exact h01 h.symm
      by_cases hi : i = il
      · subst hi
        simp [h0l, h1l]
        omega
      · simp [hi, Ne.symm hi, hne01]
    simp only [hdiag]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ il)]
    have hrest : ∑ x ∈ Finset.univ.erase il, (if x = il then 1 - (N : ℤ) else 1) = (m : ℤ) := by
      have : ∀ x ∈ Finset.univ.erase il, (if x = il then (1 - (N : ℤ)) else 1) = 1 := by
        intro x hx
        simp [Finset.ne_of_mem_erase hx]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ il),
        Finset.card_fin]
      simp
    rw [if_pos rfl, hrest]
    omega
  have htrA : (slIntToGL m F A).val.trace = ((m + 1 : ℕ) : F) := by
    have h : (slIntToGL m F A).val.trace = (A.1.trace : F) := by
      simp [slIntToGL_val, Matrix.trace, Matrix.diag]
    rw [h, hA_tr_int]
    push_cast
    rfl
  have htrTheta : (atkinLehnerConj m N F hN (slIntToGL m F A)).val.trace =
      ((m + 1 : ℕ) : F) - (N : F) := by
    have hval : (atkinLehnerConj m N F hN (slIntToGL m F A)).val =
        atkinLehnerDiag m N F * ((A⁻¹).1.map (Int.cast : ℤ → F)).transpose *
        atkinLehnerDiagInv m N F := rfl
    rw [hval, Matrix.trace_mul_cycle]
    have hinv : atkinLehnerDiagInv m N F * atkinLehnerDiag m N F = 1 :=
      (atkinLehnerDiagGL m N F hN).inv_val
    rw [hinv, one_mul, Matrix.trace_transpose]
    have h : ((A⁻¹).1.map (Int.cast : ℤ → F)).trace = ((A⁻¹).1.trace : F) := by
      simp [Matrix.trace, Matrix.diag]
    rw [h, hAinv_tr_int]
    push_cast
    rfl
  have hne : (atkinLehnerConj m N F hN (slIntToGL m F A)).val.trace ≠
      (slIntToGL m F A).val.trace := by
    rw [htrTheta, htrA]
    intro heq
    have : (N : F) = 0 := sub_eq_self.mp heq
    exact hN this
  refine ⟨⟨A, hA_mem, htrA, htrTheta, hne⟩, ?_⟩
  rintro ⟨W, hW⟩
  have hWA := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (m + 1)) F => g.val.trace) (hW A hA_mem)
  have hconj : (W * slIntToGL m F A * W⁻¹).val.trace = (slIntToGL m F A).val.trace := by
    change (W.val * (slIntToGL m F A).val * W.inv).trace = _
    rw [Matrix.trace_mul_cycle, W.inv_val, one_mul]
  exact hne (hWA.symm.trans hconj)

end Part4

end OMA.P_mo_92207

theorem OMA.solution : type_of% @OMA.S_mo_92207.main :=
  ⟨OMA.P_mo_92207.part1_mirabolic,
   OMA.P_mo_92207.part2_operator,
   OMA.P_mo_92207.part3_gl2,
   OMA.P_mo_92207.part4_no_linear_conj⟩
