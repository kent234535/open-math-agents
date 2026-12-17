import OMAStatements.S_mo_210703

/-!
# MathOverflow 210703 — Beauville's Integrable System with Singular Spectral Curves

Complete proof of `OMA.S_mo_210703.main`.
-/

namespace OMA.P_mo_210703

open Matrix Polynomial OMA.S_mo_210703

lemma conjPoly_scalar {r : ℕ} {R : Type*} [CommRing R] (g : GL (Fin r) R)
    (M : Matrix (Fin r) (Fin r) (Polynomial R))
    (hc : ∃ c : Rˣ, g.1 = (c : R) • 1) :
    conjPoly g M = M := by
  rcases hc with ⟨c, hg⟩
  have hginv : (g⁻¹).1 = ((c⁻¹ : Rˣ) : R) • 1 := by
    have hmul : g.1 * (((c⁻¹ : Rˣ) : R) • (1 : Matrix (Fin r) (Fin r) R)) = 1 := by
      rw [hg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Units.mul_inv, one_smul]
    calc
      (g⁻¹).1 = (g⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (g⁻¹).1 * (g.1 * (((c⁻¹ : Rˣ) : R) • 1)) := by rw [hmul]
      _ = ((g⁻¹).1 * g.1) * (((c⁻¹ : Rˣ) : R) • 1) := by rw [Matrix.mul_assoc]
      _ = 1 * (((c⁻¹ : Rˣ) : R) • 1) := by rw [Units.inv_mul]
      _ = ((c⁻¹ : Rˣ) : R) • 1 := Matrix.one_mul _
  have hgmap : g.1.map Polynomial.C = Polynomial.C (c : R) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [hg, h]
  have hginvmap : (g⁻¹).1.map Polynomial.C = Polynomial.C ((c⁻¹ : Rˣ) : R) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [hginv, h]
  unfold conjPoly
  rw [hgmap, hginvmap, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]

lemma conjPoly_natDegree_le {r d : ℕ} {R : Type*} [CommRing R] (g : GL (Fin r) R)
    (M : Matrix (Fin r) (Fin r) (Polynomial R))
    (hdeg : ∀ i j, (M i j).natDegree ≤ d) (i j : Fin r) :
    (conjPoly g M i j).natDegree ≤ d := by
  have h1 : ∀ a b : Fin r, ((g.1.map Polynomial.C * M) a b).natDegree ≤ d := by
    intro a b
    rw [Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hdeg k b)
  change (((g.1.map Polynomial.C * M) * (g⁻¹).1.map Polynomial.C) i j).natDegree ≤ d
  rw [Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
  exact (Polynomial.natDegree_mul_C_le _ _).trans (h1 i k)

lemma leadingCoeffMatrix_conjPoly {r d : ℕ} {R : Type*} [CommRing R] (g : GL (Fin r) R)
    (M : Matrix (Fin r) (Fin r) (Polynomial R)) :
    leadingCoeffMatrix d (conjPoly g M) = g.1 * leadingCoeffMatrix d M * (g⁻¹).1 := by
  ext i j
  simp only [leadingCoeffMatrix, conjPoly, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]

lemma charpoly_conjPoly {r : ℕ} {R : Type*} [CommRing R] (g : GL (Fin r) R)
    (M : Matrix (Fin r) (Fin r) (Polynomial R)) :
    (conjPoly g M).charpoly = M.charpoly := by
  unfold conjPoly
  have hqp : (g⁻¹).1.map Polynomial.C * g.1.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul]
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  calc
    (g.1.map Polynomial.C * M * (g⁻¹).1.map Polynomial.C).charpoly
        = ((g⁻¹).1.map Polynomial.C * (g.1.map Polynomial.C * M)).charpoly :=
          Matrix.charpoly_mul_comm _ _
    _ = (((g⁻¹).1.map Polynomial.C * g.1.map Polynomial.C) * M).charpoly := by
          rw [Matrix.mul_assoc]
    _ = M.charpoly := by rw [hqp, Matrix.one_mul]

lemma regNilp_pow_apply {r : ℕ} {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (i j : Fin r), ((regNilp r R) ^ k) i j = if i.1 + k = j.1 then 1 else 0
  | 0, i, j => by
    simp [Matrix.one_apply, Fin.ext_iff]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : 0 < j.1
    · let j' : Fin r := ⟨j.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j']
      · rw [regNilp_pow_apply k i j']
        have h1 : j'.1 + 1 = j.1 := by simp [j']; omega
        have hiff : i.1 + k = j'.1 ↔ i.1 + (k + 1) = j.1 := by simp [j']; omega
        simp [regNilp, h1, hiff]
      · intro t _ ht
        have hne : t.1 + 1 ≠ j.1 := by
          intro heq
          apply ht
          ext
          simp [j']
          omega
        simp [regNilp, hne]
      · intro h
        exact (h (Finset.mem_univ j')).elim
    · have hj0 : j.1 = 0 := by omega
      have hne : ¬ (i.1 + (k + 1) = j.1) := by omega
      rw [if_neg hne]
      refine Finset.sum_eq_zero (fun t _ => ?_)
      have ht : t.1 + 1 ≠ j.1 := by omega
      simp [regNilp, ht]

lemma regNilp_pow_self_eq_zero (r : ℕ) (R : Type*) [CommRing R] :
    (regNilp r R) ^ r = 0 := by
  ext i j
  rw [regNilp_pow_apply]
  have h : ¬ (i.1 + r = j.1) := by omega
  simp [h]

lemma mul_regNilp_apply {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (A * regNilp r R) i j = if h : 0 < j.1 then A i ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · let j' : Fin r := ⟨j.1 - 1, by omega⟩
    rw [Finset.sum_eq_single j']
    · have h1 : j'.1 + 1 = j.1 := by simp [j']; omega
      simp [regNilp, h1, j']
    · intro t _ ht
      have hne : t.1 + 1 ≠ j.1 := by
        intro heq
        apply ht
        ext
        simp [j']
        omega
      simp [regNilp, hne]
    · intro h
      exact (h (Finset.mem_univ j')).elim
  · refine Finset.sum_eq_zero (fun t _ => ?_)
    have hne : t.1 + 1 ≠ j.1 := by omega
    simp [regNilp, hne]

lemma regNilp_mul_apply {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (regNilp r R * A) i j = if h : i.1 + 1 < r then A ⟨i.1 + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · let i' : Fin r := ⟨i.1 + 1, hi⟩
    rw [Finset.sum_eq_single i']
    · simp [regNilp, i']
    · intro t _ ht
      have hne : i.1 + 1 ≠ t.1 := by
        intro heq
        apply ht
        ext
        simp [i', heq]
      simp [regNilp, hne]
    · intro h
      exact (h (Finset.mem_univ i')).elim
  · refine Finset.sum_eq_zero (fun t _ => ?_)
    have hne : i.1 + 1 ≠ t.1 := by omega
    simp [regNilp, hne]

lemma commute_regNilp_iff {r : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R) :
    A * regNilp r R = regNilp r R * A ↔
      ∃ c : Fin r → R, ∀ i j : Fin r,
        A i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0 := by
  constructor
  · intro hcomm
    cases r with
    | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ m =>
      let c : Fin (m + 1) → R := fun k => A ⟨0, Nat.zero_lt_succ m⟩ k
      refine ⟨c, ?_⟩
      have hstep : ∀ (a : ℕ) (ha : a < m + 1) (j : Fin (m + 1)),
          A ⟨a, ha⟩ j = if h : a ≤ j.1 then c ⟨j.1 - a, by omega⟩ else 0 := by
        intro a
        induction a with
        | zero =>
          intro ha j
          simp [c]
        | succ a ih =>
          intro ha j
          have ha' : a < m + 1 := by omega
          have hent := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) R => M ⟨a, ha'⟩ j) hcomm
          rw [mul_regNilp_apply, regNilp_mul_apply, dif_pos ha] at hent
          by_cases hj : 0 < j.1
          · rw [dif_pos hj] at hent
            rw [← hent, ih ha' ⟨j.1 - 1, by omega⟩]
            by_cases hle : a + 1 ≤ j.1
            · have hle' : a ≤ j.1 - 1 := by omega
              rw [dif_pos hle, dif_pos hle']
              congr 1
              ext
              dsimp only
              omega
            · have hle' : ¬ (a ≤ j.1 - 1) := by omega
              rw [dif_neg hle, dif_neg hle']
          · rw [dif_neg hj] at hent
            have hle : ¬ (a + 1 ≤ j.1) := by omega
            rw [dif_neg hle]
            exact hent.symm
      intro i j
      exact hstep i.1 i.2 j
  · rintro ⟨c, hA⟩
    ext i j
    rw [mul_regNilp_apply, regNilp_mul_apply]
    split_ifs with hj hi hi
    · rw [hA, hA]
      by_cases h1 : i.1 ≤ j.1 - 1
      · have h2 : i.1 + 1 ≤ j.1 := by omega
        rw [dif_pos h1, dif_pos h2]
        congr 1
        ext
        dsimp only
        omega
      · have h2 : ¬ (i.1 + 1 ≤ j.1) := by omega
        rw [dif_neg h1, dif_neg h2]
    · rw [hA]
      have h1 : ¬ (i.1 ≤ j.1 - 1) := by omega
      rw [dif_neg h1]
    · rw [hA]
      have h2 : ¬ (i.1 + 1 ≤ j.1) := by omega
      rw [dif_neg h2]
    · rfl

lemma toeplitz_eq_sum_pow {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) (c : Fin r → R)
    (hA : ∀ i j : Fin r, A i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0) :
    A = ∑ k : Fin r, c k • (regNilp r R) ^ k.1 := by
  ext i j
  rw [hA, Matrix.sum_apply]
  by_cases hij : i.1 ≤ j.1
  · rw [dif_pos hij]
    let k0 : Fin r := ⟨j.1 - i.1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · simp only [Matrix.smul_apply, smul_eq_mul, regNilp_pow_apply]
      have hk : i.1 + k0.1 = j.1 := by simp [k0]; omega
      simp [hk, k0]
    · intro k _ hk
      simp only [Matrix.smul_apply, smul_eq_mul, regNilp_pow_apply]
      have hne : ¬ (i.1 + k.1 = j.1) := by
        intro heq
        apply hk
        ext
        simp [k0]
        omega
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ k0)).elim
  · rw [dif_neg hij]
    symm
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [Matrix.smul_apply, smul_eq_mul, regNilp_pow_apply]
    have hne : ¬ (i.1 + k.1 = j.1) := by omega
    simp [hne]

lemma commute_of_commute_regNilp {r : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin r) (Fin r) R)
    (hA : A * regNilp r R = regNilp r R * A)
    (hB : B * regNilp r R = regNilp r R * B) :
    A * B = B * A := by
  rcases (commute_regNilp_iff A).mp hA with ⟨cA, hcA⟩
  rcases (commute_regNilp_iff B).mp hB with ⟨cB, hcB⟩
  rw [toeplitz_eq_sum_pow A cA hcA, toeplitz_eq_sum_pow B cB hcB]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [mul_comm (cA l) (cB k), add_comm l.1 k.1]

noncomputable def sliceMat {A : Type*} [CommRing A] (r : ℕ) (s : A) (c : Fin r → A) :
    Matrix (Fin r) (Fin r) A :=
  Matrix.of fun i j =>
    if i.1 + 1 = r then c j
    else if i.1 + 1 = j.1 then s
    else 0

lemma charpoly_sliceMat {A : Type*} [CommRing A] (s : A) :
    ∀ (r : ℕ) (c : Fin r → A),
      (sliceMat r s c).charpoly =
        Polynomial.X ^ r -
          ∑ j : Fin r, Polynomial.C (c j * s ^ (r - 1 - j.1)) * Polynomial.X ^ j.1
  | 0, c => by
    simp [Matrix.charpoly, Matrix.charmatrix]
  | 1, c => by
    simp only [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, sliceMat,
      Matrix.of_apply, Fin.val_zero, zero_add, ↓reduceIte, pow_one, Fin.sum_univ_one,
      Nat.sub_self, pow_zero, mul_one]
  | m + 2, c => by
    rw [Matrix.charpoly, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_add (0 : Fin (m + 2)) (Fin.last (m + 1)) (by simp [Fin.ext_iff])]
    · have h0 :
          (-1 : Polynomial A) ^ (0 : Fin (m + 2)).1 *
              (Matrix.charmatrix (sliceMat (m + 2) s c) 0 0) *
              ((Matrix.charmatrix (sliceMat (m + 2) s c)).submatrix (0 : Fin (m + 2)).succAbove
                Fin.succ).det =
            Polynomial.X *
              (Polynomial.X ^ (m + 1) -
                ∑ j : Fin (m + 1),
                  Polynomial.C (c j.succ * s ^ (m - j.1)) * Polynomial.X ^ j.1) := by
        have hsub :
            (Matrix.charmatrix (sliceMat (m + 2) s c)).submatrix (0 : Fin (m + 2)).succAbove
              Fin.succ =
              Matrix.charmatrix (sliceMat (m + 1) s (fun j => c j.succ)) := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
          by_cases hij : i = j
          · subst hij
            rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
            simp [sliceMat]
          · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
            rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij']
            simp [sliceMat]
        rw [hsub]
        have hih := charpoly_sliceMat s (m + 1) (fun j => c j.succ)
        rw [Matrix.charpoly] at hih
        rw [hih]
        have h00 : Matrix.charmatrix (sliceMat (m + 2) s c) 0 0 = Polynomial.X := by
          simp [Matrix.charmatrix_apply_eq, sliceMat]
        rw [h00]
        simp
      have hlast :
          (-1 : Polynomial A) ^ (Fin.last (m + 1)).1 *
              (Matrix.charmatrix (sliceMat (m + 2) s c) (Fin.last (m + 1)) 0) *
              ((Matrix.charmatrix (sliceMat (m + 2) s c)).submatrix
                (Fin.last (m + 1)).succAbove Fin.succ).det =
            -(Polynomial.C (c 0 * s ^ (m + 1)) * Polynomial.X ^ 0) := by
        let N : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial A) :=
          (Matrix.charmatrix (sliceMat (m + 2) s c)).submatrix
            (Fin.last (m + 1)).succAbove Fin.succ
        have htri : N.BlockTriangular OrderDual.toDual := by
          intro i j hij
          have hlt : i.1 < j.1 := hij
          have hne : Fin.castSucc i ≠ j.succ := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_succ] at hv
            omega
          simp only [N, Matrix.submatrix_apply, Fin.succAbove_last]
          rw [Matrix.charmatrix_apply_ne _ _ _ hne]
          have h1 : i.1 ≠ m + 1 := by omega
          have h2 : i.1 ≠ j.1 := by omega
          simp [sliceMat, h1, h2]
        have hdetN : N.det = (-Polynomial.C s) ^ (m + 1) := by
          rw [Matrix.det_of_isLowerTriangular N htri]
          have hdiag : ∀ i : Fin (m + 1), N i i = -Polynomial.C s := by
            intro i
            have hne : Fin.castSucc i ≠ i.succ := by
              intro h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castSucc, Fin.val_succ] at hv
              omega
            simp only [N, Matrix.submatrix_apply, Fin.succAbove_last]
            rw [Matrix.charmatrix_apply_ne _ _ _ hne]
            have h1 : i.1 ≠ m + 1 := by omega
            simp [sliceMat, h1]
          simp [hdiag]
        have hlast0 : Matrix.charmatrix (sliceMat (m + 2) s c) (Fin.last (m + 1)) 0 =
            -Polynomial.C (c 0) := by
          have hne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by
            simp [Fin.ext_iff]
          rw [Matrix.charmatrix_apply_ne _ _ _ hne]
          simp [sliceMat]
        change (-1 : Polynomial A) ^ (Fin.last (m + 1)).1 *
            Matrix.charmatrix (sliceMat (m + 2) s c) (Fin.last (m + 1)) 0 * N.det = _
        rw [hlast0, hdetN, Fin.val_last, neg_eq_neg_one_mul (Polynomial.C s), mul_pow]
        have hsign : (-1 : Polynomial A) ^ (m + 1) * (-1 : Polynomial A) ^ (m + 1) = 1 := by
          rw [← mul_pow]
          simp
        rw [pow_zero, mul_one, map_mul, map_pow]
        calc
          (-1 : Polynomial A) ^ (m + 1) * -Polynomial.C (c 0) *
              ((-1 : Polynomial A) ^ (m + 1) * Polynomial.C s ^ (m + 1))
              = -(((-1 : Polynomial A) ^ (m + 1) * (-1 : Polynomial A) ^ (m + 1)) *
                  (Polynomial.C (c 0) * Polynomial.C s ^ (m + 1))) := by ring
          _ = -(Polynomial.C (c 0) * Polynomial.C s ^ (m + 1)) := by rw [hsign, one_mul]
      have hpowX : (Polynomial.X : Polynomial A) * Polynomial.X ^ (m + 1) =
          Polynomial.X ^ (m + 2) := by ring
      have hsum :
          ∑ x : Fin (m + 1), Polynomial.X * (Polynomial.C (c x.succ * s ^ (m - x.1)) * Polynomial.X ^ x.1) =
            ∑ x : Fin (m + 1), Polynomial.C (c x.succ * s ^ (m - x.1)) * Polynomial.X ^ (x.1 + 1) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring
      have hrhs :
          ∑ j : Fin (m + 2), Polynomial.C (c j * s ^ (m + 2 - 1 - j.1)) * Polynomial.X ^ j.1 =
            Polynomial.C (c 0 * s ^ (m + 1)) * Polynomial.X ^ 0 +
              ∑ x : Fin (m + 1),
                Polynomial.C (c x.succ * s ^ (m - x.1)) * Polynomial.X ^ (x.1 + 1) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
          Nat.succ_sub_succ_eq_sub]
      rw [h0, hlast, mul_sub, hpowX, Finset.mul_sum, hsum, hrhs]
      ring
    · intro i _ hi
      have hi0 : i ≠ 0 := hi.1
      have hilast : i ≠ Fin.last (m + 1) := hi.2
      have h1 : i.1 ≠ m + 1 := by
        intro heq
        apply hilast
        ext; simp [heq]
      rw [Matrix.charmatrix_apply_ne _ _ _ hi0]
      simp [sliceMat, h1]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma beauvilleSlice_charpoly {R : Type*} [CommRing R] (r d : ℕ) (c : Fin r → Polynomial R) :
    (beauvilleSlice r d c).charpoly =
      Polynomial.X ^ r -
        ∑ j : Fin r,
          Polynomial.C (c j * (Polynomial.X ^ d) ^ (r - 1 - j.1)) * Polynomial.X ^ j.1 := by
  exact charpoly_sliceMat (Polynomial.X ^ d) r c

lemma beauvilleSlice_charpoly_injective {R : Type*} [CommRing R] [IsDomain R] (r d : ℕ)
    (c₁ c₂ : Fin r → Polynomial R)
    (h : (beauvilleSlice r d c₁).charpoly = (beauvilleSlice r d c₂).charpoly) :
    c₁ = c₂ := by
  rw [beauvilleSlice_charpoly, beauvilleSlice_charpoly] at h
  funext j
  have hcoeff := congrArg (fun p : Polynomial (Polynomial R) => p.coeff j.1) h
  have hX : (Polynomial.X ^ r : Polynomial (Polynomial R)).coeff j.1 = 0 := by
    rw [Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt j.2)]
  have hsum : ∀ c : Fin r → Polynomial R,
      (∑ k : Fin r, Polynomial.C (c k * (Polynomial.X ^ d) ^ (r - 1 - k.1)) *
        Polynomial.X ^ k.1).coeff j.1 = c j * (Polynomial.X ^ d) ^ (r - 1 - j.1) := by
    intro c
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hkj
      have hne : j.1 ≠ k.1 := fun heq => hkj (Fin.ext heq.symm)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  simp only [Polynomial.coeff_sub, hX, hsum, zero_sub, neg_inj] at hcoeff
  have hne : ((Polynomial.X : Polynomial R) ^ d) ^ (r - 1 - j.1) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero)
  exact mul_right_cancel₀ hne hcoeff

lemma single_mul_single_ne {r : ℕ} {R : Type*} [CommRing R]
    {i j l k : Fin r} (hjl : j ≠ l) (a b : R) :
    single i j a * single l k b = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  by_cases h1 : j = t
  · subst h1; simp [hjl.symm]
  · simp [h1]

lemma nonabelian_gl_of_two_le {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ} (hr : 2 ≤ r) :
    ∃ g₁ g₂ : GL (Fin r) R, g₁ * g₂ ≠ g₂ * g₁ := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let E01 : Matrix (Fin r) (Fin r) R := single i0 i1 (1 : R)
  let E10 : Matrix (Fin r) (Fin r) R := single i1 i0 (1 : R)
  have hE01 : E01 * E01 = 0 := single_mul_single_ne h01.symm (1 : R) (1 : R)
  have hE10 : E10 * E10 = 0 := single_mul_single_ne h01 (1 : R) (1 : R)
  let g₁ : GL (Fin r) R :=
    { val := 1 + E01
      inv := 1 - E01
      val_inv := by rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hE01]; abel
      inv_val := by rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, hE01]; abel }
  let g₂ : GL (Fin r) R :=
    { val := 1 + E10
      inv := 1 - E10
      val_inv := by rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hE10]; abel
      inv_val := by rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, hE10]; abel }
  refine ⟨g₁, g₂, ?_⟩
  intro heq
  have hmat := congrArg (fun g : GL (Fin r) R => g.1 i0 i0) heq
  have h12 : (g₁ * g₂).1 i0 i0 = 1 + 1 := by
    change ((1 + E01) * (1 + E10)) i0 i0 = 1 + 1
    rw [Matrix.mul_apply, Finset.sum_eq_add i0 i1 h01]
    · simp [E01, E10, h01, h01.symm]
    · intro c _ hc
      simp [E01, Ne.symm hc.1, Ne.symm hc.2]
    · intro h; exact (h (Finset.mem_univ i0)).elim
    · intro h; exact (h (Finset.mem_univ i1)).elim
  have h21 : (g₂ * g₁).1 i0 i0 = 1 := by
    change ((1 + E10) * (1 + E01)) i0 i0 = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [E01, E10, h01.symm]
    · intro c _ hc
      simp [E10, h01.symm, Ne.symm hc]
    · intro h; exact (h (Finset.mem_univ i0)).elim
  rw [h12, h21] at hmat
  have hzero : (1 : R) = 0 := by
    have := congrArg (fun x : R => x - 1) hmat
    simp at this
  exact one_ne_zero hzero

end OMA.P_mo_210703

open Matrix Polynomial OMA.S_mo_210703 OMA.P_mo_210703 in
theorem OMA.solution : type_of% @OMA.S_mo_210703.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: PGL_r action on M_r(d), leading-coefficient equivariance, spectral-curve invariance
    intro R _ r d g M
    exact ⟨conjPoly_scalar g M, conjPoly_natDegree_le g M,
      leadingCoeffMatrix_conjPoly g M, charpoly_conjPoly g M⟩
  · -- Part 2: Regular nilpotent J_r: nilpotency and abelian Toeplitz centralizer
    intro R _ r
    exact ⟨regNilp_pow_self_eq_zero r R, commute_regNilp_iff, commute_of_commute_regNilp⟩
  · -- Part 3: Canonical regular-nilpotent Beauville slice and exact spectral curve
    refine ⟨?_, fun R _ r d c => beauvilleSlice_charpoly r d c,
      fun R _ _ r d c₁ c₂ h => beauvilleSlice_charpoly_injective r d c₁ c₂ h⟩
    intro R _ r d c hc
    refine ⟨?_, ?_⟩
    · intro i j
      simp only [beauvilleSlice, Matrix.of_apply]
      split_ifs
      · exact Nat.le_of_lt (hc j)
      · exact Polynomial.natDegree_X_pow_le d
      · simp
    · ext i j
      simp only [leadingCoeffMatrix, beauvilleSlice, regNilp, Matrix.of_apply]
      by_cases h1 : i.1 + 1 = r
      · have hne : ¬ (i.1 + 1 = j.1) := by omega
        rw [if_pos h1, if_neg hne]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hc j)
      · rw [if_neg h1]
        by_cases h2 : i.1 + 1 = j.1
        · rw [if_pos h2, if_pos h2]
          exact Polynomial.coeff_X_pow_self d
        · rw [if_neg h2, if_neg h2, Polynomial.coeff_zero]
  · -- Part 4: Non-abelian centralizer obstruction for general nilpotents (r ≥ 2)
    intro R _ _ r hr
    rcases nonabelian_gl_of_two_le (R := R) hr with ⟨g₁, g₂, hne⟩
    refine ⟨0, zero_pow (by omega), g₁, g₂, by simp, by simp, hne⟩
