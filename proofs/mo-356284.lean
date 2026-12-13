import OMAStatements.S_mo_356284

open OMA.S_mo_356284 Polynomial Matrix

namespace OMA.P_mo_356284

/-! ### Part 1: Explicit annihilating polynomial via Cayley–Hamilton -/

private theorem pow_mul_span {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {d : Nat} (e : Fin d → A) (v : A) (M : Matrix (Fin d) (Fin d) K)
    (hM : ∀ j : Fin d, v * e j = ∑ i : Fin d, M i j • e i) :
    ∀ (k : Nat) (j : Fin d), v ^ k * e j = ∑ i : Fin d, (M ^ k) i j • e i := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [pow_zero, pow_zero, one_mul]
    simp [Matrix.one_apply]
  | succ k ih =>
    intro j
    rw [pow_succ, mul_assoc, hM j, Finset.mul_sum]
    have hstep :
        ∑ l : Fin d, v ^ k * (M l j • e l) =
          ∑ l : Fin d, ∑ i : Fin d, ((M ^ k) i l * M l j) • e i := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.mul_smul_comm, ih l, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, pow_succ, Matrix.mul_apply]

private theorem aeval_mul_span {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {d : Nat} (e : Fin d → A) (v : A) (M : Matrix (Fin d) (Fin d) K)
    (hM : ∀ j : Fin d, v * e j = ∑ i : Fin d, M i j • e i)
    (p : Polynomial K) :
    ∀ j : Fin d, Polynomial.aeval v p * e j = ∑ i : Fin d, (Polynomial.aeval M p) i j • e i := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q ihp ihq j
    rw [map_add, map_add, add_mul, ihp j, ihq j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.add_apply, add_smul]
  · intro k a j
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    rw [← Algebra.smul_def, smul_mul_assoc, pow_mul_span e v M hM k j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Algebra.smul_def, Matrix.smul_apply, smul_smul, smul_eq_mul]

private theorem cayley_hamilton_annihilator
    (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    (d : Nat) (e : Fin d → A) (c : Fin d → K)
    (v : A) (M : Matrix (Fin d) (Fin d) K)
    (h1 : ∑ i : Fin d, c i • e i = 1)
    (hM : ∀ j : Fin d, v * e j = ∑ i : Fin d, M i j • e i) :
    M.charpoly.Monic ∧ Polynomial.aeval v M.charpoly = 0 := by
  refine ⟨Matrix.charpoly_monic M, ?_⟩
  have hvan : ∀ j : Fin d, Polynomial.aeval v M.charpoly * e j = 0 := by
    intro j
    rw [aeval_mul_span e v M hM M.charpoly j, Matrix.aeval_self_charpoly M]
    simp
  calc
    Polynomial.aeval v M.charpoly
        = Polynomial.aeval v M.charpoly * 1 := (mul_one _).symm
    _ = Polynomial.aeval v M.charpoly * ∑ j : Fin d, c j • e j := by rw [h1]
    _ = ∑ j : Fin d, c j • (Polynomial.aeval v M.charpoly * e j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.mul_smul_comm]
    _ = 0 := by simp [hvan]

/-! ### Part 2: Sylvester resultant Bézout elimination identity -/

private theorem sylvester_row_lt {R : Type*} [CommRing R] {m n : Nat}
    (P Q : Polynomial R) (hP : P.natDegree ≤ m) (r : Fin (m + n)) (hr : r.1 < n) :
    ∑ j : Fin (m + n), C (sylvesterMatrix m n P Q r j) * X ^ j.1 = X ^ r.1 * P := by
  ext t
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul']
  by_cases ht : t < m + n
  · rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (m + n))]
    · simp only [↓reduceIte, sylvesterMatrix, hr]
    · intro j _ hne
      have hne' : t ≠ j.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : ∀ j : Fin (m + n),
        (if t = j.1 then sylvesterMatrix m n P Q r j else 0) = 0 := by
      intro j
      have hne : t ≠ j.1 := by omega
      simp [hne]
    rw [Finset.sum_eq_zero (fun j _ => hzero j)]
    have hle : r.1 ≤ t := by omega
    rw [if_pos hle]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

private theorem sylvester_row_ge {R : Type*} [CommRing R] {m n : Nat}
    (P Q : Polynomial R) (hQ : Q.natDegree ≤ n) (r : Fin (m + n)) (hr : ¬ r.1 < n) :
    ∑ j : Fin (m + n), C (sylvesterMatrix m n P Q r j) * X ^ j.1 = X ^ (r.1 - n) * Q := by
  ext t
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul']
  by_cases ht : t < m + n
  · rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (m + n))]
    · simp only [↓reduceIte, sylvesterMatrix, hr]
    · intro j _ hne
      have hne' : t ≠ j.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : ∀ j : Fin (m + n),
        (if t = j.1 then sylvesterMatrix m n P Q r j else 0) = 0 := by
      intro j
      have hne : t ≠ j.1 := by omega
      simp [hne]
    rw [Finset.sum_eq_zero (fun j _ => hzero j)]
    have hle : r.1 - n ≤ t := by omega
    rw [if_pos hle]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

private theorem sylvester_bezout_and_vanishing
    (R : Type) [CommRing R] (m n : Nat) (hmn : 0 < m + n) (P Q : Polynomial R)
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (∃ A B : Polynomial R, A * P + B * Q = C (sylvesterResultant m n P Q)) ∧
    (∀ (S : Type) [CommRing S] (φ : R →+* S) (y : S),
      P.eval₂ φ y = 0 → Q.eval₂ φ y = 0 → φ (sylvesterResultant m n P Q) = 0) := by
  let M := sylvesterMatrix m n P Q
  let r0 : Fin (m + n) := ⟨0, hmn⟩
  let A : Polynomial R :=
    ∑ r : Fin (m + n), if r.1 < n then C (adjugate M r0 r) * X ^ r.1 else 0
  let B : Polynomial R :=
    ∑ r : Fin (m + n), if r.1 < n then 0 else C (adjugate M r0 r) * X ^ (r.1 - n)
  have hbez : A * P + B * Q = C (sylvesterResultant m n P Q) := by
    have h1 : A * P + B * Q =
        ∑ r : Fin (m + n),
          C (adjugate M r0 r) * (∑ j : Fin (m + n), C (M r j) * X ^ j.1) := by
      simp only [A, B, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r.1 < n
      · rw [if_pos hr, if_pos hr, zero_mul, add_zero, mul_assoc,
            sylvester_row_lt P Q hP r hr]
      · rw [if_neg hr, if_neg hr, zero_mul, zero_add, mul_assoc,
            sylvester_row_ge P Q hQ r hr]
    rw [h1]
    have h2 :
        ∑ r : Fin (m + n), C (adjugate M r0 r) * (∑ j : Fin (m + n), C (M r j) * X ^ j.1) =
          ∑ j : Fin (m + n), C ((adjugate M * M) r0 j) * X ^ j.1 := by
      calc
        ∑ r : Fin (m + n), C (adjugate M r0 r) * (∑ j : Fin (m + n), C (M r j) * X ^ j.1)
            = ∑ r : Fin (m + n), ∑ j : Fin (m + n),
                C (adjugate M r0 r * M r j) * X ^ j.1 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul, mul_assoc]
        _ = ∑ j : Fin (m + n), ∑ r : Fin (m + n),
                C (adjugate M r0 r * M r j) * X ^ j.1 := Finset.sum_comm
        _ = ∑ j : Fin (m + n), C ((adjugate M * M) r0 j) * X ^ j.1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
    rw [h2, Matrix.adjugate_mul M]
    rw [Finset.sum_eq_single r0]
    · simp [r0, sylvesterResultant, M]
    · intro j _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨⟨A, B, hbez⟩, ?_⟩
  intro S _ φ y hPy hQy
  have hev := congrArg (Polynomial.eval₂ φ y) hbez
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    hPy, hQy, mul_zero, add_zero] at hev
  exact hev.symm

/-! ### Part 3: Explicit denominator clearing -/

private theorem clearDenom_eval
    (D E : Type) [CommRing D] [CommRing E] (ι : D →+* E)
    (d : Nat) (a b : Fin (d + 1) → D) (binv : Fin (d + 1) → E)
    (hinv : ∀ j : Fin (d + 1), ι (b j) * binv j = 1) :
    (∀ v : E,
      (clearDenomPoly d a b).eval₂ ι v =
        ι (∏ l : Fin (d + 1), b l) *
          ∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1) ∧
    (∀ v : E,
      (∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1 = 0) →
      (clearDenomPoly d a b).eval₂ ι v = 0) := by
  have hmain : ∀ v : E,
      (clearDenomPoly d a b).eval₂ ι v =
        ι (∏ l : Fin (d + 1), b l) *
          ∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1 := by
    intro v
    unfold clearDenomPoly
    rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul]
    have hprod : ∏ l : Fin (d + 1), b l = b j * ∏ l ∈ Finset.univ.erase j, b l :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
    rw [hprod, map_mul]
    calc
      ι (a j) * ι (∏ l ∈ Finset.univ.erase j, b l) * v ^ j.1
          = (ι (b j) * binv j) *
              (ι (a j) * ι (∏ l ∈ Finset.univ.erase j, b l) * v ^ j.1) := by
            rw [hinv j, one_mul]
      _ = ι (b j) * ι (∏ l ∈ Finset.univ.erase j, b l) *
            (ι (a j) * binv j * v ^ j.1) := by ring
  refine ⟨hmain, fun v hv => ?_⟩
  rw [hmain v, hv, mul_zero]

private theorem clearDenom_ne_zero
    (D : Type) [CommRing D] [IsDomain D] (d : Nat) (a b : Fin (d + 1) → D)
    (hb : ∀ l : Fin (d + 1), b l ≠ 0) (ha : ∃ k : Fin (d + 1), a k ≠ 0) :
    clearDenomPoly d a b ≠ 0 := by
  rcases ha with ⟨k, hak⟩
  intro hzero
  have hc : (clearDenomPoly d a b).coeff k.1 = 0 := by rw [hzero, Polynomial.coeff_zero]
  unfold clearDenomPoly at hc
  rw [Polynomial.finsetSum_coeff] at hc
  simp only [Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single k] at hc
  · simp only [↓reduceIte] at hc
    have hprod_ne : (∏ l ∈ Finset.univ.erase k, b l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun l _ => hb l)
    exact mul_ne_zero hak hprod_ne hc
  · intro j _ hne
    have hne' : k.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### Part 4: Concrete 4×4 Sylvester resultant witness -/

private theorem witness_sylvester_det (R : Type) [CommRing R] (v₁ v₂ w : R) :
    sylvesterResultant 2 2
      (X ^ 2 + C v₁ * X + C v₂)
      (X ^ 2 - C (v₂ + w)) =
      4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w) := by
  unfold sylvesterResultant
  let P : Polynomial R := X ^ 2 + C v₁ * X + C v₂
  let Q : Polynomial R := X ^ 2 - C (v₂ + w)
  have hP0 : P.coeff 0 = v₂ := by simp [P, Polynomial.coeff_X_pow]
  have hP1 : P.coeff 1 = v₁ := by simp [P, Polynomial.coeff_X_pow]
  have hP2 : P.coeff 2 = 1 := by simp [P, Polynomial.coeff_X_pow]
  have hP3 : P.coeff 3 = 0 := by simp [P, Polynomial.coeff_X_pow]
  have hQ0 : Q.coeff 0 = -(v₂ + w) := by simp [Q, Polynomial.coeff_X_pow]
  have hQ1 : Q.coeff 1 = 0 := by simp [Q, Polynomial.coeff_X_pow]
  have hQ2 : Q.coeff 2 = 1 := by simp [Q, Polynomial.coeff_X_pow]
  have hQ3 : Q.coeff 3 = 0 := by simp [Q, Polynomial.coeff_X_pow]
  have hmat : sylvesterMatrix 2 2 P Q =
      !![v₂, v₁, 1, 0;
         0, v₂, v₁, 1;
         -(v₂ + w), 0, 1, 0;
         0, -(v₂ + w), 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sylvesterMatrix, hP0, hP1, hP2, hP3, hQ0, hQ1, hQ2, hQ3]
  change (sylvesterMatrix 2 2 P Q).det = _
  rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem witness_vanishing (R : Type) [CommRing R] (v₁ v₂ v₃ w : R)
    (hV : v₃ ^ 2 + v₁ * v₃ + v₂ = 0) (hf : v₃ ^ 2 - v₂ = w) :
    4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w) = 0 := by
  have h1 : v₁ * v₃ = -(2 * v₂ + w) := by linear_combination hV - hf
  have h2 : v₃ ^ 2 = v₂ + w := by linear_combination hf
  calc
    4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w)
        = (2 * v₂ + w) ^ 2 - v₁ ^ 2 * (v₂ + w) := by ring
    _ = (-(2 * v₂ + w)) ^ 2 - v₁ ^ 2 * v₃ ^ 2 := by rw [← h2]; ring
    _ = (v₁ * v₃) ^ 2 - v₁ ^ 2 * v₃ ^ 2 := by rw [← h1]
    _ = 0 := by ring

end OMA.P_mo_356284

theorem OMA.solution : type_of% @OMA.S_mo_356284.main :=
  ⟨OMA.P_mo_356284.cayley_hamilton_annihilator,
   OMA.P_mo_356284.sylvester_bezout_and_vanishing,
   OMA.P_mo_356284.clearDenom_eval,
   OMA.P_mo_356284.clearDenom_ne_zero,
   OMA.P_mo_356284.witness_sylvester_det,
   OMA.P_mo_356284.witness_vanishing⟩
