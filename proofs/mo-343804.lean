import OMAStatements.S_mo_343804

/-!
# Proof of MathOverflow 343804: Hochschild and Topological Hochschild Homology of Azumaya Algebras

Constructive, first-principles proof of `OMA.S_mo_343804.main`:
1. **Hamilton Quaternions `H(K)`**: associativity, unit, center, Azumaya enveloping
   bijection `H ⊗ H^op ≅ End_K(H)`, separability idempotent, and exact contracting
   homotopy on `C_2(H) → C_1(H) → C_0(H)`.
2. **Quadratic Etale Splitting**: explicit `K[I]/(I^2+1)`-algebra isomorphism
   `H ⊗_K K[I]/(I^2+1) ≅ M_2(K[I]/(I^2+1))`.
3. **Morita Invariance of `C_*(M_n(R))`**: chain map and contracting homotopy identities
   for arbitrary `n ≥ 1` over any commutative ring `R`.
-/

namespace OMA.S_mo_343804

/-! ### Helper Lemmas for Part 1 (Integer Coefficient Kernel Reduction) -/

private lemma fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Fin 2, P x :=
  fun ⟨n, hn⟩ => match n, hn with | 0, _ => h0 | 1, _ => h1

private lemma fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x :=
  fun ⟨n, hn⟩ => match n, hn with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3

private def qMulZ (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun r =>
    if r.val = 0 then x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3
    else if r.val = 1 then x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2
    else if r.val = 2 then x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1
    else x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0

private def qBasisZ (a : Fin 4) : Fin 4 → ℤ :=
  fun r => if r = a then 1 else 0

private def qSepZ (a b : Fin 4) : ℤ :=
  if a = b then (if a.val = 0 then 1 else -1) else 0

private def qEnvelZ (a b r c : Fin 4) : ℤ :=
  qMulZ (qMulZ (qBasisZ a) (qBasisZ c)) (qBasisZ b) r

private def qB1Z (a b r : Fin 4) : ℤ :=
  qMulZ (qBasisZ a) (qBasisZ b) r - qMulZ (qBasisZ b) (qBasisZ a) r

private def qB2Z (a b c p q : Fin 4) : ℤ :=
  qMulZ (qBasisZ a) (qBasisZ b) p * (if c = q then 1 else 0) -
  (if a = p then 1 else 0) * qMulZ (qBasisZ b) (qBasisZ c) q +
  qMulZ (qBasisZ c) (qBasisZ a) p * (if b = q then 1 else 0)

private lemma four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h4 : (4 : K) = (2 : K) * (2 : K) := by
    change ((4 : ℕ) : K) = ((2 : ℕ) : K) * ((2 : ℕ) : K)
    rw [← Nat.cast_mul]
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma quatBasis_cast {K : Type*} [CommRing K] (a r : Fin 4) :
    (quatBasis a r : K) = ((qBasisZ a r : ℤ) : K) := by
  simp only [quatBasis, qBasisZ]
  split_ifs <;> simp

private lemma quatMul_cast {K : Type*} [CommRing K] (x y : Fin 4 → ℤ) (r : Fin 4) :
    quatMul (fun i => ((x i : ℤ) : K)) (fun i => ((y i : ℤ) : K)) r =
      ((qMulZ x y r : ℤ) : K) := by
  simp only [quatMul, qMulZ]
  split_ifs <;> simp

private lemma quatMul_basis_cast {K : Type*} [CommRing K] (a b r : Fin 4) :
    quatMul (quatBasis a) (quatBasis b) r = ((qMulZ (qBasisZ a) (qBasisZ b) r : ℤ) : K) := by
  have ha : (quatBasis a : Fin 4 → K) = fun i => ((qBasisZ a i : ℤ) : K) :=
    funext (quatBasis_cast a)
  have hb : (quatBasis b : Fin 4 → K) = fun i => ((qBasisZ b i : ℤ) : K) :=
    funext (quatBasis_cast b)
  rw [ha, hb, quatMul_cast]

private lemma quatEnvel_coeff_cast {K : Type*} [CommRing K] (a b r c : Fin 4) :
    quatMul (quatMul (quatBasis a) (quatBasis c)) (quatBasis b) r =
      ((qEnvelZ a b r c : ℤ) : K) := by
  have hac : quatMul (quatBasis a) (quatBasis c) =
      fun i => ((qMulZ (qBasisZ a) (qBasisZ c) i : ℤ) : K) :=
    funext (quatMul_basis_cast a c)
  have hb : (quatBasis b : Fin 4 → K) = fun i => ((qBasisZ b i : ℤ) : K) :=
    funext (quatBasis_cast b)
  rw [hac, hb, quatMul_cast]
  rfl

private lemma quatSepIdem_eq {K : Type*} [Field K] (a b : Fin 4) :
    quatSepIdem (K := K) a b = (4 : K)⁻¹ * ((qSepZ a b : ℤ) : K) := by
  simp only [quatSepIdem, qSepZ]
  split_ifs <;> simp

private lemma qEnvelZ_orth_rc :
    ∀ r c r' c' : Fin 4,
      (∑ a : Fin 4, ∑ b : Fin 4, qEnvelZ a b r' c' * qEnvelZ a b r c) =
        if r = r' ∧ c = c' then 4 else 0 := by
  decide

private lemma qEnvelZ_orth_ab :
    ∀ a b a' b' : Fin 4,
      (∑ r : Fin 4, ∑ c : Fin 4, qEnvelZ a' b' r c * qEnvelZ a b r c) =
        if a = a' ∧ b = b' then 4 else 0 := by
  decide

private lemma qSepZ_mu :
    ∀ r : Fin 4,
      (∑ a : Fin 4, ∑ b : Fin 4, qSepZ a b * qMulZ (qBasisZ a) (qBasisZ b) r) =
        if r.val = 0 then 4 else 0 := by
  decide

private lemma qSepZ_comm :
    ∀ p q a : Fin 4,
      (∑ b : Fin 4, qSepZ b q * qMulZ (qBasisZ a) (qBasisZ b) p) =
      (∑ b : Fin 4, qSepZ p b * qMulZ (qBasisZ b) (qBasisZ a) q) := by
  decide

private lemma qB1_qB2_zero :
    ∀ r a b c : Fin 4,
      (∑ p : Fin 4, ∑ q : Fin 4, qB2Z a b c p q * qB1Z p q r) = 0 := by
  decide

private lemma qB1_zero_coord :
    ∀ a b : Fin 4, qB1Z a b 0 = 0 := by
  decide

private lemma qB1_qS0_coeff :
    ∀ r a : Fin 4,
      (∑ p : Fin 4, ∑ q : Fin 4, qSepZ q q * qMulZ (qBasisZ a) (qBasisZ q) p * qB1Z p q r) =
        if r = a ∧ r.val ≠ 0 then 4 else 0 := by
  decide

private lemma qHomotopy1_coeff :
    ∀ p q a s : Fin 4,
      (∑ p' : Fin 4, ∑ q' : Fin 4,
          qSepZ q' q' * qMulZ (qBasisZ a) (qBasisZ q') p' * qB2Z p' q' s p q) +
      (∑ r : Fin 4, qB1Z a s r * qSepZ q q * qMulZ (qBasisZ r) (qBasisZ q) p) =
        if a = p ∧ s = q then 4 else 0 := by
  decide

private lemma qMulZ_assoc :
    ∀ a b c r : Fin 4,
      (∑ d : Fin 4, qMulZ (qBasisZ a) (qBasisZ b) d * qMulZ (qBasisZ d) (qBasisZ c) r) =
      (∑ d : Fin 4, qMulZ (qBasisZ a) (qBasisZ d) r * qMulZ (qBasisZ b) (qBasisZ c) d) := by
  decide

private lemma quatMul_eq_sum {K : Type*} [CommRing K] (x y : Fin 4 → K) (r : Fin 4) :
    quatMul x y r =
      ∑ a : Fin 4, ∑ b : Fin 4, x a * y b * ((qMulZ (qBasisZ a) (qBasisZ b) r : ℤ) : K) := by
  revert r
  refine fin4_all ?_ ?_ ?_ ?_ <;>
  · simp [quatMul, qMulZ, qBasisZ, Fin.sum_univ_four, sub_eq_add_neg, add_assoc]

private lemma quatMul_assoc {K : Type*} [CommRing K] (x y z : Fin 4 → K) :
    quatMul (quatMul x y) z = quatMul x (quatMul y z) := by
  funext r
  rw [quatMul_eq_sum, quatMul_eq_sum]
  simp_rw [quatMul_eq_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc
    (∑ d : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
          (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))))
      = ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
          x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
            (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))) := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
          x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
            (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))) :=
        Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          x a * (y b * (z c *
            ((∑ d : Fin 4, qMulZ (qBasisZ a) (qBasisZ b) d * qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc
          (∑ d : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
              x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
                (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))))
            = ∑ d : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
                  (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))) := by
              refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4,
                x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
                  (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))) :=
              Finset.sum_comm
          _ = ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                x a * (y b * (((qMulZ (qBasisZ a) (qBasisZ b) d : ℤ) : K) *
                  (z c * ((qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K)))) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ b : Fin 4, ∑ c : Fin 4,
                x a * (y b * (z c *
                  ((∑ d : Fin 4, qMulZ (qBasisZ a) (qBasisZ b) d * qMulZ (qBasisZ d) (qBasisZ c) r : ℤ) : K))) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              simp only [mul_left_comm (z c)]
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          x a * (y b * (z c *
            ((∑ d : Fin 4, qMulZ (qBasisZ a) (qBasisZ d) r * qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        rw [qMulZ_assoc a b c r]
    _ = ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          x a * (y b * (z c * (((qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K) *
            ((qMulZ (qBasisZ a) (qBasisZ d) r : ℤ) : K)))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc
          (∑ b : Fin 4, ∑ c : Fin 4,
              x a * (y b * (z c *
                ((∑ d : Fin 4, qMulZ (qBasisZ a) (qBasisZ d) r * qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K))))
            = ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                x a * (y b * (z c * (((qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K) *
                  ((qMulZ (qBasisZ a) (qBasisZ d) r : ℤ) : K)))) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [mul_comm ((qMulZ (qBasisZ a) (qBasisZ d) r : ℤ) : K)]
          _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4,
                x a * (y b * (z c * (((qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K) *
                  ((qMulZ (qBasisZ a) (qBasisZ d) r : ℤ) : K)))) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ d : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                x a * (y b * (z c * (((qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K) *
                  ((qMulZ (qBasisZ a) (qBasisZ d) r : ℤ) : K)))) :=
              Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ d : Fin 4,
          (∑ b : Fin 4, ∑ c : Fin 4,
            x a * (y b * (z c * ((qMulZ (qBasisZ b) (qBasisZ c) d : ℤ) : K)))) *
            ((qMulZ (qBasisZ a) (qBasisZ d) r : ℤ) : K) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [Finset.sum_mul, mul_assoc]

private lemma quatMul_one {K : Type*} [CommRing K] (x : Fin 4 → K) :
    quatMul quatOne x = x ∧ quatMul x quatOne = x := by
  constructor
  · refine funext (fin4_all ?_ ?_ ?_ ?_) <;> simp [quatMul, quatOne]
  · refine funext (fin4_all ?_ ?_ ?_ ?_) <;> simp [quatMul, quatOne]

private lemma quatMul_center {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) :
    (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro hcomm
    have hi := hcomm (quatBasis 1)
    have hj := hcomm (quatBasis 2)
    have h2x3 : (2 : K) * x 3 = 0 := by
      have h := congrFun hi 2
      have h' : x 3 = -x 3 := by simpa [quatMul, quatBasis] using h
      rw [two_mul]
      calc x 3 + x 3 = -x 3 + x 3 := by rw [← h']
        _ = 0 := neg_add_cancel (x 3)
    have h2x2 : (2 : K) * x 2 = 0 := by
      have h := congrFun hi 3
      have h' : -x 2 = x 2 := by simpa [quatMul, quatBasis] using h
      rw [two_mul]
      calc x 2 + x 2 = -x 2 + x 2 := by rw [h']
        _ = 0 := neg_add_cancel (x 2)
    have h2x1 : (2 : K) * x 1 = 0 := by
      have h := congrFun hj 3
      have h' : x 1 = -x 1 := by simpa [quatMul, quatBasis] using h
      rw [two_mul]
      calc x 1 + x 1 = -x 1 + x 1 := by rw [← h']
        _ = 0 := neg_add_cancel (x 1)
    exact ⟨(mul_eq_zero.mp h2x1).resolve_left h2,
      (mul_eq_zero.mp h2x2).resolve_left h2,
      (mul_eq_zero.mp h2x3).resolve_left h2⟩
  · rintro ⟨h1, h2x, h3⟩ y
    refine funext (fin4_all ?_ ?_ ?_ ?_) <;> simp [quatMul, h1, h2x, h3, mul_comm]

private lemma quatEnvel_bijection {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) = T ∧ quatEnvelInv (quatEnvel T) = T := by
  have h4 := four_ne_zero h2
  constructor
  · funext r c
    simp only [quatEnvel, quatEnvelInv, quatEnvel_coeff_cast]
    calc
      ∑ a : Fin 4, ∑ b : Fin 4,
          (4 : K)⁻¹ * (∑ r' : Fin 4, ∑ c' : Fin 4,
            T r' c' * ((qEnvelZ a b r' c' : ℤ) : K)) * ((qEnvelZ a b r c : ℤ) : K)
        = (4 : K)⁻¹ * ∑ r' : Fin 4, ∑ c' : Fin 4,
            T r' c' * ((∑ a : Fin 4, ∑ b : Fin 4, qEnvelZ a b r' c' * qEnvelZ a b r c : ℤ) : K) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul, mul_assoc]
          calc
            (∑ a : Fin 4, ∑ b : Fin 4, ∑ r' : Fin 4, ∑ c' : Fin 4,
                T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)))
              = ∑ a : Fin 4, ∑ r' : Fin 4, ∑ b : Fin 4, ∑ c' : Fin 4,
                  T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ r' : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c' : Fin 4,
                  T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) :=
                Finset.sum_comm
            _ = ∑ r' : Fin 4, ∑ c' : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                  T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) := by
                refine Finset.sum_congr rfl fun r' _ => ?_
                calc
                  (∑ a : Fin 4, ∑ b : Fin 4, ∑ c' : Fin 4,
                      T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)))
                    = ∑ a : Fin 4, ∑ c' : Fin 4, ∑ b : Fin 4,
                        T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) := by
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ c' : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                        T r' c' * (((qEnvelZ a b r' c' : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) :=
                      Finset.sum_comm
            _ = ∑ r' : Fin 4, ∑ c' : Fin 4,
                  T r' c' * ((∑ a : Fin 4, ∑ b : Fin 4, qEnvelZ a b r' c' * qEnvelZ a b r c : ℤ) : K) := by
                refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c' _ => ?_
                simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      _ = (4 : K)⁻¹ * ∑ r' : Fin 4, ∑ c' : Fin 4,
            T r' c' * (if r = r' ∧ c = c' then (4 : K) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c' _ => ?_
          rw [qEnvelZ_orth_rc r c r' c']
          split_ifs <;> simp
      _ = (4 : K)⁻¹ * (T r c * 4) := by
          congr 1
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro c' _ hc'; simp [hc'.symm]
            · intro h; exact absurd (Finset.mem_univ c) h
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun c' _ => ?_
            simp [hr'.symm]
          · intro h; exact absurd (Finset.mem_univ r) h
      _ = T r c := by
          rw [mul_comm (T r c) 4, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]
  · funext a b
    simp only [quatEnvelInv, quatEnvel, quatEnvel_coeff_cast]
    calc
      (4 : K)⁻¹ * ∑ r : Fin 4, ∑ c : Fin 4,
          (∑ a' : Fin 4, ∑ b' : Fin 4,
            T a' b' * ((qEnvelZ a' b' r c : ℤ) : K)) * ((qEnvelZ a b r c : ℤ) : K)
        = (4 : K)⁻¹ * ∑ a' : Fin 4, ∑ b' : Fin 4,
            T a' b' * ((∑ r : Fin 4, ∑ c : Fin 4, qEnvelZ a' b' r c * qEnvelZ a b r c : ℤ) : K) := by
          congr 1
          simp_rw [Finset.sum_mul, mul_assoc]
          calc
            (∑ r : Fin 4, ∑ c : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
                T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)))
              = ∑ r : Fin 4, ∑ a' : Fin 4, ∑ c : Fin 4, ∑ b' : Fin 4,
                  T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) := by
                refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ a' : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4, ∑ b' : Fin 4,
                  T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) :=
                Finset.sum_comm
            _ = ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
                  T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) := by
                refine Finset.sum_congr rfl fun a' _ => ?_
                calc
                  (∑ r : Fin 4, ∑ c : Fin 4, ∑ b' : Fin 4,
                      T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)))
                    = ∑ r : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4,
                        T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) := by
                      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
                  _ = ∑ b' : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
                        T a' b' * (((qEnvelZ a' b' r c : ℤ) : K) * ((qEnvelZ a b r c : ℤ) : K)) :=
                      Finset.sum_comm
            _ = ∑ a' : Fin 4, ∑ b' : Fin 4,
                  T a' b' * ((∑ r : Fin 4, ∑ c : Fin 4, qEnvelZ a' b' r c * qEnvelZ a b r c : ℤ) : K) := by
                refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
                simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      _ = (4 : K)⁻¹ * ∑ a' : Fin 4, ∑ b' : Fin 4,
            T a' b' * (if a = a' ∧ b = b' then (4 : K) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          rw [qEnvelZ_orth_ab a b a' b']
          split_ifs <;> simp
      _ = (4 : K)⁻¹ * (T a b * 4) := by
          congr 1
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [hb'.symm]
            · intro h; exact absurd (Finset.mem_univ b) h
          · intro a' _ ha'
            refine Finset.sum_eq_zero fun b' _ => ?_
            simp [ha'.symm]
          · intro h; exact absurd (Finset.mem_univ a) h
      _ = T a b := by
          rw [mul_comm (T a b) 4, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]

private lemma quatSepIdem_mu {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (fun r => ∑ a : Fin 4, ∑ b : Fin 4,
        quatSepIdem (K := K) a b * quatMul (quatBasis a) (quatBasis b) r) = quatOne := by
  have h4 := four_ne_zero h2
  funext r
  simp_rw [quatSepIdem_eq, quatMul_basis_cast, mul_assoc, ← Finset.mul_sum]
  have hsum :
      (∑ a : Fin 4, ∑ b : Fin 4,
          ((qSepZ a b : ℤ) : K) * ((qMulZ (qBasisZ a) (qBasisZ b) r : ℤ) : K)) =
        if r.val = 0 then (4 : K) else 0 := by
    calc
      (∑ a : Fin 4, ∑ b : Fin 4,
          ((qSepZ a b : ℤ) : K) * ((qMulZ (qBasisZ a) (qBasisZ b) r : ℤ) : K))
        = ((∑ a : Fin 4, ∑ b : Fin 4,
            qSepZ a b * qMulZ (qBasisZ a) (qBasisZ b) r : ℤ) : K) := by
          simp only [Int.cast_sum, Int.cast_mul]
      _ = if r.val = 0 then (4 : K) else 0 := by
          rw [qSepZ_mu r]
          split_ifs <;> simp
  rw [hsum]
  simp only [quatOne]
  split_ifs
  · exact inv_mul_cancel₀ h4
  · exact mul_zero _

private lemma quatSepIdem_central {K : Type*} [Field K] (x : Fin 4 → K) (p q : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p) =
    (∑ a : Fin 4, ∑ b : Fin 4,
      quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q) := by
  rw [Finset.sum_comm (f := fun a b =>
    quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q)]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    (∑ b : Fin 4, x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p)
      = x a * (4 : K)⁻¹ *
          ((∑ b : Fin 4, qSepZ b q * qMulZ (qBasisZ a) (qBasisZ b) p : ℤ) : K) := by
        simp only [quatSepIdem_eq, quatMul_basis_cast, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum, mul_assoc]
    _ = x a * (4 : K)⁻¹ *
          ((∑ b : Fin 4, qSepZ p b * qMulZ (qBasisZ b) (qBasisZ a) q : ℤ) : K) := by
        rw [qSepZ_comm p q a]
    _ = ∑ b : Fin 4, quatSepIdem (K := K) p b * x a * quatMul (quatBasis b) (quatBasis a) q := by
        simp only [quatSepIdem_eq, quatMul_basis_cast, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [mul_comm, mul_left_comm, mul_assoc]

private lemma quatB1_quatB2 {K : Type*} [CommRing K] (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) = 0 := by
  funext r
  simp only [quatB1, quatB2, Pi.zero_apply]
  have hcast : ∀ p q : Fin 4,
      quatMul (quatBasis p) (quatBasis q) r - quatMul (quatBasis q) (quatBasis p) r =
        ((qB1Z p q r : ℤ) : K) := by
    intro p q
    simp only [qB1Z, quatMul_basis_cast, Int.cast_sub]
  have hcast2 : ∀ a b c p q : Fin 4,
      quatMul (quatBasis a) (quatBasis b) p * (if c = q then (1 : K) else 0) -
        (if a = p then (1 : K) else 0) * quatMul (quatBasis b) (quatBasis c) q +
        quatMul (quatBasis c) (quatBasis a) p * (if b = q then (1 : K) else 0) =
        ((qB2Z a b c p q : ℤ) : K) := by
    intro a b c p q
    simp only [qB2Z, quatMul_basis_cast, Int.cast_add, Int.cast_sub, Int.cast_mul]
    congr 1
    · congr 1
      · congr 1; split_ifs <;> simp
      · congr 1; split_ifs <;> simp
    · congr 1; split_ifs <;> simp
  simp_rw [hcast, hcast2, Finset.sum_mul, mul_assoc]
  calc
    (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)))
      = ∑ p : Fin 4, ∑ a : Fin 4, ∑ q : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)) :=
        Finset.sum_comm
    _ = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        calc
          (∑ p : Fin 4, ∑ q : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)))
            = ∑ p : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4,
                U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ b : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4,
                U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)) :=
              Finset.sum_comm
          _ = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              calc
                (∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4,
                    U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)))
                  = ∑ p : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4,
                      U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)) := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                _ = ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
                      U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K)) :=
                    Finset.sum_comm
                _ = 0 := by
                    refine Finset.sum_eq_zero fun c _ => ?_
                    have hinner :
                        (∑ p : Fin 4, ∑ q : Fin 4,
                            U a b c * (((qB2Z a b c p q : ℤ) : K) * ((qB1Z p q r : ℤ) : K))) =
                          U a b c *
                            ((∑ p : Fin 4, ∑ q : Fin 4, qB2Z a b c p q * qB1Z p q r : ℤ) : K) := by
                      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
                    rw [hinner, qB1_qB2_zero r a b c, Int.cast_zero, mul_zero]

private lemma quatTrd_quatB1 {K : Type*} [CommRing K] (T : Fin 4 → Fin 4 → K) :
    quatTrd (quatB1 T) = 0 := by
  simp only [quatTrd, quatB1]
  have hzero :
      (∑ a : Fin 4, ∑ b : Fin 4,
          T a b * (quatMul (quatBasis a) (quatBasis b) 0 -
            quatMul (quatBasis b) (quatBasis a) 0)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have h := qB1_zero_coord a b
    have hc : quatMul (quatBasis a) (quatBasis b) 0 - quatMul (quatBasis b) (quatBasis a) 0 =
        ((qB1Z a b 0 : ℤ) : K) := by
      simp only [qB1Z, quatMul_basis_cast, Int.cast_sub]
    rw [hc, h, Int.cast_zero, mul_zero]
  rw [hzero, mul_zero]

private lemma quatS0_simp {K : Type*} [Field K] (x : Fin 4 → K) (p q : Fin 4) :
    quatS0 x p q =
      (4 : K)⁻¹ * ∑ a : Fin 4,
        x a * (((qSepZ q q : ℤ) : K) * ((qMulZ (qBasisZ a) (qBasisZ q) p : ℤ) : K)) := by
  simp only [quatS0]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single q]
  · simp only [quatSepIdem_eq, quatMul_basis_cast]
    simp only [mul_comm, mul_left_comm]
  · intro u _ hu
    simp [quatSepIdem, hu]
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma quatS1_simp {K : Type*} [Field K] (T : Fin 4 → Fin 4 → K) (p q s : Fin 4) :
    quatS1 T p q s =
      (4 : K)⁻¹ * ∑ a : Fin 4,
        T a s * (((qSepZ q q : ℤ) : K) * ((qMulZ (qBasisZ a) (qBasisZ q) p : ℤ) : K)) := by
  simp only [quatS1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single q]
  · simp only [quatSepIdem_eq, quatMul_basis_cast]
    simp only [mul_comm, mul_left_comm]
  · intro u _ hu
    simp [quatSepIdem, hu]
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma quatB1_quatS0 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) = x - x 0 • quatOne := by
  have h4 := four_ne_zero h2
  funext r
  simp only [quatB1, quatS0_simp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcast : ∀ p q : Fin 4,
      quatMul (quatBasis p) (quatBasis q) r - quatMul (quatBasis q) (quatBasis p) r =
        ((qB1Z p q r : ℤ) : K) := by
    intro p q
    simp only [qB1Z, quatMul_basis_cast, Int.cast_sub]
  simp_rw [hcast]
  calc
    (∑ p : Fin 4, ∑ q : Fin 4,
        (4 : K)⁻¹ * (∑ a : Fin 4,
          x a * (((qSepZ q q : ℤ) : K) * ((qMulZ (qBasisZ a) (qBasisZ q) p : ℤ) : K))) *
          ((qB1Z p q r : ℤ) : K))
      = (4 : K)⁻¹ * ∑ a : Fin 4, x a *
          ((∑ p : Fin 4, ∑ q : Fin 4,
            qSepZ q q * qMulZ (qBasisZ a) (qBasisZ q) p * qB1Z p q r : ℤ) : K) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul, mul_assoc]
        calc
          (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4,
              x a * (((qSepZ q q : ℤ) : K) *
                (((qMulZ (qBasisZ a) (qBasisZ q) p : ℤ) : K) * ((qB1Z p q r : ℤ) : K))))
            = ∑ p : Fin 4, ∑ a : Fin 4, ∑ q : Fin 4,
                x a * (((qSepZ q q : ℤ) : K) *
                  (((qMulZ (qBasisZ a) (qBasisZ q) p : ℤ) : K) * ((qB1Z p q r : ℤ) : K))) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
                x a * (((qSepZ q q : ℤ) : K) *
                  (((qMulZ (qBasisZ a) (qBasisZ q) p : ℤ) : K) * ((qB1Z p q r : ℤ) : K))) :=
              Finset.sum_comm
          _ = ∑ a : Fin 4, x a *
                ((∑ p : Fin 4, ∑ q : Fin 4,
                  qSepZ q q * (qMulZ (qBasisZ a) (qBasisZ q) p * qB1Z p q r) : ℤ) : K) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    _ = (4 : K)⁻¹ * ∑ a : Fin 4, x a * (if r = a ∧ r.val ≠ 0 then (4 : K) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [qB1_qS0_coeff r a]
        split_ifs <;> simp
    _ = x r - x 0 * quatOne r := by
        simp only [quatOne]
        by_cases hr : r.val = 0
        · have hr0 : r = 0 := Fin.ext hr
          simp [hr0]
        · rw [Finset.sum_eq_single r]
          · simp [hr]
            rw [mul_comm (x r) 4, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]
          · intro a _ ha; simp [ha.symm]
          · intro h; exact absurd (Finset.mem_univ r) h

private lemma quatHomotopy1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) + quatS0 (quatB1 T) = T := by
  have h4 := four_ne_zero h2
  funext p q
  simp only [Pi.add_apply, quatB2, quatS1_simp, quatS0_simp, quatB1]
  have hcast1 : ∀ a s r : Fin 4,
      quatMul (quatBasis a) (quatBasis s) r - quatMul (quatBasis s) (quatBasis a) r =
        ((qB1Z a s r : ℤ) : K) := by
    intro a s r
    simp only [qB1Z, quatMul_basis_cast, Int.cast_sub]
  have hcast2 : ∀ p' q' s : Fin 4,
      quatMul (quatBasis p') (quatBasis q') p * (if s = q then (1 : K) else 0) -
        (if p' = p then (1 : K) else 0) * quatMul (quatBasis q') (quatBasis s) q +
        quatMul (quatBasis s) (quatBasis p') p * (if q' = q then (1 : K) else 0) =
        ((qB2Z p' q' s p q : ℤ) : K) := by
    intro p' q' s
    simp only [qB2Z, quatMul_basis_cast, Int.cast_add, Int.cast_sub, Int.cast_mul]
    congr 1
    · congr 1
      · congr 1; split_ifs <;> simp
      · congr 1; split_ifs <;> simp
    · congr 1; split_ifs <;> simp
  simp_rw [hcast1, hcast2]
  have hterm1 :
      (∑ p' : Fin 4, ∑ q' : Fin 4, ∑ s : Fin 4,
          (4 : K)⁻¹ * (∑ a : Fin 4,
            T a s * (((qSepZ q' q' : ℤ) : K) * ((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K))) *
            ((qB2Z p' q' s p q : ℤ) : K)) =
        (4 : K)⁻¹ * ∑ a : Fin 4, ∑ s : Fin 4,
          T a s * ((∑ p' : Fin 4, ∑ q' : Fin 4,
            qSepZ q' q' * qMulZ (qBasisZ a) (qBasisZ q') p' * qB2Z p' q' s p q : ℤ) : K) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, mul_assoc]
    calc
      (∑ p' : Fin 4, ∑ q' : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4,
          T a s * (((qSepZ q' q' : ℤ) : K) *
            (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))))
        = ∑ p' : Fin 4, ∑ q' : Fin 4, ∑ a : Fin 4, ∑ s : Fin 4,
            T a s * (((qSepZ q' q' : ℤ) : K) *
              (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))) := by
          refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => Finset.sum_comm
      _ = ∑ p' : Fin 4, ∑ a : Fin 4, ∑ q' : Fin 4, ∑ s : Fin 4,
            T a s * (((qSepZ q' q' : ℤ) : K) *
              (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))) := by
          refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4, ∑ s : Fin 4,
            T a s * (((qSepZ q' q' : ℤ) : K) *
              (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))) :=
          Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ s : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4,
            T a s * (((qSepZ q' q' : ℤ) : K) *
              (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          calc
            (∑ p' : Fin 4, ∑ q' : Fin 4, ∑ s : Fin 4,
                T a s * (((qSepZ q' q' : ℤ) : K) *
                  (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))))
              = ∑ p' : Fin 4, ∑ s : Fin 4, ∑ q' : Fin 4,
                  T a s * (((qSepZ q' q' : ℤ) : K) *
                    (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))) := by
                refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
            _ = ∑ s : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4,
                  T a s * (((qSepZ q' q' : ℤ) : K) *
                    (((qMulZ (qBasisZ a) (qBasisZ q') p' : ℤ) : K) * ((qB2Z p' q' s p q : ℤ) : K))) :=
                Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ s : Fin 4,
            T a s * ((∑ p' : Fin 4, ∑ q' : Fin 4,
              qSepZ q' q' * (qMulZ (qBasisZ a) (qBasisZ q') p' * qB2Z p' q' s p q) : ℤ) : K) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  have hterm2 :
      (4 : K)⁻¹ * (∑ r : Fin 4,
          (∑ a : Fin 4, ∑ s : Fin 4, T a s * ((qB1Z a s r : ℤ) : K)) *
            (((qSepZ q q : ℤ) : K) * ((qMulZ (qBasisZ r) (qBasisZ q) p : ℤ) : K))) =
        (4 : K)⁻¹ * ∑ a : Fin 4, ∑ s : Fin 4,
          T a s * ((∑ r : Fin 4,
            qB1Z a s r * qSepZ q q * qMulZ (qBasisZ r) (qBasisZ q) p : ℤ) : K) := by
    congr 1
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [hterm1, hterm2, ← mul_add, ← Finset.sum_add_distrib]
  calc
    (4 : K)⁻¹ * ∑ a : Fin 4,
        ((∑ s : Fin 4, T a s * ((∑ p' : Fin 4, ∑ q' : Fin 4,
            qSepZ q' q' * qMulZ (qBasisZ a) (qBasisZ q') p' * qB2Z p' q' s p q : ℤ) : K)) +
         (∑ s : Fin 4, T a s * ((∑ r : Fin 4,
            qB1Z a s r * qSepZ q q * qMulZ (qBasisZ r) (qBasisZ q) p : ℤ) : K)))
      = (4 : K)⁻¹ * ∑ a : Fin 4, ∑ s : Fin 4,
          T a s * (if a = p ∧ s = q then (4 : K) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_add, ← Int.cast_add, qHomotopy1_coeff p q a s]
        split_ifs <;> simp
    _ = (4 : K)⁻¹ * (T p q * 4) := by
        congr 1
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun s _ => ?_
          simp [ha]
        · intro h; exact absurd (Finset.mem_univ p) h
    _ = T p q := by
        rw [mul_comm (T p q) 4, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]

/-! ### Helper Lemmas for Part 2 (Quadratic Etale Splitting) -/

private lemma half_add_self {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (u : K) :
    (2 : K)⁻¹ * (u + u) = u := by
  rw [← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

private lemma half_sub_neg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (u v : K) :
    (2 : K)⁻¹ * ((u + v) + (u - v)) = u := by
  have h : (u + v) + (u - v) = u + u := by
    rw [sub_eq_add_neg, add_assoc, ← add_assoc v u (-v), add_comm v u, add_assoc,
      add_neg_cancel, add_zero]
  rw [h, half_add_self h2]

private lemma half_sub_pos {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (u v : K) :
    (2 : K)⁻¹ * ((u + v) - (u - v)) = v := by
  have h : (u + v) - (u - v) = v + v := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm u v, add_assoc,
      ← add_assoc u (-u) v, add_neg_cancel, zero_add]
  rw [h, half_add_self h2]

private lemma cplxMul_add_left {K : Type*} [CommRing K] (a b c : Fin 2 → K) :
    cplxMul (a + b) c = cplxMul a c + cplxMul b c := by
  refine funext (fin2_all ?_ ?_) <;>
  · simp [cplxMul, add_mul, sub_eq_add_neg]
    ac_rfl

private lemma cplxMul_add_right {K : Type*} [CommRing K] (a b c : Fin 2 → K) :
    cplxMul a (b + c) = cplxMul a b + cplxMul a c := by
  refine funext (fin2_all ?_ ?_) <;>
  · simp [cplxMul, mul_add, sub_eq_add_neg]
    ac_rfl

private lemma cplxMul_neg_left {K : Type*} [CommRing K] (a b : Fin 2 → K) :
    cplxMul (-a) b = -cplxMul a b := by
  refine funext (fin2_all ?_ ?_) <;>
  · simp [cplxMul, neg_mul, sub_eq_add_neg]
    exact add_comm _ _

private lemma cplxMul_neg_right {K : Type*} [CommRing K] (a b : Fin 2 → K) :
    cplxMul a (-b) = -cplxMul a b := by
  refine funext (fin2_all ?_ ?_) <;>
  · simp [cplxMul, mul_neg, sub_eq_add_neg]
    exact add_comm _ _

private lemma cplxMul_I_left {K : Type*} [CommRing K] (a b : Fin 2 → K) :
    cplxMul (cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) a) b =
      cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) (cplxMul a b) := by
  refine funext (fin2_all ?_ ?_)
  · simp [cplxMul, sub_eq_add_neg]
  · simp [cplxMul, sub_eq_add_neg]
    exact add_comm _ _

private lemma cplxMul_I_right {K : Type*} [CommRing K] (a b : Fin 2 → K) :
    cplxMul a (cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) b) =
      cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) (cplxMul a b) := by
  refine funext (fin2_all ?_ ?_)
  · simp [cplxMul, sub_eq_add_neg]
    exact add_comm _ _
  · simp [cplxMul, sub_eq_add_neg]

private lemma cplxMul_I_I {K : Type*} [CommRing K] (a : Fin 2 → K) :
    cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1)
      (cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) a) = -a := by
  refine funext (fin2_all ?_ ?_) <;> simp [cplxMul]

private lemma quatCplxToMat2_mul {K : Type*} [CommRing K] (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) := by
  refine funext (fin2_all ?_ ?_)
  · refine funext (fin2_all ?_ ?_)
    · simp only [quatCplxToMat2, quatCplxMul, cplxMatMul, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, ite_true, ite_false, and_self, and_false, false_and,
        show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
        show (3 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide,
        show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide,
        sub_eq_add_neg, cplxMul_add_left, cplxMul_add_right, cplxMul_neg_right,
        cplxMul_I_left, cplxMul_I_right, cplxMul_I_I, neg_add, neg_neg]
      simp only [add_comm, add_left_comm, add_assoc]
    · simp only [quatCplxToMat2, quatCplxMul, cplxMatMul, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, ite_true, ite_false, and_self, and_false, false_and,
        show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
        show (3 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide,
        show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide,
        sub_eq_add_neg, cplxMul_add_left, cplxMul_add_right, cplxMul_neg_right,
        cplxMul_I_left, cplxMul_I_right, cplxMul_I_I, neg_add, neg_neg]
      simp only [add_comm, add_left_comm, add_assoc]
  · refine funext (fin2_all ?_ ?_)
    · simp only [quatCplxToMat2, quatCplxMul, cplxMatMul, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, ite_true, ite_false, and_self, and_false, false_and,
        show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
        show (3 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide,
        show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide,
        sub_eq_add_neg, cplxMul_add_left, cplxMul_add_right, cplxMul_neg_left, cplxMul_neg_right,
        cplxMul_I_left, cplxMul_I_right, cplxMul_I_I, neg_add, neg_neg]
      simp only [add_comm, add_left_comm, add_assoc]
    · simp only [quatCplxToMat2, quatCplxMul, cplxMatMul, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, ite_true, ite_false, and_self, and_false, false_and,
        show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
        show (3 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide,
        show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide,
        sub_eq_add_neg, cplxMul_add_left, cplxMul_add_right, cplxMul_neg_left, cplxMul_neg_right,
        cplxMul_I_left, cplxMul_I_right, cplxMul_I_I, neg_add, neg_neg]
      generalize cplxMul (x 0) (y 0) = t0
      generalize cplxMul (x 1) (y 1) = t1
      generalize cplxMul (x 2) (y 2) = t2
      generalize cplxMul (x 3) (y 3) = t3
      generalize cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) (cplxMul (x 0) (y 1)) = t4
      generalize cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) (cplxMul (x 1) (y 0)) = t5
      generalize cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) (cplxMul (x 2) (y 3)) = t6
      generalize cplxMul (fun r : Fin 2 => if r.val = 0 then (0 : K) else 1) (cplxMul (x 3) (y 2)) = t7
      simp only [add_comm, add_left_comm, add_assoc]

private lemma mat2ToQuatCplx_left_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) = x := by
  refine funext (fin4_all ?_ ?_ ?_ ?_)
  · refine funext (fin2_all ?_ ?_)
    · simp [mat2ToQuatCplx, quatCplxToMat2]
      exact half_add_self h2 (x 0 0)
    · simp [mat2ToQuatCplx, quatCplxToMat2]
      exact half_add_self h2 (x 0 1)
  · refine funext (fin2_all ?_ ?_)
    · simp [mat2ToQuatCplx, quatCplxToMat2, cplxMul]
      exact half_add_self h2 (x 1 0)
    · simp [mat2ToQuatCplx, quatCplxToMat2, cplxMul]
      exact half_add_self h2 (x 1 1)
  · refine funext (fin2_all ?_ ?_)
    · simp [mat2ToQuatCplx, quatCplxToMat2]
      exact half_add_self h2 (x 2 0)
    · simp [mat2ToQuatCplx, quatCplxToMat2]
      exact half_add_self h2 (x 2 1)
  · refine funext (fin2_all ?_ ?_)
    · simp [mat2ToQuatCplx, quatCplxToMat2, cplxMul]
      have h : (x 2 1 + x 3 0) + (-x 2 1 + x 3 0) = x 3 0 + x 3 0 := by
        rw [add_comm (x 2 1) (x 3 0), add_assoc, ← add_assoc (x 2 1) (-x 2 1) (x 3 0),
          add_neg_cancel, zero_add]
      rw [h, half_add_self h2]
    · simp [mat2ToQuatCplx, quatCplxToMat2, cplxMul]
      rw [← sub_eq_add_neg]
      exact half_sub_neg h2 (x 3 1) (x 2 0)

private lemma mat2ToQuatCplx_right_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx A) = A := by
  refine funext (fin2_all ?_ ?_)
  · refine funext (fin2_all ?_ ?_)
    · refine funext (fin2_all ?_ ?_)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_neg, neg_sub, ← mul_add]
        exact half_sub_neg h2 (A 0 0 0) (A 1 1 0)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_add]
        exact half_sub_neg h2 (A 0 0 1) (A 1 1 1)
    · refine funext (fin2_all ?_ ?_)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_neg, neg_add, neg_neg, neg_neg, ← mul_add,
          add_comm (A 1 0 0) (A 0 1 0), add_comm (A 0 1 0 - A 1 0 0)]
        exact half_sub_neg h2 (A 0 1 0) (A 1 0 0)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_add, add_comm (A 0 1 1 - A 1 0 1)]
        exact half_sub_neg h2 (A 0 1 1) (A 1 0 1)
  · refine funext (fin2_all ?_ ?_)
    · refine funext (fin2_all ?_ ?_)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_neg, ← mul_neg, neg_sub, neg_add, neg_neg, neg_neg, ← mul_add,
          add_comm (A 1 0 0 - A 0 1 0)]
        exact half_sub_neg h2 (A 1 0 0) (A 0 1 0)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_neg, neg_sub, ← mul_add, add_comm (A 1 0 1 - A 0 1 1),
          add_comm (A 0 1 1) (A 1 0 1)]
        exact half_sub_neg h2 (A 1 0 1) (A 0 1 1)
    · refine funext (fin2_all ?_ ?_)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_add, add_comm (A 0 0 0) (A 1 1 0)]
        exact half_sub_neg h2 (A 1 1 0) (A 0 0 0)
      · simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul]
        rw [← mul_sub]
        exact half_sub_pos h2 (A 0 0 1) (A 1 1 1)

/-! ### Helper Lemmas for Part 3 (Exact Morita Invariance of `C_*(M_n(R))`) -/

private lemma matB1_matB2 {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    matB1 (matB2 U) = 0 := by
  funext a d
  simp only [matB1, matB2, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ b : Fin n, ∑ c : Fin n, U a c c b b d) =
      ∑ b : Fin n, ∑ c : Fin n, U a b b c c d := Finset.sum_comm
  have h2 : (∑ b : Fin n, ∑ c : Fin n, U c b b d a c) =
      ∑ b : Fin n, ∑ c : Fin n, U b c c d a b := Finset.sum_comm
  have h3 : (∑ b : Fin n, ∑ c : Fin n, U b d a c c b) =
      ∑ b : Fin n, ∑ c : Fin n, U c d a b b c := Finset.sum_comm
  rw [h1, h2, h3, sub_self, zero_add, sub_add_eq_add_sub, add_sub_cancel_right, sub_self]

private lemma matTr0_matB1 {R : Type*} [CommRing R] {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → R) :
    matTr0 (matB1 T) = 0 := by
  simp only [matTr0, matB1, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => T b a a b), sub_self]

private lemma matTr1_matB2 {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    matTr1 (matB2 U) = matTr2 U := by
  simp only [matTr1, matB2, matTr2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel :
      (∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, U a b b d d a) =
        ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, U a d d b b a := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hcancel, sub_self, zero_add]
  calc
    (∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, U b d d a a b)
      = ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, U b d d a a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b : Fin n, ∑ a : Fin n, ∑ d : Fin n, U b d d a a b := Finset.sum_comm
    _ = ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, U b d d a a b := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

private lemma matTr_matIota {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : R) :
    matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r := by
  let z0 : Fin n := ⟨0, hn⟩
  constructor
  · simp only [matTr0, matIota0]
    rw [Finset.sum_eq_single z0]
    · simp [z0]
    · intro a _ ha; simp [z0, ha]
    · intro h; exact absurd (Finset.mem_univ z0) h
  · simp only [matTr1, matIota1]
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single z0]
      · simp [z0]
      · intro b _ hb; simp [z0, hb]
      · intro h; exact absurd (Finset.mem_univ z0) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [z0, ha]
    · intro h; exact absurd (Finset.mem_univ z0) h

private lemma matB1_matH0 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Fin n → Fin n → R) :
    matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A) := by
  let z0 : Fin n := ⟨0, hn⟩
  funext a d
  simp only [matB1, matH0, matIota0, matTr0, Pi.sub_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single z0]
    · simp [z0]
    · intro b _ hb; simp [z0, hb]
    · intro h; exact absurd (Finset.mem_univ z0) h
  · by_cases h : a = z0 ∧ d = z0
    · rcases h with ⟨ha, hd⟩
      simp [z0, ha, hd]
    · have h' : ¬(d = z0 ∧ a = z0) := fun ⟨hd, ha⟩ => h ⟨ha, hd⟩
      simp [z0, h, h']

private lemma matHomotopy1 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Fin n → Fin n → R) :
    matB2 (matH1 hn T) + matH0 hn (matB1 T) = T := by
  let z0 : Fin n := ⟨0, hn⟩
  funext a d e f
  simp only [Pi.add_apply, matB2, matH1, matH0, matB1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfirst :
      (∑ b : Fin n, if b = z0 ∧ b = z0 then T a d e f else 0) = T a d e f := by
    rw [Finset.sum_eq_single z0]
    · simp [z0]
    · intro b _ hb; simp [z0, hb]
    · intro h; exact absurd (Finset.mem_univ z0) h
  rw [hfirst]
  by_cases hde : d = z0 ∧ e = z0
  · rcases hde with ⟨hd, he⟩
    simp only [z0, hd, he, and_self, ite_true, Finset.sum_sub_distrib]
    rw [sub_add_eq_add_sub, sub_add_sub_cancel, add_sub_cancel_right]
  · simp [z0, hde]

end OMA.S_mo_343804

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_343804.main := by
  open OMA.S_mo_343804 in
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h2
    exact ⟨quatMul_assoc, quatMul_one, quatMul_center h2, quatEnvel_bijection h2,
      quatSepIdem_mu h2, quatSepIdem_central, quatB1_quatB2, quatTrd_quatB1,
      quatB1_quatS0 h2, quatHomotopy1 h2⟩
  · intro K _ h2
    exact ⟨quatCplxToMat2_mul, mat2ToQuatCplx_left_inv h2, mat2ToQuatCplx_right_inv h2⟩
  · intro R _ n hn
    exact ⟨matB1_matB2, matTr0_matB1, matTr1_matB2, matTr_matIota hn,
      matB1_matH0 hn, matHomotopy1 hn⟩
