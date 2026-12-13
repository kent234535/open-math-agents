import OMAStatements.S_mo_394542

open scoped BigOperators
open OMA.S_mo_394542

namespace OMA.P_mo_394542

/-! ### Basic integer and product helpers -/

private theorem intPos_sub_intNeg (z : Int) : intPos z - intNeg z = z := by
  unfold intPos intNeg
  split_ifs <;> omega

private theorem intPos_neg (z : Int) : intPos (-z) = intNeg z := by
  unfold intPos intNeg
  split_ifs <;> omega

private theorem intNeg_neg (z : Int) : intNeg (-z) = intPos z := by
  unfold intPos intNeg
  split_ifs <;> omega

private theorem skew_diag {n : Nat} {B : Fin n → Fin n → Int} (hB : IsSkewSymm B) (i : Fin n) :
    B i i = 0 := by
  have h := hB i i
  omega

private theorem prod_zpow_eq_zpow_sum {α : Type*} [DecidableEq α] {K : Type} [Field K]
    (s : Finset α) {a : K} (ha : a ≠ 0) (f : α → Int) :
    (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, zpow_add₀ ha]

private theorem prod_zpow_comm {α : Type*} [DecidableEq α] {K : Type} [Field K]
    (s : Finset α) (f : α → K) (z : Int) :
    (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, (f i) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, mul_zpow, ih]

private theorem prod_comm_local {α β : Type*} [DecidableEq α] [DecidableEq β] {K : Type} [Field K]
    (s : Finset α) (t : Finset β) (f : α → β → K) :
    (∏ i ∈ s, ∏ j ∈ t, f i j) = ∏ j ∈ t, ∏ i ∈ s, f i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun y _ => ?_)
    rw [Finset.prod_insert hxs]

private theorem prod_ne_zero_local {α : Type*} [DecidableEq α] {K : Type} [Field K]
    (s : Finset α) (f : α → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    exact mul_ne_zero (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem ensembleMap_ne_zero {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (lam : Fin n → K) (hlam : ∀ j : Fin n, lam j ≠ 0) (i : Fin n) :
    ensembleMap B lam i ≠ 0 := by
  unfold ensembleMap
  exact prod_ne_zero_local Finset.univ _ (fun j _ => zpow_ne_zero (B i j) (hlam j))

private theorem sum_mul_local {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Int) (c : Int) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, add_mul, ih, Finset.sum_insert hxs]

private theorem sum_sub_local {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Int) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Finset.sum_insert hxs, ih]
    omega

private theorem cancel_helper {K : Type} [Field K] {a b c d e : K}
    (hc : c ≠ 0) (ha : a * e = 1) :
    a * b / c * (d * c * e) = d * b := by
  calc
    a * b / c * (d * c * e)
        = (a * e) * (d * b) * (c / c) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 * (d * b) * 1 := by rw [ha, div_self hc]
    _ = d * b := by rw [one_mul, mul_one]

/-! ### Part 1: Skew-symmetry preservation and involutivity of `mutMat` -/

theorem mutMat_skew {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (hB : IsSkewSymm B) :
    IsSkewSymm (mutMat B k) := by
  intro i j
  unfold mutMat
  by_cases hij : j = k ∨ i = k
  · have hji : i = k ∨ j = k := hij.symm
    simp only [hij, hji, ↓reduceIte, hB i j]
  · have hji : ¬ (i = k ∨ j = k) := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte, hB i j, hB k j, hB i k, intPos_neg, intNeg_neg]
    rw [mul_comm (intNeg (B k j)) (intNeg (B i k)), mul_comm (intPos (B k j)) (intPos (B i k))]
    omega

theorem mutMat_involutive {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) :
    mutMat (mutMat B k) k = B := by
  funext i j
  unfold mutMat
  by_cases hij : i = k ∨ j = k
  · simp [hij]
  · simp only [hij, or_true, true_or, ↓reduceIte, intPos_neg, intNeg_neg]
    omega

/-! ### Part 2: Exact Fock–Goncharov ensemble equivariance -/

theorem ensembleMap_mutA {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (k : Fin n) (lam : Fin n → K)
    (hB : IsSkewSymm B) (hlam : ∀ j : Fin n, lam j ≠ 0) :
    ensembleMap (mutMat B k) (mutA B k lam) = mutX B k (ensembleMap B lam) := by
  set Mp : K := ∏ j : Fin n, (lam j) ^ (intPos (B k j))
  set Mm : K := ∏ j : Fin n, (lam j) ^ (intNeg (B k j))
  set xk : K := ensembleMap B lam k
  have hMp : Mp ≠ 0 := prod_ne_zero_local Finset.univ _ (fun j _ => zpow_ne_zero _ (hlam j))
  have hMm : Mm ≠ 0 := prod_ne_zero_local Finset.univ _ (fun j _ => zpow_ne_zero _ (hlam j))
  have hxk_ne : xk ≠ 0 := ensembleMap_ne_zero B lam hlam k
  have hxk_eq : xk = Mp / Mm := by
    simp only [xk, Mp, Mm, ensembleMap, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← zpow_sub₀ (hlam j), intPos_sub_intNeg]
  have hMp_eq : Mp = Mm * xk := by
    rw [hxk_eq, mul_div_cancel₀ _ hMm]
  have hMm_eq : Mm = Mp * xk⁻¹ := by
    rw [hMp_eq, mul_assoc, mul_inv_cancel₀ hxk_ne, mul_one]
  have hmutAk_pos : mutA B k lam k = Mp * (1 + xk⁻¹) / lam k := by
    unfold mutA
    simp only [↓reduceIte]
    change (Mp + Mm) / lam k = Mp * (1 + xk⁻¹) / lam k
    rw [hMm_eq, mul_add, mul_one]
  have hmutAk_neg : mutA B k lam k = Mm * (1 + xk) / lam k := by
    unfold mutA
    simp only [↓reduceIte]
    change (Mp + Mm) / lam k = Mm * (1 + xk) / lam k
    rw [hMp_eq, add_comm (Mm * xk) Mm, mul_add, mul_one]
  have hBkk : B k k = 0 := skew_diag hB k
  funext i
  by_cases hik : i = k
  · subst hik
    unfold ensembleMap mutX
    simp only [↓reduceIte]
    have hprod :
        (∏ j : Fin n, (mutA B i lam j) ^ (mutMat B i i j)) =
          ∏ j : Fin n, (lam j) ^ (-B i j) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hmut : mutMat B i i j = -B i j := by simp [mutMat]
      rw [hmut]
      by_cases hji : j = i
      · subst hji
        simp [hBkk]
      · simp [mutA, hji]
    rw [hprod]
    have hinv : (∏ j : Fin n, (lam j) ^ (-B i j)) = (∏ j : Fin n, (lam j) ^ (B i j))⁻¹ := by
      rw [← zpow_neg_one, prod_zpow_comm]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [← zpow_mul, mul_neg_one]
    exact hinv
  · unfold ensembleMap mutX
    simp only [hik, ↓reduceIte]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have hmut_ik : mutMat B k i k = -B i k := by simp [mutMat]
    rw [hmut_ik]
    have herase_lam :
        (∏ j ∈ Finset.univ.erase k, (mutA B k lam j) ^ (mutMat B k i j)) =
          ∏ j ∈ Finset.univ.erase k,
            (lam j) ^ (B i j + intPos (B i k) * intPos (B k j) -
              intNeg (B i k) * intNeg (B k j)) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [mutA, mutMat, hik, hjk]
    rw [herase_lam]
    have hxi_split :
        (∏ j ∈ Finset.univ.erase k, (lam j) ^ (B i j)) =
          ensembleMap B lam i * (lam k) ^ (-B i k) := by
      unfold ensembleMap
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm ((lam k) ^ (B i k)),
        mul_assoc, ← zpow_add₀ (hlam k), add_neg_cancel, zpow_zero, mul_one]
    by_cases hpos : 0 < B i k
    · simp only [hpos, ↓reduceIte]
      have hpp : intPos (B i k) = B i k := by simp [intPos, hpos]
      have hnp : intNeg (B i k) = 0 := by unfold intNeg; split_ifs <;> omega
      have herase_simp :
          (∏ j ∈ Finset.univ.erase k,
              (lam j) ^ (B i j + intPos (B i k) * intPos (B k j) -
                intNeg (B i k) * intNeg (B k j))) =
            (∏ j ∈ Finset.univ.erase k, (lam j) ^ (B i j)) * Mp ^ (B i k) := by
        have hMp_erase : Mp = ∏ j ∈ Finset.univ.erase k, (lam j) ^ (intPos (B k j)) := by
          simp only [Mp]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have : intPos (B k k) = 0 := by simp [intPos, hBkk]
          simp [this]
        rw [hMp_erase, prod_zpow_comm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [hpp, hnp, zero_mul, sub_zero, ← zpow_mul, mul_comm (intPos (B k j)),
          ← zpow_add₀ (hlam j)]
      rw [herase_simp, hxi_split, hmutAk_pos, div_zpow, mul_zpow]
      have h1 : Mp ^ (-B i k) * Mp ^ (B i k) = 1 := by
        rw [← zpow_add₀ hMp, neg_add_cancel, zpow_zero]
      exact cancel_helper (zpow_ne_zero _ (hlam k)) h1
    · simp only [hpos, ↓reduceIte]
      have hpp : intPos (B i k) = 0 := by simp [intPos, hpos]
      have hnp : intNeg (B i k) = -B i k := by unfold intNeg; split_ifs <;> omega
      have herase_simp :
          (∏ j ∈ Finset.univ.erase k,
              (lam j) ^ (B i j + intPos (B i k) * intPos (B k j) -
                intNeg (B i k) * intNeg (B k j))) =
            (∏ j ∈ Finset.univ.erase k, (lam j) ^ (B i j)) * Mm ^ (B i k) := by
        have hMm_erase : Mm = ∏ j ∈ Finset.univ.erase k, (lam j) ^ (intNeg (B k j)) := by
          simp only [Mm]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have : intNeg (B k k) = 0 := by simp [intNeg, hBkk]
          simp [this]
        rw [hMm_erase, prod_zpow_comm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hexp : B i j + intPos (B i k) * intPos (B k j) -
            intNeg (B i k) * intNeg (B k j) = B i j + intNeg (B k j) * B i k := by
          rw [hpp, hnp, zero_mul, add_zero, neg_mul, sub_neg_eq_add, mul_comm]
        rw [hexp, ← zpow_mul, ← zpow_add₀ (hlam j)]
      rw [herase_simp, hxi_split, hmutAk_neg, div_zpow, mul_zpow]
      have h1 : Mm ^ (-B i k) * Mm ^ (B i k) = 1 := by
        rw [← zpow_add₀ hMm, neg_add_cancel, zpow_zero]
      exact cancel_helper (zpow_ne_zero _ (hlam k)) h1

/-! ### Part 3: Casimir / hole-product obstruction on the image of `ensembleMap` -/

theorem ensembleMap_casimir_eq_one {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (v : Fin n → Int) (lam : Fin n → K)
    (hv : ∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0)
    (hlam : ∀ j : Fin n, lam j ≠ 0) :
    (∏ i : Fin n, (ensembleMap B lam i) ^ (v i)) = 1 := by
  unfold ensembleMap
  have h1 : (∏ i : Fin n, (∏ j : Fin n, (lam j) ^ (B i j)) ^ (v i)) =
      ∏ i : Fin n, ∏ j : Fin n, (lam j) ^ (v i * B i j) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [prod_zpow_comm]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← zpow_mul, mul_comm]
  rw [h1, prod_comm_local]
  refine Finset.prod_eq_one (fun j _ => ?_)
  rw [prod_zpow_eq_zpow_sum Finset.univ (hlam j), hv j, zpow_zero]

/-! ### Part 4: Mutation invariance of Casimir vectors and Casimir products on X-space -/

theorem mutCasimir_null {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (v : Fin n → Int)
    (hB : IsSkewSymm B) (hv : ∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0) :
    ∀ j : Fin n, (∑ i : Fin n, mutCasimir B k v i * mutMat B k i j) = 0 := by
  have hBkk : B k k = 0 := skew_diag hB k
  have hpos_eq_neg : (∑ i : Fin n, v i * intPos (B i k)) = ∑ i : Fin n, v i * intNeg (B i k) := by
    have hsub : (∑ i : Fin n, (v i * intPos (B i k) - v i * intNeg (B i k))) = 0 := by
      have hrew : ∀ i : Fin n, v i * intPos (B i k) - v i * intNeg (B i k) = v i * B i k := by
        intro i
        rw [← mul_sub, intPos_sub_intNeg]
      calc
        ∑ i : Fin n, (v i * intPos (B i k) - v i * intNeg (B i k))
            = ∑ i : Fin n, v i * B i k := Finset.sum_congr rfl (fun i _ => hrew i)
        _ = 0 := hv k
    rw [sum_sub_local] at hsub
    omega
  intro j
  by_cases hjk : j = k
  · subst hjk
    have hsum : (∑ i : Fin n, mutCasimir B j v i * mutMat B j i j) =
        ∑ i : Fin n, -(v i * B i j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hmut : mutMat B j i j = -B i j := by simp [mutMat]
      rw [hmut]
      by_cases hij : i = j
      · subst hij; simp [hBkk]
      · simp [mutCasimir, hij]
    rw [hsum, Finset.sum_neg_distrib, hv j, neg_zero]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk_term : mutCasimir B k v k * mutMat B k k j =
        v k * B k j - (∑ i : Fin n, v i * intPos (B i k)) * B k j := by
      unfold mutCasimir mutMat
      simp only [↓reduceIte, true_or]
      rw [add_mul, neg_mul_neg, mul_neg, sub_eq_add_neg]
    rw [hk_term]
    have herase :
        (∑ i ∈ Finset.univ.erase k, mutCasimir B k v i * mutMat B k i j) =
          (∑ i ∈ Finset.univ.erase k, v i * B i j) +
            (∑ i ∈ Finset.univ.erase k, v i * intPos (B i k)) * intPos (B k j) -
            (∑ i ∈ Finset.univ.erase k, v i * intNeg (B i k)) * intNeg (B k j) := by
      have h1 :
          (∑ i ∈ Finset.univ.erase k, mutCasimir B k v i * mutMat B k i j) =
            ∑ i ∈ Finset.univ.erase k,
              (v i * B i j + v i * intPos (B i k) * intPos (B k j) -
                v i * intNeg (B i k) * intNeg (B k j)) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        simp only [mutCasimir, mutMat, hik, hjk, or_self, ↓reduceIte]
        rw [mul_sub, mul_add, mul_assoc, mul_assoc]
      rw [h1, sum_sub_local, Finset.sum_add_distrib, ← sum_mul_local, ← sum_mul_local]
    rw [herase]
    have hpos_e : (∑ i ∈ Finset.univ.erase k, v i * intPos (B i k)) =
        ∑ i : Fin n, v i * intPos (B i k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have : intPos (B k k) = 0 := by simp [intPos, hBkk]
      simp [this]
    have hneg_e : (∑ i ∈ Finset.univ.erase k, v i * intNeg (B i k)) =
        ∑ i : Fin n, v i * intNeg (B i k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have : intNeg (B k k) = 0 := by simp [intNeg, hBkk]
      simp [this]
    have hvj_e : v k * B k j + (∑ i ∈ Finset.univ.erase k, v i * B i j) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => v i * B i j) (Finset.mem_univ k)]
      exact hv j
    rw [hpos_e, hneg_e, ← hpos_eq_neg]
    set A : Int := ∑ i : Fin n, v i * intPos (B i k)
    have hA_diff : A * intPos (B k j) - A * intNeg (B k j) = A * B k j := by
      rw [← mul_sub, intPos_sub_intNeg]
    omega

theorem mutX_casimir_invariant {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (k : Fin n) (v : Fin n → Int) (x : Fin n → K)
    (hB : IsSkewSymm B) (hv : ∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0)
    (hx : ∀ i : Fin n, x i ≠ 0) (hxk : 1 + x k ≠ 0) :
    (∏ i : Fin n, (mutX B k x i) ^ (mutCasimir B k v i)) =
      ∏ i : Fin n, (x i) ^ (v i) := by
  have hBkk : B k k = 0 := skew_diag hB k
  set A : Int := ∑ i : Fin n, v i * intPos (B i k)
  have hA_neg : (∑ i : Fin n, v i * intNeg (B i k)) = A := by
    have hsub : (∑ i : Fin n, (v i * intPos (B i k) - v i * intNeg (B i k))) = 0 := by
      have hrew : ∀ i : Fin n, v i * intPos (B i k) - v i * intNeg (B i k) = v i * B i k := by
        intro i; rw [← mul_sub, intPos_sub_intNeg]
      calc
        ∑ i : Fin n, (v i * intPos (B i k) - v i * intNeg (B i k))
            = ∑ i : Fin n, v i * B i k := Finset.sum_congr rfl (fun i _ => hrew i)
        _ = 0 := hv k
    rw [sum_sub_local] at hsub
    omega
  have h1xk_inv_eq : 1 + (x k)⁻¹ = (1 + x k) / x k := by
    rw [add_div, div_self (hx k), one_div, add_comm]
  have h1xk_inv_ne : 1 + (x k)⁻¹ ≠ 0 := by
    rw [h1xk_inv_eq]
    exact div_ne_zero hxk (hx k)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hk_factor : (mutX B k x k) ^ (mutCasimir B k v k) = (x k) ^ (v k - A) := by
    unfold mutX mutCasimir
    simp only [↓reduceIte]
    rw [inv_zpow, ← zpow_neg]
    congr 1
    change -(-v k + A) = v k - A
    omega
  rw [hk_factor]
  have herase_split :
      (∏ i ∈ Finset.univ.erase k, (mutX B k x i) ^ (mutCasimir B k v i)) =
        (∏ i ∈ Finset.univ.erase k, (x i) ^ (v i)) *
          ((∏ i ∈ Finset.univ.erase k, (1 + (x k)⁻¹) ^ (-(v i * intPos (B i k)))) *
            (∏ i ∈ Finset.univ.erase k, (1 + x k) ^ (v i * intNeg (B i k)))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    unfold mutX mutCasimir
    simp only [hik, ↓reduceIte]
    by_cases hpos : 0 < B i k
    · have hpp : intPos (B i k) = B i k := by simp [intPos, hpos]
      have hnp : intNeg (B i k) = 0 := by unfold intNeg; split_ifs <;> omega
      simp only [hpos, ↓reduceIte, mul_zpow, ← zpow_mul, hpp, hnp, mul_zero, zpow_zero, mul_one]
      congr 2
      rw [neg_mul, mul_comm]
    · have hpp : intPos (B i k) = 0 := by simp [intPos, hpos]
      have hnp : intNeg (B i k) = -B i k := by unfold intNeg; split_ifs <;> omega
      simp only [hpos, ↓reduceIte, mul_zpow, ← zpow_mul, hpp, hnp, mul_zero, neg_zero, zpow_zero,
        one_mul]
      congr 2
      rw [mul_comm]
  rw [herase_split]
  have hpos_e : (∑ i ∈ Finset.univ.erase k, -(v i * intPos (B i k))) = -A := by
    rw [Finset.sum_neg_distrib]
    congr 1
    dsimp only [A]
    rw [← Finset.add_sum_erase Finset.univ (fun i => v i * intPos (B i k)) (Finset.mem_univ k)]
    have : intPos (B k k) = 0 := by simp [intPos, hBkk]
    simp [this]
  have hneg_e : (∑ i ∈ Finset.univ.erase k, v i * intNeg (B i k)) = A := by
    rw [← hA_neg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have : intNeg (B k k) = 0 := by simp [intNeg, hBkk]
    simp [this]
  rw [prod_zpow_eq_zpow_sum _ h1xk_inv_ne, prod_zpow_eq_zpow_sum _ hxk, hpos_e, hneg_e]
  have hratio : (1 + (x k)⁻¹) ^ (-A) * (1 + x k) ^ A = (x k) ^ A := by
    rw [h1xk_inv_eq, zpow_neg, div_zpow, inv_div,
      div_mul_cancel₀ _ (zpow_ne_zero A hxk)]
  rw [hratio, mul_comm (∏ i ∈ Finset.univ.erase k, (x i) ^ (v i)), ← mul_assoc,
    ← zpow_add₀ (hx k), sub_add_cancel]

/-! ### Part 5: Horocycle / torus gauge invariance of `ensembleMap` -/

theorem ensembleMap_torus_invariant {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (u : Fin n → Int) (t : K) (lam : Fin n → K)
    (hu : ∀ i : Fin n, (∑ j : Fin n, B i j * u j) = 0)
    (ht : t ≠ 0) :
    ensembleMap B (fun j => t ^ (u j) * lam j) = ensembleMap B lam := by
  funext i
  unfold ensembleMap
  have h1 : (∏ j : Fin n, (t ^ (u j) * lam j) ^ (B i j)) =
      (∏ j : Fin n, t ^ (B i j * u j)) * (∏ j : Fin n, (lam j) ^ (B i j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [mul_zpow, ← zpow_mul, mul_comm (u j)]
  rw [h1, prod_zpow_eq_zpow_sum Finset.univ ht, hu i, zpow_zero, one_mul]

end OMA.P_mo_394542

theorem OMA.solution : type_of% @OMA.S_mo_394542.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n B k hB
    exact ⟨OMA.P_mo_394542.mutMat_skew B k hB,
      OMA.P_mo_394542.mutMat_involutive B k⟩
  · intro n K _ B k lam hB hlam
    exact OMA.P_mo_394542.ensembleMap_mutA B k lam hB hlam
  · intro n K _ B v lam hv hlam
    exact OMA.P_mo_394542.ensembleMap_casimir_eq_one B v lam hv hlam
  · intro n K _ B k v x hB hv hx hxk
    exact ⟨OMA.P_mo_394542.mutCasimir_null B k v hB hv,
      OMA.P_mo_394542.mutX_casimir_invariant B k v x hB hv hx hxk⟩
  · intro n K _ B u t lam hu ht
    exact OMA.P_mo_394542.ensembleMap_torus_invariant B u t lam hu ht
