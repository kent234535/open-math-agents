import OMAStatements.S_mo_455015
import Mathlib.Tactic.Ring

open OMA.S_mo_455015

-- Part 1: Falling factorials, pigeonhole, upper-triangular determinants, vanishing & positivity

private theorem fall_nat_eq_zero_of_lt (m k : ℕ) (h : m < k) : fall (m : ℚ) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [fall]
    by_cases hmk : m < k
    · rw [ih hmk, zero_mul]
    · have heq : m = k := by omega
      subst heq
      simp

private theorem fall_nat_pos_of_le (m k : ℕ) (h : k ≤ m) : 0 < fall (m : ℚ) k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    simp only [fall]
    have h1 : 0 < fall (m : ℚ) k := ih (by omega)
    have h2 : (k : ℚ) < (m : ℚ) := Nat.cast_lt.mpr (by omega)
    exact mul_pos h1 (sub_pos.mpr h2)

private theorem perm_exists_le_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∃ j : Fin n, j.1 ≤ k.1 ∧ k.1 ≤ (σ j).1 := by
  by_contra h
  have hall : ∀ j : Fin n, j.1 ≤ k.1 → (σ j).1 < k.1 := by
    intro j hj
    by_contra hlt
    exact h ⟨j, hj, by omega⟩
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k.1)
  have himg : S₁.image σ ⊆ S₂ := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hall j hj
  have hle : S₁.card ≤ S₂.card := by
    calc S₁.card = (S₁.image σ).card := (Finset.card_image_of_injective S₁ σ.injective).symm
      _ ≤ S₂.card := Finset.card_le_card himg
  have hss : S₂ ⊂ S₁ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro heq
      have hk1 : k ∈ S₁ := by simp [S₁]
      rw [← heq] at hk1
      simp [S₂] at hk1
  have hlt : S₂.card < S₁.card := Finset.card_lt_card hss
  omega

private theorem perm_exists_lt_of_ne_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ j : Fin n, j < σ j := by
  by_contra h
  have hle : ∀ j : Fin n, (σ j).1 ≤ j.1 := by
    intro j
    by_contra hlt
    exact h ⟨j, Fin.lt_def.mpr (by omega)⟩
  have hsum : ∑ j : Fin n, (σ j).1 = ∑ j : Fin n, j.1 :=
    Equiv.sum_comp σ (fun i : Fin n => i.1)
  have heq_all : ∀ j ∈ (Finset.univ : Finset (Fin n)), (σ j).1 = j.1 :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum
  apply hσ
  ext j
  exact heq_all j (Finset.mem_univ j)

private theorem det_upperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hU : ∀ i j : Fin n, j < i → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    rcases perm_exists_lt_of_ne_one σ hσ with ⟨j, hj⟩
    have hprod : (∏ i : Fin n, M (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hU (σ j) j hj)
    rw [hprod, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem vandProd_pos (n : ℕ) (μ : Fin n → ℕ) (hμ : IsPartition n μ) :
    0 < vandProd n (partEval μ) := by
  unfold vandProd partEval
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split_ifs with hij
  · have hle : μ j ≤ μ i := hμ i j (le_of_lt hij)
    have hlt_nat : μ j + (n - 1 - j.1) < μ i + (n - 1 - i.1) := by
      have hi : i.1 < n := i.2
      have hj : j.1 < n := j.2
      have hij' : i.1 < j.1 := hij
      omega
    have hlt_q : ((μ j + (n - 1 - j.1) : ℕ) : ℚ) < ((μ i + (n - 1 - i.1) : ℕ) : ℚ) :=
      Nat.cast_lt.mpr hlt_nat
    push_cast at hlt_q
    exact sub_pos.mpr hlt_q
  · exact zero_lt_one

private theorem shiftedSchur_eq_zero_of_not_partLe (n : ℕ) (μ lam : Fin n → ℕ)
    (hμ : IsPartition n μ) (hlam : IsPartition n lam) (hnot : ¬ PartLe μ lam) :
    shiftedSchur n μ (partEval lam) = 0 := by
  have hex : ∃ k : Fin n, lam k < μ k := by
    by_contra hall
    apply hnot
    intro k
    by_contra hlt
    exact hall ⟨k, by omega⟩
  rcases hex with ⟨k, hk⟩
  unfold shiftedSchur
  have hdet : (altMat n μ (partEval lam)).det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rcases perm_exists_le_ge σ k with ⟨j, hjk, hks⟩
    have hlam_le : lam (σ j) ≤ lam k := hlam k (σ j) (Fin.le_def.mpr hks)
    have hμ_le : μ k ≤ μ j := hμ j k (Fin.le_def.mpr hjk)
    have hlt : lam (σ j) + (n - 1 - (σ j).1) < μ j + (n - 1 - j.1) := by
      have hj : j.1 < n := j.2
      have hk2 : k.1 < n := k.2
      have hs : (σ j).1 < n := (σ j).2
      omega
    have hzero : altMat n μ (partEval lam) (σ j) j = 0 := by
      simp only [altMat, partEval, Matrix.of_apply]
      rw [← Nat.cast_add]
      exact fall_nat_eq_zero_of_lt _ _ hlt
    have hprod : (∏ i : Fin n, altMat n μ (partEval lam) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod, smul_zero]
  rw [hdet, zero_div]

private theorem shiftedSchur_diag_pos (n : ℕ) (μ : Fin n → ℕ) (hμ : IsPartition n μ) :
    0 < shiftedSchur n μ (partEval μ) := by
  unfold shiftedSchur
  have hdet : (altMat n μ (partEval μ)).det =
      ∏ i : Fin n, altMat n μ (partEval μ) i i := by
    refine det_upperTriangular _ fun i j hji => ?_
    have hle : μ i ≤ μ j := hμ j i (le_of_lt hji)
    have hlt : μ i + (n - 1 - i.1) < μ j + (n - 1 - j.1) := by
      have hi : i.1 < n := i.2
      have hj : j.1 < n := j.2
      have hji' : j.1 < i.1 := hji
      omega
    simp only [altMat, partEval, Matrix.of_apply]
    rw [← Nat.cast_add]
    exact fall_nat_eq_zero_of_lt _ _ hlt
  have hdet_pos : 0 < (altMat n μ (partEval μ)).det := by
    rw [hdet]
    refine Finset.prod_pos fun i _ => ?_
    simp only [altMat, partEval, Matrix.of_apply]
    rw [← Nat.cast_add]
    exact fall_nat_pos_of_le _ _ (le_refl _)
  exact div_pos hdet_pos (vandProd_pos n μ hμ)

-- Part 2: General n-variable containment & uniqueness via strong induction on partSize

private theorem partSize_le_of_partLe {n : ℕ} {μ lam : Fin n → ℕ} (h : PartLe μ lam) :
    partSize μ ≤ partSize lam :=
  Finset.sum_le_sum fun i _ => h i

private theorem partSize_lt_of_partLe_ne {n : ℕ} {τ ρ : Fin n → ℕ}
    (hle : PartLe τ ρ) (hne : τ ≠ ρ) : partSize τ < partSize ρ := by
  have hex : ∃ i : Fin n, τ i < ρ i := by
    by_contra hall
    apply hne
    funext i
    have h1 := hle i
    by_contra hneq
    exact hall ⟨i, by omega⟩
  rcases hex with ⟨i, hi⟩
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩

private theorem coeff_eq_zero_of_eval_eq_zero {n : ℕ}
    (S : Finset (Fin n → ℕ)) (hS : ∀ ρ ∈ S, IsPartition n ρ)
    (d : (Fin n → ℕ) → ℚ) (P : (Fin n → ℕ) → Prop)
    (hP_down : ∀ τ ρ, PartLe τ ρ → P ρ → P τ)
    (heval : ∀ lam, IsPartition n lam → P lam →
      ∑ ρ ∈ S, d ρ * shiftedSchur n ρ (partEval lam) = 0) :
    ∀ ρ ∈ S, P ρ → d ρ = 0 := by
  suffices h : ∀ k : ℕ, ∀ ρ ∈ S, partSize ρ = k → P ρ → d ρ = 0 by
    intro ρ hρ hP
    exact h (partSize ρ) ρ hρ rfl hP
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ρ hρ hk hP
    have hsum := heval ρ (hS ρ hρ) hP
    have hsingle : ∑ τ ∈ S, d τ * shiftedSchur n τ (partEval ρ) =
        d ρ * shiftedSchur n ρ (partEval ρ) := by
      refine Finset.sum_eq_single ρ ?_ ?_
      · intro τ hτ hne
        by_cases hle : PartLe τ ρ
        · have hlt : partSize τ < k := by
            rw [← hk]
            exact partSize_lt_of_partLe_ne hle hne
          have hd0 : d τ = 0 := ih (partSize τ) hlt τ hτ rfl (hP_down τ ρ hle hP)
          rw [hd0, zero_mul]
        · rw [shiftedSchur_eq_zero_of_not_partLe n τ ρ (hS τ hτ) (hS ρ hρ) hle, mul_zero]
      · intro hnot
        exact absurd hρ hnot
    rw [hsingle] at hsum
    have hpos := shiftedSchur_diag_pos n ρ (hS ρ hρ)
    exact (mul_eq_zero.mp hsum).resolve_right (ne_of_gt hpos)

-- Part 3 & 4: Explicit n = 2 shifted Schur formulas, universal Pieri rule & non-Pieri expansions

private theorem vandProd_two (x : Fin 2 → ℚ) :
    vandProd 2 x = x 0 + 1 - x 1 := by
  unfold vandProd
  rw [Fin.prod_univ_two]
  simp only [Fin.prod_univ_two]
  norm_num

private theorem shiftedSchur_two (a b : ℕ) (x : Fin 2 → ℚ) :
    shiftedSchur 2 (pairPart a b) x =
      (fall (x 0 + 1) (a + 1) * fall (x 1) b -
        fall (x 0 + 1) b * fall (x 1) (a + 1)) / (x 0 + 1 - x 1) := by
  unfold shiftedSchur
  rw [vandProd_two, Matrix.det_fin_two]
  simp [altMat, pairPart]

private theorem shiftedSchur_two_10 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 0) x = x 0 + x 1 := by
  rw [shiftedSchur_two]
  have hd : x 0 + 1 - x 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [div_eq_iff hd]
  simp [fall]
  ring

private theorem shiftedSchur_two_pieri (a b : ℕ) (hba : b ≤ a)
    (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 0) x * shiftedSchur 2 (pairPart a b) x =
      ((a + b : ℕ) : ℚ) * shiftedSchur 2 (pairPart a b) x +
      shiftedSchur 2 (pairPart (a + 1) b) x +
      (if b < a then shiftedSchur 2 (pairPart a (b + 1)) x else 0) := by
  rw [shiftedSchur_two_10 x hne]
  split_ifs with hlt
  · rw [shiftedSchur_two a b, shiftedSchur_two (a + 1) b, shiftedSchur_two a (b + 1)]
    have hf1 : fall (x 0 + 1) (a + 1 + 1) = fall (x 0 + 1) (a + 1) * (x 0 - (a : ℚ)) := by
      simp only [fall]; push_cast; ring
    have hf2 : fall (x 1) (a + 1 + 1) = fall (x 1) (a + 1) * (x 1 - (a : ℚ) - 1) := by
      simp only [fall]; push_cast; ring
    have hf3 : fall (x 0 + 1) (b + 1) = fall (x 0 + 1) b * (x 0 + 1 - (b : ℚ)) := by
      simp [fall]
    have hf4 : fall (x 1) (b + 1) = fall (x 1) b * (x 1 - (b : ℚ)) := by
      simp [fall]
    rw [hf1, hf2, hf3, hf4]
    have hlhs : (x 0 + x 1) * ((fall (x 0 + 1) (a + 1) * fall (x 1) b -
        fall (x 0 + 1) b * fall (x 1) (a + 1)) / (x 0 + 1 - x 1)) =
        ((x 0 + x 1) * (fall (x 0 + 1) (a + 1) * fall (x 1) b -
        fall (x 0 + 1) b * fall (x 1) (a + 1))) / (x 0 + 1 - x 1) := by ring
    rw [hlhs]
    have hrhs : ∀ p q r : ℚ, ((a + b : ℕ) : ℚ) * (p / (x 0 + 1 - x 1)) +
        q / (x 0 + 1 - x 1) + r / (x 0 + 1 - x 1) =
        (((a + b : ℕ) : ℚ) * p + q + r) / (x 0 + 1 - x 1) := fun p q r => by ring
    rw [hrhs]
    congr 1
    push_cast
    ring
  · have heq : b = a := by omega
    subst heq
    rw [add_zero, shiftedSchur_two b b, shiftedSchur_two (b + 1) b]
    have hf1 : fall (x 0 + 1) (b + 1 + 1) = fall (x 0 + 1) (b + 1) * (x 0 - (b : ℚ)) := by
      simp only [fall]; push_cast; ring
    have hf2 : fall (x 1) (b + 1 + 1) = fall (x 1) (b + 1) * (x 1 - (b : ℚ) - 1) := by
      simp only [fall]; push_cast; ring
    have hf3 : fall (x 0 + 1) (b + 1) = fall (x 0 + 1) b * (x 0 + 1 - (b : ℚ)) := by
      simp [fall]
    have hf4 : fall (x 1) (b + 1) = fall (x 1) b * (x 1 - (b : ℚ)) := by
      simp [fall]
    rw [hf1, hf2]
    have hlhs : (x 0 + x 1) * ((fall (x 0 + 1) (b + 1) * fall (x 1) b -
        fall (x 0 + 1) b * fall (x 1) (b + 1)) / (x 0 + 1 - x 1)) =
        ((x 0 + x 1) * (fall (x 0 + 1) (b + 1) * fall (x 1) b -
        fall (x 0 + 1) b * fall (x 1) (b + 1))) / (x 0 + 1 - x 1) := by ring
    rw [hlhs]
    have hrhs : ∀ p q : ℚ, ((b + b : ℕ) : ℚ) * (p / (x 0 + 1 - x 1)) +
        q / (x 0 + 1 - x 1) = (((b + b : ℕ) : ℚ) * p + q) / (x 0 + 1 - x 1) := fun p q => by ring
    rw [hrhs]
    congr 1
    rw [hf3, hf4]
    push_cast
    ring

private theorem shiftedSchur_two_11 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 1) x = x 0 * x 1 + x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

private theorem shiftedSchur_two_20 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 2 0) x = x 0 ^ 2 + x 0 * x 1 - x 0 + x 1 ^ 2 - 2 * x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

private theorem shiftedSchur_two_21 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 2 1) x =
      x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 - x 0 * x 1 + x 1 ^ 2 - 2 * x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

private theorem shiftedSchur_two_22 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 2 2) x =
      x 0 ^ 2 * x 1 ^ 2 - x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 - x 0 * x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

private theorem shiftedSchur_two_30 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 3 0) x =
      x 0 ^ 3 + x 0 ^ 2 * x 1 - 3 * x 0 ^ 2 + x 0 * x 1 ^ 2 - 4 * x 0 * x 1 +
      2 * x 0 + x 1 ^ 3 - 5 * x 1 ^ 2 + 6 * x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

private theorem shiftedSchur_two_31 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 3 1) x =
      x 0 ^ 3 * x 1 + x 0 ^ 2 * x 1 ^ 2 - 3 * x 0 ^ 2 * x 1 + x 0 * x 1 ^ 3 -
      4 * x 0 * x 1 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 3 - 5 * x 1 ^ 2 + 6 * x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

private theorem shiftedSchur_two_40 (x : Fin 2 → ℚ) (hne : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 4 0) x =
      x 0 ^ 4 + x 0 ^ 3 * x 1 - 6 * x 0 ^ 3 + x 0 ^ 2 * x 1 ^ 2 - 7 * x 0 ^ 2 * x 1 +
      11 * x 0 ^ 2 + x 0 * x 1 ^ 3 - 8 * x 0 * x 1 ^ 2 + 18 * x 0 * x 1 - 6 * x 0 +
      x 1 ^ 4 - 9 * x 1 ^ 3 + 26 * x 1 ^ 2 - 24 * x 1 := by
  rw [shiftedSchur_two, div_eq_iff (sub_ne_zero.mpr hne)]
  simp only [fall]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_455015.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n μ lam hμ hlam
    exact ⟨shiftedSchur_eq_zero_of_not_partLe n μ lam hμ hlam,
      shiftedSchur_diag_pos n μ hμ⟩
  · intro n μ ν S c hμ hν hS hexp
    refine ⟨?_, ?_⟩
    · intro ρ hρ hcne
      have hμρ : PartLe μ ρ := by
        by_contra hnot
        have hzero : c ρ = 0 :=
          coeff_eq_zero_of_eval_eq_zero S hS c (fun lam => ¬ PartLe μ lam)
            (fun τ τ' hle hnot' hμτ => hnot' (fun i => le_trans (hμτ i) (hle i)))
            (fun lam hlam hnot' => by
              rw [← hexp lam hlam,
                shiftedSchur_eq_zero_of_not_partLe n μ lam hμ hlam hnot', zero_mul])
            ρ hρ hnot
        exact hcne hzero
      have hνρ : PartLe ν ρ := by
        by_contra hnot
        have hzero : c ρ = 0 :=
          coeff_eq_zero_of_eval_eq_zero S hS c (fun lam => ¬ PartLe ν lam)
            (fun τ τ' hle hnot' hντ => hnot' (fun i => le_trans (hντ i) (hle i)))
            (fun lam hlam hnot' => by
              rw [← hexp lam hlam,
                shiftedSchur_eq_zero_of_not_partLe n ν lam hν hlam hnot', mul_zero])
            ρ hρ hnot
        exact hcne hzero
      exact ⟨hμρ, hνρ, max_le (partSize_le_of_partLe hμρ) (partSize_le_of_partLe hνρ)⟩
    · intro c' hexp' ρ hρ
      have hdiff : c' ρ - c ρ = 0 :=
        coeff_eq_zero_of_eval_eq_zero S hS (fun τ => c' τ - c τ) (fun _ => True)
          (fun _ _ _ _ => trivial)
          (fun lam hlam _ => by
            have h1 := hexp lam hlam
            have h2 := hexp' lam hlam
            have hsub : ∑ τ ∈ S, (c' τ - c τ) * shiftedSchur n τ (partEval lam) =
                (∑ τ ∈ S, c' τ * shiftedSchur n τ (partEval lam)) -
                (∑ τ ∈ S, c τ * shiftedSchur n τ (partEval lam)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun τ _ => sub_mul _ _ _
            rw [hsub, ← h1, ← h2, sub_self])
          ρ hρ trivial
      exact sub_eq_zero.mp hdiff
  · refine ⟨shiftedSchur_two_10, ?_⟩
    intro a b hba
    refine ⟨shiftedSchur_two_pieri a b hba, ?_, ?_, ?_⟩
    · simp only [IsKlyachkoShifted2]; omega
    · intro hlt; simp only [IsKlyachkoShifted2]; omega
    · intro hpos; simp only [IsKlyachkoShifted2]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hne
      rw [shiftedSchur_two_11 x hne, shiftedSchur_two_21 x hne, shiftedSchur_two_22 x hne]
      ring
    · intro l₁ l₂ hle
      simp only [IsKlyachkoShifted2, Prod.mk.injEq]
      omega
    · intro x hne
      rw [shiftedSchur_two_20 x hne, shiftedSchur_two_11 x hne,
        shiftedSchur_two_21 x hne, shiftedSchur_two_31 x hne]
      ring
    · intro l₁ l₂ hle
      simp only [IsKlyachkoShifted2, Prod.mk.injEq]
      omega
    · intro x hne
      rw [shiftedSchur_two_20 x hne, shiftedSchur_two_21 x hne, shiftedSchur_two_30 x hne,
        shiftedSchur_two_22 x hne, shiftedSchur_two_31 x hne, shiftedSchur_two_40 x hne]
      ring
    · intro l₁ l₂ hle
      simp only [IsKlyachkoShifted2, Prod.mk.injEq]
      omega
