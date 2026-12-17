import OMAStatements.S_mo_221885

open OMA.S_mo_221885

namespace OMA.P_mo_221885

-- ============================================================================
-- 1. Finite-Sum Helpers
-- ============================================================================

private theorem natSumInt_zero (f : Nat → Int) :
    ∀ k : Nat, (∀ j, j < k → f j = 0) → natSumInt k f = 0
  | 0, _ => rfl
  | k + 1, hz => by
      simp only [natSumInt, natSumInt_zero f k (fun j hj => hz j (Nat.lt_succ_of_lt hj)),
        hz k (Nat.lt_succ_self k), Int.add_zero]

private theorem natSumInt_single (f : Nat → Int) (idx : Nat) :
    ∀ k : Nat, idx < k → (∀ j, j < k → j ≠ idx → f j = 0) → natSumInt k f = f idx
  | 0, hlt, _ => False.elim (Nat.not_lt_zero idx hlt)
  | k + 1, hlt, hzero => by
      simp only [natSumInt]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · rw [natSumInt_zero f idx (fun j hj => hzero j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)),
            Int.zero_add]
      · rw [natSumInt_single f idx k hlt' (fun j hj hne => hzero j (Nat.lt_succ_of_lt hj) hne),
            hzero k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt'), Int.add_zero]

private theorem natSumInt_add (f g : Nat → Int) :
    ∀ n : Nat, natSumInt n (fun j => f j + g j) = natSumInt n f + natSumInt n g
  | 0 => rfl
  | n + 1 => by
      simp only [natSumInt, natSumInt_add f g n]
      omega

private theorem natSumInt_swap (F : Nat → Nat → Int) :
    ∀ n m : Nat,
      natSumInt n (fun j => natSumInt m (fun k => F j k)) =
      natSumInt m (fun k => natSumInt n (fun j => F j k))
  | 0, m => by
      simp only [natSumInt]
      exact (natSumInt_zero (fun _ => 0) m (fun _ _ => rfl)).symm
  | n + 1, m => by
      simp only [natSumInt, natSumInt_swap F n m, natSumInt_add]

private theorem natSumInt_const_one :
    ∀ n : Nat, natSumInt n (fun _ => (1 : Int)) = (n : Int)
  | 0 => rfl
  | n + 1 => by
      simp only [natSumInt, natSumInt_const_one n]
      omega

-- ============================================================================
-- 2. Unnormalized HOMFLY & Kauffman Triply Graded Series Identities
-- ============================================================================

private theorem homfly_series_id :
    ∀ i j k : Nat,
      mulOneMinusQ homflyUnknotCoeff i j k =
        (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) +
        (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0) := by
  intro i j k
  rcases Decidable.em (i = 0 ∧ k = 0) with ⟨rfl, rfl⟩ | h0
  · cases j <;> simp [mulOneMinusQ, homflyUnknotCoeff]
  · rcases Decidable.em (i = 1 ∧ k = 1) with ⟨rfl, rfl⟩ | h1
    · cases j <;> simp [mulOneMinusQ, homflyUnknotCoeff]
    · cases j with
      | zero =>
          simp [mulOneMinusQ, homflyUnknotCoeff, h0, h1]
      | succ j' =>
          simp [mulOneMinusQ, homflyUnknotCoeff]

private theorem homfly_euler_spec :
    ∀ N j : Nat, homflyEulerSpec N j = if j < N then 1 else 0 := by
  intro N j
  simp only [homflyEulerSpec, homflyUnknotCoeff, true_and, true_or, or_true, ↓reduceIte]
  split <;> split <;> omega

private theorem kauffman_series_id :
    ∀ i j k : Nat,
      mulOneMinusQ kauffmanUnknotCoeff i j k =
        (if i = 0 ∧ j = 0 ∧ k = 0 then 2 else 0) -
        (if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0) +
        (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0) := by
  intro i j k
  rcases Decidable.em (i = 0 ∧ k = 0) with ⟨rfl, rfl⟩ | h0
  · cases j with
    | zero => simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
    | succ j' =>
        cases j' <;> simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
  · rcases Decidable.em (i = 1 ∧ k = 1) with ⟨rfl, rfl⟩ | h1
    · cases j with
      | zero => simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
      | succ j' =>
          cases j' <;> simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
    · cases j with
      | zero => simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff, h0, h1]
      | succ j' =>
          cases j' <;>
            simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff, h0, h1]

-- ============================================================================
-- 3. Closed Form for SO(M) Kauffman Unknot Coefficients
-- ============================================================================

private theorem kauffmanSO_sum_closed (M : Nat) (hM : M ≥ 2) (d : Int) :
    natSumInt (M - 1) (fun k => if (2 * k : Int) - ((M - 2 : Nat) : Int) = d then 1 else 0) =
      if -((M - 2 : Nat) : Int) ≤ d ∧ d ≤ ((M - 2 : Nat) : Int) ∧
         (d + ((M - 2 : Nat) : Int)) % 2 = 0 then 1 else 0 := by
  split
  · rename_i hcond
    let idx : Nat := Int.toNat ((d + ((M - 2 : Nat) : Int)) / 2)
    have hidx_eq : (2 * idx : Int) - ((M - 2 : Nat) : Int) = d := by omega
    have hidx_lt : idx < M - 1 := by omega
    have hsingle := natSumInt_single
      (fun k => if (2 * k : Int) - ((M - 2 : Nat) : Int) = d then 1 else 0)
      idx (M - 1) hidx_lt
      (fun j _ hne => by
        split
        · omega
        · rfl)
    rw [hsingle]
    simp [hidx_eq]
  · rename_i hcond
    apply natSumInt_zero
    intro j hj
    split
    · omega
    · rfl

private theorem kauffmanSO_laurent_id :
    ∀ M : Nat, M ≥ 2 → ∀ d : Int,
      mulQMinusQInv (kauffmanSOCoeff M) d =
        (if d = 1 then 1 else 0) - (if d = -1 then 1 else 0) +
        (if d = ((M - 1 : Nat) : Int) then 1 else 0) -
        (if d = -((M - 1 : Nat) : Int) then 1 else 0) := by
  intro M hM d
  have h1 : (if d - 1 = 0 then (1 : Int) else 0) - (if d + 1 = 0 then (1 : Int) else 0) =
      (if d = 1 then 1 else 0) - (if d = -1 then 1 else 0) := by
    split <;> split <;> split <;> split <;> omega
  have h2 :
      (if -((M - 2 : Nat) : Int) ≤ d - 1 ∧ d - 1 ≤ ((M - 2 : Nat) : Int) ∧
          (d - 1 + ((M - 2 : Nat) : Int)) % 2 = 0 then (1 : Int) else 0) -
      (if -((M - 2 : Nat) : Int) ≤ d + 1 ∧ d + 1 ≤ ((M - 2 : Nat) : Int) ∧
          (d + 1 + ((M - 2 : Nat) : Int)) % 2 = 0 then (1 : Int) else 0) =
      (if d = ((M - 1 : Nat) : Int) then 1 else 0) -
      (if d = -((M - 1 : Nat) : Int) then 1 else 0) := by
    split <;> split <;> split <;> split <;> omega
  simp only [mulQMinusQInv, kauffmanSOCoeff,
    kauffmanSO_sum_closed M hM (d - 1), kauffmanSO_sum_closed M hM (d + 1)]
  omega

private theorem kauffmanSO_palindromic :
    ∀ M : Nat, M ≥ 2 → ∀ d : Int,
      kauffmanSOCoeff M (-d) = kauffmanSOCoeff M d := by
  intro M hM d
  simp only [kauffmanSOCoeff, kauffmanSO_sum_closed M hM (-d), kauffmanSO_sum_closed M hM d]
  split <;> split <;> split <;> split <;> omega

private theorem kauffmanSO_total_dim :
    ∀ M : Nat, M ≥ 2 → kauffmanSOTotalDim M = (M : Int) := by
  intro M hM
  unfold kauffmanSOTotalDim kauffmanSOCoeff
  rw [natSumInt_add]
  have hzeroTerm :
      natSumInt (2 * M - 3) (fun j => if (j : Int) - ((M - 2 : Nat) : Int) = 0 then (1 : Int) else 0) = 1 := by
    have hsingle := natSumInt_single
      (fun j => if (j : Int) - ((M - 2 : Nat) : Int) = 0 then (1 : Int) else 0)
      (M - 2) (2 * M - 3) (by omega)
      (fun j _ hne => by
        split
        · omega
        · rfl)
    rw [hsingle]
    simp
  have hdouble :
      natSumInt (2 * M - 3) (fun j =>
        natSumInt (M - 1) (fun k =>
          if (2 * k : Int) - ((M - 2 : Nat) : Int) = (j : Int) - ((M - 2 : Nat) : Int) then (1 : Int) else 0)) =
      ((M - 1 : Nat) : Int) := by
    rw [natSumInt_swap]
    have hinner : ∀ k : Nat, k < M - 1 →
        natSumInt (2 * M - 3) (fun j =>
          if (2 * k : Int) - ((M - 2 : Nat) : Int) = (j : Int) - ((M - 2 : Nat) : Int) then (1 : Int) else 0) = 1 := by
      intro k hk
      have hsingle := natSumInt_single
        (fun j =>
          if (2 * k : Int) - ((M - 2 : Nat) : Int) = (j : Int) - ((M - 2 : Nat) : Int) then (1 : Int) else 0)
        (2 * k) (2 * M - 3) (by omega)
        (fun j _ hne => by
          split
          · omega
          · rfl)
      rw [hsingle]
      simp
    have hcong : ∀ n : Nat, (∀ k, k < n →
        natSumInt (2 * M - 3) (fun j =>
          if (2 * k : Int) - ((M - 2 : Nat) : Int) = (j : Int) - ((M - 2 : Nat) : Int) then (1 : Int) else 0) = 1) →
        natSumInt n (fun k =>
          natSumInt (2 * M - 3) (fun j =>
            if (2 * k : Int) - ((M - 2 : Nat) : Int) = (j : Int) - ((M - 2 : Nat) : Int) then (1 : Int) else 0)) =
        natSumInt n (fun _ => (1 : Int)) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro h
          simp only [natSumInt, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
            h n (Nat.lt_succ_self n)]
    rw [hcong (M - 1) hinner, natSumInt_const_one (M - 1)]
  rw [hzeroTerm, hdouble]
  omega

-- ============================================================================
-- 4. Exact Contrast Between D_N = SO(2N) and B_N = SO(2N + 1)
-- ============================================================================

private theorem kauffmanSO_even_Dn :
    ∀ N : Nat, N ≥ 1 →
      kauffmanSOCoeff (2 * N) 0 = 2 ∧
      (∀ d : Int, d % 2 ≠ 0 → kauffmanSOCoeff (2 * N) d = 0) := by
  intro N hN
  constructor
  · simp only [kauffmanSOCoeff, kauffmanSO_sum_closed (2 * N) (by omega) 0, ↓reduceIte]
    split <;> omega
  · intro d hodd
    simp only [kauffmanSOCoeff, kauffmanSO_sum_closed (2 * N) (by omega) d]
    split <;> split <;> omega

private theorem kauffmanSO_odd_Bn :
    ∀ N : Nat, N ≥ 1 →
      kauffmanSOCoeff (2 * N + 1) 0 = 1 ∧
      (∀ d : Int, d ≠ 0 → d % 2 = 0 → kauffmanSOCoeff (2 * N + 1) d = 0) := by
  intro N hN
  constructor
  · simp only [kauffmanSOCoeff, kauffmanSO_sum_closed (2 * N + 1) (by omega) 0, ↓reduceIte]
    split <;> omega
  · intro d hne heven
    simp only [kauffmanSOCoeff, kauffmanSO_sum_closed (2 * N + 1) (by omega) d]
    split <;> split <;> omega

end OMA.P_mo_221885

theorem OMA.solution : type_of% @OMA.S_mo_221885.main :=
  ⟨OMA.P_mo_221885.homfly_series_id,
   OMA.P_mo_221885.homfly_euler_spec,
   OMA.P_mo_221885.kauffman_series_id,
   OMA.P_mo_221885.kauffmanSO_laurent_id,
   OMA.P_mo_221885.kauffmanSO_palindromic,
   OMA.P_mo_221885.kauffmanSO_total_dim,
   OMA.P_mo_221885.kauffmanSO_even_Dn,
   OMA.P_mo_221885.kauffmanSO_odd_Bn⟩
