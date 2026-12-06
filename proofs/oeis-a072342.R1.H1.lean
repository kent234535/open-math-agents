import OMAReductions.R_oeis_a072342_R1
import Mathlib

/-!
# Proof of oeis-a072342.R1.H1

Verifies for every `1 ≤ n ≤ 3000` an explicit witness `k ≤ n` such that
`k * reverseDigits n + 1` is prime via `6k±1` trial division (`by rfl`, zero
`native_decide`).
-/

namespace OEIS_A072342_H1

open OMA.S_oeis_a072342

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 40)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 40 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def checkWit (n k : ℕ) : Bool :=
  decide (k ≤ n) && isPrimeBool (k * reverseDigits n + 1)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => checkWit start k && checkBlk (start + 1) ks

private theorem checkBlk_sound (start : ℕ) (ks : List ℕ) (h : checkBlk start ks = true) :
    ∀ i (hi : i < ks.length), checkWit (start + i) ks[i] = true := by
  induction ks generalizing start with
  | nil => intro i hi; simp at hi
  | cons k rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n k : ℕ} (h : checkWit n k = true) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (m * reverseDigits n + 1) := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨k, h.1, isPrimeBool_sound h.2⟩

private def kC_0 : List ℕ := [1, 1, 2, 1, 2, 1, 4, 2, 2, 1, 2, 2, 10, 2, 2, 6]
private def kC_1 : List ℕ := [8, 2, 6, 1, 1, 1, 3, 1, 1, 5, 1, 1, 3, 2, 4, 2]
private def kC_2 : List ℕ := [2, 4, 2, 2, 4, 2, 4, 1, 2, 3, 3, 2, 2, 3, 2, 4]
private def kC_3 : List ℕ := [3, 2, 2, 4, 2, 4, 6, 2, 2, 12, 2, 1, 1, 2, 1, 1]
private def kC_4 : List ℕ := [2, 1, 3, 2, 1, 4, 6, 4, 4, 6, 4, 4, 6, 4, 4, 2]
private def kC_5 : List ℕ := [1, 1, 5, 2, 1, 2, 1, 1, 2, 2, 10, 2, 2, 4, 12, 2]
private def kC_6 : List ℕ := [4, 2, 2, 1, 6, 8, 10, 8, 10, 6, 18, 10, 6, 2, 2, 10]
private def kC_7 : List ℕ := [6, 2, 6, 2, 2, 10, 2, 2, 6, 2, 2, 10, 32, 6, 6, 8]
private def kC_8 : List ℕ := [6, 10, 2, 2, 6, 2, 2, 10, 8, 2, 10, 2, 2, 6, 2, 2]
private def kC_9 : List ℕ := [18, 2, 2, 12, 6, 2, 6, 2, 10, 6, 2, 2, 6, 6, 10, 6]
private def kC_10 : List ℕ := [6, 2, 30, 6, 2, 6, 2, 2, 16, 8, 12, 6, 2, 8, 10, 6]
private def kC_11 : List ℕ := [2, 6, 6, 2, 6, 2, 6, 6, 2, 8, 16, 18, 10, 6, 2, 6]
private def kC_12 : List ℕ := [6, 2, 6, 10, 2, 2, 18, 1, 1, 3, 3, 4, 1, 5, 5, 4]
private def kC_13 : List ℕ := [3, 1, 1, 5, 1, 3, 15, 1, 3, 3, 5, 1, 3, 1, 3, 5]
private def kC_14 : List ℕ := [1, 3, 15, 1, 3, 3, 3, 1, 3, 1, 3, 6, 1, 4, 3, 1]
private def kC_15 : List ℕ := [4, 3, 6, 1, 3, 1, 1, 5, 4, 1, 3, 3, 1, 6, 3, 1]
private def kC_16 : List ℕ := [5, 1, 1, 5, 1, 1, 3, 1, 1, 3, 3, 1, 3, 1, 1, 5]
private def kC_17 : List ℕ := [1, 4, 5, 1, 1, 3, 3, 1, 3, 1, 1, 3, 3, 1, 3, 1]
private def kC_18 : List ℕ := [1, 3, 1, 1, 8, 6, 1, 5, 3, 3, 6, 2, 6, 12, 2, 4]
private def kC_19 : List ℕ := [6, 12, 6, 2, 4, 4, 2, 4, 6, 2, 4, 10, 2, 2, 6, 2]
private def kC_20 : List ℕ := [6, 12, 2, 4, 10, 6, 2, 10, 2, 2, 12, 2, 6, 4, 12, 14]
private def kC_21 : List ℕ := [10, 2, 2, 4, 6, 2, 4, 2, 2, 12, 2, 4, 6, 2, 2, 4]
private def kC_22 : List ℕ := [14, 2, 4, 2, 6, 4, 2, 2, 4, 6, 2, 12, 14, 2, 12, 6]
private def kC_23 : List ℕ := [4, 4, 2, 2, 4, 2, 4, 4, 6, 2, 6, 2, 2, 6, 12, 2]
private def kC_24 : List ℕ := [4, 2, 2, 4, 14, 4, 4, 2, 2, 4, 2, 6, 6, 2, 2, 1]
private def kC_25 : List ℕ := [3, 2, 4, 2, 2, 4, 2, 2, 3, 2, 2, 3, 5, 2, 3, 2]
private def kC_26 : List ℕ := [2, 4, 15, 3, 3, 2, 4, 4, 2, 2, 4, 3, 4, 3, 2, 4]
private def kC_27 : List ℕ := [7, 3, 2, 13, 3, 2, 3, 2, 3, 3, 3, 4, 10, 2, 2, 13]
private def kC_28 : List ℕ := [2, 2, 3, 2, 2, 12, 2, 4, 7, 2, 7, 3, 5, 5, 3, 2]
private def kC_29 : List ℕ := [2, 3, 3, 3, 9, 2, 2, 3, 3, 3, 3, 5, 2, 9, 2, 4]
private def kC_30 : List ℕ := [7, 2, 2, 3, 3, 3, 4, 5, 3, 3, 2, 3, 9, 3, 3, 3]
private def kC_31 : List ℕ := [3, 2, 7, 2, 2, 4, 6, 2, 10, 6, 6, 4, 2, 2, 4, 2]
private def kC_32 : List ℕ := [2, 28, 2, 2, 4, 8, 2, 4, 2, 8, 4, 6, 2, 18, 2, 4]
private def kC_33 : List ℕ := [4, 2, 2, 4, 6, 4, 4, 8, 2, 6, 2, 4, 10, 2, 2, 6]
private def kC_34 : List ℕ := [2, 2, 10, 8, 8, 6, 2, 4, 6, 2, 4, 4, 2, 8, 4, 2]
private def kC_35 : List ℕ := [2, 4, 18, 4, 6, 14, 2, 4, 2, 2, 4, 12, 2, 4, 2, 6]
private def kC_36 : List ℕ := [6, 8, 2, 12, 8, 2, 6, 2, 2, 4, 2, 4, 10, 2, 6, 4]
private def kC_37 : List ℕ := [6, 2, 4, 18, 4, 4, 12, 1, 1, 3, 1, 6, 2, 1, 7, 2]
private def kC_38 : List ℕ := [1, 1, 2, 2, 1, 3, 2, 1, 2, 8, 3, 2, 1, 1, 2, 2]
private def kC_39 : List ℕ := [3, 3, 1, 1, 6, 1, 1, 3, 1, 6, 3, 5, 7, 8, 1, 1]
private def kC_40 : List ℕ := [2, 3, 1, 6, 1, 1, 2, 2, 1, 2, 1, 1, 3, 1, 1, 12]
private def kC_41 : List ℕ := [1, 1, 2, 1, 1, 6, 1, 1, 3, 3, 6, 2, 1, 3, 2, 1]
private def kC_42 : List ℕ := [3, 2, 1, 1, 2, 1, 1, 2, 2, 3, 2, 1, 1, 2, 1, 1]
private def kC_43 : List ℕ := [2, 1, 1, 2, 1, 3, 2, 3, 1, 3, 1, 4, 6, 4, 4, 8]
private def kC_44 : List ℕ := [4, 6, 6, 4, 6, 6, 8, 6, 26, 4, 4, 8, 8, 6, 6, 4]
private def kC_45 : List ℕ := [4, 24, 8, 4, 6, 10, 4, 14, 4, 4, 6, 6, 10, 18, 8, 4]
private def kC_46 : List ℕ := [6, 6, 6, 6, 6, 6, 6, 4, 10, 14, 6, 4, 6, 4, 10, 6]
private def kC_47 : List ℕ := [4, 30, 6, 6, 16, 8, 6, 4, 14, 4, 6, 6, 4, 6, 6, 4]
private def kC_48 : List ℕ := [16, 6, 4, 4, 14, 14, 4, 8, 4, 16, 8, 4, 6, 6, 4, 4]
private def kC_49 : List ℕ := [14, 4, 6, 6, 6, 4, 18, 6, 6, 14, 4, 4, 6, 8, 4, 2]
private def kC_50 : List ℕ := [1, 6, 2, 1, 1, 2, 1, 1, 6, 1, 6, 5, 10, 1, 5, 1]
private def kC_51 : List ℕ := [1, 2, 1, 1, 2, 1, 7, 2, 4, 6, 9, 1, 1, 5, 1, 1]
private def kC_52 : List ℕ := [2, 1, 4, 2, 1, 1, 2, 2, 1, 6, 1, 1, 2, 2, 7, 2]
private def kC_53 : List ℕ := [4, 1, 2, 4, 1, 6, 2, 1, 6, 1, 4, 2, 2, 1, 9, 2]
private def kC_54 : List ℕ := [1, 11, 1, 6, 9, 1, 1, 2, 1, 1, 6, 4, 12, 5, 6, 1]
private def kC_55 : List ℕ := [5, 2, 1, 2, 6, 4, 6, 2, 7, 2, 1, 4, 2, 1, 1, 5]
private def kC_56 : List ℕ := [2, 4, 2, 2, 10, 2, 2, 4, 2, 4, 4, 2, 4, 10, 2, 2]
private def kC_57 : List ℕ := [4, 2, 2, 4, 2, 8, 4, 2, 8, 12, 2, 2, 24, 2, 2, 10]
private def kC_58 : List ℕ := [8, 2, 4, 2, 8, 10, 12, 2, 4, 12, 2, 4, 8, 2, 10, 8]
private def kC_59 : List ℕ := [14, 10, 2, 2, 4, 12, 20, 10, 2, 2, 4, 2, 4, 22, 8, 2]
private def kC_60 : List ℕ := [4, 8, 2, 4, 12, 4, 10, 12, 4, 4, 2, 4, 12, 8, 10, 10]
private def kC_61 : List ℕ := [2, 2, 4, 2, 2, 12, 24, 12, 4, 12, 2, 4, 2, 2, 4, 2]
private def kC_62 : List ℕ := [4, 4, 8, 2, 22, 8, 2, 1, 2, 2, 10, 6, 8, 6, 8, 12]
private def kC_63 : List ℕ := [10, 6, 2, 10, 2, 10, 22, 2, 8, 12, 18, 8, 6, 8, 6, 16]
private def kC_64 : List ℕ := [8, 10, 6, 6, 6, 10, 20, 2, 16, 12, 8, 42, 12, 2, 6, 8]
private def kC_65 : List ℕ := [2, 6, 2, 2, 10, 20, 8, 10, 2, 10, 6, 2, 12, 12, 2, 2]
private def kC_66 : List ℕ := [6, 12, 12, 6, 2, 6, 10, 2, 8, 6, 32, 2, 36, 18, 10, 10]
private def kC_67 : List ℕ := [20, 2, 22, 8, 8, 10, 2, 10, 12, 8, 2, 6, 6, 8, 6, 6]
private def kC_68 : List ℕ := [2, 6, 2, 8, 16, 2, 6, 10, 2, 6, 6, 2, 6, 12, 32, 8]
private def kC_69 : List ℕ := [10, 6, 10, 10, 8, 2, 22, 8, 8, 12, 2, 8, 6, 2, 2, 10]
private def kC_70 : List ℕ := [2, 2, 6, 2, 6, 16, 2, 12, 10, 6, 6, 12, 6, 2, 16, 32]
private def kC_71 : List ℕ := [6, 12, 8, 2, 6, 8, 2, 10, 6, 2, 28, 2, 6, 6, 2, 2]
private def kC_72 : List ℕ := [6, 6, 8, 10, 8, 16, 10, 2, 8, 6, 20, 12, 18, 6, 6, 10]
private def kC_73 : List ℕ := [6, 2, 6, 6, 12, 10, 2, 16, 16, 6, 2, 10, 2, 2, 22, 2]
private def kC_74 : List ℕ := [8, 6, 6, 2, 18, 2, 2, 6, 2, 16, 22, 6, 2, 22, 6, 2]
private def kC_75 : List ℕ := [10, 30, 2, 18, 8, 2, 16, 18, 2, 6, 2, 2, 16, 2, 2, 10]
private def kC_76 : List ℕ := [2, 8, 6, 2, 8, 6, 12, 2, 6, 12, 10, 28, 2, 2, 6, 2]
private def kC_77 : List ℕ := [6, 12, 8, 10, 12, 6, 6, 10, 2, 16, 10, 18, 12, 22, 2, 2]
private def kC_78 : List ℕ := [6, 32, 6, 12, 2, 2, 16, 2, 6, 12, 26, 6, 18, 6, 2, 22]
private def kC_79 : List ℕ := [2, 6, 12, 20, 6, 6, 20, 2, 46, 18, 2, 10, 2, 2, 16, 8]
private def kC_80 : List ℕ := [2, 6, 2, 2, 10, 6, 2, 10, 8, 6, 6, 2, 22, 6, 6, 26]
private def kC_81 : List ℕ := [6, 6, 2, 10, 2, 8, 12, 18, 6, 6, 6, 2, 16, 2, 8, 28]
private def kC_82 : List ℕ := [2, 2, 28, 2, 6, 6, 6, 2, 16, 2, 6, 12, 2, 10, 36, 12]
private def kC_83 : List ℕ := [8, 6, 2, 2, 10, 2, 2, 6, 6, 10, 6, 2, 18, 12, 2, 2]
private def kC_84 : List ℕ := [6, 8, 6, 6, 12, 2, 6, 6, 6, 16, 8, 2, 12, 26, 8, 10]
private def kC_85 : List ℕ := [6, 6, 6, 8, 10, 18, 2, 6, 6, 8, 2, 22, 12, 2, 52, 2]
private def kC_86 : List ℕ := [20, 6, 2, 2, 6, 6, 8, 10, 8, 10, 10, 18, 8, 10, 2, 10]
private def kC_87 : List ℕ := [16, 6, 2, 18, 18, 2, 12, 2, 2, 10, 8, 6, 10, 12, 2, 6]
private def kC_88 : List ℕ := [18, 2, 10, 2, 12, 6, 32, 6, 10, 6, 10, 6, 8, 2, 6, 6]
private def kC_89 : List ℕ := [16, 6, 36, 8, 30, 2, 2, 18, 6, 8, 10, 6, 2, 6, 8, 2]
private def kC_90 : List ℕ := [6, 20, 2, 6, 2, 36, 6, 2, 16, 18, 2, 10, 6, 12, 2, 40]
private def kC_91 : List ℕ := [2, 8, 12, 2, 10, 16, 2, 2, 58, 6, 8, 18, 6, 2, 22, 2]
private def kC_92 : List ℕ := [6, 6, 2, 10, 6, 2, 2, 12, 6, 2, 12, 8, 10, 6, 2, 2]
private def kC_93 : List ℕ := [10, 6, 12, 10, 2, 2, 12, 2, 10, 42, 12, 2, 12, 18, 6, 16]
private def kC_94 : List ℕ := [2, 6, 6, 2, 10, 6, 6, 6, 10, 6, 2, 10, 2, 6, 6, 2]
private def kC_95 : List ℕ := [2, 10, 6, 18, 10, 2, 2, 12, 2, 10, 16, 2, 2, 6, 20, 2]
private def kC_96 : List ℕ := [16, 2, 12, 6, 2, 2, 6, 20, 2, 6, 12, 2, 22, 2, 8, 6]
private def kC_97 : List ℕ := [2, 2, 10, 2, 6, 6, 12, 2, 6, 2, 8, 10, 18, 12, 10, 6]
private def kC_98 : List ℕ := [16, 6, 8, 2, 10, 20, 2, 6, 6, 8, 10, 6, 20, 6, 2, 16]
private def kC_99 : List ℕ := [6, 26, 10, 12, 6, 10, 22, 2, 10, 18, 2, 2, 12, 2, 6, 6]
private def kC_100 : List ℕ := [6, 10, 6, 2, 6, 10, 8, 8, 6, 6, 6, 6, 2, 6, 12, 2]
private def kC_101 : List ℕ := [2, 10, 30, 2, 10, 2, 10, 10, 6, 6, 12, 8, 2, 30, 6, 2]
private def kC_102 : List ℕ := [16, 20, 2, 6, 2, 8, 6, 6, 8, 6, 8, 2, 18, 2, 2, 6]
private def kC_103 : List ℕ := [6, 2, 16, 18, 28, 6, 12, 6, 10, 2, 6, 6, 2, 2, 12, 2]
private def kC_104 : List ℕ := [6, 22, 50, 16, 12, 2, 6, 6, 2, 22, 16, 2, 6, 6, 6, 2]
private def kC_105 : List ℕ := [40, 6, 2, 6, 8, 2, 16, 18, 6, 16, 2, 2, 6, 2, 2, 18]
private def kC_106 : List ℕ := [2, 2, 10, 8, 2, 30, 2, 8, 6, 2, 2, 28, 2, 12, 6, 12]
private def kC_107 : List ℕ := [2, 12, 2, 2, 10, 26, 8, 6, 2, 6, 22, 2, 6, 12, 2, 6]
private def kC_108 : List ℕ := [12, 2, 10, 22, 18, 6, 12, 2, 16, 6, 2, 8, 16, 2, 26, 10]
private def kC_109 : List ℕ := [18, 8, 12, 2, 6, 10, 8, 6, 12, 6, 6, 12, 6, 6, 6, 6]
private def kC_110 : List ℕ := [2, 10, 6, 2, 10, 18, 6, 6, 6, 2, 6, 26, 8, 6, 20, 6]
private def kC_111 : List ℕ := [10, 6, 2, 6, 8, 2, 6, 2, 2, 6, 8, 8, 10, 6, 2, 6]
private def kC_112 : List ℕ := [6, 8, 22, 12, 20, 16, 8, 2, 12, 6, 2, 12, 2, 2, 6, 6]
private def kC_113 : List ℕ := [8, 6, 12, 2, 6, 2, 22, 6, 26, 2, 10, 2, 6, 6, 2, 2]
private def kC_114 : List ℕ := [6, 20, 2, 10, 12, 6, 6, 12, 2, 30, 8, 2, 18, 2, 10, 6]
private def kC_115 : List ℕ := [2, 6, 6, 2, 6, 10, 6, 2, 10, 2, 2, 22, 6, 6, 6, 2]
private def kC_116 : List ℕ := [8, 6, 2, 8, 10, 6, 16, 6, 18, 6, 12, 12, 16, 16, 6, 2]
private def kC_117 : List ℕ := [10, 6, 6, 12, 6, 8, 6, 18, 6, 18, 12, 6, 12, 2, 6, 10]
private def kC_118 : List ℕ := [2, 10, 6, 20, 2, 10, 36, 2, 10, 6, 2, 6, 6, 6, 10, 6]
private def kC_119 : List ℕ := [16, 18, 12, 2, 6, 2, 2, 6, 30, 6, 6, 8, 8, 46, 6, 6]
private def kC_120 : List ℕ := [10, 2, 10, 6, 12, 2, 10, 6, 2, 6, 12, 2, 6, 2, 12, 22]
private def kC_121 : List ℕ := [2, 8, 10, 2, 16, 6, 2, 6, 28, 2, 2, 18, 30, 6, 6, 18]
private def kC_122 : List ℕ := [8, 28, 6, 2, 42, 2, 2, 10, 42, 8, 6, 8, 2, 16, 2, 2]
private def kC_123 : List ℕ := [6, 2, 2, 6, 2, 8, 6, 32, 2, 6, 2, 2, 10, 2, 18, 6]
private def kC_124 : List ℕ := [2, 22, 12, 2, 10, 18, 12, 8, 16, 6, 16, 6, 6, 18, 16, 1]
private def kC_125 : List ℕ := [5, 1, 3, 1, 1, 5, 6, 3, 6, 1, 1, 6, 4, 9, 3, 3]
private def kC_126 : List ℕ := [1, 8, 1, 3, 3, 1, 1, 5, 3, 1, 5, 5, 1, 3, 1, 3]
private def kC_127 : List ℕ := [3, 3, 1, 5, 4, 3, 5, 4, 9, 3, 5, 4, 5, 3, 10, 8]
private def kC_128 : List ℕ := [1, 1, 3, 1, 4, 5, 1, 3, 5, 9, 10, 5, 5, 10, 6, 1]
private def kC_129 : List ℕ := [4, 8, 1, 6, 3, 5, 3, 8, 10, 1, 3, 1, 1, 3, 8, 4]
private def kC_130 : List ℕ := [3, 1, 1, 3, 4, 1, 8, 1, 1, 3, 5, 1, 11, 1, 1, 3]
private def kC_131 : List ℕ := [5, 10, 9, 1, 1, 3, 4, 1, 15, 4, 1, 6, 1, 1, 6, 1]
private def kC_132 : List ℕ := [3, 11, 1, 1, 8, 3, 3, 5, 1, 1, 5, 3, 4, 3, 1, 24]
private def kC_133 : List ℕ := [5, 1, 6, 6, 1, 6, 3, 8, 3, 11, 11, 3, 24, 3, 1, 9]
private def kC_134 : List ℕ := [1, 3, 5, 3, 1, 15, 5, 3, 8, 1, 6, 5, 5, 1, 3, 1]
private def kC_135 : List ℕ := [1, 8, 1, 6, 14, 4, 4, 6, 1, 3, 6, 1, 6, 5, 3, 4]
private def kC_136 : List ℕ := [5, 1, 3, 3, 3, 9, 3, 1, 1, 5, 4, 3, 3, 5, 1, 3]
private def kC_137 : List ℕ := [4, 3, 3, 14, 4, 3, 6, 1, 3, 3, 1, 6, 1, 16, 3, 4]
private def kC_138 : List ℕ := [3, 3, 1, 3, 8, 5, 9, 3, 14, 1, 3, 1, 1, 11, 4, 4]
private def kC_139 : List ℕ := [3, 4, 10, 6, 6, 3, 3, 3, 1, 3, 1, 1, 6, 3, 1, 5]
private def kC_140 : List ℕ := [1, 1, 3, 1, 3, 3, 6, 1, 5, 1, 1, 5, 3, 1, 3, 5]
private def kC_141 : List ℕ := [1, 5, 11, 3, 5, 3, 1, 6, 1, 3, 11, 1, 1, 15, 1, 3]
private def kC_142 : List ℕ := [20, 1, 3, 8, 1, 10, 3, 1, 1, 3, 1, 4, 3, 1, 1, 5]
private def kC_143 : List ℕ := [8, 3, 8, 4, 1, 3, 1, 4, 3, 1, 1, 3, 1, 9, 5, 3]
private def kC_144 : List ℕ := [4, 3, 6, 3, 5, 3, 6, 3, 3, 1, 8, 1, 3, 9, 1, 1]
private def kC_145 : List ℕ := [3, 4, 3, 3, 1, 13, 5, 1, 3, 3, 5, 1, 5, 5, 1, 6]
private def kC_146 : List ℕ := [1, 4, 3, 1, 1, 3, 1, 3, 8, 6, 1, 6, 1, 3, 3, 6]
private def kC_147 : List ℕ := [1, 3, 4, 3, 8, 4, 1, 6, 4, 1, 11, 6, 15, 5, 4, 9]
private def kC_148 : List ℕ := [6, 1, 1, 18, 1, 1, 5, 1, 3, 5, 1, 4, 5, 1, 1, 15]
private def kC_149 : List ℕ := [3, 1, 3, 3, 1, 3, 1, 30, 5, 1, 6, 6, 1, 1, 11, 1]
private def kC_150 : List ℕ := [16, 5, 3, 15, 6, 1, 1, 9, 1, 4, 5, 1, 4, 15, 3, 1]
private def kC_151 : List ℕ := [6, 4, 3, 3, 3, 1, 9, 1, 3, 8, 1, 1, 11, 6, 3, 3]
private def kC_152 : List ℕ := [1, 6, 5, 1, 3, 6, 1, 1, 3, 4, 10, 3, 1, 6, 23, 1]
private def kC_153 : List ℕ := [9, 3, 1, 1, 3, 3, 13, 11, 4, 1, 3, 1, 4, 3, 1, 1]
private def kC_154 : List ℕ := [3, 3, 1, 6, 1, 1, 3, 5, 4, 11, 1, 9, 3, 3, 1, 5]
private def kC_155 : List ℕ := [3, 1, 3, 8, 1, 5, 11, 9, 3, 4, 3, 8, 1, 1, 3, 13]
private def kC_156 : List ℕ := [3, 5, 4, 1, 5, 1, 3, 3, 5, 1, 3, 1, 4, 3, 1, 1]
private def kC_157 : List ℕ := [5, 1, 1, 3, 14, 4, 3, 3, 4, 5, 1, 1, 5, 3, 1, 18]
private def kC_158 : List ℕ := [5, 1, 3, 3, 6, 6, 3, 1, 5, 1, 3, 6, 1, 6, 3, 6]
private def kC_159 : List ℕ := [6, 5, 8, 3, 6, 3, 1, 6, 3, 15, 3, 1, 10, 3, 3, 1]
private def kC_160 : List ℕ := [3, 6, 3, 8, 1, 1, 5, 5, 4, 5, 1, 1, 3, 4, 3, 14]
private def kC_161 : List ℕ := [1, 1, 5, 1, 3, 8, 1, 3, 8, 4, 1, 3, 4, 1, 3, 1]
private def kC_162 : List ℕ := [4, 18, 1, 3, 3, 4, 16, 5, 1, 1, 3, 4, 3, 6, 3, 9]
private def kC_163 : List ℕ := [8, 1, 1, 6, 1, 3, 11, 1, 3, 6, 3, 1, 5, 4, 3, 14]
private def kC_164 : List ℕ := [3, 1, 3, 1, 4, 3, 4, 6, 5, 1, 3, 3, 8, 1, 3, 1]
private def kC_165 : List ℕ := [4, 8, 1, 1, 11, 3, 6, 6, 1, 1, 8, 3, 3, 3, 1, 1]
private def kC_166 : List ℕ := [5, 1, 3, 3, 1, 1, 3, 1, 3, 5, 4, 1, 5, 3, 9, 3]
private def kC_167 : List ℕ := [3, 6, 9, 1, 6, 15, 3, 1, 5, 9, 1, 6, 5, 1, 8, 1]
private def kC_168 : List ℕ := [3, 3, 5, 1, 3, 3, 10, 3, 1, 1, 5, 1, 3, 3, 4, 1]
private def kC_169 : List ℕ := [3, 1, 4, 5, 5, 1, 3, 4, 4, 3, 6, 1, 3, 3, 1, 5]
private def kC_170 : List ℕ := [5, 1, 3, 1, 1, 6, 3, 1, 3, 1, 1, 18, 1, 1, 5, 1]
private def kC_171 : List ℕ := [10, 3, 4, 4, 8, 1, 9, 3, 3, 1, 5, 4, 1, 5, 6, 3]
private def kC_172 : List ℕ := [6, 4, 1, 3, 1, 1, 18, 1, 4, 3, 1, 1, 6, 1, 1, 3]
private def kC_173 : List ℕ := [3, 1, 5, 3, 3, 8, 3, 13, 5, 3, 4, 3, 1, 4, 3, 4]
private def kC_174 : List ℕ := [24, 5, 1, 6, 6, 3, 1, 11, 4, 1, 8, 14, 3, 8, 1, 1]
private def kC_175 : List ℕ := [9, 1, 1, 5, 5, 4, 3, 3, 6, 3, 3, 3, 3, 3, 9, 5]
private def kC_176 : List ℕ := [4, 3, 14, 1, 1, 5, 5, 1, 8, 6, 1, 3, 1, 1, 5, 1]
private def kC_177 : List ℕ := [21, 3, 4, 15, 3, 3, 4, 3, 1, 4, 11, 1, 1, 3, 3, 3]
private def kC_178 : List ℕ := [3, 3, 1, 5, 1, 1, 3, 5, 1, 3, 4, 1, 6, 1, 3, 9]
private def kC_179 : List ℕ := [1, 3, 6, 4, 4, 3, 1, 6, 5, 1, 1, 3, 9, 1, 3, 1]
private def kC_180 : List ℕ := [3, 3, 6, 10, 5, 1, 1, 3, 1, 1, 9, 8, 6, 3, 4, 1]
private def kC_181 : List ℕ := [8, 3, 3, 3, 1, 3, 3, 1, 3, 9, 3, 1, 3, 1, 1, 3]
private def kC_182 : List ℕ := [8, 3, 6, 8, 1, 5, 9, 1, 3, 1, 6, 8, 3, 4, 6, 1]
private def kC_183 : List ℕ := [1, 8, 3, 1, 3, 3, 1, 8, 1, 4, 14, 6, 1, 3, 3, 1]
private def kC_184 : List ℕ := [3, 3, 6, 5, 3, 1, 18, 1, 1, 5, 4, 3, 3, 4, 15, 5]
private def kC_185 : List ℕ := [1, 1, 5, 8, 1, 5, 5, 1, 3, 3, 6, 3, 1, 1, 3, 1]
private def kC_186 : List ℕ := [1, 5, 9, 3, 5, 3, 3, 9, 6, 13, 3, 1, 4, 6, 1, 4]
private def kC_187 : List ℕ := [5, 1, 3, 5, 1, 4, 11, 2]

private theorem checkC_0 : checkBlk 1 kC_0 = true := by rfl
private theorem checkC_1 : checkBlk 17 kC_1 = true := by rfl
private theorem checkC_2 : checkBlk 33 kC_2 = true := by rfl
private theorem checkC_3 : checkBlk 49 kC_3 = true := by rfl
private theorem checkC_4 : checkBlk 65 kC_4 = true := by rfl
private theorem checkC_5 : checkBlk 81 kC_5 = true := by rfl
private theorem checkC_6 : checkBlk 97 kC_6 = true := by rfl
private theorem checkC_7 : checkBlk 113 kC_7 = true := by rfl
private theorem checkC_8 : checkBlk 129 kC_8 = true := by rfl
private theorem checkC_9 : checkBlk 145 kC_9 = true := by rfl
private theorem checkC_10 : checkBlk 161 kC_10 = true := by rfl
private theorem checkC_11 : checkBlk 177 kC_11 = true := by rfl
private theorem checkC_12 : checkBlk 193 kC_12 = true := by rfl
private theorem checkC_13 : checkBlk 209 kC_13 = true := by rfl
private theorem checkC_14 : checkBlk 225 kC_14 = true := by rfl
private theorem checkC_15 : checkBlk 241 kC_15 = true := by rfl
private theorem checkC_16 : checkBlk 257 kC_16 = true := by rfl
private theorem checkC_17 : checkBlk 273 kC_17 = true := by rfl
private theorem checkC_18 : checkBlk 289 kC_18 = true := by rfl
private theorem checkC_19 : checkBlk 305 kC_19 = true := by rfl
private theorem checkC_20 : checkBlk 321 kC_20 = true := by rfl
private theorem checkC_21 : checkBlk 337 kC_21 = true := by rfl
private theorem checkC_22 : checkBlk 353 kC_22 = true := by rfl
private theorem checkC_23 : checkBlk 369 kC_23 = true := by rfl
private theorem checkC_24 : checkBlk 385 kC_24 = true := by rfl
private theorem checkC_25 : checkBlk 401 kC_25 = true := by rfl
private theorem checkC_26 : checkBlk 417 kC_26 = true := by rfl
private theorem checkC_27 : checkBlk 433 kC_27 = true := by rfl
private theorem checkC_28 : checkBlk 449 kC_28 = true := by rfl
private theorem checkC_29 : checkBlk 465 kC_29 = true := by rfl
private theorem checkC_30 : checkBlk 481 kC_30 = true := by rfl
private theorem checkC_31 : checkBlk 497 kC_31 = true := by rfl
private theorem checkC_32 : checkBlk 513 kC_32 = true := by rfl
private theorem checkC_33 : checkBlk 529 kC_33 = true := by rfl
private theorem checkC_34 : checkBlk 545 kC_34 = true := by rfl
private theorem checkC_35 : checkBlk 561 kC_35 = true := by rfl
private theorem checkC_36 : checkBlk 577 kC_36 = true := by rfl
private theorem checkC_37 : checkBlk 593 kC_37 = true := by rfl
private theorem checkC_38 : checkBlk 609 kC_38 = true := by rfl
private theorem checkC_39 : checkBlk 625 kC_39 = true := by rfl
private theorem checkC_40 : checkBlk 641 kC_40 = true := by rfl
private theorem checkC_41 : checkBlk 657 kC_41 = true := by rfl
private theorem checkC_42 : checkBlk 673 kC_42 = true := by rfl
private theorem checkC_43 : checkBlk 689 kC_43 = true := by rfl
private theorem checkC_44 : checkBlk 705 kC_44 = true := by rfl
private theorem checkC_45 : checkBlk 721 kC_45 = true := by rfl
private theorem checkC_46 : checkBlk 737 kC_46 = true := by rfl
private theorem checkC_47 : checkBlk 753 kC_47 = true := by rfl
private theorem checkC_48 : checkBlk 769 kC_48 = true := by rfl
private theorem checkC_49 : checkBlk 785 kC_49 = true := by rfl
private theorem checkC_50 : checkBlk 801 kC_50 = true := by rfl
private theorem checkC_51 : checkBlk 817 kC_51 = true := by rfl
private theorem checkC_52 : checkBlk 833 kC_52 = true := by rfl
private theorem checkC_53 : checkBlk 849 kC_53 = true := by rfl
private theorem checkC_54 : checkBlk 865 kC_54 = true := by rfl
private theorem checkC_55 : checkBlk 881 kC_55 = true := by rfl
private theorem checkC_56 : checkBlk 897 kC_56 = true := by rfl
private theorem checkC_57 : checkBlk 913 kC_57 = true := by rfl
private theorem checkC_58 : checkBlk 929 kC_58 = true := by rfl
private theorem checkC_59 : checkBlk 945 kC_59 = true := by rfl
private theorem checkC_60 : checkBlk 961 kC_60 = true := by rfl
private theorem checkC_61 : checkBlk 977 kC_61 = true := by rfl
private theorem checkC_62 : checkBlk 993 kC_62 = true := by rfl
private theorem checkC_63 : checkBlk 1009 kC_63 = true := by rfl
private theorem checkC_64 : checkBlk 1025 kC_64 = true := by rfl
private theorem checkC_65 : checkBlk 1041 kC_65 = true := by rfl
private theorem checkC_66 : checkBlk 1057 kC_66 = true := by rfl
private theorem checkC_67 : checkBlk 1073 kC_67 = true := by rfl
private theorem checkC_68 : checkBlk 1089 kC_68 = true := by rfl
private theorem checkC_69 : checkBlk 1105 kC_69 = true := by rfl
private theorem checkC_70 : checkBlk 1121 kC_70 = true := by rfl
private theorem checkC_71 : checkBlk 1137 kC_71 = true := by rfl
private theorem checkC_72 : checkBlk 1153 kC_72 = true := by rfl
private theorem checkC_73 : checkBlk 1169 kC_73 = true := by rfl
private theorem checkC_74 : checkBlk 1185 kC_74 = true := by rfl
private theorem checkC_75 : checkBlk 1201 kC_75 = true := by rfl
private theorem checkC_76 : checkBlk 1217 kC_76 = true := by rfl
private theorem checkC_77 : checkBlk 1233 kC_77 = true := by rfl
private theorem checkC_78 : checkBlk 1249 kC_78 = true := by rfl
private theorem checkC_79 : checkBlk 1265 kC_79 = true := by rfl
private theorem checkC_80 : checkBlk 1281 kC_80 = true := by rfl
private theorem checkC_81 : checkBlk 1297 kC_81 = true := by rfl
private theorem checkC_82 : checkBlk 1313 kC_82 = true := by rfl
private theorem checkC_83 : checkBlk 1329 kC_83 = true := by rfl
private theorem checkC_84 : checkBlk 1345 kC_84 = true := by rfl
private theorem checkC_85 : checkBlk 1361 kC_85 = true := by rfl
private theorem checkC_86 : checkBlk 1377 kC_86 = true := by rfl
private theorem checkC_87 : checkBlk 1393 kC_87 = true := by rfl
private theorem checkC_88 : checkBlk 1409 kC_88 = true := by rfl
private theorem checkC_89 : checkBlk 1425 kC_89 = true := by rfl
private theorem checkC_90 : checkBlk 1441 kC_90 = true := by rfl
private theorem checkC_91 : checkBlk 1457 kC_91 = true := by rfl
private theorem checkC_92 : checkBlk 1473 kC_92 = true := by rfl
private theorem checkC_93 : checkBlk 1489 kC_93 = true := by rfl
private theorem checkC_94 : checkBlk 1505 kC_94 = true := by rfl
private theorem checkC_95 : checkBlk 1521 kC_95 = true := by rfl
private theorem checkC_96 : checkBlk 1537 kC_96 = true := by rfl
private theorem checkC_97 : checkBlk 1553 kC_97 = true := by rfl
private theorem checkC_98 : checkBlk 1569 kC_98 = true := by rfl
private theorem checkC_99 : checkBlk 1585 kC_99 = true := by rfl
private theorem checkC_100 : checkBlk 1601 kC_100 = true := by rfl
private theorem checkC_101 : checkBlk 1617 kC_101 = true := by rfl
private theorem checkC_102 : checkBlk 1633 kC_102 = true := by rfl
private theorem checkC_103 : checkBlk 1649 kC_103 = true := by rfl
private theorem checkC_104 : checkBlk 1665 kC_104 = true := by rfl
private theorem checkC_105 : checkBlk 1681 kC_105 = true := by rfl
private theorem checkC_106 : checkBlk 1697 kC_106 = true := by rfl
private theorem checkC_107 : checkBlk 1713 kC_107 = true := by rfl
private theorem checkC_108 : checkBlk 1729 kC_108 = true := by rfl
private theorem checkC_109 : checkBlk 1745 kC_109 = true := by rfl
private theorem checkC_110 : checkBlk 1761 kC_110 = true := by rfl
private theorem checkC_111 : checkBlk 1777 kC_111 = true := by rfl
private theorem checkC_112 : checkBlk 1793 kC_112 = true := by rfl
private theorem checkC_113 : checkBlk 1809 kC_113 = true := by rfl
private theorem checkC_114 : checkBlk 1825 kC_114 = true := by rfl
private theorem checkC_115 : checkBlk 1841 kC_115 = true := by rfl
private theorem checkC_116 : checkBlk 1857 kC_116 = true := by rfl
private theorem checkC_117 : checkBlk 1873 kC_117 = true := by rfl
private theorem checkC_118 : checkBlk 1889 kC_118 = true := by rfl
private theorem checkC_119 : checkBlk 1905 kC_119 = true := by rfl
private theorem checkC_120 : checkBlk 1921 kC_120 = true := by rfl
private theorem checkC_121 : checkBlk 1937 kC_121 = true := by rfl
private theorem checkC_122 : checkBlk 1953 kC_122 = true := by rfl
private theorem checkC_123 : checkBlk 1969 kC_123 = true := by rfl
private theorem checkC_124 : checkBlk 1985 kC_124 = true := by rfl
private theorem checkC_125 : checkBlk 2001 kC_125 = true := by rfl
private theorem checkC_126 : checkBlk 2017 kC_126 = true := by rfl
private theorem checkC_127 : checkBlk 2033 kC_127 = true := by rfl
private theorem checkC_128 : checkBlk 2049 kC_128 = true := by rfl
private theorem checkC_129 : checkBlk 2065 kC_129 = true := by rfl
private theorem checkC_130 : checkBlk 2081 kC_130 = true := by rfl
private theorem checkC_131 : checkBlk 2097 kC_131 = true := by rfl
private theorem checkC_132 : checkBlk 2113 kC_132 = true := by rfl
private theorem checkC_133 : checkBlk 2129 kC_133 = true := by rfl
private theorem checkC_134 : checkBlk 2145 kC_134 = true := by rfl
private theorem checkC_135 : checkBlk 2161 kC_135 = true := by rfl
private theorem checkC_136 : checkBlk 2177 kC_136 = true := by rfl
private theorem checkC_137 : checkBlk 2193 kC_137 = true := by rfl
private theorem checkC_138 : checkBlk 2209 kC_138 = true := by rfl
private theorem checkC_139 : checkBlk 2225 kC_139 = true := by rfl
private theorem checkC_140 : checkBlk 2241 kC_140 = true := by rfl
private theorem checkC_141 : checkBlk 2257 kC_141 = true := by rfl
private theorem checkC_142 : checkBlk 2273 kC_142 = true := by rfl
private theorem checkC_143 : checkBlk 2289 kC_143 = true := by rfl
private theorem checkC_144 : checkBlk 2305 kC_144 = true := by rfl
private theorem checkC_145 : checkBlk 2321 kC_145 = true := by rfl
private theorem checkC_146 : checkBlk 2337 kC_146 = true := by rfl
private theorem checkC_147 : checkBlk 2353 kC_147 = true := by rfl
private theorem checkC_148 : checkBlk 2369 kC_148 = true := by rfl
private theorem checkC_149 : checkBlk 2385 kC_149 = true := by rfl
private theorem checkC_150 : checkBlk 2401 kC_150 = true := by rfl
private theorem checkC_151 : checkBlk 2417 kC_151 = true := by rfl
private theorem checkC_152 : checkBlk 2433 kC_152 = true := by rfl
private theorem checkC_153 : checkBlk 2449 kC_153 = true := by rfl
private theorem checkC_154 : checkBlk 2465 kC_154 = true := by rfl
private theorem checkC_155 : checkBlk 2481 kC_155 = true := by rfl
private theorem checkC_156 : checkBlk 2497 kC_156 = true := by rfl
private theorem checkC_157 : checkBlk 2513 kC_157 = true := by rfl
private theorem checkC_158 : checkBlk 2529 kC_158 = true := by rfl
private theorem checkC_159 : checkBlk 2545 kC_159 = true := by rfl
private theorem checkC_160 : checkBlk 2561 kC_160 = true := by rfl
private theorem checkC_161 : checkBlk 2577 kC_161 = true := by rfl
private theorem checkC_162 : checkBlk 2593 kC_162 = true := by rfl
private theorem checkC_163 : checkBlk 2609 kC_163 = true := by rfl
private theorem checkC_164 : checkBlk 2625 kC_164 = true := by rfl
private theorem checkC_165 : checkBlk 2641 kC_165 = true := by rfl
private theorem checkC_166 : checkBlk 2657 kC_166 = true := by rfl
private theorem checkC_167 : checkBlk 2673 kC_167 = true := by rfl
private theorem checkC_168 : checkBlk 2689 kC_168 = true := by rfl
private theorem checkC_169 : checkBlk 2705 kC_169 = true := by rfl
private theorem checkC_170 : checkBlk 2721 kC_170 = true := by rfl
private theorem checkC_171 : checkBlk 2737 kC_171 = true := by rfl
private theorem checkC_172 : checkBlk 2753 kC_172 = true := by rfl
private theorem checkC_173 : checkBlk 2769 kC_173 = true := by rfl
private theorem checkC_174 : checkBlk 2785 kC_174 = true := by rfl
private theorem checkC_175 : checkBlk 2801 kC_175 = true := by rfl
private theorem checkC_176 : checkBlk 2817 kC_176 = true := by rfl
private theorem checkC_177 : checkBlk 2833 kC_177 = true := by rfl
private theorem checkC_178 : checkBlk 2849 kC_178 = true := by rfl
private theorem checkC_179 : checkBlk 2865 kC_179 = true := by rfl
private theorem checkC_180 : checkBlk 2881 kC_180 = true := by rfl
private theorem checkC_181 : checkBlk 2897 kC_181 = true := by rfl
private theorem checkC_182 : checkBlk 2913 kC_182 = true := by rfl
private theorem checkC_183 : checkBlk 2929 kC_183 = true := by rfl
private theorem checkC_184 : checkBlk 2945 kC_184 = true := by rfl
private theorem checkC_185 : checkBlk 2961 kC_185 = true := by rfl
private theorem checkC_186 : checkBlk 2977 kC_186 = true := by rfl
private theorem checkC_187 : checkBlk 2993 kC_187 = true := by rfl

end OEIS_A072342_H1

theorem OMA.solution : OMA.R_oeis_a072342_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_187 : n ≤ 1504
  · by_cases h_0_93 : n ≤ 752
    · by_cases h_0_46 : n ≤ 384
      · by_cases h_0_23 : n ≤ 192
        · by_cases h_0_11 : n ≤ 96
          · by_cases h_0_5 : n ≤ 48
            · by_cases h_0_2 : n ≤ 32
              · by_cases h_0_1 : n ≤ 16
                · have hlen : n - 1 < OEIS_A072342_H1.kC_0.length := by
                    change n - 1 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1 _ OEIS_A072342_H1.checkC_0 (n - 1) hlen
                  rw [show 1 + (n - 1) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 17 < OEIS_A072342_H1.kC_1.length := by
                    change n - 17 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 17 _ OEIS_A072342_H1.checkC_1 (n - 17) hlen
                  rw [show 17 + (n - 17) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 33 < OEIS_A072342_H1.kC_2.length := by
                  change n - 33 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 33 _ OEIS_A072342_H1.checkC_2 (n - 33) hlen
                rw [show 33 + (n - 33) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 80
              · by_cases h_3_4 : n ≤ 64
                · have hlen : n - 49 < OEIS_A072342_H1.kC_3.length := by
                    change n - 49 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 49 _ OEIS_A072342_H1.checkC_3 (n - 49) hlen
                  rw [show 49 + (n - 49) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 65 < OEIS_A072342_H1.kC_4.length := by
                    change n - 65 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 65 _ OEIS_A072342_H1.checkC_4 (n - 65) hlen
                  rw [show 65 + (n - 65) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 81 < OEIS_A072342_H1.kC_5.length := by
                  change n - 81 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 81 _ OEIS_A072342_H1.checkC_5 (n - 81) hlen
                rw [show 81 + (n - 81) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 144
            · by_cases h_6_8 : n ≤ 128
              · by_cases h_6_7 : n ≤ 112
                · have hlen : n - 97 < OEIS_A072342_H1.kC_6.length := by
                    change n - 97 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 97 _ OEIS_A072342_H1.checkC_6 (n - 97) hlen
                  rw [show 97 + (n - 97) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 113 < OEIS_A072342_H1.kC_7.length := by
                    change n - 113 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 113 _ OEIS_A072342_H1.checkC_7 (n - 113) hlen
                  rw [show 113 + (n - 113) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 129 < OEIS_A072342_H1.kC_8.length := by
                  change n - 129 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 129 _ OEIS_A072342_H1.checkC_8 (n - 129) hlen
                rw [show 129 + (n - 129) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 176
              · by_cases h_9_10 : n ≤ 160
                · have hlen : n - 145 < OEIS_A072342_H1.kC_9.length := by
                    change n - 145 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 145 _ OEIS_A072342_H1.checkC_9 (n - 145) hlen
                  rw [show 145 + (n - 145) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 161 < OEIS_A072342_H1.kC_10.length := by
                    change n - 161 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 161 _ OEIS_A072342_H1.checkC_10 (n - 161) hlen
                  rw [show 161 + (n - 161) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 177 < OEIS_A072342_H1.kC_11.length := by
                  change n - 177 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 177 _ OEIS_A072342_H1.checkC_11 (n - 177) hlen
                rw [show 177 + (n - 177) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 288
          · by_cases h_12_17 : n ≤ 240
            · by_cases h_12_14 : n ≤ 224
              · by_cases h_12_13 : n ≤ 208
                · have hlen : n - 193 < OEIS_A072342_H1.kC_12.length := by
                    change n - 193 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 193 _ OEIS_A072342_H1.checkC_12 (n - 193) hlen
                  rw [show 193 + (n - 193) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 209 < OEIS_A072342_H1.kC_13.length := by
                    change n - 209 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 209 _ OEIS_A072342_H1.checkC_13 (n - 209) hlen
                  rw [show 209 + (n - 209) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 225 < OEIS_A072342_H1.kC_14.length := by
                  change n - 225 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 225 _ OEIS_A072342_H1.checkC_14 (n - 225) hlen
                rw [show 225 + (n - 225) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 272
              · by_cases h_15_16 : n ≤ 256
                · have hlen : n - 241 < OEIS_A072342_H1.kC_15.length := by
                    change n - 241 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 241 _ OEIS_A072342_H1.checkC_15 (n - 241) hlen
                  rw [show 241 + (n - 241) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 257 < OEIS_A072342_H1.kC_16.length := by
                    change n - 257 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 257 _ OEIS_A072342_H1.checkC_16 (n - 257) hlen
                  rw [show 257 + (n - 257) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 273 < OEIS_A072342_H1.kC_17.length := by
                  change n - 273 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 273 _ OEIS_A072342_H1.checkC_17 (n - 273) hlen
                rw [show 273 + (n - 273) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 336
            · by_cases h_18_20 : n ≤ 320
              · by_cases h_18_19 : n ≤ 304
                · have hlen : n - 289 < OEIS_A072342_H1.kC_18.length := by
                    change n - 289 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 289 _ OEIS_A072342_H1.checkC_18 (n - 289) hlen
                  rw [show 289 + (n - 289) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 305 < OEIS_A072342_H1.kC_19.length := by
                    change n - 305 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 305 _ OEIS_A072342_H1.checkC_19 (n - 305) hlen
                  rw [show 305 + (n - 305) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 321 < OEIS_A072342_H1.kC_20.length := by
                  change n - 321 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 321 _ OEIS_A072342_H1.checkC_20 (n - 321) hlen
                rw [show 321 + (n - 321) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 368
              · by_cases h_21_22 : n ≤ 352
                · have hlen : n - 337 < OEIS_A072342_H1.kC_21.length := by
                    change n - 337 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 337 _ OEIS_A072342_H1.checkC_21 (n - 337) hlen
                  rw [show 337 + (n - 337) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 353 < OEIS_A072342_H1.kC_22.length := by
                    change n - 353 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 353 _ OEIS_A072342_H1.checkC_22 (n - 353) hlen
                  rw [show 353 + (n - 353) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 369 < OEIS_A072342_H1.kC_23.length := by
                  change n - 369 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 369 _ OEIS_A072342_H1.checkC_23 (n - 369) hlen
                rw [show 369 + (n - 369) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 576
        · by_cases h_24_35 : n ≤ 480
          · by_cases h_24_29 : n ≤ 432
            · by_cases h_24_26 : n ≤ 416
              · by_cases h_24_25 : n ≤ 400
                · have hlen : n - 385 < OEIS_A072342_H1.kC_24.length := by
                    change n - 385 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 385 _ OEIS_A072342_H1.checkC_24 (n - 385) hlen
                  rw [show 385 + (n - 385) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 401 < OEIS_A072342_H1.kC_25.length := by
                    change n - 401 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 401 _ OEIS_A072342_H1.checkC_25 (n - 401) hlen
                  rw [show 401 + (n - 401) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 417 < OEIS_A072342_H1.kC_26.length := by
                  change n - 417 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 417 _ OEIS_A072342_H1.checkC_26 (n - 417) hlen
                rw [show 417 + (n - 417) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 464
              · by_cases h_27_28 : n ≤ 448
                · have hlen : n - 433 < OEIS_A072342_H1.kC_27.length := by
                    change n - 433 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 433 _ OEIS_A072342_H1.checkC_27 (n - 433) hlen
                  rw [show 433 + (n - 433) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 449 < OEIS_A072342_H1.kC_28.length := by
                    change n - 449 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 449 _ OEIS_A072342_H1.checkC_28 (n - 449) hlen
                  rw [show 449 + (n - 449) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 465 < OEIS_A072342_H1.kC_29.length := by
                  change n - 465 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 465 _ OEIS_A072342_H1.checkC_29 (n - 465) hlen
                rw [show 465 + (n - 465) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 528
            · by_cases h_30_32 : n ≤ 512
              · by_cases h_30_31 : n ≤ 496
                · have hlen : n - 481 < OEIS_A072342_H1.kC_30.length := by
                    change n - 481 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 481 _ OEIS_A072342_H1.checkC_30 (n - 481) hlen
                  rw [show 481 + (n - 481) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 497 < OEIS_A072342_H1.kC_31.length := by
                    change n - 497 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 497 _ OEIS_A072342_H1.checkC_31 (n - 497) hlen
                  rw [show 497 + (n - 497) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 513 < OEIS_A072342_H1.kC_32.length := by
                  change n - 513 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 513 _ OEIS_A072342_H1.checkC_32 (n - 513) hlen
                rw [show 513 + (n - 513) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 560
              · by_cases h_33_34 : n ≤ 544
                · have hlen : n - 529 < OEIS_A072342_H1.kC_33.length := by
                    change n - 529 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 529 _ OEIS_A072342_H1.checkC_33 (n - 529) hlen
                  rw [show 529 + (n - 529) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 545 < OEIS_A072342_H1.kC_34.length := by
                    change n - 545 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 545 _ OEIS_A072342_H1.checkC_34 (n - 545) hlen
                  rw [show 545 + (n - 545) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 561 < OEIS_A072342_H1.kC_35.length := by
                  change n - 561 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 561 _ OEIS_A072342_H1.checkC_35 (n - 561) hlen
                rw [show 561 + (n - 561) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 672
          · by_cases h_36_41 : n ≤ 624
            · by_cases h_36_38 : n ≤ 608
              · by_cases h_36_37 : n ≤ 592
                · have hlen : n - 577 < OEIS_A072342_H1.kC_36.length := by
                    change n - 577 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 577 _ OEIS_A072342_H1.checkC_36 (n - 577) hlen
                  rw [show 577 + (n - 577) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 593 < OEIS_A072342_H1.kC_37.length := by
                    change n - 593 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 593 _ OEIS_A072342_H1.checkC_37 (n - 593) hlen
                  rw [show 593 + (n - 593) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 609 < OEIS_A072342_H1.kC_38.length := by
                  change n - 609 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 609 _ OEIS_A072342_H1.checkC_38 (n - 609) hlen
                rw [show 609 + (n - 609) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 656
              · by_cases h_39_40 : n ≤ 640
                · have hlen : n - 625 < OEIS_A072342_H1.kC_39.length := by
                    change n - 625 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 625 _ OEIS_A072342_H1.checkC_39 (n - 625) hlen
                  rw [show 625 + (n - 625) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 641 < OEIS_A072342_H1.kC_40.length := by
                    change n - 641 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 641 _ OEIS_A072342_H1.checkC_40 (n - 641) hlen
                  rw [show 641 + (n - 641) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 657 < OEIS_A072342_H1.kC_41.length := by
                  change n - 657 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 657 _ OEIS_A072342_H1.checkC_41 (n - 657) hlen
                rw [show 657 + (n - 657) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 720
            · by_cases h_42_44 : n ≤ 704
              · by_cases h_42_43 : n ≤ 688
                · have hlen : n - 673 < OEIS_A072342_H1.kC_42.length := by
                    change n - 673 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 673 _ OEIS_A072342_H1.checkC_42 (n - 673) hlen
                  rw [show 673 + (n - 673) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 689 < OEIS_A072342_H1.kC_43.length := by
                    change n - 689 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 689 _ OEIS_A072342_H1.checkC_43 (n - 689) hlen
                  rw [show 689 + (n - 689) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 705 < OEIS_A072342_H1.kC_44.length := by
                  change n - 705 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 705 _ OEIS_A072342_H1.checkC_44 (n - 705) hlen
                rw [show 705 + (n - 705) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 736
              · have hlen : n - 721 < OEIS_A072342_H1.kC_45.length := by
                  change n - 721 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 721 _ OEIS_A072342_H1.checkC_45 (n - 721) hlen
                rw [show 721 + (n - 721) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 737 < OEIS_A072342_H1.kC_46.length := by
                  change n - 737 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 737 _ OEIS_A072342_H1.checkC_46 (n - 737) hlen
                rw [show 737 + (n - 737) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1136
      · by_cases h_47_70 : n ≤ 944
        · by_cases h_47_58 : n ≤ 848
          · by_cases h_47_52 : n ≤ 800
            · by_cases h_47_49 : n ≤ 784
              · by_cases h_47_48 : n ≤ 768
                · have hlen : n - 753 < OEIS_A072342_H1.kC_47.length := by
                    change n - 753 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 753 _ OEIS_A072342_H1.checkC_47 (n - 753) hlen
                  rw [show 753 + (n - 753) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 769 < OEIS_A072342_H1.kC_48.length := by
                    change n - 769 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 769 _ OEIS_A072342_H1.checkC_48 (n - 769) hlen
                  rw [show 769 + (n - 769) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 785 < OEIS_A072342_H1.kC_49.length := by
                  change n - 785 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 785 _ OEIS_A072342_H1.checkC_49 (n - 785) hlen
                rw [show 785 + (n - 785) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 832
              · by_cases h_50_51 : n ≤ 816
                · have hlen : n - 801 < OEIS_A072342_H1.kC_50.length := by
                    change n - 801 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 801 _ OEIS_A072342_H1.checkC_50 (n - 801) hlen
                  rw [show 801 + (n - 801) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 817 < OEIS_A072342_H1.kC_51.length := by
                    change n - 817 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 817 _ OEIS_A072342_H1.checkC_51 (n - 817) hlen
                  rw [show 817 + (n - 817) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 833 < OEIS_A072342_H1.kC_52.length := by
                  change n - 833 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 833 _ OEIS_A072342_H1.checkC_52 (n - 833) hlen
                rw [show 833 + (n - 833) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 896
            · by_cases h_53_55 : n ≤ 880
              · by_cases h_53_54 : n ≤ 864
                · have hlen : n - 849 < OEIS_A072342_H1.kC_53.length := by
                    change n - 849 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 849 _ OEIS_A072342_H1.checkC_53 (n - 849) hlen
                  rw [show 849 + (n - 849) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 865 < OEIS_A072342_H1.kC_54.length := by
                    change n - 865 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 865 _ OEIS_A072342_H1.checkC_54 (n - 865) hlen
                  rw [show 865 + (n - 865) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 881 < OEIS_A072342_H1.kC_55.length := by
                  change n - 881 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 881 _ OEIS_A072342_H1.checkC_55 (n - 881) hlen
                rw [show 881 + (n - 881) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 928
              · by_cases h_56_57 : n ≤ 912
                · have hlen : n - 897 < OEIS_A072342_H1.kC_56.length := by
                    change n - 897 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 897 _ OEIS_A072342_H1.checkC_56 (n - 897) hlen
                  rw [show 897 + (n - 897) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 913 < OEIS_A072342_H1.kC_57.length := by
                    change n - 913 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 913 _ OEIS_A072342_H1.checkC_57 (n - 913) hlen
                  rw [show 913 + (n - 913) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 929 < OEIS_A072342_H1.kC_58.length := by
                  change n - 929 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 929 _ OEIS_A072342_H1.checkC_58 (n - 929) hlen
                rw [show 929 + (n - 929) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1040
          · by_cases h_59_64 : n ≤ 992
            · by_cases h_59_61 : n ≤ 976
              · by_cases h_59_60 : n ≤ 960
                · have hlen : n - 945 < OEIS_A072342_H1.kC_59.length := by
                    change n - 945 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 945 _ OEIS_A072342_H1.checkC_59 (n - 945) hlen
                  rw [show 945 + (n - 945) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 961 < OEIS_A072342_H1.kC_60.length := by
                    change n - 961 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 961 _ OEIS_A072342_H1.checkC_60 (n - 961) hlen
                  rw [show 961 + (n - 961) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 977 < OEIS_A072342_H1.kC_61.length := by
                  change n - 977 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 977 _ OEIS_A072342_H1.checkC_61 (n - 977) hlen
                rw [show 977 + (n - 977) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1024
              · by_cases h_62_63 : n ≤ 1008
                · have hlen : n - 993 < OEIS_A072342_H1.kC_62.length := by
                    change n - 993 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 993 _ OEIS_A072342_H1.checkC_62 (n - 993) hlen
                  rw [show 993 + (n - 993) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1009 < OEIS_A072342_H1.kC_63.length := by
                    change n - 1009 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1009 _ OEIS_A072342_H1.checkC_63 (n - 1009) hlen
                  rw [show 1009 + (n - 1009) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1025 < OEIS_A072342_H1.kC_64.length := by
                  change n - 1025 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1025 _ OEIS_A072342_H1.checkC_64 (n - 1025) hlen
                rw [show 1025 + (n - 1025) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1088
            · by_cases h_65_67 : n ≤ 1072
              · by_cases h_65_66 : n ≤ 1056
                · have hlen : n - 1041 < OEIS_A072342_H1.kC_65.length := by
                    change n - 1041 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1041 _ OEIS_A072342_H1.checkC_65 (n - 1041) hlen
                  rw [show 1041 + (n - 1041) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1057 < OEIS_A072342_H1.kC_66.length := by
                    change n - 1057 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1057 _ OEIS_A072342_H1.checkC_66 (n - 1057) hlen
                  rw [show 1057 + (n - 1057) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1073 < OEIS_A072342_H1.kC_67.length := by
                  change n - 1073 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1073 _ OEIS_A072342_H1.checkC_67 (n - 1073) hlen
                rw [show 1073 + (n - 1073) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1120
              · by_cases h_68_69 : n ≤ 1104
                · have hlen : n - 1089 < OEIS_A072342_H1.kC_68.length := by
                    change n - 1089 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1089 _ OEIS_A072342_H1.checkC_68 (n - 1089) hlen
                  rw [show 1089 + (n - 1089) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1105 < OEIS_A072342_H1.kC_69.length := by
                    change n - 1105 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1105 _ OEIS_A072342_H1.checkC_69 (n - 1105) hlen
                  rw [show 1105 + (n - 1105) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1121 < OEIS_A072342_H1.kC_70.length := by
                  change n - 1121 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1121 _ OEIS_A072342_H1.checkC_70 (n - 1121) hlen
                rw [show 1121 + (n - 1121) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1328
        · by_cases h_71_82 : n ≤ 1232
          · by_cases h_71_76 : n ≤ 1184
            · by_cases h_71_73 : n ≤ 1168
              · by_cases h_71_72 : n ≤ 1152
                · have hlen : n - 1137 < OEIS_A072342_H1.kC_71.length := by
                    change n - 1137 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1137 _ OEIS_A072342_H1.checkC_71 (n - 1137) hlen
                  rw [show 1137 + (n - 1137) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1153 < OEIS_A072342_H1.kC_72.length := by
                    change n - 1153 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1153 _ OEIS_A072342_H1.checkC_72 (n - 1153) hlen
                  rw [show 1153 + (n - 1153) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1169 < OEIS_A072342_H1.kC_73.length := by
                  change n - 1169 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1169 _ OEIS_A072342_H1.checkC_73 (n - 1169) hlen
                rw [show 1169 + (n - 1169) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1216
              · by_cases h_74_75 : n ≤ 1200
                · have hlen : n - 1185 < OEIS_A072342_H1.kC_74.length := by
                    change n - 1185 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1185 _ OEIS_A072342_H1.checkC_74 (n - 1185) hlen
                  rw [show 1185 + (n - 1185) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1201 < OEIS_A072342_H1.kC_75.length := by
                    change n - 1201 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1201 _ OEIS_A072342_H1.checkC_75 (n - 1201) hlen
                  rw [show 1201 + (n - 1201) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1217 < OEIS_A072342_H1.kC_76.length := by
                  change n - 1217 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1217 _ OEIS_A072342_H1.checkC_76 (n - 1217) hlen
                rw [show 1217 + (n - 1217) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1280
            · by_cases h_77_79 : n ≤ 1264
              · by_cases h_77_78 : n ≤ 1248
                · have hlen : n - 1233 < OEIS_A072342_H1.kC_77.length := by
                    change n - 1233 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1233 _ OEIS_A072342_H1.checkC_77 (n - 1233) hlen
                  rw [show 1233 + (n - 1233) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1249 < OEIS_A072342_H1.kC_78.length := by
                    change n - 1249 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1249 _ OEIS_A072342_H1.checkC_78 (n - 1249) hlen
                  rw [show 1249 + (n - 1249) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1265 < OEIS_A072342_H1.kC_79.length := by
                  change n - 1265 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1265 _ OEIS_A072342_H1.checkC_79 (n - 1265) hlen
                rw [show 1265 + (n - 1265) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1312
              · by_cases h_80_81 : n ≤ 1296
                · have hlen : n - 1281 < OEIS_A072342_H1.kC_80.length := by
                    change n - 1281 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1281 _ OEIS_A072342_H1.checkC_80 (n - 1281) hlen
                  rw [show 1281 + (n - 1281) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1297 < OEIS_A072342_H1.kC_81.length := by
                    change n - 1297 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1297 _ OEIS_A072342_H1.checkC_81 (n - 1297) hlen
                  rw [show 1297 + (n - 1297) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1313 < OEIS_A072342_H1.kC_82.length := by
                  change n - 1313 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1313 _ OEIS_A072342_H1.checkC_82 (n - 1313) hlen
                rw [show 1313 + (n - 1313) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1424
          · by_cases h_83_88 : n ≤ 1376
            · by_cases h_83_85 : n ≤ 1360
              · by_cases h_83_84 : n ≤ 1344
                · have hlen : n - 1329 < OEIS_A072342_H1.kC_83.length := by
                    change n - 1329 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1329 _ OEIS_A072342_H1.checkC_83 (n - 1329) hlen
                  rw [show 1329 + (n - 1329) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1345 < OEIS_A072342_H1.kC_84.length := by
                    change n - 1345 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1345 _ OEIS_A072342_H1.checkC_84 (n - 1345) hlen
                  rw [show 1345 + (n - 1345) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1361 < OEIS_A072342_H1.kC_85.length := by
                  change n - 1361 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1361 _ OEIS_A072342_H1.checkC_85 (n - 1361) hlen
                rw [show 1361 + (n - 1361) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1408
              · by_cases h_86_87 : n ≤ 1392
                · have hlen : n - 1377 < OEIS_A072342_H1.kC_86.length := by
                    change n - 1377 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1377 _ OEIS_A072342_H1.checkC_86 (n - 1377) hlen
                  rw [show 1377 + (n - 1377) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1393 < OEIS_A072342_H1.kC_87.length := by
                    change n - 1393 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1393 _ OEIS_A072342_H1.checkC_87 (n - 1393) hlen
                  rw [show 1393 + (n - 1393) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1409 < OEIS_A072342_H1.kC_88.length := by
                  change n - 1409 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1409 _ OEIS_A072342_H1.checkC_88 (n - 1409) hlen
                rw [show 1409 + (n - 1409) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1472
            · by_cases h_89_91 : n ≤ 1456
              · by_cases h_89_90 : n ≤ 1440
                · have hlen : n - 1425 < OEIS_A072342_H1.kC_89.length := by
                    change n - 1425 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1425 _ OEIS_A072342_H1.checkC_89 (n - 1425) hlen
                  rw [show 1425 + (n - 1425) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1441 < OEIS_A072342_H1.kC_90.length := by
                    change n - 1441 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1441 _ OEIS_A072342_H1.checkC_90 (n - 1441) hlen
                  rw [show 1441 + (n - 1441) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1457 < OEIS_A072342_H1.kC_91.length := by
                  change n - 1457 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1457 _ OEIS_A072342_H1.checkC_91 (n - 1457) hlen
                rw [show 1457 + (n - 1457) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1488
              · have hlen : n - 1473 < OEIS_A072342_H1.kC_92.length := by
                  change n - 1473 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1473 _ OEIS_A072342_H1.checkC_92 (n - 1473) hlen
                rw [show 1473 + (n - 1473) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1489 < OEIS_A072342_H1.kC_93.length := by
                  change n - 1489 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1489 _ OEIS_A072342_H1.checkC_93 (n - 1489) hlen
                rw [show 1489 + (n - 1489) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
  · by_cases h_94_187 : n ≤ 2256
    · by_cases h_94_140 : n ≤ 1888
      · by_cases h_94_117 : n ≤ 1696
        · by_cases h_94_105 : n ≤ 1600
          · by_cases h_94_99 : n ≤ 1552
            · by_cases h_94_96 : n ≤ 1536
              · by_cases h_94_95 : n ≤ 1520
                · have hlen : n - 1505 < OEIS_A072342_H1.kC_94.length := by
                    change n - 1505 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1505 _ OEIS_A072342_H1.checkC_94 (n - 1505) hlen
                  rw [show 1505 + (n - 1505) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1521 < OEIS_A072342_H1.kC_95.length := by
                    change n - 1521 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1521 _ OEIS_A072342_H1.checkC_95 (n - 1521) hlen
                  rw [show 1521 + (n - 1521) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1537 < OEIS_A072342_H1.kC_96.length := by
                  change n - 1537 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1537 _ OEIS_A072342_H1.checkC_96 (n - 1537) hlen
                rw [show 1537 + (n - 1537) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1584
              · by_cases h_97_98 : n ≤ 1568
                · have hlen : n - 1553 < OEIS_A072342_H1.kC_97.length := by
                    change n - 1553 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1553 _ OEIS_A072342_H1.checkC_97 (n - 1553) hlen
                  rw [show 1553 + (n - 1553) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1569 < OEIS_A072342_H1.kC_98.length := by
                    change n - 1569 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1569 _ OEIS_A072342_H1.checkC_98 (n - 1569) hlen
                  rw [show 1569 + (n - 1569) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1585 < OEIS_A072342_H1.kC_99.length := by
                  change n - 1585 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1585 _ OEIS_A072342_H1.checkC_99 (n - 1585) hlen
                rw [show 1585 + (n - 1585) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1648
            · by_cases h_100_102 : n ≤ 1632
              · by_cases h_100_101 : n ≤ 1616
                · have hlen : n - 1601 < OEIS_A072342_H1.kC_100.length := by
                    change n - 1601 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1601 _ OEIS_A072342_H1.checkC_100 (n - 1601) hlen
                  rw [show 1601 + (n - 1601) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1617 < OEIS_A072342_H1.kC_101.length := by
                    change n - 1617 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1617 _ OEIS_A072342_H1.checkC_101 (n - 1617) hlen
                  rw [show 1617 + (n - 1617) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1633 < OEIS_A072342_H1.kC_102.length := by
                  change n - 1633 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1633 _ OEIS_A072342_H1.checkC_102 (n - 1633) hlen
                rw [show 1633 + (n - 1633) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1680
              · by_cases h_103_104 : n ≤ 1664
                · have hlen : n - 1649 < OEIS_A072342_H1.kC_103.length := by
                    change n - 1649 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1649 _ OEIS_A072342_H1.checkC_103 (n - 1649) hlen
                  rw [show 1649 + (n - 1649) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1665 < OEIS_A072342_H1.kC_104.length := by
                    change n - 1665 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1665 _ OEIS_A072342_H1.checkC_104 (n - 1665) hlen
                  rw [show 1665 + (n - 1665) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1681 < OEIS_A072342_H1.kC_105.length := by
                  change n - 1681 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1681 _ OEIS_A072342_H1.checkC_105 (n - 1681) hlen
                rw [show 1681 + (n - 1681) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1792
          · by_cases h_106_111 : n ≤ 1744
            · by_cases h_106_108 : n ≤ 1728
              · by_cases h_106_107 : n ≤ 1712
                · have hlen : n - 1697 < OEIS_A072342_H1.kC_106.length := by
                    change n - 1697 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1697 _ OEIS_A072342_H1.checkC_106 (n - 1697) hlen
                  rw [show 1697 + (n - 1697) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1713 < OEIS_A072342_H1.kC_107.length := by
                    change n - 1713 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1713 _ OEIS_A072342_H1.checkC_107 (n - 1713) hlen
                  rw [show 1713 + (n - 1713) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1729 < OEIS_A072342_H1.kC_108.length := by
                  change n - 1729 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1729 _ OEIS_A072342_H1.checkC_108 (n - 1729) hlen
                rw [show 1729 + (n - 1729) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1776
              · by_cases h_109_110 : n ≤ 1760
                · have hlen : n - 1745 < OEIS_A072342_H1.kC_109.length := by
                    change n - 1745 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1745 _ OEIS_A072342_H1.checkC_109 (n - 1745) hlen
                  rw [show 1745 + (n - 1745) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1761 < OEIS_A072342_H1.kC_110.length := by
                    change n - 1761 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1761 _ OEIS_A072342_H1.checkC_110 (n - 1761) hlen
                  rw [show 1761 + (n - 1761) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1777 < OEIS_A072342_H1.kC_111.length := by
                  change n - 1777 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1777 _ OEIS_A072342_H1.checkC_111 (n - 1777) hlen
                rw [show 1777 + (n - 1777) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1840
            · by_cases h_112_114 : n ≤ 1824
              · by_cases h_112_113 : n ≤ 1808
                · have hlen : n - 1793 < OEIS_A072342_H1.kC_112.length := by
                    change n - 1793 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1793 _ OEIS_A072342_H1.checkC_112 (n - 1793) hlen
                  rw [show 1793 + (n - 1793) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1809 < OEIS_A072342_H1.kC_113.length := by
                    change n - 1809 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1809 _ OEIS_A072342_H1.checkC_113 (n - 1809) hlen
                  rw [show 1809 + (n - 1809) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1825 < OEIS_A072342_H1.kC_114.length := by
                  change n - 1825 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1825 _ OEIS_A072342_H1.checkC_114 (n - 1825) hlen
                rw [show 1825 + (n - 1825) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1872
              · by_cases h_115_116 : n ≤ 1856
                · have hlen : n - 1841 < OEIS_A072342_H1.kC_115.length := by
                    change n - 1841 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1841 _ OEIS_A072342_H1.checkC_115 (n - 1841) hlen
                  rw [show 1841 + (n - 1841) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1857 < OEIS_A072342_H1.kC_116.length := by
                    change n - 1857 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1857 _ OEIS_A072342_H1.checkC_116 (n - 1857) hlen
                  rw [show 1857 + (n - 1857) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1873 < OEIS_A072342_H1.kC_117.length := by
                  change n - 1873 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1873 _ OEIS_A072342_H1.checkC_117 (n - 1873) hlen
                rw [show 1873 + (n - 1873) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2080
        · by_cases h_118_129 : n ≤ 1984
          · by_cases h_118_123 : n ≤ 1936
            · by_cases h_118_120 : n ≤ 1920
              · by_cases h_118_119 : n ≤ 1904
                · have hlen : n - 1889 < OEIS_A072342_H1.kC_118.length := by
                    change n - 1889 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1889 _ OEIS_A072342_H1.checkC_118 (n - 1889) hlen
                  rw [show 1889 + (n - 1889) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1905 < OEIS_A072342_H1.kC_119.length := by
                    change n - 1905 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1905 _ OEIS_A072342_H1.checkC_119 (n - 1905) hlen
                  rw [show 1905 + (n - 1905) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1921 < OEIS_A072342_H1.kC_120.length := by
                  change n - 1921 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1921 _ OEIS_A072342_H1.checkC_120 (n - 1921) hlen
                rw [show 1921 + (n - 1921) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1968
              · by_cases h_121_122 : n ≤ 1952
                · have hlen : n - 1937 < OEIS_A072342_H1.kC_121.length := by
                    change n - 1937 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1937 _ OEIS_A072342_H1.checkC_121 (n - 1937) hlen
                  rw [show 1937 + (n - 1937) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 1953 < OEIS_A072342_H1.kC_122.length := by
                    change n - 1953 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1953 _ OEIS_A072342_H1.checkC_122 (n - 1953) hlen
                  rw [show 1953 + (n - 1953) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 1969 < OEIS_A072342_H1.kC_123.length := by
                  change n - 1969 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 1969 _ OEIS_A072342_H1.checkC_123 (n - 1969) hlen
                rw [show 1969 + (n - 1969) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2032
            · by_cases h_124_126 : n ≤ 2016
              · by_cases h_124_125 : n ≤ 2000
                · have hlen : n - 1985 < OEIS_A072342_H1.kC_124.length := by
                    change n - 1985 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 1985 _ OEIS_A072342_H1.checkC_124 (n - 1985) hlen
                  rw [show 1985 + (n - 1985) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2001 < OEIS_A072342_H1.kC_125.length := by
                    change n - 2001 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2001 _ OEIS_A072342_H1.checkC_125 (n - 2001) hlen
                  rw [show 2001 + (n - 2001) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2017 < OEIS_A072342_H1.kC_126.length := by
                  change n - 2017 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2017 _ OEIS_A072342_H1.checkC_126 (n - 2017) hlen
                rw [show 2017 + (n - 2017) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2064
              · by_cases h_127_128 : n ≤ 2048
                · have hlen : n - 2033 < OEIS_A072342_H1.kC_127.length := by
                    change n - 2033 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2033 _ OEIS_A072342_H1.checkC_127 (n - 2033) hlen
                  rw [show 2033 + (n - 2033) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2049 < OEIS_A072342_H1.kC_128.length := by
                    change n - 2049 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2049 _ OEIS_A072342_H1.checkC_128 (n - 2049) hlen
                  rw [show 2049 + (n - 2049) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2065 < OEIS_A072342_H1.kC_129.length := by
                  change n - 2065 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2065 _ OEIS_A072342_H1.checkC_129 (n - 2065) hlen
                rw [show 2065 + (n - 2065) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2176
          · by_cases h_130_135 : n ≤ 2128
            · by_cases h_130_132 : n ≤ 2112
              · by_cases h_130_131 : n ≤ 2096
                · have hlen : n - 2081 < OEIS_A072342_H1.kC_130.length := by
                    change n - 2081 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2081 _ OEIS_A072342_H1.checkC_130 (n - 2081) hlen
                  rw [show 2081 + (n - 2081) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2097 < OEIS_A072342_H1.kC_131.length := by
                    change n - 2097 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2097 _ OEIS_A072342_H1.checkC_131 (n - 2097) hlen
                  rw [show 2097 + (n - 2097) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2113 < OEIS_A072342_H1.kC_132.length := by
                  change n - 2113 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2113 _ OEIS_A072342_H1.checkC_132 (n - 2113) hlen
                rw [show 2113 + (n - 2113) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2160
              · by_cases h_133_134 : n ≤ 2144
                · have hlen : n - 2129 < OEIS_A072342_H1.kC_133.length := by
                    change n - 2129 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2129 _ OEIS_A072342_H1.checkC_133 (n - 2129) hlen
                  rw [show 2129 + (n - 2129) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2145 < OEIS_A072342_H1.kC_134.length := by
                    change n - 2145 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2145 _ OEIS_A072342_H1.checkC_134 (n - 2145) hlen
                  rw [show 2145 + (n - 2145) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2161 < OEIS_A072342_H1.kC_135.length := by
                  change n - 2161 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2161 _ OEIS_A072342_H1.checkC_135 (n - 2161) hlen
                rw [show 2161 + (n - 2161) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2224
            · by_cases h_136_138 : n ≤ 2208
              · by_cases h_136_137 : n ≤ 2192
                · have hlen : n - 2177 < OEIS_A072342_H1.kC_136.length := by
                    change n - 2177 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2177 _ OEIS_A072342_H1.checkC_136 (n - 2177) hlen
                  rw [show 2177 + (n - 2177) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2193 < OEIS_A072342_H1.kC_137.length := by
                    change n - 2193 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2193 _ OEIS_A072342_H1.checkC_137 (n - 2193) hlen
                  rw [show 2193 + (n - 2193) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2209 < OEIS_A072342_H1.kC_138.length := by
                  change n - 2209 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2209 _ OEIS_A072342_H1.checkC_138 (n - 2209) hlen
                rw [show 2209 + (n - 2209) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2240
              · have hlen : n - 2225 < OEIS_A072342_H1.kC_139.length := by
                  change n - 2225 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2225 _ OEIS_A072342_H1.checkC_139 (n - 2225) hlen
                rw [show 2225 + (n - 2225) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2241 < OEIS_A072342_H1.kC_140.length := by
                  change n - 2241 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2241 _ OEIS_A072342_H1.checkC_140 (n - 2241) hlen
                rw [show 2241 + (n - 2241) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
    · by_cases h_141_187 : n ≤ 2640
      · by_cases h_141_164 : n ≤ 2448
        · by_cases h_141_152 : n ≤ 2352
          · by_cases h_141_146 : n ≤ 2304
            · by_cases h_141_143 : n ≤ 2288
              · by_cases h_141_142 : n ≤ 2272
                · have hlen : n - 2257 < OEIS_A072342_H1.kC_141.length := by
                    change n - 2257 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2257 _ OEIS_A072342_H1.checkC_141 (n - 2257) hlen
                  rw [show 2257 + (n - 2257) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2273 < OEIS_A072342_H1.kC_142.length := by
                    change n - 2273 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2273 _ OEIS_A072342_H1.checkC_142 (n - 2273) hlen
                  rw [show 2273 + (n - 2273) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2289 < OEIS_A072342_H1.kC_143.length := by
                  change n - 2289 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2289 _ OEIS_A072342_H1.checkC_143 (n - 2289) hlen
                rw [show 2289 + (n - 2289) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2336
              · by_cases h_144_145 : n ≤ 2320
                · have hlen : n - 2305 < OEIS_A072342_H1.kC_144.length := by
                    change n - 2305 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2305 _ OEIS_A072342_H1.checkC_144 (n - 2305) hlen
                  rw [show 2305 + (n - 2305) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2321 < OEIS_A072342_H1.kC_145.length := by
                    change n - 2321 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2321 _ OEIS_A072342_H1.checkC_145 (n - 2321) hlen
                  rw [show 2321 + (n - 2321) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2337 < OEIS_A072342_H1.kC_146.length := by
                  change n - 2337 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2337 _ OEIS_A072342_H1.checkC_146 (n - 2337) hlen
                rw [show 2337 + (n - 2337) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2400
            · by_cases h_147_149 : n ≤ 2384
              · by_cases h_147_148 : n ≤ 2368
                · have hlen : n - 2353 < OEIS_A072342_H1.kC_147.length := by
                    change n - 2353 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2353 _ OEIS_A072342_H1.checkC_147 (n - 2353) hlen
                  rw [show 2353 + (n - 2353) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2369 < OEIS_A072342_H1.kC_148.length := by
                    change n - 2369 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2369 _ OEIS_A072342_H1.checkC_148 (n - 2369) hlen
                  rw [show 2369 + (n - 2369) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2385 < OEIS_A072342_H1.kC_149.length := by
                  change n - 2385 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2385 _ OEIS_A072342_H1.checkC_149 (n - 2385) hlen
                rw [show 2385 + (n - 2385) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2432
              · by_cases h_150_151 : n ≤ 2416
                · have hlen : n - 2401 < OEIS_A072342_H1.kC_150.length := by
                    change n - 2401 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2401 _ OEIS_A072342_H1.checkC_150 (n - 2401) hlen
                  rw [show 2401 + (n - 2401) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2417 < OEIS_A072342_H1.kC_151.length := by
                    change n - 2417 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2417 _ OEIS_A072342_H1.checkC_151 (n - 2417) hlen
                  rw [show 2417 + (n - 2417) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2433 < OEIS_A072342_H1.kC_152.length := by
                  change n - 2433 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2433 _ OEIS_A072342_H1.checkC_152 (n - 2433) hlen
                rw [show 2433 + (n - 2433) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_153_164 : n ≤ 2544
          · by_cases h_153_158 : n ≤ 2496
            · by_cases h_153_155 : n ≤ 2480
              · by_cases h_153_154 : n ≤ 2464
                · have hlen : n - 2449 < OEIS_A072342_H1.kC_153.length := by
                    change n - 2449 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2449 _ OEIS_A072342_H1.checkC_153 (n - 2449) hlen
                  rw [show 2449 + (n - 2449) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2465 < OEIS_A072342_H1.kC_154.length := by
                    change n - 2465 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2465 _ OEIS_A072342_H1.checkC_154 (n - 2465) hlen
                  rw [show 2465 + (n - 2465) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2481 < OEIS_A072342_H1.kC_155.length := by
                  change n - 2481 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2481 _ OEIS_A072342_H1.checkC_155 (n - 2481) hlen
                rw [show 2481 + (n - 2481) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2528
              · by_cases h_156_157 : n ≤ 2512
                · have hlen : n - 2497 < OEIS_A072342_H1.kC_156.length := by
                    change n - 2497 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2497 _ OEIS_A072342_H1.checkC_156 (n - 2497) hlen
                  rw [show 2497 + (n - 2497) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2513 < OEIS_A072342_H1.kC_157.length := by
                    change n - 2513 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2513 _ OEIS_A072342_H1.checkC_157 (n - 2513) hlen
                  rw [show 2513 + (n - 2513) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2529 < OEIS_A072342_H1.kC_158.length := by
                  change n - 2529 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2529 _ OEIS_A072342_H1.checkC_158 (n - 2529) hlen
                rw [show 2529 + (n - 2529) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_159_164 : n ≤ 2592
            · by_cases h_159_161 : n ≤ 2576
              · by_cases h_159_160 : n ≤ 2560
                · have hlen : n - 2545 < OEIS_A072342_H1.kC_159.length := by
                    change n - 2545 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2545 _ OEIS_A072342_H1.checkC_159 (n - 2545) hlen
                  rw [show 2545 + (n - 2545) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2561 < OEIS_A072342_H1.kC_160.length := by
                    change n - 2561 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2561 _ OEIS_A072342_H1.checkC_160 (n - 2561) hlen
                  rw [show 2561 + (n - 2561) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2577 < OEIS_A072342_H1.kC_161.length := by
                  change n - 2577 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2577 _ OEIS_A072342_H1.checkC_161 (n - 2577) hlen
                rw [show 2577 + (n - 2577) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_162_164 : n ≤ 2624
              · by_cases h_162_163 : n ≤ 2608
                · have hlen : n - 2593 < OEIS_A072342_H1.kC_162.length := by
                    change n - 2593 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2593 _ OEIS_A072342_H1.checkC_162 (n - 2593) hlen
                  rw [show 2593 + (n - 2593) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2609 < OEIS_A072342_H1.kC_163.length := by
                    change n - 2609 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2609 _ OEIS_A072342_H1.checkC_163 (n - 2609) hlen
                  rw [show 2609 + (n - 2609) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2625 < OEIS_A072342_H1.kC_164.length := by
                  change n - 2625 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2625 _ OEIS_A072342_H1.checkC_164 (n - 2625) hlen
                rw [show 2625 + (n - 2625) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
      · by_cases h_165_187 : n ≤ 2832
        · by_cases h_165_176 : n ≤ 2736
          · by_cases h_165_170 : n ≤ 2688
            · by_cases h_165_167 : n ≤ 2672
              · by_cases h_165_166 : n ≤ 2656
                · have hlen : n - 2641 < OEIS_A072342_H1.kC_165.length := by
                    change n - 2641 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2641 _ OEIS_A072342_H1.checkC_165 (n - 2641) hlen
                  rw [show 2641 + (n - 2641) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2657 < OEIS_A072342_H1.kC_166.length := by
                    change n - 2657 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2657 _ OEIS_A072342_H1.checkC_166 (n - 2657) hlen
                  rw [show 2657 + (n - 2657) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2673 < OEIS_A072342_H1.kC_167.length := by
                  change n - 2673 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2673 _ OEIS_A072342_H1.checkC_167 (n - 2673) hlen
                rw [show 2673 + (n - 2673) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_168_170 : n ≤ 2720
              · by_cases h_168_169 : n ≤ 2704
                · have hlen : n - 2689 < OEIS_A072342_H1.kC_168.length := by
                    change n - 2689 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2689 _ OEIS_A072342_H1.checkC_168 (n - 2689) hlen
                  rw [show 2689 + (n - 2689) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2705 < OEIS_A072342_H1.kC_169.length := by
                    change n - 2705 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2705 _ OEIS_A072342_H1.checkC_169 (n - 2705) hlen
                  rw [show 2705 + (n - 2705) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2721 < OEIS_A072342_H1.kC_170.length := by
                  change n - 2721 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2721 _ OEIS_A072342_H1.checkC_170 (n - 2721) hlen
                rw [show 2721 + (n - 2721) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_171_176 : n ≤ 2784
            · by_cases h_171_173 : n ≤ 2768
              · by_cases h_171_172 : n ≤ 2752
                · have hlen : n - 2737 < OEIS_A072342_H1.kC_171.length := by
                    change n - 2737 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2737 _ OEIS_A072342_H1.checkC_171 (n - 2737) hlen
                  rw [show 2737 + (n - 2737) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2753 < OEIS_A072342_H1.kC_172.length := by
                    change n - 2753 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2753 _ OEIS_A072342_H1.checkC_172 (n - 2753) hlen
                  rw [show 2753 + (n - 2753) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2769 < OEIS_A072342_H1.kC_173.length := by
                  change n - 2769 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2769 _ OEIS_A072342_H1.checkC_173 (n - 2769) hlen
                rw [show 2769 + (n - 2769) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_174_176 : n ≤ 2816
              · by_cases h_174_175 : n ≤ 2800
                · have hlen : n - 2785 < OEIS_A072342_H1.kC_174.length := by
                    change n - 2785 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2785 _ OEIS_A072342_H1.checkC_174 (n - 2785) hlen
                  rw [show 2785 + (n - 2785) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2801 < OEIS_A072342_H1.kC_175.length := by
                    change n - 2801 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2801 _ OEIS_A072342_H1.checkC_175 (n - 2801) hlen
                  rw [show 2801 + (n - 2801) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2817 < OEIS_A072342_H1.kC_176.length := by
                  change n - 2817 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2817 _ OEIS_A072342_H1.checkC_176 (n - 2817) hlen
                rw [show 2817 + (n - 2817) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
        · by_cases h_177_187 : n ≤ 2928
          · by_cases h_177_182 : n ≤ 2880
            · by_cases h_177_179 : n ≤ 2864
              · by_cases h_177_178 : n ≤ 2848
                · have hlen : n - 2833 < OEIS_A072342_H1.kC_177.length := by
                    change n - 2833 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2833 _ OEIS_A072342_H1.checkC_177 (n - 2833) hlen
                  rw [show 2833 + (n - 2833) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2849 < OEIS_A072342_H1.kC_178.length := by
                    change n - 2849 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2849 _ OEIS_A072342_H1.checkC_178 (n - 2849) hlen
                  rw [show 2849 + (n - 2849) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2865 < OEIS_A072342_H1.kC_179.length := by
                  change n - 2865 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2865 _ OEIS_A072342_H1.checkC_179 (n - 2865) hlen
                rw [show 2865 + (n - 2865) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_180_182 : n ≤ 2912
              · by_cases h_180_181 : n ≤ 2896
                · have hlen : n - 2881 < OEIS_A072342_H1.kC_180.length := by
                    change n - 2881 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2881 _ OEIS_A072342_H1.checkC_180 (n - 2881) hlen
                  rw [show 2881 + (n - 2881) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2897 < OEIS_A072342_H1.kC_181.length := by
                    change n - 2897 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2897 _ OEIS_A072342_H1.checkC_181 (n - 2897) hlen
                  rw [show 2897 + (n - 2897) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2913 < OEIS_A072342_H1.kC_182.length := by
                  change n - 2913 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2913 _ OEIS_A072342_H1.checkC_182 (n - 2913) hlen
                rw [show 2913 + (n - 2913) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
          · by_cases h_183_187 : n ≤ 2976
            · by_cases h_183_185 : n ≤ 2960
              · by_cases h_183_184 : n ≤ 2944
                · have hlen : n - 2929 < OEIS_A072342_H1.kC_183.length := by
                    change n - 2929 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2929 _ OEIS_A072342_H1.checkC_183 (n - 2929) hlen
                  rw [show 2929 + (n - 2929) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
                · have hlen : n - 2945 < OEIS_A072342_H1.kC_184.length := by
                    change n - 2945 < 16; omega
                  have hchk := OEIS_A072342_H1.checkBlk_sound 2945 _ OEIS_A072342_H1.checkC_184 (n - 2945) hlen
                  rw [show 2945 + (n - 2945) = n by omega] at hchk
                  exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2961 < OEIS_A072342_H1.kC_185.length := by
                  change n - 2961 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2961 _ OEIS_A072342_H1.checkC_185 (n - 2961) hlen
                rw [show 2961 + (n - 2961) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
            · by_cases h_186_187 : n ≤ 2992
              · have hlen : n - 2977 < OEIS_A072342_H1.kC_186.length := by
                  change n - 2977 < 16; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2977 _ OEIS_A072342_H1.checkC_186 (n - 2977) hlen
                rw [show 2977 + (n - 2977) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
              · have hlen : n - 2993 < OEIS_A072342_H1.kC_187.length := by
                  change n - 2993 < 8; omega
                have hchk := OEIS_A072342_H1.checkBlk_sound 2993 _ OEIS_A072342_H1.checkC_187 (n - 2993) hlen
                rw [show 2993 + (n - 2993) = n by omega] at hchk
                exact OEIS_A072342_H1.checkWit_sound hchk
