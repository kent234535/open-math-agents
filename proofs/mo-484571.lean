import OMAStatements.S_mo_484571
import Mathlib

/-!
# Proof of MO 484571

We prove `OMA.S_mo_484571.main`: `70^2 ∣ ∑_{n=1}^{24} n^{2p}` for `p = 1` and every prime `p > 3`.
Case `p = 1` holds by direct evaluation (`∑_{n=1}^{24} n^2 = 4900 = 70^2`).
For primes `p > 3`, we split `70^2 = 4 * (25 * 49)` into pairwise coprime prime-power moduli:
* mod `4`: `(n : ZMod 4)^(2p) = (n : ZMod 4)^2` for all `n`, reducing to `p = 1`;
* mod `25`: by `(n : ZMod 25)^20 = 1` (for `5 ∤ n`) and `(n : ZMod 25)^2 = 0` (for `5 ∣ n`), the sum
  depends only on `p % 10 ∈ {1, 3, 5, 7, 9}`, each vanishing in `ZMod 25`;
* mod `49`: similarly using `(n : ZMod 49)^42 = 1` (for `7 ∤ n`) and `(n : ZMod 49)^2 = 0` (for
  `7 ∣ n`), the sum depends only on `p % 21` with `3 ∤ p`, each vanishing in `ZMod 49`.
-/

namespace OMA.P_mo_484571

private lemma zmod4_pow_two_mul {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (n : ZMod 4) ^ (2 * p) = (n : ZMod 4) ^ 2 := by
  have hmod : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by
    rw [← ZMod.natCast_mod n 4]
  rw [hmod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4)
  · simp [zero_pow (by omega : 2 * p ≠ 0)]
  · simp
  · rw [pow_mul, show ((2 : ℕ) : ZMod 4) ^ 2 = 0 by decide, zero_pow hp.ne']
  · rw [pow_mul, show ((3 : ℕ) : ZMod 4) ^ 2 = 1 by decide, one_pow]

private lemma zmod25_pow_20 (a : Fin 25) (ha : a.val % 5 ≠ 0) :
    ((a.val : ZMod 25) ^ 20) = 1 := by
  revert a ha
  decide

private lemma zmod25_sum_odd (r : Fin 10) (hr : r.val % 2 = 1) :
    (∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 25) ^ (2 * r.val)) = 0 := by
  revert r hr
  decide

private lemma zmod49_pow_42 (a : Fin 49) (ha : a.val % 7 ≠ 0) :
    ((a.val : ZMod 49) ^ 42) = 1 := by
  revert a ha
  decide

private lemma zmod49_sum_mod21 (r : Fin 21) (hr3 : r.val % 3 ≠ 0) :
    (∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 49) ^ (2 * r.val)) = 0 := by
  revert r hr3
  decide

private lemma dvd_4_sum {p : ℕ} (hp : 0 < p) :
    4 ∣ ∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * p) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have heq : (∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 4) ^ (2 * p)) =
      ∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod 4) ^ 2 :=
    Finset.sum_congr rfl fun n _ => zmod4_pow_two_mul hp n
  rw [heq]
  decide

private lemma dvd_25_sum {p : ℕ} (hp_odd : p % 2 = 1) :
    25 ∣ ∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * p) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  let q := p / 10
  let r : Fin 10 := ⟨p % 10, Nat.mod_lt p (by decide)⟩
  have hpr : p = 10 * q + r.val := (Nat.div_add_mod p 10).symm
  have hr_odd : r.val % 2 = 1 := by
    change (p % 10) % 2 = 1
    omega
  have hr_pos : 0 < r.val := by omega
  have heq : ∀ n : ℕ, (n : ZMod 25) ^ (2 * p) = (n : ZMod 25) ^ (2 * r.val) := by
    intro n
    by_cases h5 : (n % 25) % 5 = 0
    · have hdvd5 : 5 ∣ n := by omega
      rcases hdvd5 with ⟨k, hk⟩
      have hsq0 : (n : ZMod 25) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact ⟨k ^ 2, by rw [hk]; ring⟩
      rw [pow_mul, pow_mul, hsq0, zero_pow (by omega : p ≠ 0), zero_pow hr_pos.ne']
    · let a : Fin 25 := ⟨n % 25, Nat.mod_lt n (by decide)⟩
      have hna : (n : ZMod 25) = (a.val : ZMod 25) := by
        dsimp [a]
        rw [← ZMod.natCast_mod n 25]
      have h20 : (n : ZMod 25) ^ 20 = 1 := by
        rw [hna]
        exact zmod25_pow_20 a h5
      have hexp : 2 * p = 20 * q + 2 * r.val := by omega
      rw [hexp, pow_add, pow_mul, h20, one_pow, one_mul]
  rw [Finset.sum_congr rfl fun n _ => heq n]
  exact zmod25_sum_odd r hr_odd

private lemma dvd_49_sum {p : ℕ} (hp3 : p % 3 ≠ 0) :
    49 ∣ ∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * p) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  let q := p / 21
  let r : Fin 21 := ⟨p % 21, Nat.mod_lt p (by decide)⟩
  have hpr : p = 21 * q + r.val := (Nat.div_add_mod p 21).symm
  have hr3 : r.val % 3 ≠ 0 := by
    change (p % 21) % 3 ≠ 0
    omega
  have hr_pos : 0 < r.val := by omega
  have heq : ∀ n : ℕ, (n : ZMod 49) ^ (2 * p) = (n : ZMod 49) ^ (2 * r.val) := by
    intro n
    by_cases h7 : (n % 49) % 7 = 0
    · have hdvd7 : 7 ∣ n := by omega
      rcases hdvd7 with ⟨k, hk⟩
      have hsq0 : (n : ZMod 49) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact ⟨k ^ 2, by rw [hk]; ring⟩
      rw [pow_mul, pow_mul, hsq0, zero_pow (by omega : p ≠ 0), zero_pow hr_pos.ne']
    · let a : Fin 49 := ⟨n % 49, Nat.mod_lt n (by decide)⟩
      have hna : (n : ZMod 49) = (a.val : ZMod 49) := by
        dsimp [a]
        rw [← ZMod.natCast_mod n 49]
      have h42 : (n : ZMod 49) ^ 42 = 1 := by
        rw [hna]
        exact zmod49_pow_42 a h7
      have hexp : 2 * p = 42 * q + 2 * r.val := by omega
      rw [hexp, pow_add, pow_mul, h42, one_pow, one_mul]
  rw [Finset.sum_congr rfl fun n _ => heq n]
  exact zmod49_sum_mod21 r hr3

private lemma main_aux :
    70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * 1) ∧
      ∀ p : ℕ, p.Prime → 3 < p → 70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  refine ⟨by decide, fun p hp h3 => ?_⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have h25_49 : 25 * 49 ∣ ∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * p) :=
    (by decide : Nat.Coprime 25 49).mul_dvd_of_dvd_of_dvd
      (dvd_25_sum hp_odd) (dvd_49_sum hp3)
  have h4_all : 4 * (25 * 49) ∣ ∑ n ∈ Finset.Icc (1 : ℕ) 24, n ^ (2 * p) :=
    (by decide : Nat.Coprime 4 (25 * 49)).mul_dvd_of_dvd_of_dvd
      (dvd_4_sum hp.pos) h25_49
  simpa [show 70 ^ 2 = 4 * (25 * 49) by decide] using h4_all

end OMA.P_mo_484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := OMA.P_mo_484571.main_aux
