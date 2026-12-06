import OMAStatements.S_arxiv_2504_21204

/-!
# Refutation of Conjecture 5.18 of arXiv:2504.21204

We disprove `OMA.S_arxiv_2504_21204.main` at the non-degenerate witness
`k = 2`, `r = 7`, `s = 0`, `t₁ = 2`, `t₂ = 8` (corresponding to the two faithful
irreducible two-dimensional representations `ϱ_{2,0}` and `ϱ_{8,0}` of `D_{120}`).
For `k = 2`, `s = 0`, and even `t`, the first and third sums of `apsInvariant` do
not depend on `t`, while the difference in `mixedTerm` telescopes modulo `Φ₁₅`
across `q ∈ {1, ..., 14}` to zero, yielding `apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0`
despite `2 ≠ 8`.
-/

namespace OMA.P_arxiv_2504_21204

open Finset
open OMA.S_arxiv_2504_21204

private lemma root4_eq_I : root 4 = Complex.I := by
  unfold root
  have harg : 2 * (Real.pi : ℂ) * Complex.I / (4 : ℕ) = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma root15_pow : root 15 ^ 15 = 1 := by
  unfold root
  rw [← Complex.exp_nat_mul]
  have harg : (15 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / (15 : ℕ)) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp

private lemma root15_ne_zero : root 15 ≠ 0 := by
  unfold root
  exact Complex.exp_ne_zero _

private lemma root15_pow_ne_one {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 15) : root 15 ^ q ≠ 1 := by
  unfold root
  rw [← Complex.exp_nat_mul]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨m, hm⟩
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((q : ℂ) - 15 * (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    calc
      ((q : ℂ) - 15 * (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
          = 15 * ((q : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / (15 : ℕ)) -
              (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
            push_cast
            ring
      _ = 0 := by rw [hm, sub_self, mul_zero]
  rcases mul_eq_zero.mp hmul with hq | hzero
  · have hqi : (q : ℤ) = 15 * m := by
      exact_mod_cast sub_eq_zero.mp hq
    omega
  · exact hpi hzero

private lemma root15_phi :
    let w := root 15
    w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1 = 0 := by
  intro w
  have h5 : w ^ 5 - 1 ≠ 0 := sub_ne_zero.mpr (root15_pow_ne_one (by norm_num) (by norm_num))
  have h3 : w ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (root15_pow_ne_one (by norm_num) (by norm_num))
  have hprod : (w ^ 5 - 1) * (w ^ 3 - 1) *
      (w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1) = (w ^ 15 - 1) * (w - 1) := by
    ring
  rw [root15_pow, sub_self, zero_mul] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h5 h3)

private lemma pair_root15_ne_zero {q : ℕ} : pair (root 15) q ≠ 0 := by
  intro h
  have hpow0 : root 15 ^ q ≠ 0 := pow_ne_zero q root15_ne_zero
  have h1 : (root 15 ^ q) ^ 2 = -1 := by
    calc
      (root 15 ^ q) ^ 2 = root 15 ^ q * pair (root 15) q - 1 := by
        unfold pair
        field_simp [hpow0]
        ring
      _ = -1 := by rw [h, mul_zero, zero_sub]
  have hsq : root 15 ^ (2 * q) = -1 := by
    rw [mul_comm 2 q, pow_mul, h1]
  have h15 : (root 15 ^ (2 * q)) ^ 15 = (-1 : ℂ) ^ 15 := by rw [hsq]
  have h15' : (root 15 ^ (2 * q)) ^ 15 = 1 := by
    rw [← pow_mul, mul_comm (2 * q) 15, pow_mul, root15_pow, one_pow]
  rw [h15'] at h15
  norm_num at h15

private lemma pair_root15_ne_two {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 15) :
    pair (root 15) q ≠ 2 := by
  intro h
  have hpow0 : root 15 ^ q ≠ 0 := pow_ne_zero q root15_ne_zero
  have hsq : (root 15 ^ q - 1) ^ 2 = 0 := by
    unfold pair at h
    calc
      (root 15 ^ q - 1) ^ 2 = root 15 ^ q * (root 15 ^ q + (root 15 ^ q)⁻¹ - 2) := by
        field_simp [hpow0]
        ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  exact root15_pow_ne_one hq1 hq2 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma pair_root15_ne_neg_two {q : ℕ} : pair (root 15) q ≠ -2 := by
  intro h
  have hpow0 : root 15 ^ q ≠ 0 := pow_ne_zero q root15_ne_zero
  have hsq : (root 15 ^ q + 1) ^ 2 = 0 := by
    unfold pair at h
    calc
      (root 15 ^ q + 1) ^ 2 = root 15 ^ q * (root 15 ^ q + (root 15 ^ q)⁻¹ + 2) := by
        field_simp [hpow0]
        ring
      _ = 0 := by rw [h]; ring
  have hneg : root 15 ^ q = -1 := add_eq_zero_iff_eq_neg.mp (sq_eq_zero_iff.mp hsq)
  have h15 : (root 15 ^ q) ^ 15 = (-1 : ℂ) ^ 15 := by rw [hneg]
  have h15' : (root 15 ^ q) ^ 15 = 1 := by
    rw [← pow_mul, mul_comm q 15, pow_mul, root15_pow, one_pow]
  rw [h15'] at h15
  norm_num at h15

private lemma pair_root15_symm {a b : ℕ} (h : 15 ∣ a + b) :
    pair (root 15) a = pair (root 15) b := by
  rcases h with ⟨k, hk⟩
  have hpow : root 15 ^ a * root 15 ^ b = 1 := by
    rw [← pow_add, hk, pow_mul, root15_pow, one_pow]
  have h1 : (root 15 ^ a)⁻¹ = root 15 ^ b := inv_eq_of_mul_eq_one_right hpow
  have h2 : (root 15 ^ b)⁻¹ = root 15 ^ a := inv_eq_of_mul_eq_one_left hpow
  unfold pair
  rw [h1, h2, add_comm]

private lemma pair_root15_mod {a b : ℕ} (h : a ≡ b [MOD 15]) :
    pair (root 15) a = pair (root 15) b := by
  have ha : root 15 ^ a = root 15 ^ b := by
    wlog hab : a ≤ b generalizing a b
    · exact (this h.symm (le_of_not_ge hab)).symm
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp h
    have hpow : b = a + 15 * k := by omega
    rw [hpow, pow_add, pow_mul, root15_pow, one_pow, mul_one]
  unfold pair
  rw [ha]

private lemma inner_sum_eq {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 15) :
    (∑ l ∈ range (2 ^ 2),
      (1 : ℂ) / (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * pair (root 15) q)) =
    8 / (pair (root 15) q * (4 - pair (root 15) q ^ 2)) := by
  have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
  rw [h4, root4_eq_I]
  have h0 : pair Complex.I 0 = 2 := by unfold pair; norm_num
  have h1 : pair Complex.I 1 = 0 := by unfold pair; simp [Complex.inv_I]
  have h2 : pair Complex.I 2 = -2 := by unfold pair; norm_num [Complex.I_sq]
  have h3 : pair Complex.I 3 = 0 := by
    unfold pair
    have : Complex.I ^ 3 = -Complex.I := by ring_nf; simp [Complex.I_sq]
    rw [this]
    simp [Complex.inv_I]
  rw [show range 4 = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [h0, h1, h2, h3]
  norm_num
  have hu0 : pair (root 15) q ≠ 0 := pair_root15_ne_zero
  have hu2 : pair (root 15) q ≠ 2 := pair_root15_ne_two hq1 hq2
  have hum2 : pair (root 15) q ≠ -2 := pair_root15_ne_neg_two
  have h2u : 2 - pair (root 15) q ≠ 0 := sub_ne_zero.mpr hu2.symm
  have hm2u : -2 - pair (root 15) q ≠ 0 := by
    intro heq
    apply hum2
    linear_combination -heq
  have h4u : 4 - pair (root 15) q ^ 2 ≠ 0 := by
    have : 4 - pair (root 15) q ^ 2 = (2 - pair (root 15) q) * (2 + pair (root 15) q) := by ring
    rw [this]
    refine mul_ne_zero h2u ?_
    intro heq
    apply hum2
    linear_combination heq
  field_simp [hu0, h2u, hm2u, h4u]
  ring

private noncomputable def diffTerm (q : ℕ) : ℂ :=
  (pair (root 15) (2 * q) - pair (root 15) (8 * q)) /
    (pair (root 15) q * (4 - pair (root 15) q ^ 2))

private lemma mixed_diff {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 15) :
    mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q = 8 * diffTerm q := by
  unfold mixedTerm diffTerm
  have h7 : 2 * 7 + 1 = 15 := by norm_num
  rw [h7, ← Finset.sum_sub_distrib]
  have hsum : (∑ l ∈ range (2 ^ 2),
      (((-1 : ℂ) ^ (2 * l) * root (2 ^ 2) ^ (l * 0) * pair (root 15) (2 * q) - 2) /
          (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * pair (root 15) q) -
        ((-1 : ℂ) ^ (8 * l) * root (2 ^ 2) ^ (l * 0) * pair (root 15) (8 * q) - 2) /
          (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * pair (root 15) q))) =
      (pair (root 15) (2 * q) - pair (root 15) (8 * q)) *
        ∑ l ∈ range (2 ^ 2), (1 : ℂ) / (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * pair (root 15) q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have he2 : (-1 : ℂ) ^ (2 * l) = 1 := (even_two.mul_right l).neg_one_pow
    have h8e : Even 8 := ⟨4, rfl⟩
    have he8 : (-1 : ℂ) ^ (8 * l) = 1 := (h8e.mul_right l).neg_one_pow
    rw [he2, he8]
    simp only [mul_zero, pow_zero, one_mul, mul_one]
    ring
  rw [hsum, inner_sum_eq hq1 hq2]
  ring

private lemma diffTerm_symm {q : ℕ} (hq : q ≤ 15) : diffTerm (15 - q) = diffTerm q := by
  unfold diffTerm
  have h1 : pair (root 15) (15 - q) = pair (root 15) q :=
    pair_root15_symm ⟨1, by omega⟩
  have h2 : pair (root 15) (2 * (15 - q)) = pair (root 15) (2 * q) :=
    pair_root15_symm ⟨2, by omega⟩
  have h8 : pair (root 15) (8 * (15 - q)) = pair (root 15) (8 * q) :=
    pair_root15_symm ⟨8, by omega⟩
  rw [h1, h2, h8]

private lemma diffTerm_zero_of_dvd {q : ℕ} (h : 3 ∣ q ∨ 5 ∣ q) : diffTerm q = 0 := by
  unfold diffTerm
  have hp : pair (root 15) (2 * q) = pair (root 15) (8 * q) := by
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact pair_root15_symm ⟨2 * k, by ring⟩
    · exact pair_root15_mod (by rw [Nat.ModEq]; omega)
  rw [hp, sub_self, zero_div]

private lemma diffTerm_of_id {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 15) {P C Q : ℂ}
    (hid : (root 15 ^ (2 * q % 15) + root 15 ^ (15 - 2 * q % 15) -
        (root 15 ^ (8 * q % 15) + root 15 ^ (15 - 8 * q % 15))) -
      P * ((root 15 ^ q + root 15 ^ (15 - q)) * (4 - (root 15 ^ q + root 15 ^ (15 - q)) ^ 2)) =
      C * (root 15 ^ 15 - 1) +
      Q * (root 15 ^ 8 - root 15 ^ 7 + root 15 ^ 5 - root 15 ^ 4 + root 15 ^ 3 - root 15 + 1)) :
    diffTerm q = P := by
  let w := root 15
  have hw15 : w ^ 15 = 1 := root15_pow
  have hu0 : pair w q ≠ 0 := pair_root15_ne_zero
  have hu2 : pair w q ≠ 2 := pair_root15_ne_two hq1 hq2
  have hum2 : pair w q ≠ -2 := pair_root15_ne_neg_two
  have h4u : 4 - pair w q ^ 2 ≠ 0 := by
    have : 4 - pair w q ^ 2 = (2 - pair w q) * (2 + pair w q) := by ring
    rw [this]
    refine mul_ne_zero (sub_ne_zero.mpr hu2.symm) ?_
    intro heq
    apply hum2
    linear_combination heq
  have hden : pair w q * (4 - pair w q ^ 2) ≠ 0 := mul_ne_zero hu0 h4u
  unfold diffTerm
  rw [div_eq_iff hden]
  have h2q : pair w (2 * q) = w ^ (2 * q % 15) + w ^ (15 - 2 * q % 15) := by
    have ha : pair w (2 * q) = pair w (2 * q % 15) :=
      pair_root15_mod (Nat.mod_modEq (2 * q) 15).symm
    have hb : (w ^ (2 * q % 15))⁻¹ = w ^ (15 - 2 * q % 15) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show 2 * q % 15 + (15 - 2 * q % 15) = 15 by omega, hw15]
    rw [ha]
    unfold pair
    rw [hb]
  have h8q : pair w (8 * q) = w ^ (8 * q % 15) + w ^ (15 - 8 * q % 15) := by
    have ha : pair w (8 * q) = pair w (8 * q % 15) :=
      pair_root15_mod (Nat.mod_modEq (8 * q) 15).symm
    have hb : (w ^ (8 * q % 15))⁻¹ = w ^ (15 - 8 * q % 15) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show 8 * q % 15 + (15 - 8 * q % 15) = 15 by omega, hw15]
    rw [ha]
    unfold pair
    rw [hb]
  have hqinv : pair w q = w ^ q + w ^ (15 - q) := by
    have hb : (w ^ q)⁻¹ = w ^ (15 - q) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show q + (15 - q) = 15 by omega, hw15]
    unfold pair
    rw [hb]
  change pair w (2 * q) - pair w (8 * q) = P * (pair w q * (4 - pair w q ^ 2))
  rw [h2q, h8q, hqinv]
  change (w ^ (2 * q % 15) + w ^ (15 - 2 * q % 15) -
      (w ^ (8 * q % 15) + w ^ (15 - 8 * q % 15))) -
    P * ((w ^ q + w ^ (15 - q)) * (4 - (w ^ q + w ^ (15 - q)) ^ 2)) =
    C * (w ^ 15 - 1) + Q * (w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1) at hid
  rw [hw15, root15_phi] at hid
  simp only [sub_self, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid

private lemma diffTerm_sum_zero : ∑ q ∈ Ico 1 15, diffTerm q = 0 := by
  have hdecomp : Ico 1 15 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [hdecomp]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hz3 : diffTerm 3 = 0 := diffTerm_zero_of_dvd (Or.inl ⟨1, rfl⟩)
  have hz5 : diffTerm 5 = 0 := diffTerm_zero_of_dvd (Or.inr ⟨1, rfl⟩)
  have hz6 : diffTerm 6 = 0 := diffTerm_zero_of_dvd (Or.inl ⟨2, rfl⟩)
  have hz9 : diffTerm 9 = 0 := diffTerm_zero_of_dvd (Or.inl ⟨3, rfl⟩)
  have hz10 : diffTerm 10 = 0 := diffTerm_zero_of_dvd (Or.inr ⟨2, rfl⟩)
  have hz12 : diffTerm 12 = 0 := diffTerm_zero_of_dvd (Or.inl ⟨4, rfl⟩)
  have hs14 : diffTerm 14 = diffTerm 1 := diffTerm_symm (q := 1) (by norm_num)
  have hs13 : diffTerm 13 = diffTerm 2 := diffTerm_symm (q := 2) (by norm_num)
  have hs11 : diffTerm 11 = diffTerm 4 := diffTerm_symm (q := 4) (by norm_num)
  have hs8 : diffTerm 8 = diffTerm 7 := diffTerm_symm (q := 7) (by norm_num)
  rw [hz3, hz5, hz6, hz9, hz10, hz12, hs14, hs13, hs11, hs8]
  let w := root 15
  have hp1 : diffTerm 1 = -2 * w ^ 7 + w ^ 6 - w ^ 5 + 3 * w ^ 3 - 4 * w ^ 2 + 2 * w + 1 := by
    refine diffTerm_of_id (by norm_num) (by norm_num) (C :=
      -2 * w ^ 34 + w ^ 33 - w ^ 32 + 3 * w ^ 30 - 4 * w ^ 29 + 2 * w ^ 28 + w ^ 27 -
      6 * w ^ 21 + 3 * w ^ 20 - 5 * w ^ 19 + w ^ 18 + 8 * w ^ 17 - 12 * w ^ 16 + 9 * w ^ 15 -
      w ^ 14 + 2 * w ^ 13 + w ^ 12 - 6 * w ^ 8 + 3 * w ^ 7 - w ^ 6 - w ^ 5 + 8 * w ^ 4 -
      11 * w ^ 3 + 2 * w ^ 2 + 7 * w + 1) (Q :=
      -5 * w ^ 6 - 2 * w ^ 5 - w ^ 4 + 4 * w ^ 3 - w ^ 2 + 4 * w + 1) ?_
    norm_num
    ring
  have hp2 : diffTerm 2 = w ^ 7 + w ^ 6 + w ^ 5 - 2 * w ^ 4 - 2 * w ^ 3 + 3 * w ^ 2 := by
    refine diffTerm_of_id (by norm_num) (by norm_num) (C :=
      w ^ 31 + w ^ 30 + w ^ 29 - 2 * w ^ 28 - 2 * w ^ 27 + 3 * w ^ 26 + 3 * w ^ 20 +
      3 * w ^ 19 + 3 * w ^ 18 - 6 * w ^ 17 - 5 * w ^ 16 + 10 * w ^ 15 + w ^ 14 - 2 * w ^ 13 -
      2 * w ^ 12 + 3 * w ^ 11 + 3 * w ^ 9 + 3 * w ^ 8 + 3 * w ^ 7 - 6 * w ^ 6 - 7 * w ^ 5 +
      8 * w ^ 4 - w ^ 3 + 2 * w ^ 2 + 3 * w - 2) (Q :=
      -w ^ 5 - 2 * w ^ 4 + 3 * w ^ 3 + 2 * w ^ 2 - 2) ?_
    norm_num
    ring
  have hp4 : diffTerm 4 = -4 * w ^ 7 - w ^ 6 + w ^ 5 + 3 * w ^ 3 - 2 * w ^ 2 - 2 * w + 2 := by
    refine diffTerm_of_id (by norm_num) (by norm_num) (C :=
      -4 * w ^ 25 - w ^ 24 + w ^ 23 + 3 * w ^ 21 - 2 * w ^ 20 - 2 * w ^ 19 - 10 * w ^ 18 -
      3 * w ^ 17 + 3 * w ^ 16 + 9 * w ^ 14 - 6 * w ^ 13 - 6 * w ^ 12 - 6 * w ^ 11 - 7 * w ^ 10 +
      2 * w ^ 9 + w ^ 8 + 9 * w ^ 7 - 3 * w ^ 6 - 8 * w ^ 5 + 5 * w ^ 3 + 2 * w ^ 2 - w + 3)
      (Q := -5 * w ^ 6 - 6 * w ^ 5 - 2 * w ^ 4 + 5 * w ^ 3 + 3 * w ^ 2 + 2 * w + 3) ?_
    norm_num
    ring
  have hp7 : diffTerm 7 = 5 * w ^ 7 - w ^ 6 - w ^ 5 + 2 * w ^ 4 - 4 * w ^ 3 + 3 * w ^ 2 - 3 := by
    refine diffTerm_of_id (by norm_num) (by norm_num) (C :=
      5 * w ^ 16 + 14 * w ^ 15 + 11 * w ^ 14 + w ^ 13 - 2 * w ^ 12 - 4 * w ^ 11 - w ^ 10 +
      2 * w ^ 9 - 6 * w ^ 8 - 9 * w ^ 7 - 3 * w ^ 6 + 5 * w - 6)
      (Q := -4 * w ^ 6 + 5 * w ^ 5 - w ^ 4 + 6 * w ^ 3 - 6) ?_
    norm_num
    ring
  rw [hp1, hp2, hp4, hp7]
  ring

private lemma aps_counterexample : apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0 := by
  apply sub_eq_zero.mp
  unfold apsInvariant
  have hs1 : (∑ l ∈ Ico 1 (2 ^ 2),
      ((-1 : ℂ) ^ (2 * l) * 2 * root (2 ^ 2) ^ (l * 0) - 2) /
        (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * 2)) =
      (∑ l ∈ Ico 1 (2 ^ 2),
      ((-1 : ℂ) ^ (8 * l) * 2 * root (2 ^ 2) ^ (l * 0) - 2) /
        (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * 2)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have he2 : (-1 : ℂ) ^ (2 * l) = 1 := (even_two.mul_right l).neg_one_pow
    have h8e : Even 8 := ⟨4, rfl⟩
    have he8 : (-1 : ℂ) ^ (8 * l) = 1 := (h8e.mul_right l).neg_one_pow
    rw [he2, he8]
  have hs2 : ∑ q ∈ Ico 1 (2 * 7 + 1), (mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q) = 0 := by
    have hcongr : ∑ q ∈ Ico 1 (2 * 7 + 1), (mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q) =
        ∑ q ∈ Ico 1 15, (8 * diffTerm q) := by
      refine Finset.sum_congr (by norm_num) fun q hq => ?_
      rw [Finset.mem_Ico] at hq
      exact mixed_diff hq.1 hq.2
    rw [hcongr, ← Finset.mul_sum, diffTerm_sum_zero, mul_zero]
  rw [hs1]
  have hzero : (∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 2 0 q) -
      ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 8 0 q = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact hs2
  calc
    ((∑ l ∈ Ico 1 (2 ^ 2),
        ((-1 : ℂ) ^ (8 * l) * 2 * root (2 ^ 2) ^ (l * 0) - 2) /
          (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * 2)) +
        ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 2 0 q -
        ∑ _q ∈ range (2 * 7 + 1), ∑ l ∈ range (2 ^ 2), 2 / pair (root (2 ^ (2 + 1))) (2 * l + 1)) /
        ((2 : ℂ) ^ (2 + 1) * (2 * (7 : ℂ) + 1)) -
      ((∑ l ∈ Ico 1 (2 ^ 2),
          ((-1 : ℂ) ^ (8 * l) * 2 * root (2 ^ 2) ^ (l * 0) - 2) /
            (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * 2)) +
        ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 8 0 q -
        ∑ _q ∈ range (2 * 7 + 1), ∑ l ∈ range (2 ^ 2), 2 / pair (root (2 ^ (2 + 1))) (2 * l + 1)) /
        ((2 : ℂ) ^ (2 + 1) * (2 * (7 : ℂ) + 1))
        = ((∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 2 0 q) -
            ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 8 0 q) /
            ((2 : ℂ) ^ (2 + 1) * (2 * (7 : ℂ) + 1)) := by ring
    _ = 0 := by rw [hzero, zero_div]

end OMA.P_arxiv_2504_21204

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  intro h
  have h28 : (2 : ℕ) = 8 :=
    h 2 7 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) OMA.P_arxiv_2504_21204.aps_counterexample
  norm_num at h28
