import OMAStatements.S_mo_486496
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_486496_Proof

open OMA.S_mo_486496

/-! ### Bridge lemmas between `isQuadResMod`, `IsSquare`, and `legendreSym` -/

private lemma isQuadResMod_iff_isSquare (p : ℕ) [Fact p.Prime] (d : ℤ) :
    isQuadResMod d p ↔ IsSquare (d : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    have hdvd : (p : ℤ) ∣ (x.val : ℤ) * (x.val : ℤ) - d := Int.dvd_of_emod_eq_zero hx
    have hz : (((x.val : ℤ) * (x.val : ℤ) - d : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hz
    refine ⟨(x.val : ZMod p), ?_⟩
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨y, hy⟩
    have hpos : 0 < p := (Fact.out : p.Prime).pos
    have : NeZero p := ⟨Nat.ne_of_gt hpos⟩
    refine ⟨⟨y.val, y.val_lt⟩, ?_⟩
    have hycast : (y.val : ZMod p) = y := ZMod.natCast_zmod_val y
    have hz : (((y.val : ℤ) * (y.val : ℤ) - d : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hycast, ← hy, sub_self]
    have hdvd : (p : ℤ) ∣ (y.val : ℤ) * (y.val : ℤ) - d :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    exact Int.emod_eq_zero_of_dvd hdvd

private lemma legendreSym_eq_quadCharSign (p : ℕ) [Fact p.Prime] (d : ℤ)
    (hd : ¬ ((p : ℤ) ∣ d)) :
    legendreSym p d = quadCharSign d p := by
  have hne : (d : ZMod p) ≠ 0 := by
    intro h
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  unfold quadCharSign
  by_cases h : isQuadResMod d p
  · rw [if_pos h]
    exact (legendreSym.eq_one_iff p hne).mpr ((isQuadResMod_iff_isSquare p d).mp h)
  · rw [if_neg h]
    exact (legendreSym.eq_neg_one_iff p).mpr (fun hs => h ((isQuadResMod_iff_isSquare p d).mpr hs))

private lemma two_mul_quadSplitCount_sub_three (d : ℤ) (p : ℕ) :
    2 * (quadSplitCount d p : ℤ) - 3 = quadCharSign d p := by
  unfold quadSplitCount quadCharSign
  split_ifs <;> norm_num

private lemma odd_prime_mod_eight (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  omega

private lemma isQuadResMod_neg_one (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    isQuadResMod (-1) p ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : ¬ ((p : ℤ) ∣ (-1 : ℤ)) := by
    intro h
    have h1 : (p : ℤ) ∣ (1 : ℤ) := dvd_neg.mp h
    have h2 : p ∣ 1 := Int.ofNat_dvd.mp h1
    exact hp.not_dvd_one h2
  have hleg := legendreSym_eq_quadCharSign p (-1) hd
  rw [legendreSym.at_neg_one hp2] at hleg
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases odd_prime_mod_eight p hp hp2 with h | h | h | h <;> omega
  have hchi : ZMod.χ₄ (p : ZMod 4) = if p % 4 = 1 then 1 else -1 := by
    have hp4 : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
      rw [← ZMod.natCast_mod]
    rw [hp4]
    rcases hmod with h | h <;> rw [h] <;> decide
  rw [hchi] at hleg
  unfold quadCharSign at hleg
  by_cases h1 : isQuadResMod (-1) p <;> by_cases h2 : p % 4 = 1 <;>
    simp [h1, h2] at hleg ⊢

private lemma isQuadResMod_two (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    isQuadResMod 2 p ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : ¬ ((p : ℤ) ∣ (2 : ℤ)) := by
    intro h
    have h2 : p ∣ 2 := Int.ofNat_dvd.mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hge : 2 ≤ p := hp.two_le
    omega
  have hleg := legendreSym_eq_quadCharSign p 2 hd
  rw [legendreSym.at_two hp2] at hleg
  have hchi : ZMod.χ₈ (p : ZMod 8) = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
    have hp8 : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
      rw [← ZMod.natCast_mod]
    rw [hp8]
    rcases odd_prime_mod_eight p hp hp2 with h | h | h | h <;> rw [h] <;> decide
  rw [hchi] at hleg
  unfold quadCharSign at hleg
  by_cases h1 : isQuadResMod 2 p <;> by_cases h2 : p % 8 = 1 ∨ p % 8 = 7 <;>
    simp [h1, h2] at hleg ⊢

private lemma isQuadResMod_neg_two (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    isQuadResMod (-2) p ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : ¬ ((p : ℤ) ∣ (-2 : ℤ)) := by
    intro h
    have h1 : (p : ℤ) ∣ (2 : ℤ) := dvd_neg.mp h
    have h2 : p ∣ 2 := Int.ofNat_dvd.mp h1
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hge : 2 ≤ p := hp.two_le
    omega
  have hleg := legendreSym_eq_quadCharSign p (-2) hd
  rw [legendreSym.at_neg_two hp2] at hleg
  have hchi : ZMod.χ₈' (p : ZMod 8) = if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1 := by
    have hp8 : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
      rw [← ZMod.natCast_mod]
    rw [hp8]
    rcases odd_prime_mod_eight p hp hp2 with h | h | h | h <;> rw [h] <;> decide
  rw [hchi] at hleg
  unfold quadCharSign at hleg
  by_cases h1 : isQuadResMod (-2) p <;> by_cases h2 : p % 8 = 1 ∨ p % 8 = 3 <;>
    simp [h1, h2] at hleg ⊢

/-! ### Part 1: Gaussian integers mod-4 recovery -/

private lemma omegaQuad_le_two_omegaQ (d : ℤ) (L : List ℕ) :
    omegaQ L ≤ omegaQuad d L ∧ omegaQuad d L ≤ 2 * omegaQ L := by
  induction L with
  | nil => simp [omegaQ, omegaQuad]
  | cons p tl ih =>
    simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    have hq : 1 ≤ quadSplitCount d p ∧ quadSplitCount d p ≤ 2 := by
      unfold quadSplitCount; split_ifs <;> omega
    omega

private lemma part1 (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    (L.filter (fun p => p % 4 == 1)).length = omegaQuad (-1) L - omegaQ L ∧
    (L.filter (fun p => p % 4 == 3)).length = 2 * omegaQ L - omegaQuad (-1) L := by
  induction L with
  | nil => simp [omegaQ, omegaQuad]
  | cons p tl ih =>
    have hp := hL p (by simp)
    have htl := ih (fun q hq => hL q (by simp [hq]))
    have hbounds := omegaQuad_le_two_omegaQ (-1) tl
    have hqr := isQuadResMod_neg_one p hp.1 hp.2
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases odd_prime_mod_eight p hp.1 hp.2 with h | h | h | h <;> omega
    simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons,
      List.filter_cons] at htl hbounds ⊢
    rcases hmod with h1 | h3
    · have hsc : quadSplitCount (-1) p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr.mpr h1)]
      rw [hsc]
      have hb1 : (p % 4 == 1) = true := by simp [h1]
      have hb3 : (p % 4 == 3) = false := by simp [h1]
      rw [hb1, hb3]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      clear hqr hL hp
      omega
    · have hsc : quadSplitCount (-1) p = 1 := by
        unfold quadSplitCount
        rw [if_neg (by intro h; have := hqr.mp h; omega)]
      rw [hsc]
      have hb1 : (p % 4 == 1) = false := by simp [h3]
      have hb3 : (p % 4 == 3) = true := by simp [h3]
      rw [hb1, hb3]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      clear hqr hL hp
      omega

/-! ### Part 2: Mod-8 recovery from `ℚ(i)`, `ℚ(√2)`, `ℚ(√(-2))` -/

private lemma part2 (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 1)).length : ℤ) =
      (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) + (omegaQuad (-2) L : ℤ) -
        4 * (omegaQ L : ℤ) ∧
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 3)).length : ℤ) =
      2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) +
        (omegaQuad (-2) L : ℤ) ∧
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 5)).length : ℤ) =
      2 * (omegaQ L : ℤ) + (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) -
        (omegaQuad (-2) L : ℤ) ∧
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 7)).length : ℤ) =
      2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) -
        (omegaQuad (-2) L : ℤ) := by
  induction L with
  | nil => simp [omegaQ, omegaQuad]
  | cons p tl ih =>
    have hp := hL p (by simp)
    obtain ⟨ih1, ih3, ih5, ih7⟩ := ih (fun q hq => hL q (by simp [hq]))
    have hqr_m1 := isQuadResMod_neg_one p hp.1 hp.2
    have hqr_2 := isQuadResMod_two p hp.1 hp.2
    have hqr_m2 := isQuadResMod_neg_two p hp.1 hp.2
    simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons,
      List.filter_cons] at ih1 ih3 ih5 ih7 ⊢
    rcases odd_prime_mod_eight p hp.1 hp.2 with h | h | h | h
    · have s1 : quadSplitCount (-1) p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr_m1.mpr (by omega))]
      have s2 : quadSplitCount 2 p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr_2.mpr (Or.inl h))]
      have s3 : quadSplitCount (-2) p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr_m2.mpr (Or.inl h))]
      rw [s1, s2, s3]
      simp only [h, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have s1 : quadSplitCount (-1) p = 1 := by
        unfold quadSplitCount; rw [if_neg (fun hx => by have := hqr_m1.mp hx; omega)]
      have s2 : quadSplitCount 2 p = 1 := by
        unfold quadSplitCount; rw [if_neg (fun hx => by rcases hqr_2.mp hx with h' | h' <;> omega)]
      have s3 : quadSplitCount (-2) p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr_m2.mpr (Or.inr h))]
      rw [s1, s2, s3]
      simp only [h, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have s1 : quadSplitCount (-1) p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr_m1.mpr (by omega))]
      have s2 : quadSplitCount 2 p = 1 := by
        unfold quadSplitCount; rw [if_neg (fun hx => by rcases hqr_2.mp hx with h' | h' <;> omega)]
      have s3 : quadSplitCount (-2) p = 1 := by
        unfold quadSplitCount; rw [if_neg (fun hx => by rcases hqr_m2.mp hx with h' | h' <;> omega)]
      rw [s1, s2, s3]
      simp only [h, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have s1 : quadSplitCount (-1) p = 1 := by
        unfold quadSplitCount; rw [if_neg (fun hx => by have := hqr_m1.mp hx; omega)]
      have s2 : quadSplitCount 2 p = 2 := by
        unfold quadSplitCount; rw [if_pos (hqr_2.mpr (Or.inr h))]
      have s3 : quadSplitCount (-2) p = 1 := by
        unfold quadSplitCount; rw [if_neg (fun hx => by rcases hqr_m2.mp hx with h' | h' <;> omega)]
      rw [s1, s2, s3]
      simp only [h, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 3: Multiquadratic Walsh–Hadamard inversion & Quadratic Reciprocity -/

private lemma legendreSym_finset_prod {k : ℕ} (p : ℕ) [Fact p.Prime]
    (d : Fin k → ℤ) (S : Finset (Fin k)) :
    legendreSym p (∏ j ∈ S, d j) = ∏ j ∈ S, legendreSym p (d j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, legendreSym.mul, ih]

private lemma prime_not_dvd_finset_prod {k : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (d : Fin k → ℤ) (hd : ∀ j, ¬ ((p : ℤ) ∣ d j)) (S : Finset (Fin k)) :
    ¬ ((p : ℤ) ∣ ∏ j ∈ S, d j) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro h
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact hd a h1
    · exact ih h2

private lemma walsh_hadamard_single {k : ℕ} (d ε : Fin k → ℤ) (p : ℕ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hp : Nat.Prime p) (hd : ∀ j, ¬ ((p : ℤ) ∣ d j)) :
    ∑ S : Finset (Fin k),
      (∏ j ∈ S, ε j) * (2 * (quadSplitCount (∏ j ∈ S, d j) p : ℤ) - 3) =
    if ∀ j, quadCharSign (d j) p = ε j then (2 : ℤ) ^ k else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ S : Finset (Fin k),
      (∏ j ∈ S, ε j) * (2 * (quadSplitCount (∏ j ∈ S, d j) p : ℤ) - 3) =
      ∏ j ∈ S, (ε j * quadCharSign (d j) p) := by
    intro S
    rw [two_mul_quadSplitCount_sub_three,
        ← legendreSym_eq_quadCharSign p _ (prime_not_dvd_finset_prod p hp d hd S),
        legendreSym_finset_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [legendreSym_eq_quadCharSign p (d j) (hd j)]
  simp_rw [hterm]
  have hprod : ∑ S : Finset (Fin k), ∏ j ∈ S, (ε j * quadCharSign (d j) p) =
      ∏ j : Fin k, (1 + ε j * quadCharSign (d j) p) := by
    have h := Finset.prod_add (fun j : Fin k => ε j * quadCharSign (d j) p)
      (fun _ : Fin k => (1 : ℤ)) Finset.univ
    have hcomm : ∏ j : Fin k, (1 + ε j * quadCharSign (d j) p) =
        ∏ j : Fin k, (ε j * quadCharSign (d j) p + 1) :=
      Finset.prod_congr rfl fun j _ => add_comm _ _
    rw [hcomm, h, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp
  rw [hprod]
  by_cases hall : ∀ j, quadCharSign (d j) p = ε j
  · rw [if_pos hall]
    have h2 : ∀ j : Fin k, (1 : ℤ) + ε j * quadCharSign (d j) p = 2 := by
      intro j
      rw [hall j]
      rcases hε j with h1 | h1 <;> rw [h1] <;> ring
    simp [h2]
  · rw [if_neg hall]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have hq : quadCharSign (d j₀) p = 1 ∨ quadCharSign (d j₀) p = -1 := by
      unfold quadCharSign; split_ifs <;> simp
    rcases hε j₀ with h1 | h1 <;> rcases hq with h2 | h2 <;> simp [h1, h2] at hj₀ ⊢

private lemma part3a (k : ℕ) (d ε : Fin k → ℤ) (L : List ℕ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hL : ∀ p ∈ L, Nat.Prime p ∧ ∀ j, ¬ ((p : ℤ) ∣ d j)) :
    (2 : ℤ) ^ k * ((L.filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length : ℤ) =
      ∑ S : Finset (Fin k),
        (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) L : ℤ) - 3 * (omegaQ L : ℤ)) := by
  induction L with
  | nil => simp [omegaQ, omegaQuad]
  | cons p tl ih =>
    obtain ⟨hp, hd⟩ := hL p (by simp)
    have htl := ih (fun q hq => hL q (by simp [hq]))
    have hsingle := walsh_hadamard_single d ε p hε hp hd
    have hsplit : ∑ S : Finset (Fin k),
          (∏ j ∈ S, ε j) *
            (2 * (omegaQuad (∏ j ∈ S, d j) (p :: tl) : ℤ) - 3 * (omegaQ (p :: tl) : ℤ)) =
        (∑ S : Finset (Fin k),
          (∏ j ∈ S, ε j) * (2 * (quadSplitCount (∏ j ∈ S, d j) p : ℤ) - 3)) +
        (∑ S : Finset (Fin k),
          (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) tl : ℤ) - 3 * (omegaQ tl : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [omegaQuad, omegaQ, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, hsingle, ← htl]
    simp only [List.filter_cons]
    by_cases hcond : ∀ j, quadCharSign (d j) p = ε j
    · rw [if_pos hcond, if_pos (by simp [hcond])]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · rw [if_neg hcond, if_neg (by simp [hcond])]
      ring

private lemma part3b (p ℓ : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hℓ : Nat.Prime ℓ) (hℓ2 : ℓ ≠ 2) (hne : p ≠ ℓ) :
    quadSplitCount (primeDisc ℓ) p = 2 ↔ isQuadResMod (p : ℤ) ℓ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hp_ndvd_l : ¬ ((p : ℤ) ∣ (ℓ : ℤ)) := by
    intro h
    have h1 : p ∣ ℓ := Int.ofNat_dvd.mp h
    rcases hℓ.eq_one_or_self_of_dvd p h1 with h2 | h2
    · exact hp.ne_one h2
    · exact hne h2
  have hl_ndvd_p : ¬ ((ℓ : ℤ) ∣ (p : ℤ)) := by
    intro h
    have h1 : ℓ ∣ p := Int.ofNat_dvd.mp h
    rcases hp.eq_one_or_self_of_dvd ℓ h1 with h2 | h2
    · exact hℓ.ne_one h2
    · exact hne h2.symm
  have hp_ndvd_disc : ¬ ((p : ℤ) ∣ primeDisc ℓ) := by
    intro h
    unfold primeDisc at h
    have hunit : IsUnit ((-1 : ℤ) ^ (ℓ / 2)) := IsUnit.pow _ isUnit_one.neg
    have h2 : (p : ℤ) ∣ (ℓ : ℤ) := (hunit.dvd_mul_left).mp h
    exact hp_ndvd_l h2
  have hleg_pow : ∀ (a : ℤ) (m : ℕ), legendreSym p (a ^ m) = (legendreSym p a) ^ m := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]
  have hqr_eq : legendreSym p (primeDisc ℓ) = legendreSym ℓ (p : ℤ) := by
    unfold primeDisc
    rw [legendreSym.mul, hleg_pow, legendreSym.at_neg_one hp2]
    have hchi4 : ZMod.χ₄ (p : ZMod 4) = (-1 : ℤ) ^ (p / 2) := by
      have hp4 : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by rw [← ZMod.natCast_mod]
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
        rcases odd_prime_mod_eight p hp hp2 with h | h | h | h <;> omega
      rw [hp4]
      rcases hmod with h | h
      · have heven : Even (p / 2) := by rw [Nat.even_iff]; omega
        rw [h, heven.neg_one_pow]; decide
      · have hodd : Odd (p / 2) := by rw [Nat.odd_iff]; omega
        rw [h, hodd.neg_one_pow]; decide
    rw [hchi4, ← pow_mul]
    have hrec := legendreSym.quadratic_reciprocity hp2 hℓ2 hne
    have hsq : legendreSym p (ℓ : ℤ) * legendreSym p (ℓ : ℤ) = 1 := by
      rw [legendreSym_eq_quadCharSign p (ℓ : ℤ) hp_ndvd_l]
      unfold quadCharSign; split_ifs <;> norm_num
    calc (-1 : ℤ) ^ (p / 2 * (ℓ / 2)) * legendreSym p (ℓ : ℤ)
        = (legendreSym ℓ (p : ℤ) * legendreSym p (ℓ : ℤ)) * legendreSym p (ℓ : ℤ) := by rw [← hrec]
      _ = legendreSym ℓ (p : ℤ) * (legendreSym p (ℓ : ℤ) * legendreSym p (ℓ : ℤ)) := by ring
      _ = legendreSym ℓ (p : ℤ) := by rw [hsq, mul_one]
  have h1 := legendreSym_eq_quadCharSign p (primeDisc ℓ) hp_ndvd_disc
  have h2 := legendreSym_eq_quadCharSign ℓ (p : ℤ) hl_ndvd_p
  rw [hqr_eq, h2] at h1
  unfold quadCharSign at h1
  unfold quadSplitCount
  by_cases ha : isQuadResMod (primeDisc ℓ) p <;> by_cases hb : isQuadResMod (p : ℤ) ℓ <;>
    simp [ha, hb] at h1 ⊢

/-! ### Part 4: Semiprime separation & square-root GCD factorization -/

private lemma exists_non_square_zmod (q : ℕ) (hq : Nat.Prime q) (hq2 : q ≠ 2) :
    ∃ r : ZMod q, r ≠ 0 ∧ ¬ IsSquare r := by
  have : Fact q.Prime := ⟨hq⟩
  have hpos : 0 < q := hq.pos
  have : NeZero q := ⟨Nat.ne_of_gt hpos⟩
  let nz : Finset (ZMod q) := Finset.univ.erase 0
  let sqImg : Finset (ZMod q) := nz.image (fun x => x * x)
  have hne : (1 : ZMod q) ≠ (-1 : ZMod q) := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ q := hq.two_le
    omega
  have h1mem : (1 : ZMod q) ∈ nz := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have hm1mem : (-1 : ZMod q) ∈ nz :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
  have hlt : sqImg.card < nz.card := by
    have hsub : sqImg ⊆ (nz.erase (-1)).image (fun x => x * x) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      by_cases hxm1 : x = -1
      · refine Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨hne, h1mem⟩, ?_⟩
        rw [hxm1]; ring
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxm1, hx⟩, rfl⟩
    calc sqImg.card
        ≤ ((nz.erase (-1)).image (fun x => x * x)).card := Finset.card_le_card hsub
      _ ≤ (nz.erase (-1)).card := Finset.card_image_le
      _ < nz.card := Finset.card_erase_lt_of_mem hm1mem
  have hsub_nz : sqImg ⊆ nz := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    exact mul_ne_zero (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hx).1
  obtain ⟨r, hr_nz, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨r, (Finset.mem_erase.mp hr_nz).1, ?_⟩
  rintro ⟨x, hx⟩
  apply hr_not
  refine Finset.mem_image.mpr ⟨x, ?_, hx.symm⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
  intro hx0
  rw [hx0, mul_zero] at hx
  exact (Finset.mem_erase.mp hr_nz).1 hx

private lemma part4a (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hq2 : q ≠ 2) (hne : p ≠ q) :
    ∃ d : ℤ, ¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ omegaQuad d [p, q] = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one] at h
    simpa using h
  obtain ⟨r, hr0, hrns⟩ := exists_non_square_zmod q hq hq2
  let d : ℤ := (r.val : ℤ) * ((p : ℤ) * Nat.gcdA p q) + (q : ℤ) * Nat.gcdB p q
  have hd_mod_p : (d : ZMod p) = 1 := by
    have h1 : (q : ZMod p) * (Nat.gcdB p q : ZMod p) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod p) hbez
      simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, zero_add] at h
      exact h.symm
    dsimp only [d]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, mul_zero, zero_add]
    exact h1
  have hd_mod_q : (d : ZMod q) = r := by
    have h1 : (p : ZMod q) * (Nat.gcdA p q : ZMod q) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod q) hbez
      simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero] at h
      exact h.symm
    have hpos : 0 < q := hq.pos
    have : NeZero q := ⟨Nat.ne_of_gt hpos⟩
    dsimp only [d]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [h1, mul_one]
  have hp_ndvd : ¬ ((p : ℤ) ∣ d) := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr h
    rw [hd_mod_p] at hz
    exact one_ne_zero hz
  have hq_ndvd : ¬ ((q : ℤ) ∣ d) := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mpr h
    rw [hd_mod_q] at hz
    exact hr0 hz
  have hqr_p : isQuadResMod d p := by
    rw [isQuadResMod_iff_isSquare, hd_mod_p]
    exact ⟨1, by ring⟩
  have hqr_q : ¬ isQuadResMod d q := by
    rw [isQuadResMod_iff_isSquare, hd_mod_q]
    exact hrns
  refine ⟨d, hp_ndvd, hq_ndvd, ?_⟩
  simp only [omegaQuad, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    quadSplitCount, if_pos hqr_p, if_neg hqr_q]

private lemma part4b (p q : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hne : p ≠ q)
    (a : ℤ) (hpa : ¬ ((p : ℤ) ∣ a)) (hqa : ¬ ((q : ℤ) ∣ a))
    (h4 : omegaQuad a [p, q] = 4) :
    ∃ x y : ℤ,
      ((p * q : ℕ) : ℤ) ∣ (x * x - a) ∧
      ((p * q : ℕ) : ℤ) ∣ (y * y - a) ∧
      ¬ (((p * q : ℕ) : ℤ) ∣ (x - y)) ∧
      ¬ (((p * q : ℕ) : ℤ) ∣ (x + y)) ∧
      Int.gcd (x - y) ((p * q : ℕ) : ℤ) = p ∧
      Int.gcd (x + y) ((p * q : ℕ) : ℤ) = q := by
  have hqr_p : isQuadResMod a p := by
    by_contra h
    simp only [omegaQuad, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      quadSplitCount, if_neg h] at h4
    split_ifs at h4 <;> omega
  have hqr_q : isQuadResMod a q := by
    by_contra h
    simp only [omegaQuad, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      quadSplitCount, if_pos hqr_p, if_neg h] at h4
    omega
  rcases hqr_p with ⟨xp, hxp⟩
  rcases hqr_q with ⟨xq, hxq⟩
  have hxp_dvd : (p : ℤ) ∣ (xp.val : ℤ) * (xp.val : ℤ) - a := Int.dvd_of_emod_eq_zero hxp
  have hxq_dvd : (q : ℤ) ∣ (xq.val : ℤ) * (xq.val : ℤ) - a := Int.dvd_of_emod_eq_zero hxq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one] at h
    simpa using h
  let u : ℤ := Nat.gcdA p q
  let v : ℤ := Nat.gcdB p q
  let x : ℤ := (xq.val : ℤ) * ((p : ℤ) * u) + (xp.val : ℤ) * ((q : ℤ) * v)
  let y : ℤ := -(xq.val : ℤ) * ((p : ℤ) * u) + (xp.val : ℤ) * ((q : ℤ) * v)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hp_ndvd_xp : ¬ ((p : ℤ) ∣ (xp.val : ℤ)) := by
    intro h
    have h1 : (p : ℤ) ∣ (xp.val : ℤ) * (xp.val : ℤ) := dvd_mul_of_dvd_left h _
    have h2 : (p : ℤ) ∣ a := by
      have := dvd_sub h1 hxp_dvd
      simpa using this
    exact hpa h2
  have hq_ndvd_xq : ¬ ((q : ℤ) ∣ (xq.val : ℤ)) := by
    intro h
    have h1 : (q : ℤ) ∣ (xq.val : ℤ) * (xq.val : ℤ) := dvd_mul_of_dvd_left h _
    have h2 : (q : ℤ) ∣ a := by
      have := dvd_sub h1 hxq_dvd
      simpa using this
    exact hqa h2
  have hxp_sub : (p : ℤ) ∣ (x - (xp.val : ℤ)) := by
    have heq : x - (xp.val : ℤ) = (p : ℤ) * (u * ((xq.val : ℤ) - (xp.val : ℤ))) := by
      dsimp only [x, u, v]
      linear_combination -(xp.val : ℤ) * hbez
    rw [heq]; exact dvd_mul_right _ _
  have hxq_sub : (q : ℤ) ∣ (x - (xq.val : ℤ)) := by
    have heq : x - (xq.val : ℤ) = (q : ℤ) * (v * ((xp.val : ℤ) - (xq.val : ℤ))) := by
      dsimp only [x, u, v]
      linear_combination -(xq.val : ℤ) * hbez
    rw [heq]; exact dvd_mul_right _ _
  have hyp_sub : (p : ℤ) ∣ (y - (xp.val : ℤ)) := by
    have heq : y - (xp.val : ℤ) = (p : ℤ) * (u * (-(xq.val : ℤ) - (xp.val : ℤ))) := by
      dsimp only [y, u, v]
      linear_combination -(xp.val : ℤ) * hbez
    rw [heq]; exact dvd_mul_right _ _
  have hyq_sub : (q : ℤ) ∣ (y + (xq.val : ℤ)) := by
    have heq : y + (xq.val : ℤ) = (q : ℤ) * (v * ((xp.val : ℤ) + (xq.val : ℤ))) := by
      dsimp only [y, u, v]
      linear_combination (xq.val : ℤ) * hbez
    rw [heq]; exact dvd_mul_right _ _
  have hx_sq : ((p * q : ℕ) : ℤ) ∣ (x * x - a) := by
    have h1 : (p : ℤ) ∣ (x * x - a) := by
      have hsq : (p : ℤ) ∣ (x * x - (xp.val : ℤ) * (xp.val : ℤ)) := by
        rw [show x * x - (xp.val : ℤ) * (xp.val : ℤ) = (x - (xp.val : ℤ)) * (x + (xp.val : ℤ)) by ring]
        exact dvd_mul_of_dvd_left hxp_sub _
      have := dvd_add hsq hxp_dvd
      simpa [sub_add_sub_cancel] using this
    have h2 : (q : ℤ) ∣ (x * x - a) := by
      have hsq : (q : ℤ) ∣ (x * x - (xq.val : ℤ) * (xq.val : ℤ)) := by
        rw [show x * x - (xq.val : ℤ) * (xq.val : ℤ) = (x - (xq.val : ℤ)) * (x + (xq.val : ℤ)) by ring]
        exact dvd_mul_of_dvd_left hxq_sub _
      have := dvd_add hsq hxq_dvd
      simpa [sub_add_sub_cancel] using this
    rw [Nat.cast_mul]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop.gcd_eq_one)).mul_dvd h1 h2
  have hy_sq : ((p * q : ℕ) : ℤ) ∣ (y * y - a) := by
    have h1 : (p : ℤ) ∣ (y * y - a) := by
      have hsq : (p : ℤ) ∣ (y * y - (xp.val : ℤ) * (xp.val : ℤ)) := by
        rw [show y * y - (xp.val : ℤ) * (xp.val : ℤ) = (y - (xp.val : ℤ)) * (y + (xp.val : ℤ)) by ring]
        exact dvd_mul_of_dvd_left hyp_sub _
      have := dvd_add hsq hxp_dvd
      simpa [sub_add_sub_cancel] using this
    have h2 : (q : ℤ) ∣ (y * y - a) := by
      have hsq : (q : ℤ) ∣ (y * y - (xq.val : ℤ) * (xq.val : ℤ)) := by
        rw [show y * y - (xq.val : ℤ) * (xq.val : ℤ) = (y + (xq.val : ℤ)) * (y - (xq.val : ℤ)) by ring]
        exact dvd_mul_of_dvd_left hyq_sub _
      have := dvd_add hsq hxq_dvd
      simpa [sub_add_sub_cancel] using this
    rw [Nat.cast_mul]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop.gcd_eq_one)).mul_dvd h1 h2
  have hxy_sub_p : (p : ℤ) ∣ (x - y) := by
    have heq : x - y = (p : ℤ) * (2 * (xq.val : ℤ) * u) := by dsimp only [x, y]; ring
    rw [heq]; exact dvd_mul_right _ _
  have hxy_sub_not_q : ¬ ((q : ℤ) ∣ (x - y)) := by
    intro h
    have h1 : (q : ℤ) ∣ (2 * (xq.val : ℤ)) := by
      have heq : 2 * (xq.val : ℤ) = (x - y) + (q : ℤ) * (2 * (xq.val : ℤ) * v) := by
        dsimp only [x, y, u, v]
        linear_combination 2 * (xq.val : ℤ) * hbez
      rw [heq]
      exact dvd_add h (dvd_mul_right _ _)
    rcases hqZ.dvd_or_dvd h1 with h2 | h2
    · have hle : q ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
      have hge : 2 ≤ q := hq.two_le
      omega
    · exact hq_ndvd_xq h2
  have hxy_add_q : (q : ℤ) ∣ (x + y) := by
    have heq : x + y = (q : ℤ) * (2 * (xp.val : ℤ) * v) := by dsimp only [x, y]; ring
    rw [heq]; exact dvd_mul_right _ _
  have hxy_add_not_p : ¬ ((p : ℤ) ∣ (x + y)) := by
    intro h
    have h1 : (p : ℤ) ∣ (2 * (xp.val : ℤ)) := by
      have heq : 2 * (xp.val : ℤ) = (x + y) + (p : ℤ) * (2 * (xp.val : ℤ) * u) := by
        dsimp only [x, y, u, v]
        linear_combination 2 * (xp.val : ℤ) * hbez
      rw [heq]
      exact dvd_add h (dvd_mul_right _ _)
    rcases hpZ.dvd_or_dvd h1 with h2 | h2
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
      have hge : 2 ≤ p := hp.two_le
      omega
    · exact hp_ndvd_xp h2
  have hgcd_sub : Int.gcd (x - y) ((p * q : ℕ) : ℤ) = p := by
    have hd1 : p ∣ Int.gcd (x - y) ((p * q : ℕ) : ℤ) :=
      Int.dvd_gcd hxy_sub_p (by rw [Nat.cast_mul]; exact dvd_mul_right _ _)
    have hd2 : Int.gcd (x - y) ((p * q : ℕ) : ℤ) ∣ p * q := by
      have h := Int.gcd_dvd_right (x - y) ((p * q : ℕ) : ℤ)
      exact Int.ofNat_dvd.mp h
    have hnq : ¬ (q ∣ Int.gcd (x - y) ((p * q : ℕ) : ℤ)) := by
      intro hq_g
      have h1 : (q : ℤ) ∣ (x - y) := dvd_trans (Int.ofNat_dvd.mpr hq_g) (Int.gcd_dvd_left _ _)
      exact hxy_sub_not_q h1
    rcases hd1 with ⟨k, hk⟩
    rw [hk] at hd2 hnq
    have hk_dvd : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd2
    rcases hq.eq_one_or_self_of_dvd k hk_dvd with hk1 | hkq
    · rw [hk, hk1, mul_one]
    · exfalso; apply hnq; rw [hkq]; exact dvd_mul_left q p
  have hgcd_add : Int.gcd (x + y) ((p * q : ℕ) : ℤ) = q := by
    have hd1 : q ∣ Int.gcd (x + y) ((p * q : ℕ) : ℤ) :=
      Int.dvd_gcd hxy_add_q (by rw [Nat.cast_mul]; exact dvd_mul_left _ _)
    have hd2 : Int.gcd (x + y) ((p * q : ℕ) : ℤ) ∣ p * q := by
      have h := Int.gcd_dvd_right (x + y) ((p * q : ℕ) : ℤ)
      exact Int.ofNat_dvd.mp h
    have hnp : ¬ (p ∣ Int.gcd (x + y) ((p * q : ℕ) : ℤ)) := by
      intro hp_g
      have h1 : (p : ℤ) ∣ (x + y) := dvd_trans (Int.ofNat_dvd.mpr hp_g) (Int.gcd_dvd_left _ _)
      exact hxy_add_not_p h1
    rcases hd1 with ⟨k, hk⟩
    rw [hk] at hd2 hnp
    have hk_dvd : k ∣ p := by
      rw [mul_comm p q] at hd2
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hd2
    rcases hp.eq_one_or_self_of_dvd k hk_dvd with hk1 | hkp
    · rw [hk, hk1, mul_one]
    · exfalso; apply hnp; rw [hkp]; exact dvd_mul_left p q
  refine ⟨x, y, hx_sq, hy_sq, ?_, ?_, hgcd_sub, hgcd_add⟩
  · intro h
    apply hxy_sub_not_q
    rw [Nat.cast_mul] at h
    exact dvd_trans (dvd_mul_left (q : ℤ) (p : ℤ)) h
  · intro h
    apply hxy_add_not_p
    rw [Nat.cast_mul] at h
    exact dvd_trans (dvd_mul_right (p : ℤ) (q : ℤ)) h

end OMA.S_mo_486496_Proof

theorem OMA.solution : type_of% @OMA.S_mo_486496.main :=
  ⟨OMA.S_mo_486496_Proof.part1,
   OMA.S_mo_486496_Proof.part2,
   ⟨OMA.S_mo_486496_Proof.part3a, OMA.S_mo_486496_Proof.part3b⟩,
   fun p q hp hp2 hq hq2 hne =>
     ⟨OMA.S_mo_486496_Proof.part4a p q hp hq hq2 hne,
      OMA.S_mo_486496_Proof.part4b p q hp hp2 hq hq2 hne⟩⟩
