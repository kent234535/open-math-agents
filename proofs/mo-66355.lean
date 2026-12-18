import OMAStatements.S_mo_66355
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_66355

namespace OMA.P_mo_66355

/-! ### Constructive finite-sum and finite-product helpers -/

private lemma sum_two {n : ℕ} (f : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b)
    (h0 : ∀ i, i ≠ a → i ≠ b → f i = 0) :
    ∑ i : Fin n, f i = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hzero : ∑ i ∈ (Finset.univ.erase a).erase b, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact h0 i hi.2.1 hi.1
  rw [hzero, add_zero]

private lemma sum_three {n : ℕ} (f : Fin n → ℤ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) :
    ∑ i : Fin n, f i = f a + f b + f c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase _ _ hc]
  have hzero : ∑ i ∈ ((Finset.univ.erase a).erase b).erase c, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact h0 i hi.2.2.1 hi.2.1 hi.1
  rw [hzero, add_zero, add_assoc]

private lemma sum_four {n : ℕ} (f : Fin n → ℤ) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0 : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → f i = 0) :
    ∑ i : Fin n, f i = f a + f b + f c + f d := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase _ _ hc]
  have hd : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨hcd.symm,
      Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ hd]
  have hzero : ∑ i ∈ (((Finset.univ.erase a).erase b).erase c).erase d, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact h0 i hi.2.2.2.1 hi.2.2.1 hi.2.1 hi.1
  rw [hzero, add_zero]
  ring

private lemma sum_nat_after_two {n : ℕ} (f : Fin n → ℕ) (a b : Fin n) (hab : a ≠ b) (v : ℕ)
    (hmid : ∀ i, i ≠ a → i ≠ b → f i = v) :
    ∑ i : Fin n, f i = f a + f b + (n - 2) * v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hconst : ∑ i ∈ (Finset.univ.erase a).erase b, f i =
      ∑ _i ∈ (Finset.univ.erase a).erase b, v := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact hmid i hi.2.1 hi.1
  rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub]
  ring

private lemma sum_nat_after_four {n : ℕ} (f : Fin n → ℕ) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (v : ℕ) (hmid : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → f i = v) :
    ∑ i : Fin n, f i = f a + f b + f c + f d + (n - 4) * v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase _ _ hc]
  have hd : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨hcd.symm,
      Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ hd]
  have hconst : ∑ i ∈ (((Finset.univ.erase a).erase b).erase c).erase d, f i =
      ∑ _i ∈ (((Finset.univ.erase a).erase b).erase c).erase d, v := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact hmid i hi.2.2.2.1 hi.2.2.1 hi.2.1 hi.1
  rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hd,
    Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
  ring

private lemma prod_rat_after_two {n : ℕ} (f : Fin n → ℚ) (a b : Fin n) (hab : a ≠ b) (v : ℚ)
    (hmid : ∀ i, i ≠ a → i ≠ b → f i = v) :
    ∏ i : Fin n, f i = f a * f b * v ^ (n - 2) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb]
  have hconst : ∏ i ∈ (Finset.univ.erase a).erase b, f i =
      ∏ _i ∈ (Finset.univ.erase a).erase b, v := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact hmid i hi.2.1 hi.1
  rw [hconst, Finset.prod_const, Finset.card_erase_of_mem hb,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub]
  ring

private lemma prod_rat_after_three {n : ℕ} (f : Fin n → ℚ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : ℚ)
    (hmid : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = v) :
    ∏ i : Fin n, f i = f a * f b * f c * v ^ (n - 3) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.mul_prod_erase _ _ hc]
  have hconst : ∏ i ∈ ((Finset.univ.erase a).erase b).erase c, f i =
      ∏ _i ∈ ((Finset.univ.erase a).erase b).erase c, v := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact hmid i hi.2.2.1 hi.2.1 hi.1
  rw [hconst, Finset.prod_const, Finset.card_erase_of_mem hc,
    Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.sub_sub]
  ring

private lemma prod_rat_after_four {n : ℕ} (f : Fin n → ℚ) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (v : ℚ) (hmid : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → f i = v) :
    ∏ i : Fin n, f i = f a * f b * f c * f d * v ^ (n - 4) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.mul_prod_erase _ _ hc]
  have hd : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨hcd.symm,
      Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩
  rw [← Finset.mul_prod_erase _ _ hd]
  have hconst : ∏ i ∈ (((Finset.univ.erase a).erase b).erase c).erase d, f i =
      ∏ _i ∈ (((Finset.univ.erase a).erase b).erase c).erase d, v := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact hmid i hi.2.2.2.1 hi.2.2.1 hi.2.1 hi.1
  rw [hconst, Finset.prod_const, Finset.card_erase_of_mem hd,
    Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
  ring

private lemma gcd_eq_one_of_one {n : ℕ} {ks : Fin n → ℕ} (i₀ : Fin n) (h1 : ks i₀ = 1) :
    ∀ g : ℕ, (∀ i, g ∣ ks i) → g = 1 := by
  intro g hg
  have h := hg i₀
  rw [h1] at h
  exact Nat.eq_one_of_dvd_one h

/-! ### Untwisted `A_m^(1)` (`m ≥ 2`) -/

private lemma cartanA_1_data (m : ℕ) (hm : 2 ≤ m) :
    isAffineCartanData (cartanA_1 m) (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, ?_, ?_, ⟨⟨0, by omega⟩, rfl⟩, ?_, ?_, ?_, gcd_eq_one_of_one ⟨0, by omega⟩ rfl⟩
  · intro i; simp [cartanA_1]
  · intro i j hij; simp only [cartanA_1, hij, ↓reduceIte]; split_ifs <;> omega
  · intro _; exact ⟨by norm_num, le_rfl⟩
  · intro i j
    simp only [one_mul, cartanA_1]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      have hiff : (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val = m) ∨ (i.val = m ∧ j.val = 0)) ↔
          (j.val + 1 = i.val ∨ i.val + 1 = j.val ∨
          (j.val = 0 ∧ i.val = m) ∨ (j.val = m ∧ i.val = 0)) := by tauto
      simp only [hiff]
  · intro _; exact Nat.zero_lt_one
  · intro j
    let p : Fin (m + 1) := if hj : j.val = 0 then ⟨m, by omega⟩ else ⟨j.val - 1, by omega⟩
    let q : Fin (m + 1) := if hj : j.val = m then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hjp : j ≠ p := by
      intro h; have hv := congr_arg Fin.val h; dsimp [p] at hv; split_ifs at hv <;> dsimp at hv <;> omega
    have hjq : j ≠ q := by
      intro h; have hv := congr_arg Fin.val h; dsimp [q] at hv; split_ifs at hv <;> dsimp at hv <;> omega
    have hpq : p ≠ q := by
      intro h; have hv := congr_arg Fin.val h; dsimp [p, q] at hv; split_ifs at hv <;> dsimp at hv <;> omega
    rw [sum_three _ j p q hjp hjq hpq]
    · have hjj : cartanA_1 m j j = 2 := by simp [cartanA_1]
      have hpj : cartanA_1 m p j = -1 := by
        simp only [cartanA_1, hjp.symm, ↓reduceIte]
        rw [if_pos]; dsimp [p]; split_ifs <;> dsimp <;> omega
      have hqj : cartanA_1 m q j = -1 := by
        simp only [cartanA_1, hjq.symm, ↓reduceIte]
        rw [if_pos]; dsimp [q]; split_ifs <;> dsimp <;> omega
      simp only [Nat.cast_one, one_mul, hjj, hpj, hqj]
      norm_num
    · intro i hij hip hiq
      simp only [Nat.cast_one, one_mul, cartanA_1, hij, ↓reduceIte]
      rw [if_neg]
      intro h
      rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply hip; ext; dsimp [p]; split_ifs <;> dsimp <;> omega
      · apply hiq; ext; dsimp [q]; split_ifs <;> dsimp <;> omega
      · apply hiq; ext; dsimp [q]; split_ifs; dsimp; omega
      · apply hip; ext; dsimp [p]; split_ifs; dsimp; omega

/-! ### Pair 1: `A₂^(1)` vs `A₂^(2)` (`L = 2`) -/

private lemma pair_A2 :
    ∃ (du : Fin 3 → ℚ) (ksu : Fin 3 → ℕ) (dt : Fin 2 → ℚ) (kst : Fin 2 → ℕ),
      isAffineCartanData (cartanA_1 2) du ksu ∧ isAffineCartanData cartanA2_2 dt kst ∧
      kst 0 = 2 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 3 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1 := by
  refine ⟨fun _ => 1, fun _ => 1, ![1, 1 / 4], ![2, 1], cartanA_1_data 2 le_rfl, ?_,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨0, rfl⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, gcd_eq_one_of_one 1 rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### Pair 2: `A_{2r}^(1)` vs `A_{2r}^(2)` for all `r ≥ 2` (`L = 2`) -/

private lemma cartanA2r_2_val {r : ℕ} (hr : 2 ≤ r) (i j : Fin (r + 1)) :
    (i = j → cartanA2r_2 r i j = 2) ∧
    (i.val = 0 ∧ j.val = 1 → cartanA2r_2 r i j = -1) ∧
    (i.val = 1 ∧ j.val = 0 → cartanA2r_2 r i j = -2) ∧
    (i.val + 1 = r ∧ j.val = r → cartanA2r_2 r i j = -1) ∧
    (i.val = r ∧ j.val + 1 = r → cartanA2r_2 r i j = -2) ∧
    (i ≠ j → ¬(i.val = 0 ∧ j.val = 1) → ¬(i.val = 1 ∧ j.val = 0) →
      ¬(i.val + 1 = r ∧ j.val = r) → ¬(i.val = r ∧ j.val + 1 = r) →
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) → cartanA2r_2 r i j = -1) ∧
    (i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) → cartanA2r_2 r i j = 0) := by
  refine ⟨fun h => by simp [cartanA2r_2, h], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; unfold cartanA2r_2; rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_pos ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩; unfold cartanA2r_2
    rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩; unfold cartanA2r_2
    rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩; unfold cartanA2r_2
    rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · intro hne h1 h2 h3 h4 hadj; unfold cartanA2r_2
    rw [if_neg hne, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos hadj]
  · intro hne hnadj; unfold cartanA2r_2
    rw [if_neg hne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hnadj]

private lemma pair_A2r (r : ℕ) (hr : 2 ≤ r) :
    ∃ (du : Fin (2 * r + 1) → ℚ) (ksu : Fin (2 * r + 1) → ℕ)
      (dt : Fin (r + 1) → ℚ) (kst : Fin (r + 1) → ℕ),
      isAffineCartanData (cartanA_1 (2 * r)) du ksu ∧
      isAffineCartanData (cartanA2r_2 r) dt kst ∧
      kst 0 = 2 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 2 * r + 1 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1 := by
  let dt : Fin (r + 1) → ℚ := fun i =>
    if i.val = 0 then 1 else if i.val = r then 1 / 4 else 1 / 2
  let kst : Fin (r + 1) → ℕ := fun i => if i.val = r then 1 else 2
  refine ⟨fun _ => 1, fun _ => 1, dt, kst, cartanA_1_data (2 * r) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ⟨⟨0, by omega⟩, by simp [dt]⟩, ?_, ?_, ?_,
      gcd_eq_one_of_one ⟨r, by omega⟩ (by simp [kst])⟩
    · intro i; simp [cartanA2r_2]
    · intro i j hij; simp only [cartanA2r_2, hij, ↓reduceIte]; split_ifs <;> omega
    · intro i; dsimp [dt]; split_ifs <;> norm_num
    · intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · by_cases h01 : i.val = 0 ∧ j.val = 1
          · rw [(cartanA2r_2_val hr i j).2.1 h01, (cartanA2r_2_val hr j i).2.2.1 ⟨h01.2, h01.1⟩]
            simp only [dt, h01.1, h01.2, ↓reduceIte]; rw [if_neg (by omega), if_neg (by omega)]; norm_num
          · by_cases h10 : i.val = 1 ∧ j.val = 0
            · rw [(cartanA2r_2_val hr i j).2.2.1 h10, (cartanA2r_2_val hr j i).2.1 ⟨h10.2, h10.1⟩]
              simp only [dt, h10.1, h10.2, ↓reduceIte]; rw [if_neg (by omega), if_neg (by omega)]; norm_num
            · by_cases hrr : i.val + 1 = r ∧ j.val = r
              · rw [(cartanA2r_2_val hr i j).2.2.2.1 hrr, (cartanA2r_2_val hr j i).2.2.2.2.1 ⟨hrr.2, hrr.1⟩]
                simp only [dt, hrr.2, ↓reduceIte]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
              · by_cases hrr' : i.val = r ∧ j.val + 1 = r
                · rw [(cartanA2r_2_val hr i j).2.2.2.2.1 hrr', (cartanA2r_2_val hr j i).2.2.2.1 ⟨hrr'.2, hrr'.1⟩]
                  simp only [dt, hrr'.1, ↓reduceIte]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
                · rw [(cartanA2r_2_val hr i j).2.2.2.2.2.1 hij h01 h10 hrr hrr' hadj,
                      (cartanA2r_2_val hr j i).2.2.2.2.2.1 (Ne.symm hij) (by omega) (by omega) (by omega) (by omega) (by omega)]
                  simp only [dt]
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · rw [(cartanA2r_2_val hr i j).2.2.2.2.2.2 hij hadj,
              (cartanA2r_2_val hr j i).2.2.2.2.2.2 (Ne.symm hij) (by omega)]
          simp
    · intro i; dsimp [kst]; split_ifs <;> omega
    · intro j
      by_cases hj0 : j.val = 0
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [h0]
        rw [sum_two _ ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
        · have h1 := (cartanA2r_2_val hr ⟨0, by omega⟩ ⟨0, by omega⟩).1 rfl
          have h2 := (cartanA2r_2_val hr ⟨1, by omega⟩ ⟨0, by omega⟩).2.2.1 ⟨rfl, rfl⟩
          rw [h1, h2]; simp only [kst]; rw [if_neg (by omega), if_neg (by omega)]; norm_num
        · intro i hi0 hi1
          have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          rw [(cartanA2r_2_val hr i ⟨0, by omega⟩).2.2.2.2.2.2 hi0 (by omega), mul_zero]
      · by_cases hjr : j.val = r
        · have hrm : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hrm]
          rw [sum_two _ ⟨r, by omega⟩ ⟨r - 1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
          · have h1 := (cartanA2r_2_val hr ⟨r, by omega⟩ ⟨r, by omega⟩).1 rfl
            have h2 := (cartanA2r_2_val hr ⟨r - 1, by omega⟩ ⟨r, by omega⟩).2.2.2.1 ⟨by dsimp; omega, rfl⟩
            rw [h1, h2]; simp only [kst, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
          · intro i hir hirm
            have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
            have hvrm : i.val ≠ r - 1 := fun h => hirm (Fin.ext h)
            rw [(cartanA2r_2_val hr i ⟨r, by omega⟩).2.2.2.2.2.2 hir (by omega), mul_zero]
        · let p : Fin (r + 1) := ⟨j.val - 1, by omega⟩
          let q : Fin (r + 1) := ⟨j.val + 1, by omega⟩
          have hjp : j ≠ p := by intro h; have := congr_arg Fin.val h; dsimp [p] at this; omega
          have hjq : j ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [q] at this; omega
          have hpq : p ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [p, q] at this; omega
          rw [sum_three _ j p q hjp hjq hpq]
          · have hjj : cartanA2r_2 r j j = 2 := (cartanA2r_2_val hr j j).1 rfl
            have hpj : cartanA2r_2 r p j = -1 := by
              by_cases hj1 : j.val = 1
              · exact (cartanA2r_2_val hr p j).2.1 ⟨by dsimp [p]; omega, hj1⟩
              · exact (cartanA2r_2_val hr p j).2.2.2.2.2.1 hjp.symm (by dsimp [p]; omega)
                  (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega)
            have hqj : (kst q : ℤ) * cartanA2r_2 r q j = -2 := by
              by_cases hjrm : j.val + 1 = r
              · have hqval : q.val = r := by dsimp [q]; omega
                have hA := (cartanA2r_2_val hr q j).2.2.2.2.1 ⟨hqval, hjrm⟩
                rw [hA]; simp only [kst, hqval, ↓reduceIte]; norm_num
              · have hqval : q.val ≠ r := by dsimp [q]; omega
                have hA := (cartanA2r_2_val hr q j).2.2.2.2.2.1 hjq.symm (by dsimp [q]; omega)
                  (by dsimp [q]; omega) (by dsimp [q]; omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
                rw [hA]; simp only [kst, hqval, ↓reduceIte]; norm_num
            have hkj : kst j = 2 := by simp only [kst, hjr, ↓reduceIte]
            have hkp : kst p = 2 := by simp only [kst, p]; rw [if_neg (by omega)]
            rw [hjj, hpj, hqj, hkj, hkp]; norm_num
          · intro i hij hip hiq
            have hvp : i.val ≠ j.val - 1 := fun h => hip (Fin.ext h)
            have hvq : i.val ≠ j.val + 1 := fun h => hiq (Fin.ext h)
            rw [(cartanA2r_2_val hr i j).2.2.2.2.2.2 hij (by omega), mul_zero]
  · have h0r : (0 : ℕ) ≠ r := by omega
    simp [kst, h0r]
  · have h1 : dualCoxeter (fun _ : Fin (2 * r + 1) => (1 : ℕ)) = 2 * r + 1 := by simp [dualCoxeter]
    have h2 : dualCoxeter kst = 2 * r + 1 := by
      dsimp [dualCoxeter]
      rw [sum_nat_after_two kst ⟨0, by omega⟩ ⟨r, by omega⟩
        (by intro h; simp only [Fin.mk.injEq] at h; omega) 2]
      · simp only [kst, ↓reduceIte]; rw [if_neg (by omega)]; omega
      · intro i _ hir
        have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
        simp only [kst, hvr, ↓reduceIte]
    rw [h1, h2]
  · simp [dualCoxeter]
  · norm_num [twistRatio]
  · have h0r : (0 : ℕ) ≠ r := by omega
    simp [twistRatio, dt, kst, h0r]
  · have hu : twistProd (fun _ : Fin (2 * r + 1) => (1 : ℚ)) (fun _ => 1) = 1 := by simp [twistProd]
    have ht : twistProd dt kst = 1 := by
      dsimp [twistProd]
      rw [prod_rat_after_two _ ⟨0, by omega⟩ ⟨r, by omega⟩
        (by intro h; simp only [Fin.mk.injEq] at h; omega) 1]
      · simp only [dt, kst, one_pow, mul_one, ↓reduceIte]
        rw [if_neg (by omega), if_neg (by omega)]; norm_num
      · intro i hi0 hir
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
        simp only [dt, kst, hv0, hvr, ↓reduceIte]; norm_num
    rw [hu, ht]
  · simp [twistProd]

/-! ### Pair 3: `A_{2r-1}^(1)` vs `A_{2r-1}^(2)` for all `r ≥ 3` (`L = 2`) -/

private lemma cartanA2rm1_2_val {r : ℕ} (hr : 3 ≤ r) (i j : Fin (r + 1)) :
    (i = j → cartanA2rm1_2 r i j = 2) ∧
    ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) → cartanA2rm1_2 r i j = -1) ∧
    ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) → cartanA2rm1_2 r i j = -1) ∧
    (i.val + 1 = r ∧ j.val = r → cartanA2rm1_2 r i j = -2) ∧
    (i.val = r ∧ j.val + 1 = r → cartanA2rm1_2 r i j = -1) ∧
    (2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val < r ∧ j.val < r ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      cartanA2rm1_2 r i j = -1) := by
  refine ⟨fun h => by simp [cartanA2rm1_2, h], ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold cartanA2rm1_2
    rw [if_neg (by intro heq; have := congr_arg Fin.val heq; omega), if_pos h]
  · intro h; unfold cartanA2rm1_2
    rw [if_neg (by intro heq; have := congr_arg Fin.val heq; omega), if_neg (by omega), if_pos h]
  · intro h; unfold cartanA2rm1_2
    rw [if_neg (by intro heq; have := congr_arg Fin.val heq; omega),
      if_neg (by omega), if_neg (by omega), if_pos h]
  · intro h; unfold cartanA2rm1_2
    rw [if_neg (by intro heq; have := congr_arg Fin.val heq; omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
  · rintro ⟨h1, h2, h3, h4, h5⟩; unfold cartanA2rm1_2
    rw [if_neg (by intro heq; have := congr_arg Fin.val heq; omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos ⟨⟨h1, h2, h3, h4⟩, h5⟩]

private lemma cartanA2rm1_2_zero {r : ℕ} (i j : Fin (r + 1)) (hne : i ≠ j)
    (h1 : ¬((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)))
    (h2 : ¬((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)))
    (h3 : ¬(i.val + 1 = r ∧ j.val = r))
    (h4 : ¬(i.val = r ∧ j.val + 1 = r))
    (h5 : ¬((2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val < r ∧ j.val < r) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))) :
    cartanA2rm1_2 r i j = 0 := by
  unfold cartanA2rm1_2
  rw [if_neg hne, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

private lemma pair_A2rm1 (r : ℕ) (hr : 3 ≤ r) :
    ∃ (du : Fin (2 * r - 1 + 1) → ℚ) (ksu : Fin (2 * r - 1 + 1) → ℕ)
      (dt : Fin (r + 1) → ℚ) (kst : Fin (r + 1) → ℕ),
      isAffineCartanData (cartanA_1 (2 * r - 1)) du ksu ∧
      isAffineCartanData (cartanA2rm1_2 r) dt kst ∧
      kst 0 = 1 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 2 * r ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1 := by
  let dt : Fin (r + 1) → ℚ := fun i => if i.val = r then 1 else 1 / 2
  let kst : Fin (r + 1) → ℕ := fun i => if i.val = 0 ∨ i.val = 1 then 1 else 2
  refine ⟨fun _ => 1, fun _ => 1, dt, kst, cartanA_1_data (2 * r - 1) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ⟨⟨r, by omega⟩, by simp [dt]⟩, ?_, ?_, ?_,
      gcd_eq_one_of_one ⟨0, by omega⟩ (by simp [kst])⟩
    · intro i; simp [cartanA2rm1_2]
    · intro i j hij; simp only [cartanA2rm1_2, hij, ↓reduceIte]; split_ifs <;> omega
    · intro i; dsimp [dt]; split_ifs <;> norm_num
    · intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · by_cases h1 : i.val + 1 = r ∧ j.val = r
        · rw [(cartanA2rm1_2_val hr i j).2.2.2.1 h1, (cartanA2rm1_2_val hr j i).2.2.2.2.1 ⟨h1.2, h1.1⟩]
          simp only [dt, h1.2, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
        · by_cases h2 : i.val = r ∧ j.val + 1 = r
          · rw [(cartanA2rm1_2_val hr i j).2.2.2.2.1 h2, (cartanA2rm1_2_val hr j i).2.2.2.1 ⟨h2.2, h2.1⟩]
            simp only [dt, h2.1, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
          · by_cases h02 : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)
            · rw [(cartanA2rm1_2_val hr i j).2.1 h02, (cartanA2rm1_2_val hr j i).2.1 (by omega)]
              simp only [dt]; rw [if_neg (by omega), if_neg (by omega)]
            · by_cases h12 : (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)
              · rw [(cartanA2rm1_2_val hr i j).2.2.1 h12, (cartanA2rm1_2_val hr j i).2.2.1 (by omega)]
                simp only [dt]; rw [if_neg (by omega), if_neg (by omega)]
              · by_cases hch : (2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val < r ∧ j.val < r) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
                · rw [(cartanA2rm1_2_val hr i j).2.2.2.2.2 ⟨hch.1.1, hch.1.2.1, hch.1.2.2.1, hch.1.2.2.2, hch.2⟩,
                      (cartanA2rm1_2_val hr j i).2.2.2.2.2 ⟨hch.1.2.1, hch.1.1, hch.1.2.2.2, hch.1.2.2.1, by omega⟩]
                  simp only [dt]; rw [if_neg (by omega), if_neg (by omega)]
                · rw [cartanA2rm1_2_zero i j hij h02 h12 h1 h2 hch,
                      cartanA2rm1_2_zero j i (Ne.symm hij) (by omega) (by omega) (by omega) (by omega) (by omega)]
                  simp
    · intro i; dsimp [kst]; split_ifs <;> omega
    · intro j
      by_cases hj0 : j.val = 0
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [h0]
        rw [sum_two _ ⟨0, by omega⟩ ⟨2, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
        · rw [(cartanA2rm1_2_val hr _ _).1 rfl, (cartanA2rm1_2_val hr _ _).2.1 (Or.inr ⟨rfl, rfl⟩)]
          simp [kst]
        · intro i hi0 hi2
          have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hv2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
          rw [cartanA2rm1_2_zero i ⟨0, by omega⟩ hi0 (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
      · by_cases hj1 : j.val = 1
        · have h1 : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [h1]
          rw [sum_two _ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
          · rw [(cartanA2rm1_2_val hr _ _).1 rfl, (cartanA2rm1_2_val hr _ _).2.2.1 (Or.inr ⟨rfl, rfl⟩)]
            simp [kst]
          · intro i hi1 hi2
            have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            have hv2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
            rw [cartanA2rm1_2_zero i ⟨1, by omega⟩ hi1 (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
        · by_cases hj2 : j.val = 2
          · have h2 : j = ⟨2, by omega⟩ := Fin.ext hj2; rw [h2]
            rw [sum_four _ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
              (by intro h; simp only [Fin.mk.injEq] at h; omega)
              (by intro h; simp only [Fin.mk.injEq] at h; omega)
              (by intro h; simp only [Fin.mk.injEq] at h; omega)
              (by intro h; simp only [Fin.mk.injEq] at h; omega)
              (by intro h; simp only [Fin.mk.injEq] at h; omega)
              (by intro h; simp only [Fin.mk.injEq] at h; omega)]
            · rw [(cartanA2rm1_2_val hr _ _).1 rfl, (cartanA2rm1_2_val hr _ _).2.1 (Or.inl ⟨rfl, rfl⟩),
                  (cartanA2rm1_2_val hr _ _).2.2.1 (Or.inl ⟨rfl, rfl⟩)]
              have h32 : cartanA2rm1_2 r ⟨3, by omega⟩ ⟨2, by omega⟩ = -1 := by
                by_cases hr3 : r = 3
                · exact (cartanA2rm1_2_val hr _ _).2.2.2.2.1 ⟨by dsimp; omega, by dsimp; omega⟩
                · exact (cartanA2rm1_2_val hr _ _).2.2.2.2.2 ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
              rw [h32]; simp [kst]
            · intro i hi2 hi0 hi1 hi3
              have hv2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
              have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
              have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              have hv3 : i.val ≠ 3 := fun h => hi3 (Fin.ext h)
              rw [cartanA2rm1_2_zero i ⟨2, by omega⟩ hi2 (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
          · by_cases hjr : j.val = r
            · have hrm : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hrm]
              rw [sum_two _ ⟨r, by omega⟩ ⟨r - 1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
              · rw [(cartanA2rm1_2_val hr _ _).1 rfl, (cartanA2rm1_2_val hr _ _).2.2.2.1 ⟨by dsimp; omega, rfl⟩]
                simp only [kst]; rw [if_neg (by omega), if_neg (by omega)]; norm_num
              · intro i hir hirm
                have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
                have hvrm : i.val ≠ r - 1 := fun h => hirm (Fin.ext h)
                rw [cartanA2rm1_2_zero i ⟨r, by omega⟩ hir (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
            · let p : Fin (r + 1) := ⟨j.val - 1, by omega⟩
              let q : Fin (r + 1) := ⟨j.val + 1, by omega⟩
              have hjp : j ≠ p := by intro h; have := congr_arg Fin.val h; dsimp [p] at this; omega
              have hjq : j ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [q] at this; omega
              have hpq : p ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [p, q] at this; omega
              rw [sum_three _ j p q hjp hjq hpq]
              · have hjj := (cartanA2rm1_2_val hr j j).1 rfl
                have hpj : cartanA2rm1_2 r p j = -1 :=
                  (cartanA2rm1_2_val hr p j).2.2.2.2.2 ⟨by dsimp [p]; omega, by omega, by dsimp [p]; omega, by omega, by dsimp [p]; omega⟩
                have hqj : cartanA2rm1_2 r q j = -1 := by
                  by_cases hqr : j.val + 1 = r
                  · exact (cartanA2rm1_2_val hr q j).2.2.2.2.1 ⟨by dsimp [q]; omega, hqr⟩
                  · exact (cartanA2rm1_2_val hr q j).2.2.2.2.2 ⟨by dsimp [q]; omega, by omega, by dsimp [q]; omega, by omega, by dsimp [q]; omega⟩
                rw [hjj, hpj, hqj]
                simp only [kst, p, q]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
              · intro i hij hip hiq
                have hvp : i.val ≠ j.val - 1 := fun h => hip (Fin.ext h)
                have hvq : i.val ≠ j.val + 1 := fun h => hiq (Fin.ext h)
                rw [cartanA2rm1_2_zero i j hij (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
  · simp [kst]
  · have h1 : dualCoxeter (fun _ : Fin (2 * r - 1 + 1) => (1 : ℕ)) = 2 * r := by simp [dualCoxeter]; omega
    have h2 : dualCoxeter kst = 2 * r := by
      dsimp [dualCoxeter]
      rw [sum_nat_after_two kst ⟨0, by omega⟩ ⟨1, by omega⟩
        (by intro h; simp only [Fin.mk.injEq] at h; omega) 2]
      · simp [kst]; omega
      · intro i hi0 hi1
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        simp only [kst, hv0, hv1, or_self, ↓reduceIte]
    rw [h1, h2]
  · simp [dualCoxeter]; omega
  · norm_num [twistRatio]
  · have h0r : (0 : ℕ) ≠ r := by omega
    simp [twistRatio, dt, kst, h0r]
  · have hu : twistProd (fun _ : Fin (2 * r - 1 + 1) => (1 : ℚ)) (fun _ => 1) = 1 := by simp [twistProd]
    have ht : twistProd dt kst = 1 := by
      dsimp [twistProd]
      rw [prod_rat_after_three _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, by omega⟩
        (by intro h; simp only [Fin.mk.injEq] at h; omega)
        (by intro h; simp only [Fin.mk.injEq] at h; omega)
        (by intro h; simp only [Fin.mk.injEq] at h; omega) 1]
      · simp only [dt, kst, one_pow, mul_one, true_or, or_true, ↓reduceIte]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
      · intro i hi0 hi1 hir
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
        simp only [dt, kst, hv0, hv1, hvr, or_self, ↓reduceIte]; norm_num
    rw [hu, ht]
  · simp [twistProd]

/-! ### Untwisted `D_{r+1}^(1)` (`r ≥ 3`) and Pair 4: `D_{r+1}^(1)` vs `D_{r+1}^(2)` (`L = 2`) -/

private def ksDrp1_1 (r : ℕ) (i : Fin (r + 2)) : ℕ :=
  if i.val = 0 ∨ i.val = 1 ∨ i.val = r ∨ i.val = r + 1 then 1 else 2

private lemma cartanDrp1_1_symm (r : ℕ) (i j : Fin (r + 2)) :
    cartanDrp1_1 r i j = cartanDrp1_1 r j i := by
  unfold cartanDrp1_1
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have e1 : ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)) ↔
              ((j.val = 0 ∧ i.val = 2) ∨ (j.val = 2 ∧ i.val = 0)) := by
      constructor <;> (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩])
    have e2 : ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)) ↔
              ((j.val = 1 ∧ i.val = 2) ∨ (j.val = 2 ∧ i.val = 1)) := by
      constructor <;> (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩])
    have e3 : ((i.val = r ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r)) ↔
              ((j.val = r ∧ i.val + 1 = r) ∨ (j.val + 1 = r ∧ i.val = r)) := by
      constructor <;> (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩])
    have e4 : ((i.val = r + 1 ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r + 1)) ↔
              ((j.val = r + 1 ∧ i.val + 1 = r) ∨ (j.val + 1 = r ∧ i.val = r + 1)) := by
      constructor <;> (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩])
    have e5 : ((2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val < r ∧ j.val < r) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ↔
              ((2 ≤ j.val ∧ 2 ≤ i.val ∧ j.val < r ∧ i.val < r) ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) := by
      constructor <;> rintro ⟨⟨a, b, c, d⟩, h | h⟩ <;> exact ⟨⟨b, a, d, c⟩, by omega⟩
    simp only [e1, e2, e3, e4, e5]

private lemma cartanDrp1_1_zero {r : ℕ} (i j : Fin (r + 2)) (hne : i ≠ j)
    (h1 : ¬((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)))
    (h2 : ¬((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)))
    (h3 : ¬((i.val = r ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r)))
    (h4 : ¬((i.val = r + 1 ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r + 1)))
    (h5 : ¬((2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val < r ∧ j.val < r) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))) :
    cartanDrp1_1 r i j = 0 := by
  unfold cartanDrp1_1
  rw [if_neg hne, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

private lemma cartanDrp1_1_neg1 {r : ℕ} (i j : Fin (r + 2)) (hne : i ≠ j)
    (h : ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)) ∨
         ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)) ∨
         ((i.val = r ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r)) ∨
         ((i.val = r + 1 ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r + 1)) ∨
         ((2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val < r ∧ j.val < r) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))) :
    cartanDrp1_1 r i j = -1 := by
  unfold cartanDrp1_1
  rw [if_neg hne]
  rcases h with h | h | h | h | h
  · rw [if_pos h]
  · by_cases h1 : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)
    · rw [if_pos h1]
    · rw [if_neg h1, if_pos h]
  · by_cases h1 : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)
    · rw [if_pos h1]
    · by_cases h2 : (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)
      · rw [if_neg h1, if_pos h2]
      · rw [if_neg h1, if_neg h2, if_pos h]
  · by_cases h1 : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)
    · rw [if_pos h1]
    · by_cases h2 : (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)
      · rw [if_neg h1, if_pos h2]
      · by_cases h3 : (i.val = r ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r)
        · rw [if_neg h1, if_neg h2, if_pos h3]
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]
  · by_cases h1 : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)
    · rw [if_pos h1]
    · by_cases h2 : (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)
      · rw [if_neg h1, if_pos h2]
      · by_cases h3 : (i.val = r ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r)
        · rw [if_neg h1, if_neg h2, if_pos h3]
        · by_cases h4 : (i.val = r + 1 ∧ j.val + 1 = r) ∨ (i.val + 1 = r ∧ j.val = r + 1)
          · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h]

private lemma cartanDrp1_1_data (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanDrp1_1 r) (fun _ => 1) (ksDrp1_1 r) := by
  refine ⟨?_, ?_, ?_, ⟨⟨0, by omega⟩, rfl⟩, ?_, ?_, ?_,
    gcd_eq_one_of_one ⟨0, by omega⟩ (by simp [ksDrp1_1])⟩
  · intro i; simp [cartanDrp1_1]
  · intro i j hij; simp only [cartanDrp1_1, hij, ↓reduceIte]; split_ifs <;> omega
  · intro _; exact ⟨by norm_num, le_rfl⟩
  · intro i j; simp only [one_mul, cartanDrp1_1_symm]
  · intro i; dsimp [ksDrp1_1]; split_ifs <;> omega
  · intro j
    by_cases hj0 : j.val = 0
    · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [h0]
      rw [sum_two _ ⟨0, by omega⟩ ⟨2, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
      · have hdiag : cartanDrp1_1 r ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := by simp [cartanDrp1_1]
        have h20 : cartanDrp1_1 r ⟨2, by omega⟩ ⟨0, by omega⟩ = -1 :=
          cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega) (Or.inl (Or.inr ⟨rfl, rfl⟩))
        rw [hdiag, h20]; simp [ksDrp1_1]; rw [if_neg (by omega)]; norm_num
      · intro i hi0 hi2
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
        rw [cartanDrp1_1_zero i ⟨0, by omega⟩ hi0 (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
    · by_cases hj1 : j.val = 1
      · have h1 : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [h1]
        rw [sum_two _ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
        · have hdiag : cartanDrp1_1 r ⟨1, by omega⟩ ⟨1, by omega⟩ = 2 := by simp [cartanDrp1_1]
          have h21 : cartanDrp1_1 r ⟨2, by omega⟩ ⟨1, by omega⟩ = -1 :=
            cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega) (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          rw [hdiag, h21]; simp [ksDrp1_1]; rw [if_neg (by omega)]; norm_num
        · intro i hi1 hi2
          have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          have hv2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
          rw [cartanDrp1_1_zero i ⟨1, by omega⟩ hi1 (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
      · by_cases hjr : j.val = r
        · have hrm : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hrm]
          rw [sum_two _ ⟨r, by omega⟩ ⟨r - 1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
          · have hdiag : cartanDrp1_1 r ⟨r, by omega⟩ ⟨r, by omega⟩ = 2 := by simp [cartanDrp1_1]
            have hrmr : cartanDrp1_1 r ⟨r - 1, by omega⟩ ⟨r, by omega⟩ = -1 :=
              cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega)
                (Or.inr (Or.inr (Or.inl (Or.inr ⟨by dsimp; omega, rfl⟩))))
            rw [hdiag, hrmr]; simp [ksDrp1_1]; rw [if_neg (by omega)]; norm_num
          · intro i hir hirm
            have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
            have hvrm : i.val ≠ r - 1 := fun h => hirm (Fin.ext h)
            rw [cartanDrp1_1_zero i ⟨r, by omega⟩ hir (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
        · by_cases hjrp : j.val = r + 1
          · have hrp : j = ⟨r + 1, by omega⟩ := Fin.ext hjrp; rw [hrp]
            rw [sum_two _ ⟨r + 1, by omega⟩ ⟨r - 1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
            · have hdiag : cartanDrp1_1 r ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ = 2 := by simp [cartanDrp1_1]
              have hrmrp : cartanDrp1_1 r ⟨r - 1, by omega⟩ ⟨r + 1, by omega⟩ = -1 :=
                cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega)
                  (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨by dsimp; omega, rfl⟩)))))
              rw [hdiag, hrmrp]; simp [ksDrp1_1]; rw [if_neg (by omega)]; norm_num
            · intro i hirp hirm
              have hvrp : i.val ≠ r + 1 := fun h => hirp (Fin.ext h)
              have hvrm : i.val ≠ r - 1 := fun h => hirm (Fin.ext h)
              rw [cartanDrp1_1_zero i ⟨r + 1, by omega⟩ hirp (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
          · by_cases hr3 : r = 3
            · subst hr3
              have hj2 : j = (2 : Fin 5) := Fin.ext (by dsimp; omega); rw [hj2]
              decide +kernel
            · by_cases hj2 : j.val = 2
              · have h2 : j = ⟨2, by omega⟩ := Fin.ext hj2; rw [h2]
                rw [sum_four _ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
                  (by intro h; simp only [Fin.mk.injEq] at h; omega)
                  (by intro h; simp only [Fin.mk.injEq] at h; omega)
                  (by intro h; simp only [Fin.mk.injEq] at h; omega)
                  (by intro h; simp only [Fin.mk.injEq] at h; omega)
                  (by intro h; simp only [Fin.mk.injEq] at h; omega)
                  (by intro h; simp only [Fin.mk.injEq] at h; omega)]
                · have hdiag : cartanDrp1_1 r ⟨2, by omega⟩ ⟨2, by omega⟩ = 2 := by simp [cartanDrp1_1]
                  have h02 : cartanDrp1_1 r ⟨0, by omega⟩ ⟨2, by omega⟩ = -1 :=
                    cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega) (Or.inl (Or.inl ⟨rfl, rfl⟩))
                  have h12 : cartanDrp1_1 r ⟨1, by omega⟩ ⟨2, by omega⟩ = -1 :=
                    cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega) (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
                  have h32 : cartanDrp1_1 r ⟨3, by omega⟩ ⟨2, by omega⟩ = -1 :=
                    cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega)
                      (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩))))
                  rw [hdiag, h02, h12, h32]; simp [ksDrp1_1]; rw [if_neg (by omega), if_neg (by omega)]; norm_num
                · intro i hi2 hi0 hi1 hi3
                  have hv2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
                  have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                  have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
                  have hv3 : i.val ≠ 3 := fun h => hi3 (Fin.ext h)
                  rw [cartanDrp1_1_zero i ⟨2, by omega⟩ hi2 (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
              · by_cases hjrm : j.val = r - 1
                · have hrm : j = ⟨r - 1, by omega⟩ := Fin.ext hjrm; rw [hrm]
                  rw [sum_four _ ⟨r - 1, by omega⟩ ⟨r - 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
                    (by intro h; simp only [Fin.mk.injEq] at h; omega)
                    (by intro h; simp only [Fin.mk.injEq] at h; omega)
                    (by intro h; simp only [Fin.mk.injEq] at h; omega)
                    (by intro h; simp only [Fin.mk.injEq] at h; omega)
                    (by intro h; simp only [Fin.mk.injEq] at h; omega)
                    (by intro h; simp only [Fin.mk.injEq] at h; omega)]
                  · have hdiag : cartanDrp1_1 r ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩ = 2 := by simp [cartanDrp1_1]
                    have hm2 : cartanDrp1_1 r ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ = -1 :=
                      cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega)
                        (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩))))
                    have hrr : cartanDrp1_1 r ⟨r, by omega⟩ ⟨r - 1, by omega⟩ = -1 :=
                      cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega)
                        (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩))))
                    have hrrp : cartanDrp1_1 r ⟨r + 1, by omega⟩ ⟨r - 1, by omega⟩ = -1 :=
                      cartanDrp1_1_neg1 _ _ (by intro h; simp only [Fin.mk.injEq] at h; omega)
                        (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by dsimp; omega⟩)))))
                    rw [hdiag, hm2, hrr, hrrp]; simp [ksDrp1_1]; rw [if_neg (by omega), if_neg (by omega)]; norm_num
                  · intro i hirm hirm2 hir hirp
                    have hvrm : i.val ≠ r - 1 := fun h => hirm (Fin.ext h)
                    have hvrm2 : i.val ≠ r - 2 := fun h => hirm2 (Fin.ext h)
                    have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
                    have hvrp : i.val ≠ r + 1 := fun h => hirp (Fin.ext h)
                    rw [cartanDrp1_1_zero i ⟨r - 1, by omega⟩ hirm (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
                · let p : Fin (r + 2) := ⟨j.val - 1, by omega⟩
                  let q : Fin (r + 2) := ⟨j.val + 1, by omega⟩
                  have hjp : j ≠ p := by intro h; have := congr_arg Fin.val h; dsimp [p] at this; omega
                  have hjq : j ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [q] at this; omega
                  have hpq : p ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [p, q] at this; omega
                  rw [sum_three _ j p q hjp hjq hpq]
                  · have hjj : cartanDrp1_1 r j j = 2 := by simp [cartanDrp1_1]
                    have hpj : cartanDrp1_1 r p j = -1 :=
                      cartanDrp1_1_neg1 p j hjp.symm
                        (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by dsimp [p]; omega, by omega, by dsimp [p]; omega, by omega⟩, by dsimp [p]; omega⟩))))
                    have hqj : cartanDrp1_1 r q j = -1 :=
                      cartanDrp1_1_neg1 q j hjq.symm
                        (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by dsimp [q]; omega, by omega, by dsimp [q]; omega, by omega⟩, by dsimp [q]; omega⟩))))
                    rw [hjj, hpj, hqj]; simp only [ksDrp1_1, p, q]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
                  · intro i hij hip hiq
                    have hvp : i.val ≠ j.val - 1 := fun h => hip (Fin.ext h)
                    have hvq : i.val ≠ j.val + 1 := fun h => hiq (Fin.ext h)
                    rw [cartanDrp1_1_zero i j hij (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]

private lemma cartanDrp1_2_val {r : ℕ} (hr : 3 ≤ r) (i j : Fin (r + 1)) :
    (i = j → cartanDrp1_2 r i j = 2) ∧
    (i.val = 0 ∧ j.val = 1 → cartanDrp1_2 r i j = -2) ∧
    (i.val = 1 ∧ j.val = 0 → cartanDrp1_2 r i j = -1) ∧
    (i.val + 1 = r ∧ j.val = r → cartanDrp1_2 r i j = -1) ∧
    (i.val = r ∧ j.val + 1 = r → cartanDrp1_2 r i j = -2) ∧
    (i ≠ j → ¬(i.val = 0 ∧ j.val = 1) → ¬(i.val = 1 ∧ j.val = 0) →
      ¬(i.val + 1 = r ∧ j.val = r) → ¬(i.val = r ∧ j.val + 1 = r) →
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) → cartanDrp1_2 r i j = -1) ∧
    (i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) → cartanDrp1_2 r i j = 0) := by
  refine ⟨fun h => by simp [cartanDrp1_2, h], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; unfold cartanDrp1_2; rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_pos ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩; unfold cartanDrp1_2
    rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩; unfold cartanDrp1_2
    rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩; unfold cartanDrp1_2
    rw [if_neg (by intro h; have := congr_arg Fin.val h; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · intro hne h1 h2 h3 h4 hadj; unfold cartanDrp1_2
    rw [if_neg hne, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos hadj]
  · intro hne hnadj; unfold cartanDrp1_2
    rw [if_neg hne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hnadj]

private def dtDrp1_2 (r : ℕ) (i : Fin (r + 1)) : ℚ :=
  if i.val = 0 ∨ i.val = r then 1 / 2 else 1

private def ksDrp1_2 (r : ℕ) (i : Fin (r + 1)) : ℕ :=
  if i.val = 0 ∨ i.val = r then 1 else 2

private lemma cartanDrp1_2_data (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanDrp1_2 r) (dtDrp1_2 r) (ksDrp1_2 r) := by
  refine ⟨?_, ?_, ?_, ⟨⟨1, by omega⟩, by simp only [dtDrp1_2]; rw [if_neg (by omega)]⟩, ?_, ?_, ?_,
    gcd_eq_one_of_one ⟨0, by omega⟩ (by simp [ksDrp1_2])⟩
  · intro i; simp [cartanDrp1_2]
  · intro i j hij; simp only [cartanDrp1_2, hij, ↓reduceIte]; split_ifs <;> omega
  · intro i; dsimp [dtDrp1_2]; split_ifs <;> norm_num
  · intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · by_cases h01 : i.val = 0 ∧ j.val = 1
        · rw [(cartanDrp1_2_val hr i j).2.1 h01, (cartanDrp1_2_val hr j i).2.2.1 ⟨h01.2, h01.1⟩]
          simp only [dtDrp1_2, h01.1, h01.2, true_or, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
        · by_cases h10 : i.val = 1 ∧ j.val = 0
          · rw [(cartanDrp1_2_val hr i j).2.2.1 h10, (cartanDrp1_2_val hr j i).2.1 ⟨h10.2, h10.1⟩]
            simp only [dtDrp1_2, h10.1, h10.2, true_or, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
          · by_cases hrr : i.val + 1 = r ∧ j.val = r
            · rw [(cartanDrp1_2_val hr i j).2.2.2.1 hrr, (cartanDrp1_2_val hr j i).2.2.2.2.1 ⟨hrr.2, hrr.1⟩]
              simp only [dtDrp1_2, hrr.2, or_true, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
            · by_cases hrr' : i.val = r ∧ j.val + 1 = r
              · rw [(cartanDrp1_2_val hr i j).2.2.2.2.1 hrr', (cartanDrp1_2_val hr j i).2.2.2.1 ⟨hrr'.2, hrr'.1⟩]
                simp only [dtDrp1_2, hrr'.1, or_true, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
              · rw [(cartanDrp1_2_val hr i j).2.2.2.2.2.1 hij h01 h10 hrr hrr' hadj,
                    (cartanDrp1_2_val hr j i).2.2.2.2.2.1 (Ne.symm hij) (by omega) (by omega) (by omega) (by omega) (by omega)]
                simp only [dtDrp1_2]; rw [if_neg (by omega), if_neg (by omega)]
      · rw [(cartanDrp1_2_val hr i j).2.2.2.2.2.2 hij hadj,
            (cartanDrp1_2_val hr j i).2.2.2.2.2.2 (Ne.symm hij) (by omega)]
        simp
  · intro i; dsimp [ksDrp1_2]; split_ifs <;> omega
  · intro j
    by_cases hj0 : j.val = 0
    · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [h0]
      rw [sum_two _ ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
      · rw [(cartanDrp1_2_val hr _ _).1 rfl, (cartanDrp1_2_val hr _ _).2.2.1 ⟨rfl, rfl⟩]
        simp only [ksDrp1_2, true_or, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
      · intro i hi0 hi1
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        rw [(cartanDrp1_2_val hr i ⟨0, by omega⟩).2.2.2.2.2.2 hi0 (by omega), mul_zero]
    · by_cases hjr : j.val = r
      · have hrm : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hrm]
        rw [sum_two _ ⟨r, by omega⟩ ⟨r - 1, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)]
        · rw [(cartanDrp1_2_val hr _ _).1 rfl, (cartanDrp1_2_val hr _ _).2.2.2.1 ⟨by dsimp; omega, rfl⟩]
          simp only [ksDrp1_2, or_true, ↓reduceIte]; rw [if_neg (by omega)]; norm_num
        · intro i hir hirm
          have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
          have hvrm : i.val ≠ r - 1 := fun h => hirm (Fin.ext h)
          rw [(cartanDrp1_2_val hr i ⟨r, by omega⟩).2.2.2.2.2.2 hir (by omega), mul_zero]
      · let p : Fin (r + 1) := ⟨j.val - 1, by omega⟩
        let q : Fin (r + 1) := ⟨j.val + 1, by omega⟩
        have hjp : j ≠ p := by intro h; have := congr_arg Fin.val h; dsimp [p] at this; omega
        have hjq : j ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [q] at this; omega
        have hpq : p ≠ q := by intro h; have := congr_arg Fin.val h; dsimp [p, q] at this; omega
        rw [sum_three _ j p q hjp hjq hpq]
        · have hjj := (cartanDrp1_2_val hr j j).1 rfl
          have hpj : (ksDrp1_2 r p : ℤ) * cartanDrp1_2 r p j = -2 := by
            by_cases hj1 : j.val = 1
            · have hp0 : p.val = 0 := by dsimp [p]; omega
              rw [(cartanDrp1_2_val hr p j).2.1 ⟨hp0, hj1⟩]
              simp only [ksDrp1_2, hp0, true_or, ↓reduceIte]; norm_num
            · have hpne : ¬(p.val = 0 ∨ p.val = r) := by dsimp [p]; omega
              rw [(cartanDrp1_2_val hr p j).2.2.2.2.2.1 hjp.symm (by dsimp [p]; omega)
                (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega)]
              simp only [ksDrp1_2, hpne, ↓reduceIte]; norm_num
          have hqj : (ksDrp1_2 r q : ℤ) * cartanDrp1_2 r q j = -2 := by
            by_cases hjrm : j.val + 1 = r
            · have hqr : q.val = r := by dsimp [q]; omega
              rw [(cartanDrp1_2_val hr q j).2.2.2.2.1 ⟨hqr, hjrm⟩]
              simp only [ksDrp1_2, hqr, or_true, ↓reduceIte]; norm_num
            · have hqne : ¬(q.val = 0 ∨ q.val = r) := by dsimp [q]; omega
              rw [(cartanDrp1_2_val hr q j).2.2.2.2.2.1 hjq.symm (by dsimp [q]; omega)
                (by dsimp [q]; omega) (by dsimp [q]; omega) (by dsimp [q]; omega) (by dsimp [q]; omega)]
              simp only [ksDrp1_2, hqne, ↓reduceIte]; norm_num
          have hkj : ksDrp1_2 r j = 2 := by simp only [ksDrp1_2]; rw [if_neg (by omega)]
          rw [hjj, hpj, hqj, hkj]; norm_num
        · intro i hij hip hiq
          have hvp : i.val ≠ j.val - 1 := fun h => hip (Fin.ext h)
          have hvq : i.val ≠ j.val + 1 := fun h => hiq (Fin.ext h)
          rw [(cartanDrp1_2_val hr i j).2.2.2.2.2.2 hij (by omega), mul_zero]

private lemma pair_Drp1 (r : ℕ) (hr : 3 ≤ r) :
    ∃ (du : Fin (r + 2) → ℚ) (ksu : Fin (r + 2) → ℕ)
      (dt : Fin (r + 1) → ℚ) (kst : Fin (r + 1) → ℕ),
      isAffineCartanData (cartanDrp1_1 r) du ksu ∧
      isAffineCartanData (cartanDrp1_2 r) dt kst ∧
      kst 0 = 1 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 2 * r ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = (4 : ℚ) ^ (r - 2) := by
  have hdu_cox : dualCoxeter (ksDrp1_1 r) = 2 * r := by
    dsimp [dualCoxeter]
    rw [sum_nat_after_four (ksDrp1_1 r) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega) 2]
    · simp [ksDrp1_1]; omega
    · intro i hi0 hi1 hir hirp
      have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
      have hvrp : i.val ≠ r + 1 := fun h => hirp (Fin.ext h)
      simp only [ksDrp1_1, hv0, hv1, hvr, hvrp, or_self, ↓reduceIte]
  have hdu_prod : twistProd (fun _ : Fin (r + 2) => (1 : ℚ)) (ksDrp1_1 r) = (4 : ℚ) ^ (r - 2) := by
    dsimp [twistProd]
    rw [prod_rat_after_four _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega) 4]
    · have hexp : r + 2 - 4 = r - 2 := by omega
      rw [hexp]; simp [ksDrp1_1]
    · intro i hi0 hi1 hir hirp
      have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
      have hvrp : i.val ≠ r + 1 := fun h => hirp (Fin.ext h)
      simp only [ksDrp1_1, hv0, hv1, hvr, hvrp, or_self, ↓reduceIte]; norm_num
  refine ⟨fun _ => 1, ksDrp1_1 r, dtDrp1_2 r, ksDrp1_2 r,
    cartanDrp1_1_data r hr, cartanDrp1_2_data r hr, ?_, ?_, hdu_cox, ?_, ?_, ?_, hdu_prod⟩
  · simp [ksDrp1_2]
  · rw [hdu_cox]
    dsimp [dualCoxeter]
    rw [sum_nat_after_two (ksDrp1_2 r) ⟨0, by omega⟩ ⟨r, by omega⟩
      (by intro h; simp only [Fin.mk.injEq] at h; omega) 2]
    · simp only [ksDrp1_2, true_or, or_true, ↓reduceIte]; omega
    · intro i hi0 hir
      have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
      simp only [ksDrp1_2, hv0, hvr, or_self, ↓reduceIte]
  · simp [twistRatio, ksDrp1_1]
  · simp [twistRatio, dtDrp1_2, ksDrp1_2]
  · rw [hdu_prod]
    dsimp [twistProd]
    rw [prod_rat_after_two _ ⟨0, by omega⟩ ⟨r, by omega⟩
      (by intro h; simp only [Fin.mk.injEq] at h; omega) 4]
    · have hexp : r + 1 - 2 = (r - 2) + 1 := by omega
      rw [hexp, pow_succ]
      simp only [dtDrp1_2, ksDrp1_2, true_or, or_true, ↓reduceIte]
      ring
    · intro i hi0 hir
      have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hvr : i.val ≠ r := fun h => hir (Fin.ext h)
      simp only [dtDrp1_2, ksDrp1_2, hv0, hvr, or_self, ↓reduceIte]; norm_num

/-! ### Pair 5: `D₄^(1)` vs `D₄^(3)` (`L = 3`) -/

private lemma pair_D4_3 :
    ∃ (du : Fin 5 → ℚ) (ksu : Fin 5 → ℕ) (dt : Fin 3 → ℚ) (kst : Fin 3 → ℕ),
      isAffineCartanData (cartanDrp1_1 3) du ksu ∧ isAffineCartanData cartanD4_3 dt kst ∧
      kst 0 = 1 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 6 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 3 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 4 := by
  refine ⟨fun _ => 1, ksDrp1_1 3, ![1 / 3, 1 / 3, 1], ![1, 2, 3],
    cartanDrp1_1_data 3 le_rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨2, rfl⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, gcd_eq_one_of_one 0 rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### Pair 6: `E₆^(1)` vs `E₆^(2)` (`L = 2`) -/

private lemma pair_E6 :
    ∃ (du : Fin 7 → ℚ) (ksu : Fin 7 → ℕ) (dt : Fin 5 → ℚ) (kst : Fin 5 → ℕ),
      isAffineCartanData cartanE6_1 du ksu ∧ isAffineCartanData cartanE6_2 dt kst ∧
      kst 0 = 1 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 12 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1728 := by
  refine ⟨fun _ => 1, ![1, 2, 3, 2, 1, 2, 1], ![1 / 2, 1 / 2, 1 / 2, 1, 1], ![1, 2, 3, 4, 2],
    ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨0, rfl⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, gcd_eq_one_of_one 0 rfl⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨3, rfl⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, gcd_eq_one_of_one 0 rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end OMA.P_mo_66355

theorem OMA.solution : type_of% @OMA.S_mo_66355.main :=
  ⟨OMA.P_mo_66355.pair_A2,
   OMA.P_mo_66355.pair_A2r,
   OMA.P_mo_66355.pair_A2rm1,
   OMA.P_mo_66355.pair_Drp1,
   OMA.P_mo_66355.pair_D4_3,
   OMA.P_mo_66355.pair_E6⟩
