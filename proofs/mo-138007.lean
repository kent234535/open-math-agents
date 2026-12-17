import OMAStatements.S_mo_138007

namespace OMA.S_mo_138007.Proof

open PowerSeries

/-! ### Part 1: Rationality, Functional Equation, and Class Number Formula -/

private lemma geom_sum_mul_sub_one (q : ℤ) (k : ℕ) :
    (q - 1) * ∑ j ∈ Finset.range k, q ^ j = q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma scaled_effDivCount (q h : ℕ) (dimL : ℕ → Fin h → ℕ) (n : ℕ) :
    ((q : ℤ) - 1) * (effDivCount q h dimL n : ℤ) =
      (∑ c : Fin h, (q : ℤ) ^ dimL n c) - (h : ℤ) := by
  unfold effDivCount
  push_cast
  rw [Finset.mul_sum]
  have hterm : ∀ c : Fin h,
      ((q : ℤ) - 1) * ∑ j ∈ Finset.range (dimL n c), (q : ℤ) ^ j =
        (q : ℤ) ^ dimL n c - 1 := fun c => geom_sum_mul_sub_one (q : ℤ) (dimL n c)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

private lemma effDivCount_zero (q h : ℕ) (dimL : ℕ → Fin h → ℕ)
    (h0 : ∃ c0 : Fin h, dimL 0 c0 = 1 ∧ ∀ c : Fin h, c ≠ c0 → dimL 0 c = 0) :
    (effDivCount q h dimL 0 : ℤ) = 1 := by
  rcases h0 with ⟨c0, hc0, hne⟩
  unfold effDivCount
  have hsum : ∑ c : Fin h, ∑ j ∈ Finset.range (dimL 0 c), q ^ j =
      ∑ j ∈ Finset.range (dimL 0 c0), q ^ j := by
    refine Finset.sum_eq_single c0 (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ c0) h)
    rw [hne c hc]
    simp
  rw [hsum, hc0]
  simp

private lemma scaled_effDivCount_large (q g h : ℕ) (dimL : ℕ → Fin h → ℕ)
    (hRR_large : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (n : ℕ) (hn : 2 * g ≤ n + 1) :
    ((q : ℤ) - 1) * (effDivCount q h dimL n : ℤ) =
      (h : ℤ) * ((q : ℤ) ^ (n + 1 - g) - 1) := by
  rw [scaled_effDivCount]
  have hsum : ∑ c : Fin h, (q : ℤ) ^ dimL n c = (h : ℤ) * (q : ℤ) ^ (n + 1 - g) := by
    have : ∀ c : Fin h, (q : ℤ) ^ dimL n c = (q : ℤ) ^ (n + 1 - g) := fun c => by
      rw [hRR_large n hn c]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hsum]
  ring

private lemma scaled_effDivCount_dual (q g h : ℕ) (dimL : ℕ → Fin h → ℕ)
    (hRR_dual : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ dual : Fin h ≃ Fin h,
        ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1)
    (n : ℕ) (hn : n + 2 ≤ 2 * g) :
    ((q : ℤ) - 1) * ((q : ℤ) ^ (n + 1) * (effDivCount q h dimL (2 * g - 2 - n) : ℤ)) =
      ((q : ℤ) - 1) * ((q : ℤ) ^ g * (effDivCount q h dimL n : ℤ)) -
        (h : ℤ) * ((q : ℤ) ^ (n + 1) - (q : ℤ) ^ g) := by
  rcases hRR_dual n hn with ⟨dual, hdual⟩
  have h1 : (q : ℤ) ^ g * (((q : ℤ) - 1) * (effDivCount q h dimL n : ℤ)) =
      (∑ c : Fin h, (q : ℤ) ^ (dimL n c + g)) - (h : ℤ) * (q : ℤ) ^ g := by
    rw [scaled_effDivCount, mul_sub, Finset.mul_sum]
    have hpow : ∀ c : Fin h, (q : ℤ) ^ g * (q : ℤ) ^ dimL n c = (q : ℤ) ^ (dimL n c + g) := by
      intro c; rw [pow_add, mul_comm]
    simp_rw [hpow]
    ring
  have h2 : (q : ℤ) ^ (n + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL (2 * g - 2 - n) : ℤ)) =
      (∑ c : Fin h, (q : ℤ) ^ (dimL (2 * g - 2 - n) (dual c) + n + 1)) -
        (h : ℤ) * (q : ℤ) ^ (n + 1) := by
    rw [scaled_effDivCount, mul_sub, Finset.mul_sum]
    have hre : ∑ c : Fin h, (q : ℤ) ^ (n + 1) * (q : ℤ) ^ dimL (2 * g - 2 - n) c =
        ∑ c : Fin h, (q : ℤ) ^ (n + 1) * (q : ℤ) ^ dimL (2 * g - 2 - n) (dual c) :=
      (Equiv.sum_comp dual fun c => (q : ℤ) ^ (n + 1) * (q : ℤ) ^ dimL (2 * g - 2 - n) c).symm
    rw [hre]
    have hpow : ∀ c : Fin h,
        (q : ℤ) ^ (n + 1) * (q : ℤ) ^ dimL (2 * g - 2 - n) (dual c) =
          (q : ℤ) ^ (dimL (2 * g - 2 - n) (dual c) + n + 1) := by
      intro c
      rw [← pow_add]; congr 1; omega
    simp_rw [hpow]
    ring
  have hsum_eq : ∑ c : Fin h, (q : ℤ) ^ (dimL n c + g) =
      ∑ c : Fin h, (q : ℤ) ^ (dimL (2 * g - 2 - n) (dual c) + n + 1) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hdual c]
  rw [hsum_eq] at h1
  have hdiff : (q : ℤ) ^ (n + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL (2 * g - 2 - n) : ℤ)) -
      (q : ℤ) ^ g * (((q : ℤ) - 1) * (effDivCount q h dimL n : ℤ)) =
      -((h : ℤ) * ((q : ℤ) ^ (n + 1) - (q : ℤ) ^ g)) := by
    rw [h2, h1]; ring
  calc
    ((q : ℤ) - 1) * ((q : ℤ) ^ (n + 1) * (effDivCount q h dimL (2 * g - 2 - n) : ℤ))
        = (q : ℤ) ^ (n + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL (2 * g - 2 - n) : ℤ)) := by
          ring
    _ = (q : ℤ) ^ g * (((q : ℤ) - 1) * (effDivCount q h dimL n : ℤ)) +
          ((q : ℤ) ^ (n + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL (2 * g - 2 - n) : ℤ)) -
            (q : ℤ) ^ g * (((q : ℤ) - 1) * (effDivCount q h dimL n : ℤ))) := by ring
    _ = ((q : ℤ) - 1) * ((q : ℤ) ^ g * (effDivCount q h dimL n : ℤ)) -
          (h : ℤ) * ((q : ℤ) ^ (n + 1) - (q : ℤ) ^ g) := by
          rw [hdiff]; ring

private lemma coeff_X_mul_zero (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp

private lemma coeff_X_mul_succ (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (1, n)]
  · simp
  · intro p hp hne
    have hp1 : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    have h1 : p.1 ≠ 1 := by
      intro h
      apply hne
      ext <;> omega
    simp [PowerSeries.coeff_X, h1]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

private lemma coeff_quad_mul_zero (q : ℤ) (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f) =
      PowerSeries.coeff 0 f := by
  have hsplit : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f =
      f - PowerSeries.C (q + 1) * (PowerSeries.X * f) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * f)) := by
    rw [map_add, map_one]; ring
  rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_X_mul_zero, coeff_X_mul_zero]
  ring

private lemma coeff_quad_mul_one (q : ℤ) (f : PowerSeries ℤ) :
    PowerSeries.coeff 1 ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f) =
      PowerSeries.coeff 1 f - (q + 1) * PowerSeries.coeff 0 f := by
  have hsplit : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f =
      f - PowerSeries.C (q + 1) * (PowerSeries.X * f) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * f)) := by
    rw [map_add, map_one]; ring
  rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_X_mul_succ, coeff_X_mul_succ, coeff_X_mul_zero]
  ring

private lemma coeff_quad_mul_add_two (q : ℤ) (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 2)
        ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f) =
      PowerSeries.coeff (n + 2) f - (q + 1) * PowerSeries.coeff (n + 1) f +
        q * PowerSeries.coeff n f := by
  have hsplit : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f =
      f - PowerSeries.C (q + 1) * (PowerSeries.X * f) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * f)) := by
    rw [map_add, map_one]; ring
  rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_X_mul_succ, coeff_X_mul_succ, coeff_X_mul_succ]

private lemma sum_coeff_quad_mul (q : ℤ) (f : PowerSeries ℤ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 2),
      PowerSeries.coeff m ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * f) =
      PowerSeries.coeff (N + 1) f - q * PowerSeries.coeff N f := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_quad_mul_zero, coeff_quad_mul_one]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, coeff_quad_mul_add_two]
    ring

private lemma part1_weil_rationality_and_fe (q g h : ℕ) (dimL : ℕ → Fin h → ℕ)
    (hq : 2 ≤ q) (hh : 1 ≤ h)
    (h0 : ∃ c0 : Fin h, dimL 0 c0 = 1 ∧ ∀ c : Fin h, c ≠ c0 → dimL 0 c = 0)
    (hRR_large : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (hRR_dual : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ dual : Fin h ≃ Fin h,
        ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1) :
    ∃ P : Polynomial ℤ,
      (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
          zetaSeries q h dimL = (P : PowerSeries ℤ) ∧
      P.natDegree = 2 * g ∧
      P.coeff 0 = 1 ∧
      P.coeff (2 * g) = (q : ℤ) ^ g ∧
      P.eval 1 = (h : ℤ) ∧
      ∀ m : ℕ, m ≤ 2 * g →
        (q : ℤ) ^ m * P.coeff (2 * g - m) = (q : ℤ) ^ g * P.coeff m := by
  let Z : PowerSeries ℤ := zetaSeries q h dimL
  let F : PowerSeries ℤ := (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) * Z
  let P : Polynomial ℤ :=
    ∑ m ∈ Finset.range (2 * g + 1), Polynomial.C (PowerSeries.coeff m F) * Polynomial.X ^ m
  have hq1 : (q : ℤ) - 1 ≠ 0 := by omega
  have hA0 : (effDivCount q h dimL 0 : ℤ) = 1 := effDivCount_zero q h dimL h0
  have hZcoeff : ∀ n : ℕ, PowerSeries.coeff n Z = (effDivCount q h dimL n : ℤ) := fun n => by
    simp [Z, zetaSeries]
  have hPcoeff : ∀ m : ℕ, P.coeff m = if m ≤ 2 * g then PowerSeries.coeff m F else 0 := by
    intro m
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ 2 * g
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < 2 * g + 1 := Finset.mem_range.mp hk
      have hne : m ≠ k := by omega
      simp [hne]
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    rw [coeff_quad_mul_zero, hZcoeff, hA0]
  have hF_vanish : ∀ m : ℕ, 2 * g < m → PowerSeries.coeff m F = 0 := by
    intro m hm
    by_cases hg : g = 0
    · subst hg
      have hh1 : h = 1 := by
        rcases h0 with ⟨c0, _, hne⟩
        by_contra hne1
        have h2 : 2 ≤ h := by omega
        let c1 : Fin h := ⟨(c0.val + 1) % h, Nat.mod_lt _ (by omega)⟩
        have hcne : c1 ≠ c0 := by
          intro heq
          have hv : (c0.val + 1) % h = c0.val := congrArg Fin.val heq
          have hlt : c0.val < h := c0.isLt
          by_cases hlast : c0.val + 1 = h
          · rw [hlast, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hzero : dimL 0 c1 = 0 := hne c1 hcne
        have hone : dimL 0 c1 = 1 := hRR_large 0 (by omega) c1
        omega
      rcases m with _ | m
      · omega
      · rcases m with _ | m
        · apply mul_left_cancel₀ hq1
          rw [mul_zero, coeff_quad_mul_one, hZcoeff, hZcoeff, hA0, mul_sub]
          have h1 := scaled_effDivCount_large q 0 h dimL hRR_large 1 (by omega)
          simp only [Nat.sub_zero] at h1
          rw [h1, hh1]
          push_cast
          ring
        · apply mul_left_cancel₀ hq1
          rw [mul_zero, coeff_quad_mul_add_two, hZcoeff, hZcoeff, hZcoeff]
          have ha := scaled_effDivCount_large q 0 h dimL hRR_large (m + 2) (by omega)
          have hb := scaled_effDivCount_large q 0 h dimL hRR_large (m + 1) (by omega)
          have hc := scaled_effDivCount_large q 0 h dimL hRR_large m (by omega)
          simp only [Nat.sub_zero] at ha hb hc
          have heq : ((q : ℤ) - 1) * ((effDivCount q h dimL (m + 2) : ℤ) -
              ((q : ℤ) + 1) * (effDivCount q h dimL (m + 1) : ℤ) +
              (q : ℤ) * (effDivCount q h dimL m : ℤ)) =
              ((q : ℤ) - 1) * (effDivCount q h dimL (m + 2) : ℤ) -
              ((q : ℤ) + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL (m + 1) : ℤ)) +
              (q : ℤ) * (((q : ℤ) - 1) * (effDivCount q h dimL m : ℤ)) := by ring
          rw [heq, ha, hb, hc]
          have hp1 : (q : ℤ) ^ (m + 2 + 1) = (q : ℤ) ^ (m + 1) * (q : ℤ) ^ 2 := by ring
          have hp2 : (q : ℤ) ^ (m + 1 + 1) = (q : ℤ) ^ (m + 1) * (q : ℤ) := by ring
          rw [hp1, hp2]
          ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      apply mul_left_cancel₀ hq1
      rw [mul_zero, coeff_quad_mul_add_two, hZcoeff, hZcoeff, hZcoeff]
      have ha := scaled_effDivCount_large q g h dimL hRR_large (k + 2) (by omega)
      have hb := scaled_effDivCount_large q g h dimL hRR_large (k + 1) (by omega)
      have hc := scaled_effDivCount_large q g h dimL hRR_large k (by omega)
      have heq : ((q : ℤ) - 1) * ((effDivCount q h dimL (k + 2) : ℤ) -
          ((q : ℤ) + 1) * (effDivCount q h dimL (k + 1) : ℤ) +
          (q : ℤ) * (effDivCount q h dimL k : ℤ)) =
          ((q : ℤ) - 1) * (effDivCount q h dimL (k + 2) : ℤ) -
          ((q : ℤ) + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL (k + 1) : ℤ)) +
          (q : ℤ) * (((q : ℤ) - 1) * (effDivCount q h dimL k : ℤ)) := by ring
      rw [heq, ha, hb, hc]
      have hd1 : k + 2 + 1 - g = (k + 1 - g) + 2 := by omega
      have hd2 : k + 1 + 1 - g = (k + 1 - g) + 1 := by omega
      rw [hd1, hd2, pow_add, pow_add]
      ring
  have hFP : F = (P : PowerSeries ℤ) := by
    ext m
    rw [Polynomial.coeff_coe, hPcoeff]
    by_cases hm : m ≤ 2 * g
    · rw [if_pos hm]
    · rw [if_neg hm, hF_vanish m (by omega)]
  have hF_top : PowerSeries.coeff (2 * g) F = (q : ℤ) ^ g := by
    by_cases hg : g = 0
    · subst hg; simpa using hF0
    · have h2g : 2 * g = (2 * g - 2) + 2 := by omega
      apply mul_left_cancel₀ hq1
      rw [h2g, coeff_quad_mul_add_two, hZcoeff, hZcoeff, hZcoeff]
      have ha := scaled_effDivCount_large q g h dimL hRR_large ((2 * g - 2) + 2) (by omega)
      have hb := scaled_effDivCount_large q g h dimL hRR_large ((2 * g - 2) + 1) (by omega)
      have hc := scaled_effDivCount_dual q g h dimL hRR_dual 0 (by omega)
      simp only [Nat.sub_zero, zero_add, pow_one] at hc
      rw [hA0, mul_one] at hc
      have heq : ((q : ℤ) - 1) * ((effDivCount q h dimL ((2 * g - 2) + 2) : ℤ) -
          ((q : ℤ) + 1) * (effDivCount q h dimL ((2 * g - 2) + 1) : ℤ) +
          (q : ℤ) * (effDivCount q h dimL (2 * g - 2) : ℤ)) =
          ((q : ℤ) - 1) * (effDivCount q h dimL ((2 * g - 2) + 2) : ℤ) -
          ((q : ℤ) + 1) * (((q : ℤ) - 1) * (effDivCount q h dimL ((2 * g - 2) + 1) : ℤ)) +
          ((q : ℤ) - 1) * ((q : ℤ) * (effDivCount q h dimL (2 * g - 2) : ℤ)) := by ring
      rw [heq, ha, hb, hc]
      have hd1 : (2 * g - 2) + 2 + 1 - g = g + 1 := by omega
      have hd2 : (2 * g - 2) + 1 + 1 - g = g := by omega
      rw [hd1, hd2, pow_succ]
      ring
  have hFE : ∀ m : ℕ, m ≤ 2 * g →
      (q : ℤ) ^ m * PowerSeries.coeff (2 * g - m) F = (q : ℤ) ^ g * PowerSeries.coeff m F := by
    intro m hm
    by_cases hg : g = 0
    · subst hg
      have hm0 : m = 0 := by omega
      subst hm0; simp
    · by_cases hm0 : m = 0
      · subst hm0; simp [hF0, hF_top]
      · by_cases hm2g : m = 2 * g
        · subst hm2g
          rw [Nat.sub_self, hF0, hF_top, mul_one, ← pow_add, show g + g = 2 * g by omega]
        · by_cases hm1 : m = 1
          · subst hm1
            by_cases hg1 : g = 1
            · subst hg1; simp
            · apply mul_left_cancel₀ hq1
              have hidx : 2 * g - 1 = (2 * g - 3) + 2 := by omega
              rw [hidx, pow_one, coeff_quad_mul_add_two, coeff_quad_mul_one,
                hZcoeff, hZcoeff, hZcoeff, hZcoeff, hZcoeff]
              have ha := scaled_effDivCount_large q g h dimL hRR_large ((2 * g - 3) + 2) (by omega)
              have hb := scaled_effDivCount_dual q g h dimL hRR_dual 0 (by omega)
              have hc := scaled_effDivCount_dual q g h dimL hRR_dual 1 (by omega)
              simp only [Nat.sub_zero, zero_add, pow_one] at hb
              have hidx1 : (2 * g - 3) + 1 = 2 * g - 2 := by omega
              have hidx2 : 2 * g - 2 - 1 = 2 * g - 3 := by omega
              rw [hidx1]
              rw [hidx2] at hc
              have heq : ((q : ℤ) - 1) * ((q : ℤ) *
                  ((effDivCount q h dimL ((2 * g - 3) + 2) : ℤ) -
                    ((q : ℤ) + 1) * (effDivCount q h dimL (2 * g - 2) : ℤ) +
                    (q : ℤ) * (effDivCount q h dimL (2 * g - 3) : ℤ))) =
                  (q : ℤ) * (((q : ℤ) - 1) * (effDivCount q h dimL ((2 * g - 3) + 2) : ℤ)) -
                  ((q : ℤ) + 1) * (((q : ℤ) - 1) * ((q : ℤ) * (effDivCount q h dimL (2 * g - 2) : ℤ))) +
                  ((q : ℤ) - 1) * ((q : ℤ) ^ 2 * (effDivCount q h dimL (2 * g - 3) : ℤ)) := by ring
              rw [heq, ha, hb, hc]
              have hd : (2 * g - 3) + 2 + 1 - g = g := by omega
              rw [hd]
              ring
          · by_cases hm2g1 : m = 2 * g - 1
            · subst hm2g1
              by_cases hg1 : g = 1
              · subst hg1; simp
              · have h1 : (q : ℤ) ^ 1 * PowerSeries.coeff (2 * g - 1) F =
                    (q : ℤ) ^ g * PowerSeries.coeff 1 F := by
                  apply mul_left_cancel₀ hq1
                  have hidx : 2 * g - 1 = (2 * g - 3) + 2 := by omega
                  rw [hidx, pow_one, coeff_quad_mul_add_two, coeff_quad_mul_one,
                    hZcoeff, hZcoeff, hZcoeff, hZcoeff, hZcoeff]
                  have ha := scaled_effDivCount_large q g h dimL hRR_large ((2 * g - 3) + 2) (by omega)
                  have hb := scaled_effDivCount_dual q g h dimL hRR_dual 0 (by omega)
                  have hc := scaled_effDivCount_dual q g h dimL hRR_dual 1 (by omega)
                  simp only [Nat.sub_zero, zero_add, pow_one] at hb
                  have hidx1 : (2 * g - 3) + 1 = 2 * g - 2 := by omega
                  have hidx2 : 2 * g - 2 - 1 = 2 * g - 3 := by omega
                  rw [hidx1]
                  rw [hidx2] at hc
                  have heq : ((q : ℤ) - 1) * ((q : ℤ) *
                      ((effDivCount q h dimL ((2 * g - 3) + 2) : ℤ) -
                        ((q : ℤ) + 1) * (effDivCount q h dimL (2 * g - 2) : ℤ) +
                        (q : ℤ) * (effDivCount q h dimL (2 * g - 3) : ℤ))) =
                      (q : ℤ) * (((q : ℤ) - 1) * (effDivCount q h dimL ((2 * g - 3) + 2) : ℤ)) -
                      ((q : ℤ) + 1) * (((q : ℤ) - 1) * ((q : ℤ) * (effDivCount q h dimL (2 * g - 2) : ℤ))) +
                      ((q : ℤ) - 1) * ((q : ℤ) ^ 2 * (effDivCount q h dimL (2 * g - 3) : ℤ)) := by ring
                  rw [heq, ha, hb, hc]
                  have hd : (2 * g - 3) + 2 + 1 - g = g := by omega
                  rw [hd]
                  ring
                have hsub : 2 * g - (2 * g - 1) = 1 := by omega
                rw [hsub]
                have hmul := congrArg (fun x => (q : ℤ) ^ (g - 1) * x) h1
                have hp1 : (q : ℤ) ^ (g - 1) * ((q : ℤ) ^ 1 * PowerSeries.coeff (2 * g - 1) F) =
                    (q : ℤ) ^ g * PowerSeries.coeff (2 * g - 1) F := by
                  rw [← mul_assoc, ← pow_add, show g - 1 + 1 = g by omega]
                have hp2 : (q : ℤ) ^ (g - 1) * ((q : ℤ) ^ g * PowerSeries.coeff 1 F) =
                    (q : ℤ) ^ (2 * g - 1) * PowerSeries.coeff 1 F := by
                  rw [← mul_assoc, ← pow_add, show g - 1 + g = 2 * g - 1 by omega]
                rw [hp1, hp2] at hmul
                exact hmul.symm
            · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
              have h2gm : 2 * g - (k + 2) = (2 * g - 4 - k) + 2 := by omega
              apply mul_left_cancel₀ hq1
              rw [h2gm, coeff_quad_mul_add_two, coeff_quad_mul_add_two,
                hZcoeff, hZcoeff, hZcoeff, hZcoeff, hZcoeff, hZcoeff]
              have ha := scaled_effDivCount_dual q g h dimL hRR_dual (k + 2) (by omega)
              have hb := scaled_effDivCount_dual q g h dimL hRR_dual (k + 1) (by omega)
              have hc := scaled_effDivCount_dual q g h dimL hRR_dual k (by omega)
              have hi0 : 2 * g - 2 - (k + 2) = 2 * g - 4 - k := by omega
              have hi1 : 2 * g - 2 - (k + 1) = (2 * g - 4 - k) + 1 := by omega
              have hi2 : 2 * g - 2 - k = (2 * g - 4 - k) + 2 := by omega
              rw [hi0] at ha
              rw [hi1] at hb
              rw [hi2] at hc
              have heq : ((q : ℤ) - 1) * ((q : ℤ) ^ (k + 2) *
                  ((effDivCount q h dimL ((2 * g - 4 - k) + 2) : ℤ) -
                    ((q : ℤ) + 1) * (effDivCount q h dimL ((2 * g - 4 - k) + 1) : ℤ) +
                    (q : ℤ) * (effDivCount q h dimL (2 * g - 4 - k) : ℤ))) =
                  (q : ℤ) * (((q : ℤ) - 1) * ((q : ℤ) ^ (k + 1) *
                    (effDivCount q h dimL ((2 * g - 4 - k) + 2) : ℤ))) -
                  ((q : ℤ) + 1) * (((q : ℤ) - 1) * ((q : ℤ) ^ (k + 1 + 1) *
                    (effDivCount q h dimL ((2 * g - 4 - k) + 1) : ℤ))) +
                  ((q : ℤ) - 1) * ((q : ℤ) ^ (k + 2 + 1) *
                    (effDivCount q h dimL (2 * g - 4 - k) : ℤ)) := by
                have hp2 : (q : ℤ) ^ (k + 2) = (q : ℤ) * (q : ℤ) ^ (k + 1) := by ring
                have hp4 : (q : ℤ) ^ (k + 2 + 1) = (q : ℤ) ^ 2 * (q : ℤ) ^ (k + 1) := by ring
                rw [hp2, hp4]; ring
              rw [heq, ha, hb, hc]
              have hp3 : (q : ℤ) ^ (k + 1 + 1) = (q : ℤ) * (q : ℤ) ^ (k + 1) := by ring
              have hp4 : (q : ℤ) ^ (k + 2 + 1) = (q : ℤ) ^ 2 * (q : ℤ) ^ (k + 1) := by ring
              rw [hp3, hp4]
              ring
  have hP_eval1 : P.eval 1 = (h : ℤ) := by
    have hev : P.eval 1 = ∑ m ∈ Finset.range (2 * g + 1), PowerSeries.coeff m F := by
      simp [P, Polynomial.eval_finsetSum]
    rw [hev]
    by_cases hg : g = 0
    · subst hg
      have hh1 : h = 1 := by
        rcases h0 with ⟨c0, _, hne⟩
        by_contra hne1
        have h2 : 2 ≤ h := by omega
        let c1 : Fin h := ⟨(c0.val + 1) % h, Nat.mod_lt _ (by omega)⟩
        have hcne : c1 ≠ c0 := by
          intro heq
          have hv : (c0.val + 1) % h = c0.val := congrArg Fin.val heq
          have hlt : c0.val < h := c0.isLt
          by_cases hlast : c0.val + 1 = h
          · rw [hlast, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hzero : dimL 0 c1 = 0 := hne c1 hcne
        have hone : dimL 0 c1 = 1 := hRR_large 0 (by omega) c1
        omega
      simp [hF0, hh1]
    · have h2g : 2 * g + 1 = (2 * g - 1) + 2 := by omega
      rw [h2g, sum_coeff_quad_mul, hZcoeff, hZcoeff]
      apply mul_left_cancel₀ hq1
      have ha := scaled_effDivCount_large q g h dimL hRR_large ((2 * g - 1) + 1) (by omega)
      have hb := scaled_effDivCount_large q g h dimL hRR_large (2 * g - 1) (by omega)
      have heq : ((q : ℤ) - 1) * ((effDivCount q h dimL ((2 * g - 1) + 1) : ℤ) -
          (q : ℤ) * (effDivCount q h dimL (2 * g - 1) : ℤ)) =
          ((q : ℤ) - 1) * (effDivCount q h dimL ((2 * g - 1) + 1) : ℤ) -
          (q : ℤ) * (((q : ℤ) - 1) * (effDivCount q h dimL (2 * g - 1) : ℤ)) := by ring
      rw [heq, ha, hb]
      have hd1 : (2 * g - 1) + 1 + 1 - g = g + 1 := by omega
      have hd2 : (2 * g - 1) + 1 - g = g := by omega
      rw [hd1, hd2, pow_succ]
      ring
  have hP_deg : P.natDegree = 2 * g := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hPcoeff, if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hPcoeff, if_pos le_rfl, hF_top]
      exact pow_ne_zero g (by omega)
  refine ⟨P, hFP, hP_deg, ?_, ?_, hP_eval1, ?_⟩
  · rw [hPcoeff, if_pos (Nat.zero_le _), hF0]
  · rw [hPcoeff, if_pos le_rfl, hF_top]
  · intro m hm
    rw [hPcoeff, if_pos (Nat.sub_le _ _), hPcoeff, if_pos hm]
    exact hFE m hm

/-! ### Part 2: Euler Product and Exponential Generating Function Identity -/

private lemma coeff_X_pow_mul (d : ℕ) (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ d * f) =
      if d ≤ n then PowerSeries.coeff (n - d) f else 0 := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    rcases n with _ | n
    · rw [coeff_X_mul_zero, if_neg (by omega)]
    · rw [coeff_X_mul_succ, ih]
      by_cases h : d ≤ n
      · rw [if_pos h, if_pos (by omega), Nat.succ_sub_succ]
      · rw [if_neg h, if_neg (by omega)]

private lemma eulerFactor_mul_inv (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * eulerFactor d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul]
  rcases n with _ | n
  · rw [if_neg (by omega)]
    simp [eulerFactor]
  · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, eulerFactor,
      PowerSeries.coeff_mk]
    by_cases hdn : d ≤ n + 1
    · rw [if_pos hdn]
      have hiff : d ∣ (n + 1) ↔ d ∣ (n + 1 - d) := by
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          have hk1 : 1 ≤ k := by nlinarith
          have : d * (k - 1) + d = d * k := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
          omega
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      by_cases hdvd : d ∣ (n + 1)
      · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
      · rw [if_neg hdvd, if_neg (mt hiff.mpr hdvd), sub_self]
    · rw [if_neg hdn, sub_zero]
      have hndvd : ¬ d ∣ (n + 1) := fun h => by
        have := Nat.le_of_dvd (Nat.succ_pos n) h
        omega
      rw [if_neg hndvd]

private lemma deriv_X_pow (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative ℤ (PowerSeries.X ^ d : PowerSeries ℤ) =
      PowerSeries.C (d : ℤ) * PowerSeries.X ^ d := by
  ext n
  rw [PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_X_mul_zero]
    have h0 : PowerSeries.coeff 0 (PowerSeries.X ^ d : PowerSeries ℤ) = 0 := by
      rw [← mul_one (PowerSeries.X ^ d), coeff_X_pow_mul, if_neg (by omega)]
    rw [h0, mul_zero]
  · rw [coeff_X_mul_succ, PowerSeries.coeff_derivative]
    have h1 : PowerSeries.coeff (n + 1) (PowerSeries.X ^ d : PowerSeries ℤ) =
        if d = n + 1 then 1 else 0 := by
      rw [← mul_one (PowerSeries.X ^ d), coeff_X_pow_mul]
      by_cases hle : d ≤ n + 1
      · rw [if_pos hle, PowerSeries.coeff_one]
        by_cases heq : d = n + 1
        · rw [if_pos (by omega), if_pos heq]
        · rw [if_neg (by omega), if_neg heq]
      · rw [if_neg hle, if_neg (by omega)]
    rw [h1]
    by_cases heq : d = n + 1
    · rw [if_pos heq, heq]; push_cast; ring
    · rw [if_neg heq]; ring

private lemma log_deriv_eulerFactor (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d) =
      eulerFactor d * PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d : ℤ) else 0 := by
  have hinv : (1 - PowerSeries.X ^ d) * eulerFactor d = 1 := eulerFactor_mul_inv d hd
  have hderiv := congrArg (PowerSeries.derivative ℤ) hinv
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub,
    Derivation.map_one_eq_zero, zero_sub] at hderiv
  simp only [smul_eq_mul] at hderiv
  have hmul := congrArg (fun x => PowerSeries.X * eulerFactor d * x) hderiv
  rw [mul_zero] at hmul
  have hXderiv := deriv_X_pow d hd
  have hcalc : PowerSeries.X * eulerFactor d *
      ((1 - PowerSeries.X ^ d) * PowerSeries.derivative ℤ (eulerFactor d) +
        eulerFactor d * -PowerSeries.derivative ℤ (PowerSeries.X ^ d)) =
      ((1 - PowerSeries.X ^ d) * eulerFactor d) *
        (PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d)) -
      eulerFactor d * (eulerFactor d *
        (PowerSeries.X * PowerSeries.derivative ℤ (PowerSeries.X ^ d))) := by ring
  rw [hcalc, hinv, one_mul, hXderiv] at hmul
  have heq : PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d) =
      eulerFactor d * (PowerSeries.C (d : ℤ) * (PowerSeries.X ^ d * eulerFactor d)) := by
    have hsub : PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d) -
        eulerFactor d * (PowerSeries.C (d : ℤ) * (PowerSeries.X ^ d * eulerFactor d)) = 0 := by
      calc
        PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d) -
            eulerFactor d * (PowerSeries.C (d : ℤ) * (PowerSeries.X ^ d * eulerFactor d))
            = PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d) -
                eulerFactor d * (eulerFactor d * (PowerSeries.C (d : ℤ) * PowerSeries.X ^ d)) := by
              ring
        _ = 0 := hmul
    exact sub_eq_zero.mp hsub
  rw [heq]
  congr 1
  ext n
  rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul, PowerSeries.coeff_mk]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    simp only [eulerFactor, PowerSeries.coeff_mk]
    have hpos : 0 < n := by omega
    have hiff : d ∣ (n - d) ↔ d ∣ n := by
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      · rintro ⟨k, hk⟩
        have hk1 : 1 ≤ k := by nlinarith
        refine ⟨k - 1, ?_⟩
        have : d * (k - 1) + d = d * k := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
        omega
    by_cases hdvd : d ∣ n
    · rw [if_pos (hiff.mpr hdvd), if_pos ⟨hpos, hdvd⟩, mul_one]
    · rw [if_neg (mt hiff.mp hdvd), if_neg (fun h => hdvd h.2), mul_zero]
  · rw [if_neg hdn, mul_zero]
    have hnot : ¬ (0 < n ∧ d ∣ n) := fun ⟨hpos, hdvd⟩ =>
      hdn (Nat.le_of_dvd hpos hdvd)
    rw [if_neg hnot]

private lemma log_deriv_eulerFactor_pow (d k : ℕ) (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d ^ k) =
      eulerFactor d ^ k *
        PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d * k : ℤ) else 0 := by
  induction k with
  | zero =>
    simp only [pow_zero, Derivation.map_one_eq_zero, mul_zero, one_mul, Nat.cast_zero, ite_self]
    ext n; simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz]
    simp only [smul_eq_mul]
    have hsplit : PowerSeries.X *
        (eulerFactor d ^ k * PowerSeries.derivative ℤ (eulerFactor d) +
          eulerFactor d * PowerSeries.derivative ℤ (eulerFactor d ^ k)) =
        eulerFactor d ^ k * (PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d)) +
        eulerFactor d * (PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor d ^ k)) := by ring
    rw [hsplit, log_deriv_eulerFactor d hd, ih]
    have hfac : eulerFactor d ^ k * (eulerFactor d *
          PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d : ℤ) else 0) +
        eulerFactor d * (eulerFactor d ^ k *
          PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d * k : ℤ) else 0) =
        eulerFactor d ^ k * eulerFactor d *
          ((PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d : ℤ) else 0) +
            PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then (d * k : ℤ) else 0) := by ring
    rw [hfac]
    congr 1
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h : 0 < n ∧ d ∣ n
    · rw [if_pos h, if_pos h, if_pos h]; push_cast; ring
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

private lemma log_deriv_finset_prod (c : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ d ∈ s, 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative ℤ (∏ d ∈ s, eulerFactor d ^ c d) =
      (∏ d ∈ s, eulerFactor d ^ c d) *
        PowerSeries.mk fun n =>
          ∑ d ∈ s, if 0 < n ∧ d ∣ n then ((d * c d : ℕ) : ℤ) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Derivation.map_one_eq_zero, mul_zero, one_mul, Finset.sum_empty]
    ext n; simp
  | @insert a s ha ih =>
    have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
    have hs1 : ∀ d ∈ s, 1 ≤ d := fun d hd => hs d (Finset.mem_insert_of_mem hd)
    rw [Finset.prod_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have hsplit : PowerSeries.X *
        (eulerFactor a ^ c a * PowerSeries.derivative ℤ (∏ d ∈ s, eulerFactor d ^ c d) +
          (∏ d ∈ s, eulerFactor d ^ c d) * PowerSeries.derivative ℤ (eulerFactor a ^ c a)) =
        eulerFactor a ^ c a *
          (PowerSeries.X * PowerSeries.derivative ℤ (∏ d ∈ s, eulerFactor d ^ c d)) +
        (∏ d ∈ s, eulerFactor d ^ c d) *
          (PowerSeries.X * PowerSeries.derivative ℤ (eulerFactor a ^ c a)) := by ring
    rw [hsplit, ih hs1, log_deriv_eulerFactor_pow a (c a) ha1]
    have hfac : eulerFactor a ^ c a * ((∏ d ∈ s, eulerFactor d ^ c d) *
          PowerSeries.mk fun n => ∑ d ∈ s, if 0 < n ∧ d ∣ n then ((d * c d : ℕ) : ℤ) else 0) +
        (∏ d ∈ s, eulerFactor d ^ c d) * (eulerFactor a ^ c a *
          PowerSeries.mk fun n => if 0 < n ∧ a ∣ n then (a * c a : ℤ) else 0) =
        eulerFactor a ^ c a * (∏ d ∈ s, eulerFactor d ^ c d) *
          ((PowerSeries.mk fun n => if 0 < n ∧ a ∣ n then (a * c a : ℤ) else 0) +
            PowerSeries.mk fun n => ∑ d ∈ s, if 0 < n ∧ d ∣ n then ((d * c d : ℕ) : ℤ) else 0) := by
      ring
    rw [hfac]
    congr 1
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Finset.sum_insert ha]
    push_cast
    rfl

private lemma part2_euler_product_log_deriv (c : ℕ → ℕ) (M m : ℕ) (hm : m ≤ M) :
    PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℤ (eulerProduct c M)) =
      PowerSeries.coeff m
        (eulerProduct c M * PowerSeries.mk fun k => if k = 0 then 0 else (pointCount c k : ℤ)) := by
  unfold eulerProduct
  rw [log_deriv_finset_prod c (Finset.Icc 1 M) (fun d hd => (Finset.mem_Icc.mp hd).1)]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  congr 1
  have hp2 : p.2 ≤ M := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases hpeq : p.2 with _ | k
  · simp
  · rw [if_neg (Nat.succ_ne_zero k)]
    have hkM : k + 1 ≤ M := by omega
    unfold pointCount
    push_cast
    simp only [Nat.succ_pos, true_and]
    have hsub : Finset.Icc 1 (k + 1) ⊆ Finset.Icc 1 M :=
      Finset.Icc_subset_Icc_right hkM
    symm
    refine Finset.sum_subset hsub ?_
    intro d hd hnot
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hgt : k + 1 < d := by
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      exact hnot hd1
    have hndvd : ¬ d ∣ (k + 1) := fun h => by
      have := Nat.le_of_dvd (Nat.succ_pos k) h
      omega
    simp [hndvd]

end OMA.S_mo_138007.Proof

theorem OMA.solution : type_of% @OMA.S_mo_138007.main :=
  ⟨OMA.S_mo_138007.Proof.part1_weil_rationality_and_fe,
   OMA.S_mo_138007.Proof.part2_euler_product_log_deriv⟩
