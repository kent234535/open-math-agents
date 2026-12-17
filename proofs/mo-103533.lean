import OMAStatements.S_mo_103533
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.P_mo_103533

open OMA.S_mo_103533

/-! ### Part 1: Pascal matrix, Bruhat factorization, and explicit section -/

private lemma coeff_X_add_one_pow {R : Type*} [CommRing R] (m k : ℕ) :
    ((Polynomial.X + 1 : Polynomial R) ^ m).coeff k = (Nat.choose m k : R) := by
  rw [add_pow]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro b _ hbk
      simp [Polynomial.coeff_X_pow, hbk.symm]
    · intro hkmem
      exact absurd (Finset.mem_range.mpr (by omega)) hkmem
  · have hchoose : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbm : b < m + 1 := Finset.mem_range.mp hb
    have hbk : k ≠ b := by omega
    simp [Polynomial.coeff_X_pow, hbk]

private lemma choose_mul_choose_eq (a b c : ℕ) (hcb : c ≤ b) :
    Nat.choose a b * Nat.choose b c = Nat.choose a c * Nat.choose (a - c) (b - c) := by
  exact Nat.choose_mul (n := a) hcb

private lemma alternating_choose_sum {R : Type*} [CommRing R] (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (Nat.choose m r : R)) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (-1 : R) (1 : R) m
  have h0 : ((-1 : R) + 1) ^ m = if m = 0 then 1 else 0 := by
    rw [neg_add_cancel]
    cases m with
    | zero => simp
    | succ k => simp
  rw [h0] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

private lemma pascal_mul_inv_entry {R : Type*} [CommRing R] (n : ℕ) (i j : Fin n) :
    (pascalLower n R * pascalLowerInv n R) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : j ≤ i
  · have hsum :
        (∑ k : Fin n, pascalLower n R i k * pascalLowerInv n R k j) =
          ∑ r ∈ Finset.range (i.val - j.val + 1),
            (Nat.choose i.val (j.val + r) : R) *
              ((-1 : R) ^ r * (Nat.choose (j.val + r) j.val : R)) := by
      have h1 :
          (∑ k : Fin n, pascalLower n R i k * pascalLowerInv n R k j) =
            ∑ k ∈ Finset.filter (fun k : Fin n => j ≤ k ∧ k ≤ i) Finset.univ,
              (Nat.choose i.val k.val : R) *
                ((-1 : R) ^ (k.val - j.val) * (Nat.choose k.val j.val : R)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => j ≤ k ∧ k ≤ i)]
        have hzero :
            (∑ k ∈ Finset.filter (fun k : Fin n => ¬ (j ≤ k ∧ k ≤ i)) Finset.univ,
              pascalLower n R i k * pascalLowerInv n R k j) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hnot := (Finset.mem_filter.mp hk).2
          by_cases hjk : j ≤ k
          · have hki : ¬ k ≤ i := fun h => hnot ⟨hjk, h⟩
            simp [pascalLower, hki]
          · simp [pascalLowerInv, hjk]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
        simp [pascalLower, pascalLowerInv, hjk, hki]
      rw [h1]
      symm
      refine Finset.sum_bij (fun r hr => ⟨j.val + r, by
        have := Finset.mem_range.mp hr
        have := i.isLt
        omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        have := Finset.mem_range.mp hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro r₁ _ r₂ _ h
        have := congrArg Fin.val h
        dsimp at this
        omega
      · intro k hk
        have ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
        refine ⟨k.val - j.val, Finset.mem_range.mpr (by omega), ?_⟩
        apply Fin.ext
        dsimp
        have : j.val ≤ k.val := hjk
        omega
      · intro r hr
        have hsub : j.val + r - j.val = r := by omega
        simp [hsub]
    rw [hsum]
    have hfactor :
        (∑ r ∈ Finset.range (i.val - j.val + 1),
          (Nat.choose i.val (j.val + r) : R) *
            ((-1 : R) ^ r * (Nat.choose (j.val + r) j.val : R))) =
          (Nat.choose i.val j.val : R) *
            ∑ r ∈ Finset.range (i.val - j.val + 1),
              (-1 : R) ^ r * (Nat.choose (i.val - j.val) r : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ i.val - j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcm := choose_mul_choose_eq i.val (j.val + r) j.val (by omega)
      have hsub : j.val + r - j.val = r := by omega
      rw [hsub] at hcm
      have hcmR : (Nat.choose i.val (j.val + r) : R) * (Nat.choose (j.val + r) j.val : R) =
          (Nat.choose i.val j.val : R) * (Nat.choose (i.val - j.val) r : R) := by
        have h := congrArg (Nat.cast (R := R)) hcm
        simpa [Nat.cast_mul] using h
      calc
        (Nat.choose i.val (j.val + r) : R) * ((-1 : R) ^ r * (Nat.choose (j.val + r) j.val : R)) =
            (-1 : R) ^ r * ((Nat.choose i.val (j.val + r) : R) * (Nat.choose (j.val + r) j.val : R)) := by ring
        _ = (-1 : R) ^ r * ((Nat.choose i.val j.val : R) * (Nat.choose (i.val - j.val) r : R)) := by rw [hcmR]
        _ = (Nat.choose i.val j.val : R) * ((-1 : R) ^ r * (Nat.choose (i.val - j.val) r : R)) := by ring
    rw [hfactor, alternating_choose_sum]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : i.val - j.val ≠ 0 := by
        have hlt : j < i := lt_of_le_of_ne hij (Ne.symm heq)
        have : j.val < i.val := hlt
        omega
      simp [heq, hne]
  · have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k ≤ i
    · have hjk : ¬ j ≤ k := fun h => hij (le_trans h hki)
      simp [pascalLowerInv, hjk]
    · simp [pascalLower, hki]

private lemma pascal_inv_mul_entry {R : Type*} [CommRing R] (n : ℕ) (i j : Fin n) :
    (pascalLowerInv n R * pascalLower n R) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : j ≤ i
  · have hsum :
        (∑ k : Fin n, pascalLowerInv n R i k * pascalLower n R k j) =
          ∑ r ∈ Finset.range (i.val - j.val + 1),
            ((-1 : R) ^ r * (Nat.choose i.val (i.val - r) : R)) *
              (Nat.choose (i.val - r) j.val : R) := by
      have h1 :
          (∑ k : Fin n, pascalLowerInv n R i k * pascalLower n R k j) =
            ∑ k ∈ Finset.filter (fun k : Fin n => j ≤ k ∧ k ≤ i) Finset.univ,
              ((-1 : R) ^ (i.val - k.val) * (Nat.choose i.val k.val : R)) *
                (Nat.choose k.val j.val : R) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => j ≤ k ∧ k ≤ i)]
        have hzero :
            (∑ k ∈ Finset.filter (fun k : Fin n => ¬ (j ≤ k ∧ k ≤ i)) Finset.univ,
              pascalLowerInv n R i k * pascalLower n R k j) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hnot := (Finset.mem_filter.mp hk).2
          by_cases hjk : j ≤ k
          · have hki : ¬ k ≤ i := fun h => hnot ⟨hjk, h⟩
            simp [pascalLowerInv, hki]
          · simp [pascalLower, hjk]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
        simp [pascalLower, pascalLowerInv, hjk, hki]
      rw [h1]
      symm
      refine Finset.sum_bij (fun r hr => ⟨i.val - r, by
        have := i.isLt
        omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        have := Finset.mem_range.mp hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        have h1' := Finset.mem_range.mp hr₁
        have h2' := Finset.mem_range.mp hr₂
        have := congrArg Fin.val h
        dsimp at this
        omega
      · intro k hk
        have ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
        refine ⟨i.val - k.val, Finset.mem_range.mpr (by omega), ?_⟩
        apply Fin.ext
        dsimp
        have : k.val ≤ i.val := hki
        omega
      · intro r hr
        have := Finset.mem_range.mp hr
        have hsub : i.val - (i.val - r) = r := by omega
        simp [hsub]
    rw [hsum]
    have hfactor :
        (∑ r ∈ Finset.range (i.val - j.val + 1),
          ((-1 : R) ^ r * (Nat.choose i.val (i.val - r) : R)) *
            (Nat.choose (i.val - r) j.val : R)) =
          (Nat.choose i.val j.val : R) *
            ∑ r ∈ Finset.range (i.val - j.val + 1),
              (-1 : R) ^ r * (Nat.choose (i.val - j.val) r : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ i.val - j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcm := choose_mul_choose_eq i.val (i.val - r) j.val (by omega)
      have hsymm : Nat.choose (i.val - j.val) (i.val - r - j.val) = Nat.choose (i.val - j.val) r := by
        have hsub : i.val - j.val - (i.val - r - j.val) = r := by omega
        rw [← Nat.choose_symm (by omega : i.val - r - j.val ≤ i.val - j.val), hsub]
      rw [hsymm] at hcm
      have hcmR : (Nat.choose i.val (i.val - r) : R) * (Nat.choose (i.val - r) j.val : R) =
          (Nat.choose i.val j.val : R) * (Nat.choose (i.val - j.val) r : R) := by
        have h := congrArg (Nat.cast (R := R)) hcm
        simpa [Nat.cast_mul] using h
      calc
        ((-1 : R) ^ r * (Nat.choose i.val (i.val - r) : R)) * (Nat.choose (i.val - r) j.val : R) =
            (-1 : R) ^ r * ((Nat.choose i.val (i.val - r) : R) * (Nat.choose (i.val - r) j.val : R)) := by ring
        _ = (-1 : R) ^ r * ((Nat.choose i.val j.val : R) * (Nat.choose (i.val - j.val) r : R)) := by rw [hcmR]
        _ = (Nat.choose i.val j.val : R) * ((-1 : R) ^ r * (Nat.choose (i.val - j.val) r : R)) := by ring
    rw [hfactor, alternating_choose_sum]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : i.val - j.val ≠ 0 := by
        have hlt : j < i := lt_of_le_of_ne hij (Ne.symm heq)
        have : j.val < i.val := hlt
        omega
      simp [heq, hne]
  · have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k ≤ i
    · have hjk : ¬ j ≤ k := fun h => hij (le_trans h hki)
      simp [pascalLower, hjk]
    · simp [pascalLowerInv, hki]

private lemma bruhat_identity_poly {R : Type*} [CommRing R] (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (if j ≤ i then (Nat.choose i j : R) else 0) =
      ∑ k ∈ Finset.range (n - 1 - i + 1),
        (-1 : R) ^ k * (Nat.choose (n - 1 - i) k : R) *
          (Nat.choose (n - 1 - k) (n - 1 - j) : R) := by
  let p : Polynomial R := (Polynomial.X + 1) ^ i * Polynomial.X ^ (n - 1 - i)
  have hp_eq : p = ∑ k ∈ Finset.range (n - 1 - i + 1),
      Polynomial.C ((-1 : R) ^ k * (Nat.choose (n - 1 - i) k : R)) *
        (Polynomial.X + 1) ^ (n - 1 - k) := by
    have h1 : (Polynomial.X : Polynomial R) = (-1 : Polynomial R) + (Polynomial.X + 1) := by ring
    have hpow : (Polynomial.X : Polynomial R) ^ (n - 1 - i) =
        ∑ k ∈ Finset.range (n - 1 - i + 1),
          (-1 : Polynomial R) ^ k * (Polynomial.X + 1) ^ (n - 1 - i - k) *
            (Nat.choose (n - 1 - i) k : Polynomial R) := by
      conv_lhs => rw [h1]
      rw [add_pow]
    dsimp only [p]
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n - 1 - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : i + (n - 1 - i - k) = n - 1 - k := by omega
    rw [Polynomial.C_mul, map_pow, map_neg, map_one, map_natCast]
    calc
      (Polynomial.X + 1 : Polynomial R) ^ i *
          ((-1 : Polynomial R) ^ k * (Polynomial.X + 1) ^ (n - 1 - i - k) *
            (Nat.choose (n - 1 - i) k : Polynomial R)) =
          (-1 : Polynomial R) ^ k * (Nat.choose (n - 1 - i) k : Polynomial R) *
            ((Polynomial.X + 1) ^ i * (Polynomial.X + 1) ^ (n - 1 - i - k)) := by ring
      _ = (-1 : Polynomial R) ^ k * (Nat.choose (n - 1 - i) k : Polynomial R) *
            (Polynomial.X + 1) ^ (n - 1 - k) := by rw [← pow_add, hexp]
  have hcoeff := congrArg (fun q : Polynomial R => q.coeff (n - 1 - j)) hp_eq
  have hlhs : p.coeff (n - 1 - j) = if j ≤ i then (Nat.choose i j : R) else 0 := by
    dsimp only [p]
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hji : j ≤ i
    · have hle : n - 1 - i ≤ n - 1 - j := by omega
      rw [if_pos hle, if_pos hji, coeff_X_add_one_pow]
      have hsub : n - 1 - j - (n - 1 - i) = i - j := by omega
      rw [hsub, Nat.choose_symm hji]
    · have hlt : ¬ n - 1 - i ≤ n - 1 - j := by omega
      rw [if_neg hlt, if_neg hji]
  have hrhs :
      (∑ k ∈ Finset.range (n - 1 - i + 1),
        Polynomial.C ((-1 : R) ^ k * (Nat.choose (n - 1 - i) k : R)) *
          (Polynomial.X + 1) ^ (n - 1 - k)).coeff (n - 1 - j) =
      ∑ k ∈ Finset.range (n - 1 - i + 1),
        (-1 : R) ^ k * (Nat.choose (n - 1 - i) k : R) *
          (Nat.choose (n - 1 - k) (n - 1 - j) : R) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, coeff_X_add_one_pow]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private lemma bruhat_factorization (n : ℕ) (R : Type*) [CommRing R] :
    pascalLower n R = bruhatB1 n R * longestWeyl n R * bruhatB2 n R := by
  ext i j
  rw [Matrix.mul_apply]
  have hbw : ∀ k : Fin n,
      (bruhatB1 n R * longestWeyl n R) i k =
        if k.val ≤ n - 1 - i.val then (Nat.choose (n - 1 - i.val) k.val : R) else 0 := by
    intro k
    rw [Matrix.mul_apply]
    let l₀ : Fin n := ⟨n - 1 - k.val, by omega⟩
    rw [Finset.sum_eq_single l₀]
    · have hl₀ : l₀.val + k.val + 1 = n := by dsimp [l₀]; omega
      simp only [longestWeyl, Matrix.of_apply, hl₀, ↓reduceIte, mul_one, bruhatB1]
      by_cases hk : k.val ≤ n - 1 - i.val
      · have hle : i ≤ l₀ := by show i.val ≤ l₀.val; dsimp [l₀]; omega
        rw [if_pos hle, if_pos hk]
        have hsub : l₀.val - i.val = (n - 1 - i.val) - k.val := by dsimp [l₀]; omega
        rw [hsub, Nat.choose_symm hk]
      · have hle : ¬ i ≤ l₀ := by show ¬ i.val ≤ l₀.val; dsimp [l₀]; omega
        rw [if_neg hle, if_neg hk]
    · intro l _ hl
      have hne : l.val + k.val + 1 ≠ n := by
        intro heq
        apply hl
        apply Fin.ext
        dsimp [l₀]
        omega
      simp [longestWeyl, hne]
    · intro hmem
      exact absurd (Finset.mem_univ l₀) hmem
  simp_rw [hbw]
  have hsum :
      (∑ k : Fin n,
        (if k.val ≤ n - 1 - i.val then (Nat.choose (n - 1 - i.val) k.val : R) else 0) *
          bruhatB2 n R k j) =
      ∑ k ∈ Finset.range (n - 1 - i.val + 1),
        (-1 : R) ^ k * (Nat.choose (n - 1 - i.val) k : R) *
          (Nat.choose (n - 1 - k) (n - 1 - j.val) : R) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val ≤ n - 1 - i.val)]
    have hzero :
        (∑ k ∈ Finset.filter (fun k : Fin n => ¬ k.val ≤ n - 1 - i.val) Finset.univ,
          (if k.val ≤ n - 1 - i.val then (Nat.choose (n - 1 - i.val) k.val : R) else 0) *
            bruhatB2 n R k j) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hnot := (Finset.mem_filter.mp hk).2
      simp [hnot]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun k hk => ⟨k, by
      have := Finset.mem_range.mp hk
      have := i.isLt
      omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_range.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k₁ _ k₂ _ h
      exact congrArg Fin.val h
    · intro k hk
      have hle := (Finset.mem_filter.mp hk).2
      refine ⟨k.val, Finset.mem_range.mpr (by omega), rfl⟩
    · intro k hk
      have hle : k ≤ n - 1 - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hle, ↓reduceIte, bruhatB2, Matrix.of_apply]
      by_cases hkj : k ≤ j.val
      · have hkjFin : (⟨k, by have := i.isLt; omega⟩ : Fin n) ≤ j := hkj
        rw [if_pos hkjFin]
        have hsymm : Nat.choose (n - 1 - k) (j.val - k) = Nat.choose (n - 1 - k) (n - 1 - j.val) := by
          have hsub : (n - 1 - k) - (j.val - k) = n - 1 - j.val := by omega
          rw [← Nat.choose_symm (by omega : j.val - k ≤ n - 1 - k), hsub]
        rw [hsymm]
        ring
      · have hkjFin : ¬ (⟨k, by have := i.isLt; omega⟩ : Fin n) ≤ j := hkj
        rw [if_neg hkjFin, mul_zero]
        have hch0 : Nat.choose (n - 1 - k) (n - 1 - j.val) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
  rw [hsum]
  simp only [pascalLower, Matrix.of_apply]
  exact bruhat_identity_poly n i.val j.val i.isLt j.isLt

private def bruhatB1Inv (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i ≤ j then (-1 : R) ^ (j.val - i.val) * (Nat.choose (n - 1 - i.val) (j.val - i.val) : R)
    else 0

private lemma longestWeyl_sq (n : ℕ) (R : Type*) [CommRing R] :
    longestWeyl n R * longestWeyl n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k₀ : Fin n := ⟨n - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · have h1 : i.val + k₀.val + 1 = n := by dsimp [k₀]; omega
    simp only [longestWeyl, Matrix.of_apply, h1, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij
      have h2 : k₀.val + i.val + 1 = n := by dsimp [k₀]; omega
      simp [h2]
    · have h2 : k₀.val + j.val + 1 ≠ n := by
        intro heq
        apply hij
        apply Fin.ext
        dsimp [k₀] at heq
        omega
      simp [hij, h2]
  · intro k _ hk
    have hne : i.val + k.val + 1 ≠ n := by
      intro heq
      apply hk
      apply Fin.ext
      dsimp [k₀]
      omega
    simp [longestWeyl, hne]
  · intro hmem
    exact absurd (Finset.mem_univ k₀) hmem

private lemma bruhatB1_mul_inv (n : ℕ) (R : Type*) [CommRing R] :
    bruhatB1 n R * bruhatB1Inv n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i ≤ j
  · have hsum :
        (∑ k : Fin n, bruhatB1 n R i k * bruhatB1Inv n R k j) =
          ∑ r ∈ Finset.range (j.val - i.val + 1),
            (Nat.choose (n - 1 - i.val) (j.val - i.val - r) : R) *
              ((-1 : R) ^ r * (Nat.choose (n - 1 - (j.val - r)) r : R)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => i ≤ k ∧ k ≤ j)]
      have hzero :
          (∑ k ∈ Finset.filter (fun k : Fin n => ¬ (i ≤ k ∧ k ≤ j)) Finset.univ,
            bruhatB1 n R i k * bruhatB1Inv n R k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hnot := (Finset.mem_filter.mp hk).2
        by_cases hik : i ≤ k
        · have hkj : ¬ k ≤ j := fun h => hnot ⟨hik, h⟩
          simp [bruhatB1Inv, hkj]
        · simp [bruhatB1, hik]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun r hr => ⟨j.val - r, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        have := Finset.mem_range.mp hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        have := Finset.mem_range.mp hr₁
        have := Finset.mem_range.mp hr₂
        have := congrArg Fin.val h
        dsimp at this
        omega
      · intro k hk
        have ⟨hik, hkj⟩ := (Finset.mem_filter.mp hk).2
        refine ⟨j.val - k.val, Finset.mem_range.mpr (by omega), ?_⟩
        apply Fin.ext
        dsimp
        have : k.val ≤ j.val := hkj
        omega
      · intro r hr
        have := Finset.mem_range.mp hr
        have h1 : i ≤ (⟨j.val - r, by have := j.isLt; omega⟩ : Fin n) := by show i.val ≤ j.val - r; omega
        have h2 : (⟨j.val - r, by have := j.isLt; omega⟩ : Fin n) ≤ j := by show j.val - r ≤ j.val; omega
        have hs1 : j.val - r - i.val = j.val - i.val - r := by omega
        have hs2 : j.val - (j.val - r) = r := by omega
        simp [bruhatB1, bruhatB1Inv, h1, h2, hs1, hs2]
    rw [hsum]
    have hfactor :
        (∑ r ∈ Finset.range (j.val - i.val + 1),
          (Nat.choose (n - 1 - i.val) (j.val - i.val - r) : R) *
            ((-1 : R) ^ r * (Nat.choose (n - 1 - (j.val - r)) r : R))) =
        (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
          ∑ r ∈ Finset.range (j.val - i.val + 1),
            (-1 : R) ^ r * (Nat.choose (j.val - i.val) r : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ j.val - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hjlt : j.val < n := j.isLt
      have hcm := choose_mul_choose_eq (n - 1 - i.val) (n - 1 - (j.val - r)) (n - 1 - j.val) (by omega)
      have hs1 : Nat.choose (n - 1 - i.val) (n - 1 - (j.val - r)) =
          Nat.choose (n - 1 - i.val) (j.val - i.val - r) := by
        have hsub : (n - 1 - i.val) - (n - 1 - (j.val - r)) = j.val - i.val - r := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      have hs2 : Nat.choose (n - 1 - (j.val - r)) (n - 1 - j.val) =
          Nat.choose (n - 1 - (j.val - r)) r := by
        have hsub : (n - 1 - (j.val - r)) - (n - 1 - j.val) = r := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      have hs3 : Nat.choose (n - 1 - i.val) (n - 1 - j.val) =
          Nat.choose (n - 1 - i.val) (j.val - i.val) := by
        have hsub : (n - 1 - i.val) - (n - 1 - j.val) = j.val - i.val := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      have hs4 : (n - 1 - i.val) - (n - 1 - j.val) = j.val - i.val := by omega
      have hs5 : (n - 1 - (j.val - r)) - (n - 1 - j.val) = r := by omega
      rw [hs1, hs2, hs3, hs4, hs5] at hcm
      have hcmR :
          (Nat.choose (n - 1 - i.val) (j.val - i.val - r) : R) *
            (Nat.choose (n - 1 - (j.val - r)) r : R) =
          (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
            (Nat.choose (j.val - i.val) r : R) := by
        have h := congrArg (Nat.cast (R := R)) hcm
        simpa [Nat.cast_mul] using h
      calc
        (Nat.choose (n - 1 - i.val) (j.val - i.val - r) : R) *
            ((-1 : R) ^ r * (Nat.choose (n - 1 - (j.val - r)) r : R)) =
            (-1 : R) ^ r * ((Nat.choose (n - 1 - i.val) (j.val - i.val - r) : R) *
              (Nat.choose (n - 1 - (j.val - r)) r : R)) := by ring
        _ = (-1 : R) ^ r * ((Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
              (Nat.choose (j.val - i.val) r : R)) := by rw [hcmR]
        _ = (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
              ((-1 : R) ^ r * (Nat.choose (j.val - i.val) r : R)) := by ring
    rw [hfactor, alternating_choose_sum]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : j.val - i.val ≠ 0 := by
        have hlt : i < j := lt_of_le_of_ne hij heq
        have : i.val < j.val := hlt
        omega
      simp [heq, hne]
  · have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i ≤ k
    · have hkj : ¬ k ≤ j := fun h => hij (le_trans hik h)
      simp [bruhatB1Inv, hkj]
    · simp [bruhatB1, hik]

private lemma bruhatB1Inv_mul (n : ℕ) (R : Type*) [CommRing R] :
    bruhatB1Inv n R * bruhatB1 n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i ≤ j
  · have hsum :
        (∑ k : Fin n, bruhatB1Inv n R i k * bruhatB1 n R k j) =
          ∑ r ∈ Finset.range (j.val - i.val + 1),
            ((-1 : R) ^ r * (Nat.choose (n - 1 - i.val) r : R)) *
              (Nat.choose (n - 1 - (i.val + r)) (j.val - i.val - r) : R) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => i ≤ k ∧ k ≤ j)]
      have hzero :
          (∑ k ∈ Finset.filter (fun k : Fin n => ¬ (i ≤ k ∧ k ≤ j)) Finset.univ,
            bruhatB1Inv n R i k * bruhatB1 n R k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hnot := (Finset.mem_filter.mp hk).2
        by_cases hik : i ≤ k
        · have hkj : ¬ k ≤ j := fun h => hnot ⟨hik, h⟩
          simp [bruhatB1, hkj]
        · simp [bruhatB1Inv, hik]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun r hr => ⟨i.val + r, by have := j.isLt; have := Finset.mem_range.mp hr; omega⟩)
        ?_ ?_ ?_ ?_
      · intro r hr
        have := Finset.mem_range.mp hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro r₁ _ r₂ _ h
        have := congrArg Fin.val h
        dsimp at this
        omega
      · intro k hk
        have ⟨hik, hkj⟩ := (Finset.mem_filter.mp hk).2
        refine ⟨k.val - i.val, Finset.mem_range.mpr (by omega), ?_⟩
        apply Fin.ext
        dsimp
        have : i.val ≤ k.val := hik
        omega
      · intro r hr
        have := Finset.mem_range.mp hr
        have h1 : i ≤ (⟨i.val + r, by have := j.isLt; omega⟩ : Fin n) := by show i.val ≤ i.val + r; omega
        have h2 : (⟨i.val + r, by have := j.isLt; omega⟩ : Fin n) ≤ j := by show i.val + r ≤ j.val; omega
        have hs1 : i.val + r - i.val = r := by omega
        have hs2 : j.val - (i.val + r) = j.val - i.val - r := by omega
        simp [bruhatB1, bruhatB1Inv, h1, h2, hs1, hs2]
    rw [hsum]
    have hfactor :
        (∑ r ∈ Finset.range (j.val - i.val + 1),
          ((-1 : R) ^ r * (Nat.choose (n - 1 - i.val) r : R)) *
            (Nat.choose (n - 1 - (i.val + r)) (j.val - i.val - r) : R)) =
        (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
          ∑ r ∈ Finset.range (j.val - i.val + 1),
            (-1 : R) ^ r * (Nat.choose (j.val - i.val) r : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ j.val - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hjlt : j.val < n := j.isLt
      have hcm := choose_mul_choose_eq (n - 1 - i.val) (n - 1 - (i.val + r)) (n - 1 - j.val) (by omega)
      have hs1 : Nat.choose (n - 1 - i.val) (n - 1 - (i.val + r)) =
          Nat.choose (n - 1 - i.val) r := by
        have hsub : (n - 1 - i.val) - (n - 1 - (i.val + r)) = r := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      have hs2 : Nat.choose (n - 1 - (i.val + r)) (n - 1 - j.val) =
          Nat.choose (n - 1 - (i.val + r)) (j.val - i.val - r) := by
        have hsub : (n - 1 - (i.val + r)) - (n - 1 - j.val) = j.val - i.val - r := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      have hs3 : Nat.choose (n - 1 - i.val) (n - 1 - j.val) =
          Nat.choose (n - 1 - i.val) (j.val - i.val) := by
        have hsub : (n - 1 - i.val) - (n - 1 - j.val) = j.val - i.val := by omega
        rw [← Nat.choose_symm (by omega), hsub]
      have hs4 : (n - 1 - i.val) - (n - 1 - j.val) = j.val - i.val := by omega
      have hs5 : (n - 1 - (i.val + r)) - (n - 1 - j.val) = j.val - i.val - r := by omega
      have hs6 : Nat.choose (j.val - i.val) (j.val - i.val - r) = Nat.choose (j.val - i.val) r := by
        exact Nat.choose_symm hrm
      rw [hs1, hs2, hs3, hs4, hs5, hs6] at hcm
      have hcmR :
          (Nat.choose (n - 1 - i.val) r : R) *
            (Nat.choose (n - 1 - (i.val + r)) (j.val - i.val - r) : R) =
          (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
            (Nat.choose (j.val - i.val) r : R) := by
        have h := congrArg (Nat.cast (R := R)) hcm
        simpa [Nat.cast_mul] using h
      calc
        ((-1 : R) ^ r * (Nat.choose (n - 1 - i.val) r : R)) *
            (Nat.choose (n - 1 - (i.val + r)) (j.val - i.val - r) : R) =
            (-1 : R) ^ r * ((Nat.choose (n - 1 - i.val) r : R) *
              (Nat.choose (n - 1 - (i.val + r)) (j.val - i.val - r) : R)) := by ring
        _ = (-1 : R) ^ r * ((Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
              (Nat.choose (j.val - i.val) r : R)) := by rw [hcmR]
        _ = (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) *
              ((-1 : R) ^ r * (Nat.choose (j.val - i.val) r : R)) := by ring
    rw [hfactor, alternating_choose_sum]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : j.val - i.val ≠ 0 := by
        have hlt : i < j := lt_of_le_of_ne hij heq
        have : i.val < j.val := hlt
        omega
      simp [heq, hne]
  · have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i ≤ k
    · have hkj : ¬ k ≤ j := fun h => hij (le_trans hik h)
      simp [bruhatB1, hkj]
    · simp [bruhatB1Inv, hik]

private lemma bruhatB2_eq_diag_mul (n : ℕ) (R : Type*) [CommRing R] :
    bruhatB2 n R = Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val) * bruhatB1 n R := by
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [bruhatB2, bruhatB1, Matrix.of_apply]
  split_ifs <;> ring

private lemma isUpperTri_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
    rw [hB k j hjk, mul_zero]

private lemma isStrictUpper_conj_by_upper {n : ℕ} {R : Type*} [CommRing R]
    {A B Y : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperTri A) (hB : IsUpperTri B) (hY : IsStrictUpper Y) :
    IsStrictUpper (A * Y * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hjk : j < k
  · rw [hB k j hjk, mul_zero]
  · have hki : k ≤ i := le_trans (not_lt.mp hjk) hji
    have hAY : (A * Y) i k = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hli : l < i
      · rw [hA i l hli, zero_mul]
      · have hkl : k ≤ l := le_trans hki (not_lt.mp hli)
        rw [hY l k hkl, mul_zero]
    rw [hAY, zero_mul]

private lemma isStrictUpper_conj_by_w0 {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictLower M) :
    IsStrictUpper (longestWeyl n R * M * longestWeyl n R) := by
  intro i j hji
  rw [Matrix.mul_apply]
  let l₀ : Fin n := ⟨n - 1 - j.val, by omega⟩
  rw [Finset.sum_eq_single l₀]
  · have h1 : (longestWeyl n R * M) i l₀ = 0 := by
      rw [Matrix.mul_apply]
      let k₀ : Fin n := ⟨n - 1 - i.val, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hkl : k₀ ≤ l₀ := by
          show k₀.val ≤ l₀.val
          dsimp [k₀, l₀]
          have : j.val ≤ i.val := hji
          omega
        rw [hM k₀ l₀ hkl, mul_zero]
      · intro k _ hk
        have hne : i.val + k.val + 1 ≠ n := by
          intro heq; apply hk; apply Fin.ext; dsimp [k₀]; omega
        simp [longestWeyl, hne]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    rw [h1, zero_mul]
  · intro l _ hl
    have hne : l.val + j.val + 1 ≠ n := by
      intro heq; apply hl; apply Fin.ext; dsimp [l₀]; omega
    simp [longestWeyl, hne]
  · intro hmem; exact absurd (Finset.mem_univ l₀) hmem

private lemma projStrictLower_eq_of_sub_upper {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (h : IsUpperTri (A - B)) :
    projStrictLower A = projStrictLower B := by
  ext i j
  simp only [projStrictLower, Matrix.of_apply]
  split_ifs with hji
  · have h0 := h i j hji
    simp only [Matrix.sub_apply] at h0
    exact sub_eq_zero.mp h0
  · rfl

private lemma projStrictLower_of_strictLower {n : ℕ} {R : Type*} [CommRing R]
    {Z : Matrix (Fin n) (Fin n) R} (hZ : IsStrictLower Z) :
    projStrictLower Z = Z := by
  ext i j
  simp only [projStrictLower, Matrix.of_apply]
  split_ifs with hji
  · rfl
  · exact (hZ i j (not_lt.mp hji)).symm

private lemma sub_projStrictLower_isUpperTri {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsUpperTri (projStrictLower M - M) := by
  intro i j hji
  simp [projStrictLower, hji]

private lemma bruhat_section_surjective (n : ℕ) (R : Type) [CommRing R]
    (Z : Matrix (Fin n) (Fin n) R) (hZ : IsStrictLower Z) :
    ∃ X : Matrix (Fin n) (Fin n) R,
      IsStrictUpper X ∧
      cotangentMap (pascalLower n R) (pascalLowerInv n R) X = Z := by
  let b1 := bruhatB1 n R
  let b1Inv := bruhatB1Inv n R
  let b2 := bruhatB2 n R
  let b2Inv := bruhatB1Inv n R * Matrix.diagonal (fun j : Fin n => (-1 : R) ^ j.val)
  let w0 := longestWeyl n R
  have hDsq :
      Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val) *
        Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val) = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    · rfl
  have hb1 : b1 * b1Inv = 1 := bruhatB1_mul_inv n R
  have hb1' : b1Inv * b1 = 1 := bruhatB1Inv_mul n R
  have hb2 : b2 * b2Inv = 1 := by
    dsimp only [b2, b2Inv]
    rw [bruhatB2_eq_diag_mul]
    calc
      Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val) * b1 *
          (b1Inv * Matrix.diagonal (fun j : Fin n => (-1 : R) ^ j.val)) =
          Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val) * (b1 * b1Inv) *
            Matrix.diagonal (fun j : Fin n => (-1 : R) ^ j.val) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hb1, Matrix.mul_one, hDsq]
  have hb2' : b2Inv * b2 = 1 := by
    dsimp only [b2, b2Inv]
    rw [bruhatB2_eq_diag_mul]
    calc
      b1Inv * Matrix.diagonal (fun j : Fin n => (-1 : R) ^ j.val) *
          (Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val) * b1) =
          b1Inv * (Matrix.diagonal (fun j : Fin n => (-1 : R) ^ j.val) *
            Matrix.diagonal (fun i : Fin n => (-1 : R) ^ i.val)) * b1 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDsq, Matrix.mul_one, hb1']
  have hw0 : w0 * w0 = 1 := longestWeyl_sq n R
  have hP : pascalLower n R = b1 * w0 * b2 := bruhat_factorization n R
  have hPinv : pascalLowerInv n R = b2Inv * w0 * b1Inv := by
    have hmul : pascalLower n R * (b2Inv * w0 * b1Inv) = 1 := by
      rw [hP]
      calc
        b1 * w0 * b2 * (b2Inv * w0 * b1Inv) =
            b1 * w0 * (b2 * b2Inv) * w0 * b1Inv := by simp only [Matrix.mul_assoc]
        _ = b1 * (w0 * w0) * b1Inv := by rw [hb2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hw0, Matrix.mul_one, hb1]
    have hleft : pascalLowerInv n R * pascalLower n R = 1 := by
      ext i j; exact pascal_inv_mul_entry n i j
    calc
      pascalLowerInv n R = pascalLowerInv n R * 1 := (Matrix.mul_one _).symm
      _ = pascalLowerInv n R * (pascalLower n R * (b2Inv * w0 * b1Inv)) := by rw [hmul]
      _ = (pascalLowerInv n R * pascalLower n R) * (b2Inv * w0 * b1Inv) := (Matrix.mul_assoc _ _ _).symm
      _ = b2Inv * w0 * b1Inv := by rw [hleft, Matrix.one_mul]
  let M := projStrictLower (b1Inv * Z * b1)
  let X := b2Inv * (w0 * M * w0) * b2
  have hM_sl : IsStrictLower M := by
    intro i j hij
    have hnot : ¬ j < i := not_lt.mpr hij
    simp [M, projStrictLower, hnot]
  have hb1_ut : IsUpperTri b1 := by
    intro i j hji
    have hnot : ¬ i ≤ j := not_le.mpr hji
    simp [b1, bruhatB1, hnot]
  have hb1Inv_ut : IsUpperTri b1Inv := by
    intro i j hji
    have hnot : ¬ i ≤ j := not_le.mpr hji
    simp [b1Inv, bruhatB1Inv, hnot]
  have hb2_ut : IsUpperTri b2 := by
    intro i j hji
    have hnot : ¬ i ≤ j := not_le.mpr hji
    simp [b2, bruhatB2, hnot]
  have hb2Inv_ut : IsUpperTri b2Inv := by
    intro i j hji
    dsimp only [b2Inv]
    rw [Matrix.mul_diagonal]
    have h0 : bruhatB1Inv n R i j = 0 := hb1Inv_ut i j hji
    rw [h0, zero_mul]
  refine ⟨X, isStrictUpper_conj_by_upper hb2Inv_ut hb2_ut (isStrictUpper_conj_by_w0 hM_sl), ?_⟩
  unfold cotangentMap
  have hconj : pascalLower n R * X * pascalLowerInv n R = b1 * M * b1Inv := by
    rw [hP, hPinv]
    dsimp only [X]
    calc
      b1 * w0 * b2 * (b2Inv * (w0 * M * w0) * b2) * (b2Inv * w0 * b1Inv) =
          b1 * w0 * (b2 * b2Inv) * w0 * M * w0 * (b2 * b2Inv) * w0 * b1Inv := by
          simp only [Matrix.mul_assoc]
      _ = b1 * (w0 * w0) * M * (w0 * w0) * b1Inv := by
          rw [hb2, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = b1 * M * b1Inv := by
          rw [hw0, Matrix.mul_one, Matrix.mul_one]
  rw [hconj]
  have hdiff : b1 * M * b1Inv - Z = b1 * (M - b1Inv * Z * b1) * b1Inv := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc
      Z = 1 * Z * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (b1 * b1Inv) * Z * (b1 * b1Inv) := by rw [hb1]
      _ = b1 * (b1Inv * Z * b1) * b1Inv := by simp only [Matrix.mul_assoc]
  have hsub_ut : IsUpperTri (b1 * M * b1Inv - Z) := by
    rw [hdiff]
    exact isUpperTri_mul (isUpperTri_mul hb1_ut (sub_projStrictLower_isUpperTri _)) hb1Inv_ut
  rw [projStrictLower_eq_of_sub_upper hsub_ut, projStrictLower_of_strictLower hZ]

/-! ### Part 2: Torus `T`-equivariance -/

private lemma torus_equivariance (n : ℕ) (R : Type) [CommRing R]
    (d dInv : Fin n → R) (hd : ∀ i, d i * dInv i = 1)
    (u uInv X : Matrix (Fin n) (Fin n) R) :
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal d
    let DInv : Matrix (Fin n) (Fin n) R := Matrix.diagonal dInv
    cotangentMap (D * u * DInv) (D * uInv * DInv) (D * X * DInv) =
      D * cotangentMap u uInv X * DInv ∧
    ∀ i j : Fin n, j < i →
      cotangentMap (D * u * DInv) (D * uInv * DInv) (D * X * DInv) i j =
        d i * dInv j * cotangentMap u uInv X i j := by
  intro D DInv
  have hDD : DInv * D = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [mul_comm, hd i]
    · rfl
  have hprod : (D * u * DInv) * (D * X * DInv) * (D * uInv * DInv) = D * (u * X * uInv) * DInv := by
    calc
      D * u * DInv * (D * X * DInv) * (D * uInv * DInv) =
          D * u * (DInv * D) * X * (DInv * D) * uInv * DInv := by simp only [Matrix.mul_assoc]
      _ = D * (u * X * uInv) * DInv := by
          rw [hDD, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have heq : cotangentMap (D * u * DInv) (D * uInv * DInv) (D * X * DInv) =
      D * cotangentMap u uInv X * DInv := by
    unfold cotangentMap
    rw [hprod]
    ext i j
    simp only [projStrictLower, Matrix.of_apply, D, DInv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    split_ifs <;> ring
  refine ⟨heq, fun i j _ => ?_⟩
  rw [heq]
  simp only [D, DInv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-! ### Part 3: Concrete image characterization for `SL_2` -/

private lemma sl2_eval (R : Type) [CommRing R] (x y : R) :
    sl2U y * sl2U (-y) = 1 ∧
    cotangentMap (sl2U y) (sl2U (-y)) (sl2X x) ⟨1, by decide⟩ ⟨0, by decide⟩ = -(x * y ^ 2) := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [sl2U]
  · unfold cotangentMap projStrictLower
    simp only [Matrix.of_apply, show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide, ↓reduceIte]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2U, sl2X, Matrix.of_apply]
    simp
    ring

private noncomputable def sl2Exp (k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (2 * k)

private lemma sl2Exp_apply_zero (k : ℕ) : sl2Exp k 0 = k := by
  simp [sl2Exp]

private lemma sl2Exp_apply_one (k : ℕ) : sl2Exp k 1 = 2 * k := by
  simp [sl2Exp]

private lemma sl2Exp_eq_iff (k : ℕ) (d : Fin 2 →₀ ℕ) :
    sl2Exp k = d ↔ d 0 = k ∧ d 1 = 2 * k := by
  constructor
  · rintro rfl
    exact ⟨sl2Exp_apply_zero k, sl2Exp_apply_one k⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simp [sl2Exp, h0]
    · simp [sl2Exp, h1]

private lemma sl2Comorphism_monomial {R : Type*} [CommRing R] (k : ℕ) (c : R) :
    sl2Comorphism R (Polynomial.monomial k c) =
      MvPolynomial.monomial (sl2Exp k) ((-1 : R) ^ k * c) := by
  unfold sl2Comorphism
  change Polynomial.eval₂ MvPolynomial.C (-MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) (Polynomial.monomial k c) = _
  rw [Polynomial.eval₂_monomial]
  have hpow : (-MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) R) ^ k =
      MvPolynomial.monomial (sl2Exp k) ((-1 : R) ^ k) := by
    have hbase : (-MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) R) =
        MvPolynomial.C (-1 : R) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by
      simp
    rw [hbase, mul_pow, mul_pow, ← pow_mul, ← map_pow]
    have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ k =
        MvPolynomial.monomial (Finsupp.single 0 k) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hx1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (2 * k) =
        MvPolynomial.monomial (Finsupp.single 1 (2 * k)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hx0, hx1, MvPolynomial.monomial_mul, mul_one, MvPolynomial.C_mul_monomial, mul_one]
    rfl
  rw [hpow, MvPolynomial.C_mul_monomial, mul_comm]

private lemma sl2Comorphism_coeff {R : Type*} [CommRing R] (f : Polynomial R) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d (sl2Comorphism R f) =
      if d 1 = 2 * d 0 then (-1 : R) ^ (d 0) * f.coeff (d 0) else 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial k c =>
    rw [sl2Comorphism_monomial, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h1 : d 1 = 2 * d 0
    · rw [if_pos h1]
      by_cases h0 : k = d 0
      · subst h0
        have heq : sl2Exp (d 0) = d := (sl2Exp_eq_iff (d 0) d).mpr ⟨rfl, h1⟩
        simp [heq]
      · have hne : sl2Exp k ≠ d := by
          intro h
          exact h0 ((sl2Exp_eq_iff k d).mp h).1.symm
        simp [h0, hne]
    · rw [if_neg h1]
      have hne : sl2Exp k ≠ d := by
        intro h
        have ⟨h0, h2⟩ := (sl2Exp_eq_iff k d).mp h
        rw [h0] at h1
        exact h1 h2
      simp [hne]

private lemma sl2_comorphism_characterization (R : Type) [CommRing R] :
    Function.Injective (sl2Comorphism R) ∧
    ∀ P : MvPolynomial (Fin 2) R,
      P ∈ Set.range (sl2Comorphism R) ↔
        ∀ d : Fin 2 →₀ ℕ, MvPolynomial.coeff d P ≠ 0 → d 1 = 2 * d 0 := by
  constructor
  · intro f₁ f₂ h
    ext k
    have hc := congrArg (MvPolynomial.coeff (sl2Exp k)) h
    rw [sl2Comorphism_coeff, sl2Comorphism_coeff] at hc
    simp only [sl2Exp_apply_zero, sl2Exp_apply_one, ↓reduceIte] at hc
    have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      f₁.coeff k = ((-1 : R) ^ k * (-1 : R) ^ k) * f₁.coeff k := by rw [hsq, one_mul]
      _ = (-1 : R) ^ k * ((-1 : R) ^ k * f₁.coeff k) := by ring
      _ = (-1 : R) ^ k * ((-1 : R) ^ k * f₂.coeff k) := by rw [hc]
      _ = ((-1 : R) ^ k * (-1 : R) ^ k) * f₂.coeff k := by ring
      _ = f₂.coeff k := by rw [hsq, one_mul]
  · intro P
    constructor
    · rintro ⟨f, rfl⟩ d hd
      rw [sl2Comorphism_coeff] at hd
      by_contra hne
      rw [if_neg hne] at hd
      exact hd rfl
    · intro hsupp
      let f : Polynomial R :=
        ∑ d ∈ P.support, Polynomial.monomial (d 0) ((-1 : R) ^ (d 0) * MvPolynomial.coeff d P)
      refine ⟨f, ?_⟩
      dsimp only [f]
      rw [map_sum]
      have hterm :
          (∑ d ∈ P.support,
            sl2Comorphism R (Polynomial.monomial (d 0) ((-1 : R) ^ (d 0) * MvPolynomial.coeff d P))) =
          ∑ d ∈ P.support, MvPolynomial.monomial d (MvPolynomial.coeff d P) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [sl2Comorphism_monomial]
        have hd1 : d 1 = 2 * d 0 := hsupp d (MvPolynomial.mem_support_iff.mp hd)
        have hexp : sl2Exp (d 0) = d := (sl2Exp_eq_iff (d 0) d).mpr ⟨rfl, hd1⟩
        have hsq : (-1 : R) ^ (d 0) * (-1 : R) ^ (d 0) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        rw [hexp, ← mul_assoc, hsq, one_mul]
      rw [hterm]
      exact (MvPolynomial.as_sum P).symm

private lemma sl2_not_surjective (R : Type) [CommRing R] [Nontrivial R] :
    MvPolynomial.X (0 : Fin 2) ∉ Set.range (sl2Comorphism R) ∧
    MvPolynomial.X (1 : Fin 2) ∉ Set.range (sl2Comorphism R) := by
  have hchar := (sl2_comorphism_characterization R).2
  constructor
  · intro h
    have h0 := (hchar (MvPolynomial.X 0)).mp h (Finsupp.single 0 1)
    have hc : MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ≠ 0 := by
      rw [MvPolynomial.coeff_X]
      simp
    have heq := h0 hc
    simp at heq
  · intro h
    have h1 := (hchar (MvPolynomial.X 1)).mp h (Finsupp.single 1 1)
    have hc : MvPolynomial.coeff (Finsupp.single 1 1) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ≠ 0 := by
      rw [MvPolynomial.coeff_X]
      simp
    have heq := h1 hc
    simp at heq

/-! ### Part 4: Explicit generating `T`-eigenfunctions for `SL_3` -/

private lemma sl3_generators (R : Type) [CommRing R] (a b c x y w : R) :
    sl3U a b c * sl3UInv a b c = 1 ∧
    cotangentMap (sl3U a b c) (sl3UInv a b c) (sl3X x y w) ⟨1, by decide⟩ ⟨0, by decide⟩ =
      -(a ^ 2 * x) + (a * w + y) * (a * b - c) ∧
    cotangentMap (sl3U a b c) (sl3UInv a b c) (sl3X x y w) ⟨2, by decide⟩ ⟨1, by decide⟩ =
      c * x - b * (c * w + b * y) ∧
    cotangentMap (sl3U a b c) (sl3UInv a b c) (sl3X x y w) ⟨2, by decide⟩ ⟨0, by decide⟩ =
      -(a * c * x) + (c * w + b * y) * (a * b - c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (simp [sl3U, sl3UInv]; try ring)
  · unfold cotangentMap projStrictLower
    simp only [Matrix.of_apply, show (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩ by decide, ↓reduceIte]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, sl3U, sl3UInv, sl3X, Matrix.of_apply]
    simp
    ring
  · unfold cotangentMap projStrictLower
    simp only [Matrix.of_apply, show (⟨1, by decide⟩ : Fin 3) < ⟨2, by decide⟩ by decide, ↓reduceIte]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, sl3U, sl3UInv, sl3X, Matrix.of_apply]
    simp
    ring
  · unfold cotangentMap projStrictLower
    simp only [Matrix.of_apply, show (⟨0, by decide⟩ : Fin 3) < ⟨2, by decide⟩ by decide, ↓reduceIte]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, sl3U, sl3UInv, sl3X, Matrix.of_apply]
    simp
    ring

end OMA.P_mo_103533

theorem OMA.solution : type_of% @OMA.S_mo_103533.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n R _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro i; simp [OMA.S_mo_103533.pascalLower]
      · intro i j hij
        have hnot : ¬ j ≤ i := not_le.mpr hij
        simp [OMA.S_mo_103533.pascalLower, hnot]
    · intro i j hji
      have hnot : ¬ i ≤ j := not_le.mpr hji
      simp [OMA.S_mo_103533.bruhatB1, hnot]
    · intro i j hji
      have hnot : ¬ i ≤ j := not_le.mpr hji
      simp [OMA.S_mo_103533.bruhatB2, hnot]
    · ext i j; exact OMA.P_mo_103533.pascal_mul_inv_entry n i j
    · ext i j; exact OMA.P_mo_103533.pascal_inv_mul_entry n i j
    · exact OMA.P_mo_103533.bruhat_factorization n R
  · intro n R _ Z hZ
    exact OMA.P_mo_103533.bruhat_section_surjective n R Z hZ
  · intro n R _ α f₁ f₂ h Z hZ
    obtain ⟨X, hX, hmap⟩ := OMA.P_mo_103533.bruhat_section_surjective n R Z hZ
    have hu : OMA.S_mo_103533.IsUnitLower (OMA.S_mo_103533.pascalLower n R) := by
      constructor
      · intro i; simp [OMA.S_mo_103533.pascalLower]
      · intro i j hij
        have hnot : ¬ j ≤ i := not_le.mpr hij
        simp [OMA.S_mo_103533.pascalLower, hnot]
    have hmul1 : OMA.S_mo_103533.pascalLower n R * OMA.S_mo_103533.pascalLowerInv n R = 1 := by
      ext i j; exact OMA.P_mo_103533.pascal_mul_inv_entry n i j
    have hmul2 : OMA.S_mo_103533.pascalLowerInv n R * OMA.S_mo_103533.pascalLower n R = 1 := by
      ext i j; exact OMA.P_mo_103533.pascal_inv_mul_entry n i j
    have heq := h (OMA.S_mo_103533.pascalLower n R) (OMA.S_mo_103533.pascalLowerInv n R) X
      hu hmul1 hmul2 hX
    rw [hmap] at heq
    exact heq
  · intro n R _ d dInv hd u uInv X
    exact OMA.P_mo_103533.torus_equivariance n R d dInv hd u uInv X
  · intro R _ x y
    exact OMA.P_mo_103533.sl2_eval R x y
  · intro R _
    exact OMA.P_mo_103533.sl2_comorphism_characterization R
  · intro R _ _
    exact OMA.P_mo_103533.sl2_not_surjective R
  · intro R _ a b c x y w
    exact OMA.P_mo_103533.sl3_generators R a b c x y w
