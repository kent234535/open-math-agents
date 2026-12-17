import OMAStatements.S_mo_275595
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open OMA.S_mo_275595

namespace OMA.P_mo_275595

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.sinh x < 0 := by
  rw [Real.sinh_eq]
  have hlt : Real.exp x < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact ne_of_lt (sinh_neg_of_neg hlt)
  · exact ne_of_gt (sinh_pos_of_pos hgt)

private lemma complex_add_mul_I_ne_zero (x t : ℝ) (ht : t ≠ 0) :
    (x : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  exact ht him

private lemma norm_sq_add_mul_I (x t : ℝ) :
    ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private lemma gamma_norm_sq_add_one (x t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma (((x + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      (t ^ 2 + x ^ 2) * ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hne := complex_add_mul_I_ne_zero x t ht
  have heq : (((x + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((x : ℂ) + (t : ℂ) * Complex.I) + 1 := by
    push_cast
    ring
  rw [heq, Complex.Gamma_add_one _ hne, norm_mul, mul_pow, norm_sq_add_mul_I]

private lemma gamma_norm_sq_half_imag (t : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_conj : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext
    · simp [s]
      ring
    · simp [s]
  have hprod : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    rw [← Complex.Gamma_conj, hs_conj, Complex.Gamma_mul_Gamma_one_sub]
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (Real.cosh (Real.pi * t) : ℂ) := by
    have harg : (Real.pi : ℂ) * s = ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
      simp only [s]
      push_cast
      ring
    rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I]
    simp [Complex.ofReal_cosh]
  have hnorm_c : ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfull : ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    rw [hnorm_c, hprod, hsin, Complex.ofReal_div]
  exact Complex.ofReal_injective hfull

private lemma gamma_norm_sq_pure_imag (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (t * Real.sinh (Real.pi * t)) := by
  set s : ℂ := (t : ℂ) * Complex.I
  have hs_conj : starRingEnd ℂ s = -s := by
    apply Complex.ext <;> simp [s]
  have hne : -s ≠ 0 := by
    have h1 := complex_add_mul_I_ne_zero 0 t ht
    simp only [Complex.ofReal_zero, zero_add] at h1
    exact neg_ne_zero.mpr h1
  have h1s : 1 - s = (-s) + 1 := by ring
  have hprod : (-s) * (Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    rw [← Complex.Gamma_conj, hs_conj]
    have h := Complex.Gamma_mul_Gamma_one_sub s
    rw [h1s, Complex.Gamma_add_one (-s) hne] at h
    calc
      (-s) * (Complex.Gamma s * Complex.Gamma (-s)) =
          Complex.Gamma s * ((-s) * Complex.Gamma (-s)) := by ring
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := h
  have hsin : Complex.sin ((Real.pi : ℂ) * s) =
      (Real.sinh (Real.pi * t) : ℂ) * Complex.I := by
    have harg : (Real.pi : ℂ) * s = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      simp only [s]
      push_cast
      ring
    rw [harg, Complex.sin_mul_I]
    simp [Complex.ofReal_sinh]
  have hnorm_c : ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsinh_ne : (Real.sinh (Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sinh_ne_zero_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hmul : (t : ℂ) * ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) / (Real.sinh (Real.pi * t) : ℂ) := by
    have hI := congrArg (· * Complex.I) hprod
    rw [← hnorm_c, hsin] at hI
    have hlhs : (-s) * ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) := by
      simp only [s]
      calc
        -((t : ℂ) * Complex.I) * ((‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
              Complex.I
            = -(t : ℂ) * ((‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
                (Complex.I * Complex.I) := by ring
        _ = (t : ℂ) * ((‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_mul_I]
              ring
    have hrhs : (Real.pi : ℂ) / ((Real.sinh (Real.pi * t) : ℂ) * Complex.I) * Complex.I =
        (Real.pi : ℂ) / (Real.sinh (Real.pi * t) : ℂ) := by
      field_simp [hsinh_ne, Complex.I_ne_zero]
    rw [hlhs, hrhs] at hI
    exact hI
  have hfull : ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / (t * Real.sinh (Real.pi * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    apply mul_left_cancel₀ ht_ne
    rw [hmul]
    field_simp [ht_ne, hsinh_ne]
  exact Complex.ofReal_injective hfull

private lemma gamma_norm_sq_pure_imag_pos (t : ℝ) (ht : t ≠ 0) :
    0 < ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 := by
  rw [gamma_norm_sq_pure_imag t ht]
  have hts : 0 < t * Real.sinh (Real.pi * t) := by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact mul_pos_of_neg_of_neg hlt (sinh_neg_of_neg (mul_neg_of_pos_of_neg Real.pi_pos hlt))
    · exact mul_pos hgt (sinh_pos_of_pos (mul_pos Real.pi_pos hgt))
  exact div_pos Real.pi_pos hts

private lemma gamma_ratio_odd_aux (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma ((k : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
        ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
      ∏ j ∈ Finset.range k, (t ^ 2 + (j : ℝ) ^ 2) := by
  induction k with
  | zero =>
    have hpos := gamma_norm_sq_pure_imag_pos t ht
    simp [div_self (ne_of_gt hpos)]
  | succ k ih =>
    have hstep := gamma_norm_sq_add_one (k : ℝ) t ht
    have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast] at hstep
    simp only [Complex.ofReal_natCast] at hstep
    rw [hstep, mul_div_assoc, ih, Finset.prod_range_succ, mul_comm]

private lemma gamma_ratio_even_int_aux (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
        ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
      t * Real.tanh (Real.pi * t) *
        ∏ j ∈ Finset.range k, (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
    rw [gamma_norm_sq_half_imag t, gamma_norm_sq_pure_imag t ht, Real.tanh_eq_sinh_div_cosh]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcosh : Real.cosh (Real.pi * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hsinh : Real.sinh (Real.pi * t) ≠ 0 :=
      sinh_ne_zero_of_ne_zero (mul_ne_zero hpi ht)
    field_simp [hpi, hcosh, hsinh, ht]
  | succ k ih =>
    have hstep := gamma_norm_sq_add_one ((k : ℝ) + 1 / 2) t ht
    have hcast : ((((k : ℝ) + 1 / 2 + 1 : ℝ) : ℂ)) =
        ((((k + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast] at hstep
    rw [hstep, mul_div_assoc, ih, Finset.prod_range_succ]
    ring

private lemma gamma_ratio_even_half_aux (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma (((k + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
        ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      t * (Real.tanh (Real.pi * t))⁻¹ *
        ∏ j ∈ Finset.range k, (t ^ 2 + ((j : ℝ) + 1) ^ 2) := by
  induction k with
  | zero =>
    simp only [zero_add, Nat.cast_one, Finset.range_zero, Finset.prod_empty, mul_one]
    have hstep := gamma_norm_sq_add_one 0 t ht
    simp only [zero_add, Complex.ofReal_one, Complex.ofReal_zero, sq, mul_zero, add_zero] at hstep
    have h1 : ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 =
        t ^ 2 * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 := by
      simpa [sq] using hstep
    rw [h1, gamma_norm_sq_pure_imag t ht, gamma_norm_sq_half_imag t, Real.tanh_eq_sinh_div_cosh]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcosh : Real.cosh (Real.pi * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hsinh : Real.sinh (Real.pi * t) ≠ 0 :=
      sinh_ne_zero_of_ne_zero (mul_ne_zero hpi ht)
    field_simp [hpi, hcosh, hsinh, ht]
  | succ k ih =>
    have hstep := gamma_norm_sq_add_one ((k + 1 : ℕ) : ℝ) t ht
    have hcast : ((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = (((k + 1 + 1 : ℕ) : ℂ)) := by
      push_cast
      ring
    rw [hcast] at hstep
    simp only [Complex.ofReal_natCast] at hstep
    rw [hstep, mul_div_assoc, ih, Finset.prod_range_succ]
    push_cast
    ring

private lemma rhoB_pos (m : ℕ) (i : Fin (m - 1)) : 0 < rhoB m i := by
  unfold rhoB
  have h1 : 1 ≤ m - 1 - i.1 := Nat.le_sub_of_add_le (by linarith [i.2])
  have h1r : (1 : ℝ) ≤ ((m - 1 - i.1 : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

private lemma rhoB_strictAnti (m : ℕ) {i j : Fin (m - 1)} (hij : i < j) :
    rhoB m j < rhoB m i := by
  unfold rhoB
  have hlt : m - 1 - j.1 < m - 1 - i.1 :=
    Nat.sub_lt_sub_left (lt_trans hij j.2) hij
  have hltr : ((m - 1 - j.1 : ℕ) : ℝ) < ((m - 1 - i.1 : ℕ) : ℝ) := by exact_mod_cast hlt
  linarith

private lemma rhoD_nonneg (m : ℕ) (i : Fin (m - 1)) : 0 ≤ rhoD m i := by
  unfold rhoD
  exact Nat.cast_nonneg _

private lemma rhoD_strictAnti (m : ℕ) {i j : Fin (m - 1)} (hij : i < j) :
    rhoD m j < rhoD m i := by
  unfold rhoD
  have hi : i.1 < m - 2 := by
    have hj : j.1 < m - 1 := j.2
    have hlt : i.1 < j.1 := hij
    have hle : i.1 + 1 < m - 1 := lt_of_le_of_lt hlt hj
    have hle2 : i.1 + 2 < m := by
      have hsub := Nat.add_lt_of_lt_sub hle
      linarith
    exact Nat.lt_sub_of_add_lt hle2
  have hlt : m - 2 - j.1 < m - 2 - i.1 := Nat.sub_lt_sub_left hi hij
  exact_mod_cast hlt

private lemma weylDimB_zero (m : ℕ) : weylDimB m (fun _ => 0) = 1 := by
  unfold weylDimB
  have h1 : (∏ i : Fin (m - 1), (0 + rhoB m i) / rhoB m i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [zero_add, div_self (ne_of_gt (rhoB_pos m i))]
  have h2 : (∏ i : Fin (m - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => i < j),
      ((0 + rhoB m i) ^ 2 - (0 + rhoB m j) ^ 2) /
        ((rhoB m i) ^ 2 - (rhoB m j) ^ 2)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply Finset.prod_eq_one
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hpos : 0 < (rhoB m i) ^ 2 - (rhoB m j) ^ 2 := by
      have hlt := rhoB_strictAnti m hij
      have hjp := rhoB_pos m j
      nlinarith
    simp [div_self (ne_of_gt hpos)]
  rw [h1, h2, mul_one]

private lemma weylDimD_zero (m : ℕ) : weylDimD m (fun _ => 0) = 1 := by
  unfold weylDimD
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hpos : 0 < (rhoD m i) ^ 2 - (rhoD m j) ^ 2 := by
    have hlt := rhoD_strictAnti m hij
    have hjn := rhoD_nonneg m j
    nlinarith
  simp [div_self (ne_of_gt hpos)]

private lemma weylDimB_pos (m : ℕ) (a : Fin (m - 1) → ℝ) (hdom : IsDominantB m a) :
    0 < weylDimB m a := by
  unfold weylDimB
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    exact div_pos (by linarith [hdom.1 i, rhoB_pos m i]) (rhoB_pos m i)
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hr := rhoB_strictAnti m hij
    have hjp := rhoB_pos m j
    have ha := hdom.2 i j hij
    have haj := hdom.1 j
    apply div_pos <;> nlinarith

private lemma weylDimD_pos (m : ℕ) (a : Fin (m - 1) → ℝ) (hdom : IsDominantD m a) :
    0 < weylDimD m a := by
  unfold weylDimD
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hr := rhoD_strictAnti m hij
  have hjn := rhoD_nonneg m j
  have ha := hdom i j hij
  have habs : -a i ≤ a j ∧ a j ≤ a i := abs_le.mp ha
  apply div_pos
  · nlinarith [habs.1, habs.2]
  · nlinarith

private lemma prod_fin_reflect (k : ℕ) (f : ℕ → ℝ) :
    (∏ i : Fin k, f (k - 1 - i.1)) = ∏ j ∈ Finset.range k, f j := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f (k - 1 - i)) k]
  exact Finset.prod_range_reflect f k

private lemma nat_sub_eq_pred_succ {n i : ℕ} (hi : i < n) :
    n - i = (n - 1 - i) + 1 := by
  have h1 : n - 1 - i = n - (i + 1) := by
    rw [Nat.sub_sub, add_comm 1 i]
  rw [h1]
  have h2 : i + 1 ≤ n := hi
  have h3 : n - (i + 1) + (i + 1) = n := Nat.sub_add_cancel h2
  exact (Nat.sub_eq_iff_eq_add (Nat.le_of_lt hi)).mpr (by linarith)

private lemma prod_rhoB_zero (m : ℕ) (t : ℝ) :
    (∏ i : Fin (m - 1), (t ^ 2 + (0 + rhoB m i) ^ 2)) =
      ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) := by
  have heq : (∏ i : Fin (m - 1), (t ^ 2 + (0 + rhoB m i) ^ 2)) =
      ∏ i : Fin (m - 1), (t ^ 2 + (((m - 1 - 1 - i.1 : ℕ) : ℝ) + 1 / 2) ^ 2) := by
    apply Finset.prod_congr rfl
    intro i _
    unfold rhoB
    rw [nat_sub_eq_pred_succ i.2]
    push_cast
    ring
  rw [heq]
  exact prod_fin_reflect (m - 1) (fun j => t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2)

private lemma prod_rhoB_half (m : ℕ) (t : ℝ) :
    (∏ i : Fin (m - 1), (t ^ 2 + (1 / 2 + rhoB m i) ^ 2)) =
      ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1) ^ 2) := by
  have heq : (∏ i : Fin (m - 1), (t ^ 2 + (1 / 2 + rhoB m i) ^ 2)) =
      ∏ i : Fin (m - 1), (t ^ 2 + (((m - 1 - 1 - i.1 : ℕ) : ℝ) + 1) ^ 2) := by
    apply Finset.prod_congr rfl
    intro i _
    unfold rhoB
    rw [nat_sub_eq_pred_succ i.2]
    push_cast
    ring
  rw [heq]
  exact prod_fin_reflect (m - 1) (fun j => t ^ 2 + ((j : ℝ) + 1) ^ 2)

private lemma prod_rhoD_zero (m : ℕ) (t : ℝ) :
    (∏ i : Fin (m - 1), (t ^ 2 + (0 + rhoD m i) ^ 2)) =
      ∏ j ∈ Finset.range (m - 1), (t ^ 2 + (j : ℝ) ^ 2) := by
  have heq : (∏ i : Fin (m - 1), (t ^ 2 + (0 + rhoD m i) ^ 2)) =
      ∏ i : Fin (m - 1), (t ^ 2 + (((m - 1 - 1 - i.1 : ℕ) : ℝ)) ^ 2) := by
    apply Finset.prod_congr rfl
    intro i _
    unfold rhoD
    rw [zero_add, show m - 1 - 1 = m - 2 from Nat.sub_sub m 1 1]
  rw [heq]
  exact prod_fin_reflect (m - 1) (fun j => t ^ 2 + (j : ℝ) ^ 2)

private lemma pi_rpow_half_mul_sqrt (k : ℕ) :
    Real.pi ^ ((k : ℝ) + 1 / 2) * Real.sqrt Real.pi = Real.pi ^ (k + 1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  have heq : (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [heq, Real.rpow_natCast]

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  rw [Real.Gamma_one_half_eq] at h
  have heq : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [heq] at h
  exact h

private lemma gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (show (3 / 2 : ℝ) ≠ 0 by norm_num)
  rw [gamma_three_halves] at h
  have heq : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  rw [heq] at h
  linarith

private lemma gamma_seven_halves : Real.Gamma (7 / 2 : ℝ) = 15 / 8 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (show (5 / 2 : ℝ) ≠ 0 by norm_num)
  rw [gamma_five_halves] at h
  have heq : (5 / 2 : ℝ) + 1 = 7 / 2 := by norm_num
  rw [heq] at h
  linarith

private lemma weylDimD_three (a : Fin 2 → ℝ) :
    weylDimD 3 a = (a 0 + 1) ^ 2 - (a 1) ^ 2 := by
  unfold weylDimD rhoD
  rw [Fin.prod_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
  rw [hf0, hf1]
  norm_num

private lemma weylDimD_four (a : Fin 3 → ℝ) :
    weylDimD 4 a =
      (((a 0 + 2) ^ 2 - (a 1 + 1) ^ 2) *
       ((a 0 + 2) ^ 2 - (a 2) ^ 2) *
       ((a 1 + 1) ^ 2 - (a 2) ^ 2)) / 12 := by
  unfold weylDimD rhoD
  rw [Fin.prod_univ_three]
  have hf0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
  rw [hf0, hf1, hf2]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Finset.prod_pair h12, Finset.prod_singleton, Finset.prod_empty]
  norm_num
  ring

end OMA.P_mo_275595

open OMA.P_mo_275595

theorem OMA.solution : type_of% @OMA.S_mo_275595.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Harish-Chandra Gamma-ratio identities
    intro m t hm ht
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    have hm2 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    refine ⟨gamma_ratio_odd_aux (m - 1) t ht, ?_, ?_⟩
    · have h := gamma_ratio_even_int_aux (m - 1) t ht
      rw [hm1] at h
      exact h
    · have h := gamma_ratio_even_half_aux (m - 1) t ht
      rw [hm2] at h
      exact h
  · -- Part 2: Match with Harish-Chandra Gamma ratios at a = 0 and a = 1/2
    intro m t hm ht
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    have hm2 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    refine ⟨?_, ?_, ?_⟩
    · unfold plancherelEven
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [weylDimB_zero, prod_rhoB_zero]
      have h := gamma_ratio_even_int_aux (m - 1) t ht
      rw [hm1] at h
      calc
        Real.tanh (Real.pi * t) * (t * 1 / (Real.pi ^ m * Real.Gamma (m : ℝ))) *
            ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2)
          = (t * Real.tanh (Real.pi * t) *
              ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2)) /
              (Real.pi ^ m * Real.Gamma (m : ℝ)) := by ring
        _ = (‖Complex.Gamma ((((m : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
              ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) /
              (Real.pi ^ m * Real.Gamma (m : ℝ)) := by rw [← h]
        _ = ‖Complex.Gamma ((((m : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
              (Real.pi ^ m * Real.Gamma (m : ℝ) *
                ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) := by ring
    · unfold plancherelEven
      simp only [↓reduceIte]
      rw [prod_rhoB_half]
      have h := gamma_ratio_even_half_aux (m - 1) t ht
      rw [hm2] at h
      calc
        (Real.tanh (Real.pi * t))⁻¹ *
            (t * weylDimB m (fun _ => 1 / 2) / (Real.pi ^ m * Real.Gamma (m : ℝ))) *
            ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1) ^ 2)
          = weylDimB m (fun _ => 1 / 2) *
              (t * (Real.tanh (Real.pi * t))⁻¹ *
                ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1) ^ 2)) /
              (Real.pi ^ m * Real.Gamma (m : ℝ)) := by ring
        _ = weylDimB m (fun _ => 1 / 2) *
              (‖Complex.Gamma ((m : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
                ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) /
              (Real.pi ^ m * Real.Gamma (m : ℝ)) := by rw [← h]
        _ = weylDimB m (fun _ => 1 / 2) *
              ‖Complex.Gamma ((m : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
              (Real.pi ^ m * Real.Gamma (m : ℝ) *
                ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by ring
    · unfold plancherelOdd
      rw [weylDimD_zero, prod_rhoD_zero]
      have h := gamma_ratio_odd_aux (m - 1) t ht
      calc
        1 / (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2)) *
            ∏ j ∈ Finset.range (m - 1), (t ^ 2 + (j : ℝ) ^ 2)
          = (∏ j ∈ Finset.range (m - 1), (t ^ 2 + (j : ℝ) ^ 2)) /
              (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2)) := by ring
        _ = (‖Complex.Gamma (((m - 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
              ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) /
              (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2)) := by rw [← h]
        _ = ‖Complex.Gamma (((m - 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
              (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) *
                ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) := by ring
  · -- Part 3: Positivity, evenness, and Weyl-reflection invariance
    refine ⟨weylDimB_pos, weylDimD_pos, ?_, ?_, ?_, ?_, ?_⟩
    · intro m isHalfInt a t hm hdom ht
      unfold plancherelEven
      have htanh : 0 < Real.tanh (Real.pi * t) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (sinh_pos_of_pos (mul_pos Real.pi_pos ht)) (Real.cosh_pos _)
      have hfactor : 0 < if isHalfInt then (Real.tanh (Real.pi * t))⁻¹
          else Real.tanh (Real.pi * t) := by
        cases isHalfInt <;> simp [htanh]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hden : 0 < Real.pi ^ m * Real.Gamma (m : ℝ) :=
        mul_pos (pow_pos Real.pi_pos m) (Real.Gamma_pos_of_pos hmpos)
      have hprod : 0 < ∏ i : Fin (m - 1), (t ^ 2 + (a i + rhoB m i) ^ 2) := by
        apply Finset.prod_pos
        intro i _
        positivity
      exact mul_pos (mul_pos hfactor (div_pos (mul_pos ht (weylDimB_pos m a hdom)) hden)) hprod
    · intro m isHalfInt a t
      unfold plancherelEven
      cases isHalfInt <;> simp [Real.tanh_neg] <;> ring
    · intro m a t hm hdom ht
      unfold plancherelOdd
      have hmpos : (0 : ℝ) < (m : ℝ) - 1 / 2 := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hden : 0 < Real.pi ^ ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) :=
        mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hmpos)
      have hprod : 0 < ∏ i : Fin (m - 1), (t ^ 2 + (a i + rhoD m i) ^ 2) := by
        apply Finset.prod_pos
        intro i _
        positivity
      exact mul_pos (div_pos (weylDimD_pos m a hdom) hden) hprod
    · intro m a t
      unfold plancherelOdd
      simp
    · intro m a t
      dsimp only
      set a' : Fin (m - 1) → ℝ := fun i => if i.1 + 1 = m - 1 then -a i else a i
      have hsq : ∀ i : Fin (m - 1), (a' i + rhoD m i) ^ 2 = (a i + rhoD m i) ^ 2 := by
        intro i
        dsimp only [a']
        split_ifs with h
        · have hr : rhoD m i = 0 := by
            unfold rhoD
            have hsub : m - 1 - 1 = i.1 := by
              have h1 := congrArg (· - 1) h
              simpa using h1.symm
            have h0 : m - 2 - i.1 = 0 := by
              rw [← Nat.sub_sub m 1 1, hsub, Nat.sub_self]
            simp [h0]
          rw [hr]
          ring
        · rfl
      have hw : weylDimD m a' = weylDimD m a := by
        unfold weylDimD
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        rw [hsq i, hsq j]
      refine ⟨hw, ?_⟩
      unfold plancherelOdd
      rw [hw]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hsq i]
  · -- Part 4: Explicit closed forms for Spin(2,1), Spin(3,1), Spin(5,1), Spin(7,1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a t
      unfold plancherelEven weylDimB
      simp [Real.Gamma_one]
      constructor <;> ring
    · intro a t
      unfold plancherelOdd weylDimD rhoD
      have h1 : ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 := by norm_num
      rw [h1, gamma_three_halves]
      have hpi : Real.pi ^ (3 / 2 : ℝ) * Real.sqrt Real.pi = Real.pi ^ 2 := by
        have h := pi_rpow_half_mul_sqrt 1
        norm_num at h
        exact h
      have hden : Real.pi ^ (3 / 2 : ℝ) * (1 / 2 * Real.sqrt Real.pi) = Real.pi ^ 2 / 2 := by
        linarith [hpi]
      rw [hden, Fin.prod_univ_one, Fin.prod_univ_one]
      have hf : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
      rw [hf]
      norm_num
    · intro a t
      unfold plancherelOdd
      rw [weylDimD_three]
      have h1 : ((3 : ℕ) : ℝ) - 1 / 2 = 5 / 2 := by norm_num
      rw [h1, gamma_five_halves]
      have hpi : Real.pi ^ (5 / 2 : ℝ) * Real.sqrt Real.pi = Real.pi ^ 3 := by
        have h := pi_rpow_half_mul_sqrt 2
        norm_num at h
        exact h
      have hden : Real.pi ^ (5 / 2 : ℝ) * (3 / 4 * Real.sqrt Real.pi) =
          3 * Real.pi ^ 3 / 4 := by
        linarith [hpi]
      rw [hden, Fin.prod_univ_two]
      unfold rhoD
      norm_num
      ring
    · intro a t
      unfold plancherelOdd
      rw [weylDimD_four]
      have h1 : ((4 : ℕ) : ℝ) - 1 / 2 = 7 / 2 := by norm_num
      rw [h1, gamma_seven_halves]
      have hpi : Real.pi ^ (7 / 2 : ℝ) * Real.sqrt Real.pi = Real.pi ^ 4 := by
        have h := pi_rpow_half_mul_sqrt 3
        norm_num at h
        exact h
      have hden : Real.pi ^ (7 / 2 : ℝ) * (15 / 8 * Real.sqrt Real.pi) =
          15 * Real.pi ^ 4 / 8 := by
        linarith [hpi]
      rw [hden, Fin.prod_univ_three]
      unfold rhoD
      norm_num
      ring
