import OMAStatements.S_mo_145385

namespace OMA.S_mo_145385_Proof

open OMA.S_mo_145385

private lemma transMat_add (a b : ℝ) : transMat (a + b) = transMat a * transMat b := by
  ext i j
  change (transMat (a + b)).1 i j = ((transMat a).1 * (transMat b).1) i j
  fin_cases i <;> fin_cases j <;> simp [transMat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma transMat_zero : transMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transMat]

private lemma transMat_neg (t : ℝ) : (transMat t)⁻¹ = transMat (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← transMat_add, add_neg_cancel, transMat_zero]

private lemma transMat_zpow (k : ℤ) (t : ℝ) : (transMat t) ^ k = transMat ((k : ℝ) * t) := by
  induction k using Int.induction_on with
  | zero => simp [transMat_zero]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, ← transMat_add]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih, transMat_neg, ← transMat_add]
    congr 1
    push_cast
    ring

private lemma conj_transMat_coe (h : Matrix.SpecialLinearGroup (Fin 2) ℝ) (lam : ℝ) :
    (h * transMat lam * h⁻¹).1 =
      !![1 - h.1 0 0 * h.1 1 0 * lam, h.1 0 0 ^ 2 * lam;
         -(h.1 1 0) ^ 2 * lam, 1 + h.1 0 0 * h.1 1 0 * lam] := by
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    have := h.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hinv : h⁻¹.1 = !![h.1 1 1, -h.1 0 1; -h.1 1 0, h.1 0 0] := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  change ((h.1 * (transMat lam).1) * h⁻¹.1) i j = _
  rw [hinv]
  fin_cases i <;> fin_cases j <;>
    simp [transMat, Matrix.mul_apply, Fin.sum_univ_two]
  · calc h.1 0 0 * h.1 1 1 + -((h.1 0 0 * lam + h.1 0 1) * h.1 1 0)
        = (h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0) - h.1 0 0 * h.1 1 0 * lam := by ring
      _ = 1 - h.1 0 0 * h.1 1 0 * lam := by rw [hdet]
  · ring
  · ring
  · calc -(h.1 1 0 * h.1 0 1) + (h.1 1 0 * lam + h.1 1 1) * h.1 0 0
        = (h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0) + h.1 0 0 * h.1 1 0 * lam := by ring
      _ = 1 + h.1 0 0 * h.1 1 0 * lam := by rw [hdet]

private lemma shimizu_lemma (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (lam : ℝ)
    (hDisc : IsDiscreteSL2 Γ) (hlam : 0 < lam) (hT : transMat lam ∈ Γ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hg : g ∈ Γ) (hc : g.1 1 0 ≠ 0) :
    1 ≤ |g.1 1 0| * lam := by
  by_contra hlt
  push Not at hlt
  rcases hDisc with ⟨ε, hε, hiso⟩
  let r : ℝ := |g.1 1 0| * lam
  have hr_pos : 0 < r := mul_pos (abs_pos.mpr hc) hlam
  have hr_lt : r < 1 := hlt
  let seq : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    Nat.rec g (fun _ h => h * transMat lam * h⁻¹)
  have hseq_mem : ∀ n, seq n ∈ Γ := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih => exact Γ.mul_mem (Γ.mul_mem ih hT) (Γ.inv_mem ih)
  have hseq_step : ∀ n, (seq (n + 1)).1 =
      !![1 - (seq n).1 0 0 * (seq n).1 1 0 * lam, (seq n).1 0 0 ^ 2 * lam;
         -((seq n).1 1 0) ^ 2 * lam, 1 + (seq n).1 0 0 * (seq n).1 1 0 * lam] :=
    fun n => conj_transMat_coe (seq n) lam
  have hseq_c : ∀ n, |(seq n).1 1 0| * lam = r ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simp [seq, r]
    | succ n ih =>
      have hc1 : (seq (n + 1)).1 1 0 = -((seq n).1 1 0) ^ 2 * lam := by
        rw [hseq_step n]; simp
      rw [hc1, abs_mul, abs_neg, abs_pow, abs_of_pos hlam]
      calc |(seq n).1 1 0| ^ 2 * lam * lam
          = (|(seq n).1 1 0| * lam) ^ 2 := by ring
        _ = (r ^ (2 ^ n)) ^ 2 := by rw [ih]
        _ = r ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]
  have hseq_c_ne : ∀ n, (seq n).1 1 0 ≠ 0 := by
    intro n h0
    have h1 := hseq_c n
    rw [h0, abs_zero, zero_mul] at h1
    exact ne_of_gt (pow_pos hr_pos (2 ^ n)) h1.symm
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hr_lt
  have hr_pow_anti : ∀ a b : ℕ, a ≤ b → r ^ b ≤ r ^ a := fun a b hab =>
    pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt) hab
  have hN_half : ∀ k, r ^ (2 ^ (N + k)) ≤ 1 / 2 := by
    intro k
    have hle : N ≤ 2 ^ (N + k) := le_trans (le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right N k))
    exact le_trans (hr_pow_anti N (2 ^ (N + k)) hle) (le_of_lt hN)
  let M : ℝ := max |(seq N).1 0 0| 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM2
  have hseq_a_bdd : ∀ k, |(seq (N + k)).1 0 0| ≤ M := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have ha1 : (seq (N + k + 1)).1 0 0 =
          1 - (seq (N + k)).1 0 0 * (seq (N + k)).1 1 0 * lam := by
        rw [hseq_step (N + k)]; simp
      rw [show N + (k + 1) = N + k + 1 from rfl, ha1]
      have habs : |1 - (seq (N + k)).1 0 0 * (seq (N + k)).1 1 0 * lam| ≤
          1 + |(seq (N + k)).1 0 0| * (|(seq (N + k)).1 1 0| * lam) := by
        calc |1 - (seq (N + k)).1 0 0 * (seq (N + k)).1 1 0 * lam|
            = |1 + -((seq (N + k)).1 0 0 * ((seq (N + k)).1 1 0 * lam))| := by ring_nf
          _ ≤ |1| + |-((seq (N + k)).1 0 0 * ((seq (N + k)).1 1 0 * lam))| := abs_add_le _ _
          _ = 1 + |(seq (N + k)).1 0 0| * (|(seq (N + k)).1 1 0| * lam) := by
            rw [abs_one, abs_neg, abs_mul, abs_mul, abs_of_pos hlam]
      have hmul : |(seq (N + k)).1 0 0| * (|(seq (N + k)).1 1 0| * lam) ≤ M * (1 / 2) := by
        rw [hseq_c (N + k)]
        exact mul_le_mul ih (hN_half k) (le_of_lt (pow_pos hr_pos _)) (le_of_lt hM_pos)
      have hhalf : 1 + M * (1 / 2) ≤ M := by
        have hsub : 0 ≤ (M - 2) / 2 := div_nonneg (sub_nonneg.mpr hM2) (by norm_num)
        have heq : M - (1 + M * (1 / 2)) = (M - 2) / 2 := by ring
        exact sub_nonneg.mp (heq ▸ hsub)
      exact le_trans habs (le_trans (add_le_add (le_refl 1) hmul) hhalf)
  let C : ℝ := max (M + 1) (max (1 / lam) ((M * (M + 1) + M) * lam)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ M + 1 := le_of_lt (add_pos hM_pos zero_lt_one)
    exact lt_of_le_of_lt (le_trans h1 (le_max_left _ _)) (lt_add_one _)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) hr_lt
  let n0 : ℕ := N + K
  let h : Matrix.SpecialLinearGroup (Fin 2) ℝ := seq (n0 + 2) * (transMat lam)⁻¹
  have hh_mem : h ∈ Γ := Γ.mul_mem (hseq_mem (n0 + 2)) (Γ.inv_mem hT)
  let r0 : ℝ := r ^ (2 ^ n0)
  have hr0_pos : 0 < r0 := pow_pos hr_pos _
  have hr0_le1 : r0 ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt)
  have hr0_lt : r0 < ε / C := by
    have hle : K ≤ 2 ^ n0 := le_trans (Nat.le_add_left K N)
      (le_of_lt (by simpa [n0, Nat.add_comm] using Nat.lt_two_pow_self (n := N + K)))
    exact lt_of_le_of_lt (hr_pow_anti K (2 ^ n0) hle) hK
  have hr1_le : r ^ (2 ^ (n0 + 1)) ≤ r0 :=
    hr_pow_anti (2 ^ n0) (2 ^ (n0 + 1)) (Nat.pow_le_pow_right (by omega) (Nat.le_succ n0))
  have hr2_le : r ^ (2 ^ (n0 + 2)) ≤ r0 :=
    hr_pow_anti (2 ^ n0) (2 ^ (n0 + 2)) (Nat.pow_le_pow_right (by omega) (by omega))
  have ha0 : |(seq n0).1 0 0| ≤ M := hseq_a_bdd K
  have ha1 : |(seq (n0 + 1)).1 0 0| ≤ M := hseq_a_bdd (K + 1)
  have ha1_sub : |(seq (n0 + 1)).1 0 0 - 1| ≤ M * r0 := by
    have heq : (seq (n0 + 1)).1 0 0 - 1 = -((seq n0).1 0 0 * ((seq n0).1 1 0 * lam)) := by
      rw [hseq_step n0]; simp; ring
    rw [heq, abs_neg, abs_mul, abs_mul, abs_of_pos hlam, hseq_c n0]
    exact mul_le_mul_of_nonneg_right ha0 (le_of_lt hr0_pos)
  have h1_u : |(seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam| ≤ M * r0 := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos hlam, hseq_c (n0 + 1)]
    exact mul_le_mul ha1 hr1_le (le_of_lt (pow_pos hr_pos _)) (le_of_lt hM_pos)
  have hh_coe : h.1 = (seq (n0 + 2)).1 * (transMat (-lam)).1 := by
    change (seq (n0 + 2) * (transMat lam)⁻¹).1 = _
    rw [transMat_neg]
    rfl
  have hclose : ∀ i j : Fin 2, |h.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε := by
    intro i j
    have hCr0 : C * r0 < ε := by
      have := mul_lt_mul_of_pos_left hr0_lt hC_pos
      rwa [mul_div_cancel₀ ε (ne_of_gt hC_pos)] at this
    rw [hh_coe, hseq_step (n0 + 1)]
    fin_cases i <;> fin_cases j <;> simp [transMat, Matrix.mul_apply, Fin.sum_univ_two]
    · -- (0, 0)
      have hMC : M ≤ C := le_trans (le_trans (le_of_lt (lt_add_one M)) (le_max_left _ _))
        (le_of_lt (lt_add_one _))
      exact lt_of_le_of_lt (le_trans (by simpa [abs_mul, mul_comm, mul_left_comm, mul_assoc] using h1_u)
        (mul_le_mul_of_nonneg_right hMC (le_of_lt hr0_pos))) hCr0
    · -- (0, 1)
      have hsimp : -((1 - (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam) * lam) +
          (seq (n0 + 1)).1 0 0 ^ 2 * lam =
          (((seq (n0 + 1)).1 0 0 - 1) * ((seq (n0 + 1)).1 0 0 + 1) +
            (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam) * lam := by ring
      rw [hsimp, abs_mul, abs_of_pos hlam]
      have hbound : |((seq (n0 + 1)).1 0 0 - 1) * ((seq (n0 + 1)).1 0 0 + 1) +
          (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam| ≤
          (M * (M + 1) + M) * r0 := by
        have hp1 : |(seq (n0 + 1)).1 0 0 + 1| ≤ M + 1 := by
          calc |(seq (n0 + 1)).1 0 0 + 1| ≤ |(seq (n0 + 1)).1 0 0| + |1| := abs_add_le _ _
            _ = |(seq (n0 + 1)).1 0 0| + 1 := by rw [abs_one]
            _ ≤ M + 1 := add_le_add ha1 (le_refl 1)
        have hprod : |((seq (n0 + 1)).1 0 0 - 1) * ((seq (n0 + 1)).1 0 0 + 1)| ≤
            (M * r0) * (M + 1) := by
          rw [abs_mul]
          exact mul_le_mul ha1_sub hp1 (abs_nonneg _) (mul_nonneg (le_of_lt hM_pos) (le_of_lt hr0_pos))
        calc |((seq (n0 + 1)).1 0 0 - 1) * ((seq (n0 + 1)).1 0 0 + 1) +
              (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam|
            ≤ |((seq (n0 + 1)).1 0 0 - 1) * ((seq (n0 + 1)).1 0 0 + 1)| +
              |(seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam| := abs_add_le _ _
          _ ≤ (M * r0) * (M + 1) + M * r0 := add_le_add hprod h1_u
          _ = (M * (M + 1) + M) * r0 := by ring
      have hC_ge : (M * (M + 1) + M) * lam ≤ C :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt (lt_add_one _))
      have hle : |((seq (n0 + 1)).1 0 0 - 1) * ((seq (n0 + 1)).1 0 0 + 1) +
          (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam| * lam ≤ C * r0 := by
        calc _ ≤ ((M * (M + 1) + M) * r0) * lam := mul_le_mul_of_nonneg_right hbound (le_of_lt hlam)
          _ = ((M * (M + 1) + M) * lam) * r0 := by ring
          _ ≤ C * r0 := mul_le_mul_of_nonneg_right hC_ge (le_of_lt hr0_pos)
      exact lt_of_le_of_lt hle hCr0
    · -- (1, 0)
      rw [abs_of_pos hlam]
      have hsq : |(seq (n0 + 1)).1 1 0| ^ 2 * lam = (r ^ (2 ^ (n0 + 1))) ^ 2 / lam := by
        rw [← hseq_c (n0 + 1)]
        field_simp [ne_of_gt hlam]
      rw [← sq_abs, hsq]
      have hpow_le : (r ^ (2 ^ (n0 + 1))) ^ 2 ≤ r0 := by
        rw [← pow_mul, ← pow_succ]
        exact hr2_le
      have hC_ge : 1 / lam ≤ C :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt (lt_add_one _))
      have hle : (r ^ (2 ^ (n0 + 1))) ^ 2 / lam ≤ C * r0 := by
        calc (r ^ (2 ^ (n0 + 1))) ^ 2 / lam
            = (1 / lam) * (r ^ (2 ^ (n0 + 1))) ^ 2 := by ring
          _ ≤ C * r0 := mul_le_mul hC_ge hpow_le (sq_nonneg _) (le_of_lt hC_pos)
      exact lt_of_le_of_lt hle hCr0
    · -- (1, 1)
      have hsimp : (seq (n0 + 1)).1 1 0 ^ 2 * lam * lam +
          (1 + (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam) - 1 =
          ((seq (n0 + 1)).1 1 0 * lam) ^ 2 +
            (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam := by ring
      rw [hsimp]
      have hsq_le : |((seq (n0 + 1)).1 1 0 * lam) ^ 2| ≤ r0 := by
        rw [abs_pow, abs_mul, abs_of_pos hlam, hseq_c (n0 + 1), ← pow_mul, ← pow_succ]
        exact hr2_le
      have hC_ge : M + 1 ≤ C := le_trans (le_max_left _ _) (le_of_lt (lt_add_one _))
      have hle : |((seq (n0 + 1)).1 1 0 * lam) ^ 2 +
          (seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam| ≤ C * r0 := by
        calc _ ≤ |((seq (n0 + 1)).1 1 0 * lam) ^ 2| +
              |(seq (n0 + 1)).1 0 0 * (seq (n0 + 1)).1 1 0 * lam| := abs_add_le _ _
          _ ≤ r0 + M * r0 := add_le_add hsq_le h1_u
          _ = (M + 1) * r0 := by ring
          _ ≤ C * r0 := mul_le_mul_of_nonneg_right hC_ge (le_of_lt hr0_pos)
      exact lt_of_le_of_lt hle hCr0
  have hh1 : h = 1 := hiso h hh_mem hclose
  have hc0 : h.1 1 0 = 0 := by rw [hh1]; simp
  have hc_eq : h.1 1 0 = (seq (n0 + 2)).1 1 0 := by
    rw [hh_coe]
    simp [transMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hc_eq] at hc0
  exact hseq_c_ne (n0 + 2) hc0

private lemma int_eq_of_abs_sub_lt_half (n k : ℤ) (h : |(n : ℝ) - (k : ℝ)| < 1 / 2) : n = k := by
  have h1 : (n : ℝ) - (k : ℝ) < 1 := lt_trans (abs_lt.mp h).2 (by norm_num)
  have h2 : (-1 : ℝ) < (n : ℝ) - (k : ℝ) := lt_trans (by norm_num) (abs_lt.mp h).1
  have hlt : n - k < 1 := Int.cast_lt.mp (by push_cast; exact h1)
  have hgt : (-1 : ℤ) < n - k := Int.cast_lt.mp (by push_cast; exact h2)
  omega

private lemma isDiscreteSL2_sl2Z : IsDiscreteSL2 sl2Z := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro g hg hclose
  ext i j
  obtain ⟨n, hn⟩ := hg i j
  have hlt := hclose i j
  rw [hn] at hlt ⊢
  fin_cases i <;> fin_cases j <;> simp at hlt ⊢
  · exact_mod_cast int_eq_of_abs_sub_lt_half n 1 (by simpa using hlt)
  · exact_mod_cast int_eq_of_abs_sub_lt_half n 0 (by simpa using hlt)
  · exact_mod_cast int_eq_of_abs_sub_lt_half n 0 (by simpa using hlt)
  · exact_mod_cast int_eq_of_abs_sub_lt_half n 1 (by simpa using hlt)

private def sMat : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private lemma sMat_mem_sl2Z : sMat ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp [sMat]⟩
  · exact ⟨-1, by simp [sMat]⟩
  · exact ⟨1, by simp [sMat]⟩
  · exact ⟨0, by simp [sMat]⟩

private lemma transMat_int_mem_sl2Z (k : ℤ) : transMat (k : ℝ) ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [transMat]⟩
  · exact ⟨k, by simp [transMat]⟩
  · exact ⟨0, by simp [transMat]⟩
  · exact ⟨1, by simp [transMat]⟩

private lemma negOne_mem_sl2Z : (sMat * sMat) ∈ sl2Z :=
  sl2Z.mul_mem sMat_mem_sl2Z sMat_mem_sl2Z

private lemma negOne_coe : (sMat * sMat).1 = !![(-1 : ℝ), 0; 0, -1] := by
  ext i j
  change (sMat.1 * sMat.1) i j = _
  fin_cases i <;> fin_cases j <;> simp [sMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma upper_conj_transMat (h : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hc0 : h.1 1 0 = 0) (t : ℝ) :
    h * transMat t * h⁻¹ = transMat (h.1 0 0 ^ 2 * t) := by
  ext i j
  rw [conj_transMat_coe, hc0]
  fin_cases i <;> fin_cases j <;> simp [transMat]

private lemma isMaximalDiscreteSL2_sl2Z : IsMaximalDiscreteSL2 sl2Z := by
  refine ⟨isDiscreteSL2_sl2Z, ?_⟩
  intro Δ hDisc hle
  apply le_antisymm _ hle
  have hT1 : transMat 1 ∈ Δ := hle (by simpa using transMat_int_mem_sl2Z 1)
  have hS : sMat ∈ Δ := hle sMat_mem_sl2Z
  have hneg1 : sMat * sMat ∈ Δ := hle negOne_mem_sl2Z
  have hupper : ∀ h ∈ Δ, h.1 1 0 = 0 → h ∈ sl2Z := by
    intro h hh hc0
    have hdet : h.1 0 0 * h.1 1 1 = 1 := by
      have := h.2
      rw [Matrix.det_fin_two, hc0] at this
      simpa using this
    have hu_ne : h.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have habs_u : |h.1 0 0| = 1 := by
      by_contra hne1
      have hlt_or : ∃ w ∈ Δ, w.1 1 0 = 0 ∧ 0 < |w.1 0 0| ∧ |w.1 0 0| < 1 := by
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact ⟨h, hh, hc0, abs_pos.mpr hu_ne, hlt⟩
        · refine ⟨h⁻¹, Δ.inv_mem hh, ?_, ?_, ?_⟩
          · have hinv : h⁻¹.1 = !![h.1 1 1, -h.1 0 1; -h.1 1 0, h.1 0 0] := by
              simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
            rw [hinv, hc0]; simp
          · have hinv00 : h⁻¹.1 0 0 = h.1 1 1 := by
              simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
            rw [hinv00]
            exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hdet)
          · have hinv00 : h⁻¹.1 0 0 = h.1 1 1 := by
              simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
            rw [hinv00]
            have hmul : |h.1 0 0| * |h.1 1 1| = 1 := by
              rw [← abs_mul, hdet, abs_one]
            have h11 : |h.1 1 1| = |h.1 0 0|⁻¹ := eq_inv_of_mul_eq_one_right hmul
            rw [h11]
            exact inv_lt_one_of_one_lt₀ hgt
      rcases hlt_or with ⟨w, hw, hwc0, hw_pos, hw_lt⟩
      rcases hDisc with ⟨ε, hε, hiso⟩
      have hsq_pos : 0 < w.1 0 0 ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hw_pos)
      have hsq_lt : w.1 0 0 ^ 2 < 1 := by
        rw [← sq_abs, sq]
        exact mul_lt_one_of_nonneg_of_lt_one_left (le_of_lt hw_pos) hw_lt (le_of_lt hw_lt)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hsq_lt
      have hconj_pow : ∀ m : ℕ, transMat ((w.1 0 0 ^ 2) ^ m) ∈ Δ := by
        intro m
        induction m with
        | zero => simpa using hT1
        | succ m ihm =>
          have heq := upper_conj_transMat w hwc0 ((w.1 0 0 ^ 2) ^ m)
          have hmem : w * transMat ((w.1 0 0 ^ 2) ^ m) * w⁻¹ ∈ Δ :=
            Δ.mul_mem (Δ.mul_mem hw ihm) (Δ.inv_mem hw)
          rw [heq, ← pow_succ'] at hmem
          exact hmem
      have hTk : transMat ((w.1 0 0 ^ 2) ^ k) = 1 := by
        apply hiso _ (hconj_pow k)
        intro i j
        fin_cases i <;> fin_cases j <;> simp [transMat]
        · exact hε
        · exact hk
        · exact hε
        · exact hε
      have h01 : (w.1 0 0 ^ 2) ^ k = 0 := by
        have h01' : (transMat ((w.1 0 0 ^ 2) ^ k)).1 0 1 = 0 := by rw [hTk]; simp
        simpa [transMat] using h01'
      exact ne_of_gt (pow_pos hsq_pos k) h01
    have htrans_mem : ∀ t : ℝ, transMat t ∈ Δ → transMat t ∈ sl2Z := by
      intro t ht
      let k : ℤ := Int.floor t
      let t' : ℝ := t - (k : ℝ)
      have ht'_nonneg : 0 ≤ t' := sub_nonneg.mpr (Int.floor_le t)
      have ht'_lt : t' < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
      have ht'_mem : transMat t' ∈ Δ := by
        have heq : transMat t' = transMat t * (transMat 1) ^ (-k) := by
          rw [transMat_zpow, ← transMat_add]
          congr 1; simp [t']; ring
        rw [heq]
        exact Δ.mul_mem ht (Δ.zpow_mem hT1 (-k))
      have ht'_eq0 : t' = 0 := by
        by_contra hne0
        have ht'_pos : 0 < t' := lt_of_le_of_ne ht'_nonneg (Ne.symm hne0)
        have hshim := shimizu_lemma Δ t' hDisc ht'_pos ht'_mem sMat hS (by simp [sMat])
        simp [sMat] at hshim
        exact not_lt_of_ge hshim ht'_lt
      have ht_eq : t = (k : ℝ) := sub_eq_zero.mp ht'_eq0
      rw [ht_eq]
      exact transMat_int_mem_sl2Z k
    rcases eq_or_eq_neg_of_abs_eq habs_u with hu1 | hum1
    · have hd1 : h.1 1 1 = 1 := by rw [hu1, one_mul] at hdet; exact hdet
      have h_eq : h = transMat (h.1 0 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [transMat, hu1, hc0, hd1]
      rw [h_eq]
      exact htrans_mem (h.1 0 1) (h_eq ▸ hh)
    · have hdm1 : h.1 1 1 = -1 := by
        rw [hum1] at hdet
        have : -h.1 1 1 = 1 := by simpa using hdet
        exact neg_eq_iff_eq_neg.mp this
      have h_eq : (sMat * sMat) * h = transMat (-h.1 0 1) := by
        ext i j
        change ((sMat * sMat).1 * h.1) i j = _
        rw [negOne_coe]
        fin_cases i <;> fin_cases j <;>
          simp [transMat, Matrix.mul_apply, Fin.sum_univ_two, hum1, hc0, hdm1]
      have hmem : (sMat * sMat) * h ∈ sl2Z :=
        h_eq ▸ htrans_mem (-h.1 0 1) (h_eq ▸ Δ.mul_mem hneg1 hh)
      have hs2 : (sMat * sMat) * (sMat * sMat) = 1 := by
        ext i j
        change ((sMat * sMat).1 * (sMat * sMat).1) i j = _
        rw [negOne_coe]
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hmul2 : (sMat * sMat) * ((sMat * sMat) * h) = h := by
        rw [← mul_assoc, hs2, one_mul]
      rw [← hmul2]
      exact sl2Z.mul_mem negOne_mem_sl2Z hmem
  have hdescent : ∀ N : ℕ, ∀ g ∈ Δ, |g.1 1 0| < (2 : ℝ) ^ N → g ∈ sl2Z := by
    intro N
    induction N with
    | zero =>
      intro g hg hlt
      have hc0 : g.1 1 0 = 0 := by
        by_contra hne
        have hshim := shimizu_lemma Δ 1 hDisc zero_lt_one hT1 g hg hne
        simp only [mul_one] at hshim
        simp only [pow_zero] at hlt
        exact not_lt_of_ge hshim hlt
      exact hupper g hg hc0
    | succ N ih =>
      intro g hg hlt
      by_cases hc0 : g.1 1 0 = 0
      · exact hupper g hg hc0
      · let c := g.1 1 0
        let a := g.1 0 0
        let k : ℤ := -Int.floor (a / c + 1 / 2)
        let g' : Matrix.SpecialLinearGroup (Fin 2) ℝ := sMat * (transMat 1) ^ k * g
        have hg'_mem : g' ∈ Δ := Δ.mul_mem (Δ.mul_mem hS (Δ.zpow_mem hT1 k)) hg
        have hg'_c : g'.1 1 0 = a + (k : ℝ) * c := by
          change ((sMat.1 * ((transMat 1) ^ k).1) * g.1) 1 0 = _
          rw [transMat_zpow]
          simp [sMat, transMat, Matrix.mul_apply, Fin.sum_univ_two, a, c]
        have hhalf : |a / c + (k : ℝ)| ≤ 1 / 2 := by
          have h1 : (Int.floor (a / c + 1 / 2) : ℝ) ≤ a / c + 1 / 2 := Int.floor_le _
          have h2 : a / c + 1 / 2 < (Int.floor (a / c + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
          rw [abs_le]
          constructor
          · simp only [k, Int.cast_neg]
            have := sub_le_sub_right h1 (Int.floor (a / c + 1 / 2) : ℝ)
            have heq : a / c + 1 / 2 - (Int.floor (a / c + 1 / 2) : ℝ) - 1 / 2 =
                a / c + -(Int.floor (a / c + 1 / 2) : ℝ) := by ring
            have hle' : -(1 / 2 : ℝ) ≤ a / c + 1 / 2 - (Int.floor (a / c + 1 / 2) : ℝ) - 1 / 2 := by
              have h0 : (0 : ℝ) ≤ a / c + 1 / 2 - (Int.floor (a / c + 1 / 2) : ℝ) := by
                simp only [sub_self] at this; exact this
              have hneg : -(1 / 2 : ℝ) ≤ 0 - 1 / 2 := by norm_num
              exact le_trans hneg (sub_le_sub_right h0 (1 / 2))
            rwa [heq] at hle'
          · simp only [k, Int.cast_neg]
            have hlt' : a / c + -(Int.floor (a / c + 1 / 2) : ℝ) < 1 / 2 := by
              have hsub : a / c + 1 / 2 - (Int.floor (a / c + 1 / 2) : ℝ) < 1 :=
                sub_lt_iff_lt_add'.mpr h2
              have := sub_lt_sub_right hsub (1 / 2)
              have heq1 : a / c + 1 / 2 - (Int.floor (a / c + 1 / 2) : ℝ) - 1 / 2 =
                  a / c + -(Int.floor (a / c + 1 / 2) : ℝ) := by ring
              have heq2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
              rwa [heq1, heq2] at this
            exact le_of_lt hlt'
        have hc'_lt : |g'.1 1 0| < (2 : ℝ) ^ N := by
          rw [hg'_c]
          have hfac : a + (k : ℝ) * c = c * (a / c + (k : ℝ)) := by
            rw [mul_add, mul_div_cancel₀ a hc0, mul_comm c (k : ℝ)]
          rw [hfac, abs_mul]
          have hmul : |c| * |a / c + (k : ℝ)| ≤ |c| * (1 / 2) :=
            mul_le_mul_of_nonneg_left hhalf (abs_nonneg c)
          have hpow : |c| * (1 / 2) < (2 : ℝ) ^ N := by
            have hlt' : |c| < (2 : ℝ) ^ N * 2 := by simpa [c, pow_succ] using hlt
            have := mul_lt_mul_of_pos_right hlt' (show (0 : ℝ) < 1 / 2 by norm_num)
            have hr : (2 : ℝ) ^ N * 2 * (1 / 2) = (2 : ℝ) ^ N := by ring
            rwa [hr] at this
          exact lt_of_le_of_lt hmul hpow
        have hg'_sl2Z : g' ∈ sl2Z := ih g' hg'_mem hc'_lt
        have hback : g = ((transMat 1) ^ k)⁻¹ * sMat⁻¹ * g' := by
          simp [g', mul_assoc]
        rw [hback]
        exact sl2Z.mul_mem
          (sl2Z.mul_mem (sl2Z.inv_mem (sl2Z.zpow_mem (by simpa using transMat_int_mem_sl2Z 1) k))
            (sl2Z.inv_mem sMat_mem_sl2Z))
          hg'_sl2Z
  intro g hg
  obtain ⟨N, hN⟩ := exists_nat_gt |g.1 1 0|
  have hlt2 : (N : ℝ) < (2 : ℝ) ^ N := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    exact_mod_cast this
  exact hdescent N g hg (lt_trans hN hlt2)

private lemma isDiscreteSL2_conj (P : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (hDisc : IsDiscreteSL2 Γ) :
    IsDiscreteSL2 (conjSubgroup P Γ) := by
  rcases hDisc with ⟨ε, hε, hiso⟩
  let M1 : ℝ := max (max |P⁻¹.1 0 0| |P⁻¹.1 0 1|) (max |P⁻¹.1 1 0| |P⁻¹.1 1 1|) + 1
  let M2 : ℝ := max (max |P.1 0 0| |P.1 0 1|) (max |P.1 1 0| |P.1 1 1|) + 1
  have hM1_pos : 0 < M1 :=
    lt_of_le_of_lt (le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (lt_add_one _)
  have hM2_pos : 0 < M2 :=
    lt_of_le_of_lt (le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (lt_add_one _)
  have hM1_le : ∀ i j : Fin 2, |P⁻¹.1 i j| ≤ M1 := by
    intro i j; fin_cases i <;> fin_cases j
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt (lt_add_one _))
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt (lt_add_one _))
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt (lt_add_one _))
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt (lt_add_one _))
  have hM2_le : ∀ i j : Fin 2, |P.1 i j| ≤ M2 := by
    intro i j; fin_cases i <;> fin_cases j
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt (lt_add_one _))
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt (lt_add_one _))
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt (lt_add_one _))
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt (lt_add_one _))
  let δ : ℝ := ε / (4 * M1 * M2)
  have h4M_pos : 0 < 4 * M1 * M2 := mul_pos (mul_pos (by norm_num) hM1_pos) hM2_pos
  have hδ_pos : 0 < δ := div_pos hε h4M_pos
  refine ⟨δ, hδ_pos, ?_⟩
  intro g hg hclose
  have hconj_eq : P⁻¹ * g * P = 1 := by
    apply hiso (P⁻¹ * g * P) hg
    intro i j
    have hdiff : (P⁻¹ * g * P).1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        P⁻¹.1 * (g.1 - 1) * P.1 := by
      have hmul1 : P⁻¹.1 * P.1 = 1 := by
        have : (P⁻¹ * P).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 := by rw [inv_mul_cancel]
        exact this
      change P⁻¹.1 * g.1 * P.1 - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul1]
    have hentry : (P⁻¹ * g * P).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
        ∑ k : Fin 2, ∑ l : Fin 2, P⁻¹.1 i k * (g.1 k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) * P.1 l j := by
      have := congrFun (congrFun hdiff i) j
      simp only [Matrix.sub_apply, Matrix.mul_apply] at this
      rw [this]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hentry]
    have hterm : ∀ k l : Fin 2,
        |P⁻¹.1 i k * (g.1 k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) * P.1 l j| < M1 * δ * M2 := by
      intro k l
      rw [abs_mul, abs_mul]
      have h1 : |P⁻¹.1 i k| * |g.1 k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| < M1 * δ := by
        have hlt := hclose k l
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hM1_le i k) (abs_nonneg _))
          (mul_lt_mul_of_pos_left hlt hM1_pos)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM2_le l j) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (mul_lt_mul_of_pos_right h1 hM2_pos)
    have hsum_lt : |∑ k : Fin 2, ∑ l : Fin 2,
        P⁻¹.1 i k * (g.1 k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) * P.1 l j| <
        4 * (M1 * δ * M2) := by
      simp only [Fin.sum_univ_two]
      have h00 := hterm 0 0
      have h01 := hterm 0 1
      have h10 := hterm 1 0
      have h11 := hterm 1 1
      have habs1 := abs_add_le
        (P⁻¹.1 i 0 * (g.1 0 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) * P.1 0 j +
         P⁻¹.1 i 0 * (g.1 0 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1) * P.1 1 j)
        (P⁻¹.1 i 1 * (g.1 1 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * P.1 0 j +
         P⁻¹.1 i 1 * (g.1 1 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * P.1 1 j)
      have habs2 := abs_add_le
        (P⁻¹.1 i 0 * (g.1 0 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) * P.1 0 j)
        (P⁻¹.1 i 0 * (g.1 0 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1) * P.1 1 j)
      have habs3 := abs_add_le
        (P⁻¹.1 i 1 * (g.1 1 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * P.1 0 j)
        (P⁻¹.1 i 1 * (g.1 1 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * P.1 1 j)
      have hle : _ ≤ _ := le_trans habs1 (add_le_add habs2 habs3)
      have hlt4 : _ < (M1 * δ * M2 + M1 * δ * M2) + (M1 * δ * M2 + M1 * δ * M2) :=
        add_lt_add (add_lt_add h00 h01) (add_lt_add h10 h11)
      have h4eq : (M1 * δ * M2 + M1 * δ * M2) + (M1 * δ * M2 + M1 * δ * M2) =
          4 * (M1 * δ * M2) := by ring
      exact lt_of_le_of_lt hle (h4eq ▸ hlt4)
    have h4eq : 4 * (M1 * δ * M2) = ε := by
      simp only [δ]
      field_simp [ne_of_gt hM1_pos, ne_of_gt hM2_pos]
    rwa [h4eq] at hsum_lt
  calc g = P * (P⁻¹ * g * P) * P⁻¹ := by group
    _ = P * 1 * P⁻¹ := by rw [hconj_eq]
    _ = 1 := by group

private lemma isMaximalDiscreteSL2_conj (P : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (hMax : IsMaximalDiscreteSL2 Γ) :
    IsMaximalDiscreteSL2 (conjSubgroup P Γ) := by
  refine ⟨isDiscreteSL2_conj P Γ hMax.1, ?_⟩
  intro Δ hDisc hle
  have hle' : Γ ≤ conjSubgroup P⁻¹ Δ := by
    intro g hg
    change P⁻¹⁻¹ * g * P⁻¹ ∈ Δ
    apply hle
    change P⁻¹ * (P⁻¹⁻¹ * g * P⁻¹) * P ∈ Γ
    have heq : P⁻¹ * (P⁻¹⁻¹ * g * P⁻¹) * P = g := by group
    rw [heq]
    exact hg
  have heq' : conjSubgroup P⁻¹ Δ = Γ := hMax.2 (conjSubgroup P⁻¹ Δ) (isDiscreteSL2_conj P⁻¹ Δ hDisc) hle'
  calc Δ = conjSubgroup P (conjSubgroup P⁻¹ Δ) := by
        ext g
        change g ∈ Δ ↔ P⁻¹⁻¹ * (P⁻¹ * g * P) * P⁻¹ ∈ Δ
        have heq : P⁻¹⁻¹ * (P⁻¹ * g * P) * P⁻¹ = g := by group
        rw [heq]
    _ = conjSubgroup P Γ := by rw [heq']

private lemma affineElem_inv_conj_transMat (a b : ℝ) (ha : 0 < a) (t : ℝ) :
    (affineElem a b ha)⁻¹ * transMat t * affineElem a b ha = transMat ((a⁻¹) ^ 2 * t) := by
  have hinv_coe : (affineElem a b ha)⁻¹.1 = !![a⁻¹, -b; 0, a] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [affineElem]
  have hinv_c : (affineElem a b ha)⁻¹.1 1 0 = 0 := by rw [hinv_coe]; simp
  have hinv_00 : (affineElem a b ha)⁻¹.1 0 0 = a⁻¹ := by rw [hinv_coe]; simp
  have h := upper_conj_transMat (affineElem a b ha)⁻¹ hinv_c t
  rw [inv_inv, hinv_00] at h
  exact h

private lemma family_width_inj (a1 a2 : ℝ) (h1 : 0 < a1) (h2 : 0 < a2)
    (heq : conjSubgroup (affineElem a1 0 h1) sl2Z = conjSubgroup (affineElem a2 0 h2) sl2Z) :
    a1 = a2 := by
  have hmem1 : transMat (a1 ^ 2) ∈ conjSubgroup (affineElem a1 0 h1) sl2Z := by
    change (affineElem a1 0 h1)⁻¹ * transMat (a1 ^ 2) * affineElem a1 0 h1 ∈ sl2Z
    rw [affineElem_inv_conj_transMat]
    have hmul : (a1⁻¹) ^ 2 * a1 ^ 2 = (1 : ℤ) := by
      push_cast; field_simp [ne_of_gt h1]
    rw [hmul]
    exact transMat_int_mem_sl2Z 1
  have hmem12 : transMat (a1 ^ 2) ∈ conjSubgroup (affineElem a2 0 h2) sl2Z := heq ▸ hmem1
  have hmem2 : transMat (a2 ^ 2) ∈ conjSubgroup (affineElem a2 0 h2) sl2Z := by
    change (affineElem a2 0 h2)⁻¹ * transMat (a2 ^ 2) * affineElem a2 0 h2 ∈ sl2Z
    rw [affineElem_inv_conj_transMat]
    have hmul : (a2⁻¹) ^ 2 * a2 ^ 2 = (1 : ℤ) := by
      push_cast; field_simp [ne_of_gt h2]
    rw [hmul]
    exact transMat_int_mem_sl2Z 1
  have hmem21 : transMat (a2 ^ 2) ∈ conjSubgroup (affineElem a1 0 h1) sl2Z := heq.symm ▸ hmem2
  have hge1 : a2 ^ 2 ≤ a1 ^ 2 := by
    change (affineElem a2 0 h2)⁻¹ * transMat (a1 ^ 2) * affineElem a2 0 h2 ∈ sl2Z at hmem12
    rw [affineElem_inv_conj_transMat] at hmem12
    obtain ⟨n, hn⟩ := hmem12 0 1
    simp only [transMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hn
    have hpos : 0 < (a2⁻¹) ^ 2 * a1 ^ 2 := mul_pos (sq_pos_of_pos (inv_pos.mpr h2)) (sq_pos_of_pos h1)
    have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp (hn ▸ hpos)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    rw [← hn] at hn_ge1
    have := mul_le_mul_of_nonneg_left hn_ge1 (le_of_lt (sq_pos_of_pos h2))
    have hlhs : a2 ^ 2 * 1 = a2 ^ 2 := mul_one _
    have hrhs : a2 ^ 2 * ((a2⁻¹) ^ 2 * a1 ^ 2) = a1 ^ 2 := by field_simp [ne_of_gt h2]
    rwa [hlhs, hrhs] at this
  have hge2 : a1 ^ 2 ≤ a2 ^ 2 := by
    change (affineElem a1 0 h1)⁻¹ * transMat (a2 ^ 2) * affineElem a1 0 h1 ∈ sl2Z at hmem21
    rw [affineElem_inv_conj_transMat] at hmem21
    obtain ⟨n, hn⟩ := hmem21 0 1
    simp only [transMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hn
    have hpos : 0 < (a1⁻¹) ^ 2 * a2 ^ 2 := mul_pos (sq_pos_of_pos (inv_pos.mpr h1)) (sq_pos_of_pos h2)
    have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp (hn ▸ hpos)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    rw [← hn] at hn_ge1
    have := mul_le_mul_of_nonneg_left hn_ge1 (le_of_lt (sq_pos_of_pos h1))
    have hlhs : a1 ^ 2 * 1 = a1 ^ 2 := mul_one _
    have hrhs : a1 ^ 2 * ((a1⁻¹) ^ 2 * a2 ^ 2) = a2 ^ 2 := by field_simp [ne_of_gt h1]
    rwa [hlhs, hrhs] at this
  have hsq_eq : a1 ^ 2 = a2 ^ 2 := le_antisymm hge2 hge1
  have hsub : (a1 - a2) * (a1 + a2) = 0 := by
    calc (a1 - a2) * (a1 + a2) = a1 ^ 2 - a2 ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq_eq
  rcases mul_eq_zero.mp hsub with h0 | hsum
  · exact sub_eq_zero.mp h0
  · exact absurd hsum (ne_of_gt (add_pos h1 h2))

private lemma family_shift_inj (b1 b2 : ℝ) (hb10 : 0 ≤ b1) (hb11 : b1 < 1)
    (hb20 : 0 ≤ b2) (hb21 : b2 < 1)
    (heq : conjSubgroup (affineElem 1 b1 zero_lt_one) sl2Z =
      conjSubgroup (affineElem 1 b2 zero_lt_one) sl2Z) :
    b1 = b2 := by
  let P1 := affineElem 1 b1 zero_lt_one
  let P2 := affineElem 1 b2 zero_lt_one
  have hmem1 : P1 * sMat * P1⁻¹ ∈ conjSubgroup P1 sl2Z := by
    change P1⁻¹ * (P1 * sMat * P1⁻¹) * P1 ∈ sl2Z
    have hsimp : P1⁻¹ * (P1 * sMat * P1⁻¹) * P1 = sMat := by group
    rw [hsimp]
    exact sMat_mem_sl2Z
  have hmem2 : P1 * sMat * P1⁻¹ ∈ conjSubgroup P2 sl2Z := heq ▸ hmem1
  change P2⁻¹ * (P1 * sMat * P1⁻¹) * P2 ∈ sl2Z at hmem2
  obtain ⟨n, hn⟩ := hmem2 0 0
  have hP_eq : (P2⁻¹ * (P1 * sMat * P1⁻¹) * P2).1 0 0 = b1 - b2 := by
    have hP1_eq : P1 = transMat b1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P1, affineElem, transMat]
    have hP2_eq : P2 = transMat b2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P2, affineElem, transMat]
    have hP1inv : P1⁻¹.1 = !![(1 : ℝ), -b1; 0, 1] := by
      rw [hP1_eq, transMat_neg]; rfl
    have hP2inv : P2⁻¹.1 = !![(1 : ℝ), -b2; 0, 1] := by
      rw [hP2_eq, transMat_neg]; rfl
    change (((P2⁻¹.1 * ((P1.1 * sMat.1) * P1⁻¹.1)) * P2.1) 0 0) = b1 - b2
    rw [hP1inv, hP2inv]
    simp [P1, P2, affineElem, sMat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hP_eq] at hn
  have hn_lt1 : n < 1 := by
    have : (n : ℝ) < (1 : ℤ) := by
      rw [← hn]; push_cast
      have : b1 - b2 ≤ b1 := sub_le_self b1 hb20
      exact lt_of_le_of_lt this hb11
    exact Int.cast_lt.mp this
  have hn_gt : (-1 : ℤ) < n := by
    have : ((-1 : ℤ) : ℝ) < n := by
      rw [← hn]; push_cast
      have hlt : -1 < -b2 := neg_lt_neg hb21
      have hle : -b2 ≤ b1 - b2 := by
        have := add_le_add_right hb10 (-b2)
        simpa [sub_eq_add_neg, add_comm] using this
      exact lt_of_lt_of_le hlt hle
    exact Int.cast_lt.mp this
  have hn0 : n = 0 := by omega
  rw [hn0] at hn
  exact sub_eq_zero.mp (by simpa using hn)

private lemma list_defect_ge_half (m : List ℕ) (hm : ∀ k ∈ m, 2 ≤ k) :
    (m.length : ℚ) / 2 ≤ (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum := by
  induction m with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    change _ ≤ (1 - 1 / (a : ℚ)) + (t.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum
    have ha : 2 ≤ a := hm a List.mem_cons_self
    have ht : ∀ k ∈ t, 2 ≤ k := fun k hk => hm k (List.mem_cons_of_mem a hk)
    have hterm : (1 : ℚ) / 2 ≤ 1 - 1 / (a : ℚ) := by
      have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
      have ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have hinv : 1 / (a : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
      have := sub_le_sub_left hinv 1
      have h12 : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
      rwa [h12] at this
    have hrec := ih ht
    have hsplit : ((t.length : ℚ) + 1) / 2 = 1 / 2 + (t.length : ℚ) / 2 := by ring
    rw [hsplit]
    exact add_le_add hterm hrec

private lemma siegel_and_gap (g s : ℕ) (m : List ℕ) (hv : IsValidNonCocompactSig g s m) :
    (1 : ℚ) / 6 ≤ orbifoldDefect g s m ∧
      (orbifoldDefect g s m < 1 / 4 → orbifoldDefect g s m = 1 / 6) := by
  rcases hv with ⟨hs, hm, hpos⟩
  have hsum_nonneg : 0 ≤ (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum :=
    le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (list_defect_ge_half m hm)
  have hsum_half := list_defect_ge_half m hm
  by_cases hg : 1 ≤ g
  · have h1 : (1 : ℚ) ≤ orbifoldDefect g s m := by
      unfold orbifoldDefect
      have hgq : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
      have hsq : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
      have hge1 : (1 : ℚ) ≤ 2 * (g : ℚ) - 2 + (s : ℚ) := by
        have h2g : (2 : ℚ) ≤ 2 * (g : ℚ) := by
          have := mul_le_mul_of_nonneg_left hgq (show (0 : ℚ) ≤ 2 by norm_num)
          simpa using this
        have hsub : (0 : ℚ) ≤ 2 * (g : ℚ) - 2 := sub_nonneg.mpr h2g
        have := add_le_add hsub hsq
        simpa using this
      exact le_trans hge1 (le_add_of_nonneg_right hsum_nonneg)
    exact ⟨le_trans (by norm_num) h1, fun hlt => absurd (lt_of_le_of_lt h1 hlt) (by norm_num)⟩
  · have hg0 : g = 0 := by omega
    subst hg0
    by_cases hs3 : 3 ≤ s
    · have h1 : (1 : ℚ) ≤ orbifoldDefect 0 s m := by
        unfold orbifoldDefect
        have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
        have hge1 : (1 : ℚ) ≤ 2 * ((0 : ℕ) : ℚ) - 2 + (s : ℚ) := by
          calc (1 : ℚ) = 2 * ((0 : ℕ) : ℚ) - 2 + 3 := by norm_num
            _ ≤ 2 * ((0 : ℕ) : ℚ) - 2 + (s : ℚ) := add_le_add (le_refl _) hsq
        exact le_trans hge1 (le_add_of_nonneg_right hsum_nonneg)
      exact ⟨le_trans (by norm_num) h1, fun hlt => absurd (lt_of_le_of_lt h1 hlt) (by norm_num)⟩
    · by_cases hs2 : s = 2
      · subst hs2
        cases m with
        | nil =>
          exfalso
          simp [orbifoldDefect] at hpos
        | cons a t =>
          have hhalf : (1 : ℚ) / 2 ≤ orbifoldDefect 0 2 (a :: t) := by
            unfold orbifoldDefect
            have h0 : 2 * ((0 : ℕ) : ℚ) - 2 + ((2 : ℕ) : ℚ) = 0 := by norm_num
            rw [h0, zero_add]
            have hlen : (1 : ℚ) / 2 ≤ ((a :: t).length : ℚ) / 2 := by
              have : (1 : ℚ) ≤ ((a :: t).length : ℚ) := by simp
              exact div_le_div_of_nonneg_right this (by norm_num)
            exact le_trans hlen hsum_half
          exact ⟨le_trans (by norm_num) hhalf,
            fun hlt => absurd (lt_of_le_of_lt hhalf hlt) (by norm_num)⟩
      · have hs1 : s = 1 := by omega
        subst hs1
        match m with
        | [] =>
          exfalso
          simp [orbifoldDefect] at hpos
        | [a] =>
          exfalso
          have ha : 2 ≤ a := hm a List.mem_cons_self
          have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
          have hdef : orbifoldDefect 0 1 [a] = -(1 / (a : ℚ)) := by
            simp [orbifoldDefect]; ring
          rw [hdef] at hpos
          exact not_lt_of_ge (neg_nonpos.mpr (le_of_lt (one_div_pos.mpr ha_pos))) hpos
        | [a, b] =>
          have ha : 2 ≤ a := hm a (by simp)
          have hb : 2 ≤ b := hm b (by simp)
          have hdef : orbifoldDefect 0 1 [a, b] = 1 - 1 / (a : ℚ) - 1 / (b : ℚ) := by
            simp [orbifoldDefect]; ring
          have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
          have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
          by_cases ha2 : a = 2
          · subst ha2
            have hb3 : 3 ≤ b := by
              by_contra hlt3
              have hb2 : b = 2 := by omega
              subst hb2
              rw [hdef] at hpos
              norm_num at hpos
            by_cases hb3eq : b = 3
            · subst hb3eq
              rw [hdef]
              exact ⟨by norm_num, fun _ => by norm_num⟩
            · have hb4 : 4 ≤ b := by omega
              have hge : (1 : ℚ) / 4 ≤ orbifoldDefect 0 1 [2, b] := by
                rw [hdef]
                have hbq : (4 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb4
                have hinv : 1 / (b : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hbq
                have h12 : (1 : ℚ) - 1 / (2 : ℕ) = 1 / 2 := by norm_num
                rw [h12]
                have := sub_le_sub_left hinv (1 / 2)
                have h14 : (1 : ℚ) / 2 - 1 / 4 = 1 / 4 := by norm_num
                rwa [h14] at this
              exact ⟨le_trans (by norm_num) hge, fun hlt => absurd (lt_of_le_of_lt hge hlt) (by norm_num)⟩
          · by_cases hb2 : b = 2
            · subst hb2
              have ha3 : 3 ≤ a := by omega
              by_cases ha3eq : a = 3
              · subst ha3eq
                rw [hdef]
                exact ⟨by norm_num, fun _ => by norm_num⟩
              · have ha4 : 4 ≤ a := by omega
                have hge : (1 : ℚ) / 4 ≤ orbifoldDefect 0 1 [a, 2] := by
                  rw [hdef]
                  have haq : (4 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha4
                  have hinv : 1 / (a : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) haq
                  have hsub := sub_le_sub_left hinv (1 / 2)
                  have heq : (1 : ℚ) - 1 / (a : ℚ) - 1 / (2 : ℕ) = 1 / 2 - 1 / (a : ℚ) := by norm_num; ring
                  rw [heq]
                  have h14 : (1 : ℚ) / 2 - 1 / 4 = 1 / 4 := by norm_num
                  rwa [h14] at hsub
                exact ⟨le_trans (by norm_num) hge, fun hlt => absurd (lt_of_le_of_lt hge hlt) (by norm_num)⟩
            · have ha3 : 3 ≤ a := by omega
              have hb3 : 3 ≤ b := by omega
              have hge : (1 : ℚ) / 3 ≤ orbifoldDefect 0 1 [a, b] := by
                rw [hdef]
                have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
                have hbq : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
                have hia : 1 / (a : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) haq
                have hib : 1 / (b : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hbq
                have hsum := add_le_add hia hib
                have hsub := sub_le_sub_left hsum 1
                have heq : (1 : ℚ) - (1 / (a : ℚ) + 1 / (b : ℚ)) = 1 - 1 / (a : ℚ) - 1 / (b : ℚ) := by ring
                rw [← heq]
                exact le_trans (by norm_num) hsub
              exact ⟨le_trans (by norm_num) hge, fun hlt => absurd (lt_of_le_of_lt hge hlt) (by norm_num)⟩
        | a :: b :: c :: t =>
          have hge : (1 : ℚ) / 2 ≤ orbifoldDefect 0 1 (a :: b :: c :: t) := by
            unfold orbifoldDefect
            have h0 : 2 * ((0 : ℕ) : ℚ) - 2 + ((1 : ℕ) : ℚ) = -1 := by norm_num
            rw [h0]
            have hlen : (3 : ℚ) / 2 ≤ ((a :: b :: c :: t).length : ℚ) / 2 := by
              have : (3 : ℚ) ≤ ((a :: b :: c :: t).length : ℚ) := by
                simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
                calc (3 : ℚ) = 0 + 3 := by norm_num
                  _ ≤ (t.length : ℚ) + 3 := add_le_add (Nat.cast_nonneg _) (le_refl _)
                  _ = (t.length : ℚ) + 1 + 1 + 1 := by ring
              exact div_le_div_of_nonneg_right this (by norm_num)
            have h32 : (3 : ℚ) / 2 ≤ ((a :: b :: c :: t).map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum :=
              le_trans hlen hsum_half
            calc (1 : ℚ) / 2 = -1 + 3 / 2 := by norm_num
              _ ≤ -1 + ((a :: b :: c :: t).map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum :=
                add_le_add (le_refl _) h32
          exact ⟨le_trans (by norm_num) hge, fun hlt => absurd (lt_of_le_of_lt hge hlt) (by norm_num)⟩

end OMA.S_mo_145385_Proof

open OMA.S_mo_145385 OMA.S_mo_145385_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_145385.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ lam hDisc hlam hT g hg hc
    exact shimizu_lemma Γ lam hDisc hlam hT g hg hc
  · refine ⟨⟨1, zero_lt_one, by simpa using transMat_int_mem_sl2Z 1⟩, isMaximalDiscreteSL2_sl2Z⟩
  · refine ⟨?_, family_width_inj⟩
    intro a ha
    refine ⟨⟨a ^ 2, sq_pos_of_pos ha, ?_⟩,
      isMaximalDiscreteSL2_conj (affineElem a 0 ha) sl2Z isMaximalDiscreteSL2_sl2Z⟩
    change (affineElem a 0 ha)⁻¹ * transMat (a ^ 2) * affineElem a 0 ha ∈ sl2Z
    rw [affineElem_inv_conj_transMat]
    have h1 : (a⁻¹) ^ 2 * a ^ 2 = (1 : ℤ) := by push_cast; field_simp [ne_of_gt ha]
    rw [h1]
    exact transMat_int_mem_sl2Z 1
  · refine ⟨?_, family_shift_inj⟩
    intro b
    refine ⟨?_, isMaximalDiscreteSL2_conj (affineElem 1 b zero_lt_one) sl2Z isMaximalDiscreteSL2_sl2Z⟩
    change (affineElem 1 b zero_lt_one)⁻¹ * transMat 1 * affineElem 1 b zero_lt_one ∈ sl2Z
    rw [affineElem_inv_conj_transMat]
    simpa using transMat_int_mem_sl2Z 1
  · refine ⟨fun g s m hv => (siegel_and_gap g s m hv).1, ?_, ?_⟩
    · refine ⟨⟨le_refl 1, ?_, ?_⟩, ?_⟩
      · intro k hk; simp at hk; rcases hk with rfl | rfl <;> omega
      · simp [orbifoldDefect]; norm_num
      · simp [orbifoldDefect]; norm_num
    · intro q hq
      have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
      have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hdef_q : orbifoldDefect 0 1 [2, q] = 1 / 2 - 1 / (q : ℚ) := by
        simp [orbifoldDefect]; ring
      have hvalid_q : IsValidNonCocompactSig 0 1 [2, q] := by
        refine ⟨le_refl 1, ?_, ?_⟩
        · intro k hk; simp at hk; rcases hk with rfl | rfl <;> omega
        · rw [hdef_q]
          have hlt : 1 / (q : ℚ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num)
            (lt_of_lt_of_le (by norm_num) hq3)
          exact sub_pos.mpr hlt
      refine ⟨hvalid_q, ?_⟩
      constructor
      · rintro ⟨d, g', s', m', hd2, hv', hmul⟩
        have hgap := siegel_and_gap g' s' m' hv'
        have hlt_half : orbifoldDefect 0 1 [2, q] < 1 / 2 := by
          rw [hdef_q]
          exact sub_lt_self _ (one_div_pos.mpr hq_pos)
        have hd_lt3 : d < 3 := by
          by_contra hge3
          have hd3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 3 ≤ d by omega)
          have hge_half : (1 : ℚ) / 2 ≤ (d : ℚ) * orbifoldDefect g' s' m' := by
            calc (1 : ℚ) / 2 = 3 * (1 / 6) := by norm_num
              _ ≤ (d : ℚ) * orbifoldDefect g' s' m' :=
                mul_le_mul hd3 hgap.1 (by norm_num) (le_trans (by norm_num) hd3)
          rw [hmul] at hge_half
          exact not_lt_of_ge hge_half hlt_half
        have hd_eq2 : d = 2 := by omega
        subst hd_eq2
        have hlt_quarter : orbifoldDefect g' s' m' < 1 / 4 := by
          have h2lt : (2 : ℚ) * orbifoldDefect g' s' m' < 1 / 2 := by
            rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at hmul
            rwa [hmul]
          have := mul_lt_mul_of_pos_left h2lt (show (0 : ℚ) < 1 / 2 by norm_num)
          have hl : (1 : ℚ) / 2 * (2 * orbifoldDefect g' s' m') = orbifoldDefect g' s' m' := by ring
          have hr : (1 : ℚ) / 2 * (1 / 2) = 1 / 4 := by norm_num
          rwa [hl, hr] at this
        have hsixth : orbifoldDefect g' s' m' = 1 / 6 := hgap.2 hlt_quarter
        rw [hsixth, hdef_q] at hmul
        have hq_eq : (q : ℚ) = 6 := by
          have h1q : 1 / (q : ℚ) = 1 / 6 := by
            have h13 : ((2 : ℕ) : ℚ) * (1 / 6) = 1 / 3 := by norm_num
            rw [h13] at hmul
            have hsub := congrArg (fun x : ℚ => 1 / 2 - x) hmul
            have hl : (1 : ℚ) / 2 - 1 / 3 = 1 / 6 := by norm_num
            have hr : (1 : ℚ) / 2 - (1 / 2 - 1 / (q : ℚ)) = 1 / (q : ℚ) := by ring
            rw [hl, hr] at hsub
            exact hsub.symm
          have hinv := congrArg Inv.inv h1q
          simpa using hinv
        exact_mod_cast hq_eq
      · rintro rfl
        refine ⟨2, 0, 1, [2, 3], le_refl 2, ?_, ?_⟩
        · refine ⟨le_refl 1, ?_, ?_⟩
          · intro k hk; simp at hk; rcases hk with rfl | rfl <;> omega
          · simp [orbifoldDefect]; norm_num
        · simp [orbifoldDefect]; norm_num
