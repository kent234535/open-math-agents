import OMAStatements.S_mo_26961

open Filter OMA.S_mo_26961
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hm
  have visitsOutside (j : ℕ) (hj : L ≤ j) (n : ℕ) : visits L p n j = 0 := by
    cases n <;> simp [visits, not_lt_of_ge hj]
  have mOutside (j : ℕ) (hj : L ≤ j) : m j = 0 := by
    apply tendsto_nhds_unique (hm j)
    simpa only [visitsOutside j hj] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have visitsNonneg (n j : ℕ) : 0 ≤ visits L p n j := by
    induction n generalizing j with
    | zero => simp [visits]
    | succ n ih =>
      by_cases hj : j < L
      · have hnext : 0 ≤ (1-p (j+1)) * visits L p n (j+1) := by
          by_cases h : j+1 < L
          · exact mul_nonneg (sub_nonneg.mpr (hp _ h).2) (ih _)
          · rw [visitsOutside _ (le_of_not_gt h), mul_zero]
        by_cases h0 : j = 0
        · subst j
          simp only [visits, if_pos hj, if_pos rfl]
          exact add_nonneg (add_nonneg zero_le_one
            (mul_nonneg (sub_nonneg.mpr (hp _ hj).2) (ih _))) hnext
        · simp only [visits, if_pos hj, if_neg h0]
          exact add_nonneg (mul_nonneg (hp _ (by omega)).1.le (ih _)) hnext
      · rw [visitsOutside _ (le_of_not_gt hj)]
  have mNonneg (j : ℕ) : 0 ≤ m j :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      (hm j) (Eventually.of_forall (fun n => visitsNonneg n j))
  have balance (j : ℕ) (hj : j < L) :
      m j = (if j = 0 then 1 + (1 - p 0) * m 0 else p (j-1) * m (j-1)) +
        (1 - p (j+1)) * m (j+1) := by
    have hshift : Tendsto (fun n => visits L p (n+1) j) atTop (𝓝 (m j)) :=
      (hm j).comp (tendsto_add_atTop_nat 1)
    have hconstant (r : ℝ) : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
    have hleft : Tendsto
        (fun n => if j = 0 then 1 + (1-p 0) * visits L p n 0 else
          p (j-1) * visits L p n (j-1))
        atTop (𝓝 (if j = 0 then 1 + (1-p 0) * m 0 else p (j-1) * m (j-1))) := by
      by_cases h0 : j = 0
      · simpa only [if_pos h0] using (hconstant 1).add ((hconstant (1-p 0)).mul (hm 0))
      · simpa only [if_neg h0] using (hconstant (p (j-1))).mul (hm (j-1))
    have hright := (hconstant (1-p (j+1))).mul (hm (j+1))
    exact tendsto_nhds_unique hshift (by simpa only [visits, if_pos hj] using hleft.add hright)
  have flux (j : ℕ) (hj : j < L) : p j * m j - (1-p (j+1)) * m (j+1) = 1 := by
    induction j with
    | zero =>
      have h := balance 0 hj
      simp at h
      nlinarith only [h]
    | succ j ih =>
      have h := balance (j+1) hj
      have h0 : j+1 ≠ 0 := by omega
      have hpj : j+1-1 = j := by omega
      simp only [if_neg h0, hpj] at h
      nlinarith only [h, ih (by omega)]
  intro j hj
  have hnext : 0 ≤ (1-p (j+1)) * m (j+1) := by
    by_cases hh : j+1 < L
    · exact mul_nonneg (sub_nonneg.mpr (hp _ hh).2) (mNonneg _)
    · rw [mOutside _ (le_of_not_gt hh), mul_zero]
  have hf := flux j hj
  have hne : m j ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hf
    linarith
  exact (eq_div_iff hne).mpr (by linarith only [hf])
