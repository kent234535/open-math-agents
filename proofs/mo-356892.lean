import OMAStatements.S_mo_356892

open Filter Set
open scoped Topology

/-- Proof that the interval-halving/trisecting step process stays in `[0, 1]`, converges
to `0`, and remains strictly positive at every finite step when initialized at `r > 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hfac_pos : ∀ b : Bool, 0 < OMA.S_mo_356892.factor b := fun b => by
    cases b <;> norm_num [OMA.S_mo_356892.factor]
  have hfac_le : ∀ b : Bool, OMA.S_mo_356892.factor b ≤ 1 / 2 := fun b => by
    cases b <;> norm_num [OMA.S_mo_356892.factor]
  have hnonneg : ∀ n : ℕ, 0 ≤ OMA.S_mo_356892.run choose r n := by
    intro n
    induction n with
    | zero => exact hr.1
    | succ k ih => exact mul_nonneg (hfac_pos _).le ih
  have hle_pow : ∀ n : ℕ, OMA.S_mo_356892.run choose r n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa [OMA.S_mo_356892.run] using hr.2
    | succ k ih =>
      rw [OMA.S_mo_356892.run, pow_succ']
      exact mul_le_mul (hfac_le _) ih (hnonneg k) (by norm_num)
  refine ⟨fun n => ⟨hnonneg n, (hle_pow n).trans (pow_le_one₀ (by norm_num) (by norm_num))⟩, ?_, ?_⟩
  · exact squeeze_zero hnonneg hle_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · intro hr_pos n
    induction n with
    | zero => simpa [OMA.S_mo_356892.run] using hr_pos
    | succ k ih =>
      rw [OMA.S_mo_356892.run]
      exact mul_pos (hfac_pos _) ih
