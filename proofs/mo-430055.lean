import OMAStatements.S_mo_430055

open MeasureTheory ProbabilityTheory OMA.S_mo_430055
open scoped ENNReal

private noncomputable def flipMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private noncomputable def flipKernel : Kernel Bool Bool :=
  Kernel.deterministic Bool.not (measurable_of_countable _)

private noncomputable def pairFlipKernel : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic (fun p => (!p.1, !p.2)) (measurable_of_countable _)

private theorem flipAverage (f : Bool → ℝ) :
    (∫ x, f x ∂flipMeasure) = (f false + f true) / 2 := by
  have h₀ : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have h₁ : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  rw [flipMeasure, integral_smul_measure, integral_add_measure h₀ h₁, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]
  ring

private def flipSign (x : Bool) : ℝ := if x then -1 else 1

/-- A chain alternating between two states has a zero-mean invariant parity in its square. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro h
  let : IsProbabilityMeasure flipMeasure := ⟨by
    have htwo : (1 : ℝ≥0∞) + 1 = 2 := by norm_num
    rw [flipMeasure, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ false),
      Measure.dirac_apply_of_mem (Set.mem_univ true), htwo]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  let : IsMarkovKernel flipKernel := by unfold flipKernel; infer_instance
  have hi : flipKernel.Invariant flipMeasure := by
    change flipMeasure.bind (fun x => Measure.dirac (!x)) = flipMeasure
    rw [Measure.bind_dirac_eq_map _ (measurable_of_countable Bool.not)]
    simp [flipMeasure, Measure.map_add, Measure.map_dirac, measurable_of_countable, add_comm]
  have hp (x y : Bool) : pairFlipKernel (x, y) = (flipKernel x).prod (flipKernel y) := by
    simp [pairFlipKernel, flipKernel, Kernel.deterministic_apply, Measure.dirac_prod_dirac]
  have hgap : PosRightGap flipMeasure flipKernel := by
    refine ⟨0, by norm_num, fun f _ hf => ?_⟩
    rw [flipAverage] at hf
    have hft : f true = -f false := by linarith
    simp only [flipKernel, Kernel.deterministic_apply, integral_dirac, flipAverage,
      zero_mul, Bool.not_false, Bool.not_true]
    rw [hft]
    nlinarith [sq_nonneg (f false)]
  obtain ⟨c, hc, htest⟩ := h Bool flipMeasure flipKernel pairFlipKernel hi hp hgap
  let u : Bool × Bool → ℝ := fun p => flipSign p.1 * flipSign p.2
  have hu : (∫ p, u p ∂flipMeasure.prod flipMeasure) = 0 := by
    dsimp [u]
    rw [integral_prod_mul, flipAverage]
    norm_num [flipSign]
  have hfixed (p : Bool × Bool) : (∫ q, u q ∂pairFlipKernel p) = u p := by
    rcases p with ⟨a, b⟩
    rw [pairFlipKernel, Kernel.deterministic_apply, integral_dirac]
    cases a <;> cases b <;> norm_num [u, flipSign]
  have hsq (p : Bool × Bool) : u p ^ 2 = 1 := by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [u, flipSign]
  have hh := htest u MemLp.of_discrete hu
  simp_rw [hfixed, ← pow_two, hsq] at hh
  simp at hh
  linarith
