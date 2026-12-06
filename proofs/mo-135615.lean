import OMAStatements.S_mo_135615

open MeasureTheory

namespace Mo135615Proof

open OMA.S_mo_135615

private lemma shift_shift (a b : ℝ) (μ : Measure ℝ) :
    shift b (shift a μ) = shift (a + b) μ := by
  unfold shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  ring

private lemma shift_zero (μ : Measure ℝ) : shift 0 μ = μ := by
  unfold shift
  have h : (fun x : ℝ => x + 0) = id := by funext x; simp
  rw [h, Measure.map_id]

private lemma P2_shift (a : ℝ) {μ : Measure ℝ} (hμ : P2 μ) : P2 (shift a μ) := by
  rcases hμ with ⟨hprob, hmem⟩
  have : IsProbabilityMeasure μ := hprob
  refine ⟨Measure.isProbabilityMeasure_map (by fun_prop), ?_⟩
  unfold shift
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact hmem.add (memLp_const a)

private lemma mean_shift (a : ℝ) {μ : Measure ℝ} (hμ : P2 μ) :
    mean (shift a μ) = mean μ + a := by
  rcases hμ with ⟨hprob, hmem⟩
  have : IsProbabilityMeasure μ := hprob
  have hint : Integrable (fun x : ℝ => x) μ := hmem.integrable (by norm_num)
  unfold mean shift
  rw [integral_map (by fun_prop) (by fun_prop), integral_add hint (integrable_const a)]
  simp

end Mo135615Proof

theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  constructor
  · intro μ hμ
    refine ⟨Mo135615Proof.P2_shift (OMA.S_mo_135615.mean μ) hμ, ?_, ?_, ?_⟩
    · intro a
      rw [Mo135615Proof.mean_shift a hμ]
      constructor <;> intro h <;> linarith
    · unfold OMA.S_mo_135615.feedback
      rw [Mo135615Proof.mean_shift (OMA.S_mo_135615.mean μ) hμ, Mo135615Proof.shift_shift]
      have h0 : OMA.S_mo_135615.mean μ + -(OMA.S_mo_135615.mean μ + OMA.S_mo_135615.mean μ) / 2 =
          0 := by ring
      rw [h0, Mo135615Proof.shift_zero]
    · unfold OMA.S_mo_135615.feedback
      rw [Mo135615Proof.mean_shift (-(OMA.S_mo_135615.mean μ) / 2) hμ, Mo135615Proof.shift_shift]
      have h0 : -(OMA.S_mo_135615.mean μ) / 2 +
          (OMA.S_mo_135615.mean μ + -(OMA.S_mo_135615.mean μ) / 2) = 0 := by ring
      rw [h0, Mo135615Proof.shift_zero]
  · intro Ω _ P _ X V hX hV hX2 hV2
    have hXi : Integrable X P := hX2.integrable (by norm_num)
    have hVi : Integrable V P := hV2.integrable (by norm_num)
    have hfn : (fun t : ℝ => OMA.S_mo_135615.mean (P.map (fun ω => X ω + t * V ω))) =
        fun t : ℝ => (∫ ω, X ω ∂P) + t * (∫ ω, V ω ∂P) := by
      funext t
      unfold OMA.S_mo_135615.mean
      have hm : Measurable (fun ω => X ω + t * V ω) := hX.add (measurable_const.mul hV)
      rw [integral_map hm.aemeasurable (by fun_prop), integral_add hXi (hVi.const_mul t),
        integral_const_mul]
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P)
