import OMAStatements.S_mo_196756

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_196756
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_196756.main := by
  intro E _ _ _ _ _ _ m _ p hp _ t ht Ω _ P _ X hd hi
  have hw : Measurable wave := by unfold wave; fun_prop
  have law (i : ℕ) :
      ∀ᵐ ω ∂P, Tendsto (observed (fun j => X i j ω)) atTop
        (𝓝 (charFun (m.withDensity p) (t i))) := by
    have hdist (j : ℕ) := (hd i j).comp hw
    have hint : Integrable (wave ∘ X i 0) P := by
      apply (integrable_const (1 : ℝ)).mono (hdist 0).aemeasurable_fst.aestronglyMeasurable
      exact Eventually.of_forall (fun x => by simp [wave])
    have hmean : (∫ ω, (wave ∘ X i 0) ω ∂P) = charFun (m.withDensity p) (t i) := by
      rw [(hdist 0).integral_eq, charFun_eq_charFunDual_toDualMap]
      rfl
    rw [← hmean]
    exact strong_law_ae (fun j => wave ∘ X i j) hint
      (fun {j k} h => (hi i j k h).comp hw hw)
      (fun j => (hdist j).trans (hdist 0).symm)
  filter_upwards [ae_all_iff.mpr law] with ω hω
  intro q hq _
  rw [← withDensity_eq_iff_of_sigmaFinite hp hq]
  constructor
  · intro h
    apply Measure.ext_of_charFun
    apply ht.equalizer continuous_charFun continuous_charFun
    funext i
    exact tendsto_nhds_unique (hω i) (h i)
  · intro h i
    rw [← h]
    exact hω i
