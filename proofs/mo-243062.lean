import OMAStatements.S_mo_243062

open MeasureTheory ProbabilityTheory OMA.S_mo_243062

theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have hpart1 : ∀ (ω : Environment V E) (v : V),
      IsProbabilityMeasure (transition ω v) ∧
      ∀ B, MeasurableSet B → transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    intro ω v
    refine ⟨Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable, fun B hB => ?_⟩
    exact Measure.map_apply measurable_subtype_coe hB
  have hpart6 : ∀ A : Set (ℕ → V), MeasurableSet A →
      (Measure.map Prod.snd (P.compProd Q)) A = ∫⁻ ω, Q ω A ∂P := by
    intro A hA
    rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA)]
    rfl
  have hpart5 : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) := by
    ext A hA
    rw [hpart6 A hA, Measure.bind_apply hA Q.measurable.aemeasurable]
  refine ⟨hpart1, fun n => measurable_pi_apply n,
    fun n => (measurable_pi_apply n).comp measurable_snd, ?_, hpart5, hpart6⟩
  intro ω n h k hne
  have hstep := hQ ω n h {k} (measurableSet_singleton k)
  have hset : {x : ℕ → V | x (n + 1) = k} = {x : ℕ → V | x (n + 1) ∈ ({k} : Set V)} := rfl
  rw [hset, hstep, mul_comm, ENNReal.mul_div_cancel_right hne (measure_ne_top (Q ω) _)]
  exact (hpart1 ω (h n)).2 {k} (measurableSet_singleton k)
