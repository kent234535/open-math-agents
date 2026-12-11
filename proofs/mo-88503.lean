import OMAStatements.S_mo_88503

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_88503

private theorem uniformDisk_probability {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformDisk R) := by
  have hfinite : volume (disk R) ≠ ∞ := (isCompact_closedBall (0 : Plane) R).measure_lt_top.ne
  have hpos : 0 < volume (disk R) :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hR)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  constructor
  simp [uniformDisk, Measure.restrict_apply, ENNReal.inv_mul_cancel hpos.ne' hfinite]

private theorem measurableSet_graphProperty {ι : Type} [Finite ι] (D : ℝ)
    (p : SimpleGraph ι → Prop) : MeasurableSet {x : ι → Plane | p (geometricGraph D x)} := by
  classical
  have hfiber (G : SimpleGraph ι) : MeasurableSet {x : ι → Plane | geometricGraph D x = G} := by
    have hadj (i j : ι) : MeasurableSet {x : ι → Plane | (geometricGraph D x).Adj i j} := by
      by_cases hij : i = j
      · simp [geometricGraph, hij]
      · simpa [geometricGraph, hij] using
          (measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j))
            measurable_const : MeasurableSet {x : ι → Plane | dist (x i) (x j) ≤ D})
    have heq :
        {x : ι → Plane | geometricGraph D x = G} =
          ⋂ i : ι, ⋂ j : ι, {x : ι → Plane | (geometricGraph D x).Adj i j ↔ G.Adj i j} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h i j => by rw [h], fun h => SimpleGraph.ext (funext fun i => funext fun j => propext (h i j))⟩
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : G.Adj i j
    · simpa [h] using hadj i j
    · simpa [h, Set.compl_ofPred] using (hadj i j).compl
  have hsplit :
      {x : ι → Plane | p (geometricGraph D x)} =
        ⋃ G : SimpleGraph ι, ⋃ _ : p G, {x : ι → Plane | geometricGraph D x = G} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨G, h, e⟩ => e ▸ h⟩
  rw [hsplit]
  exact MeasurableSet.iUnion fun G => MeasurableSet.iUnion fun _ => hfiber G

private theorem measurableSet_component {ι : Type} [Finite ι] (D : ℝ) (S : Finset ι) :
    MeasurableSet {x : ι → Plane | isComponent D x S} :=
  measurableSet_graphProperty D (fun G => ∃ C : G.ConnectedComponent, C.supp = (S : Set ι))

private theorem component_iff {ι : Type} (D : ℝ) (x : ι → Plane) (S : Finset ι) :
    isComponent D x S ↔
      (geometricGraph D (fun i : ↑S => x i)).Connected ∧
        ∀ (i : ↑S) (j : {j : ι // j ∉ S}), D < dist (x i) (x j) := by
  let G := geometricGraph D x
  let s : Set ι := S
  have heq : geometricGraph D (fun i : ↑S => x i) = G.induce s := by
    ext i j
    change (i ≠ j ∧ dist (x i) (x j) ≤ D) ↔ ((i : ι) ≠ (j : ι) ∧ dist (x i) (x j) ≤ D)
    exact and_congr (not_congr (Subtype.coe_injective.eq_iff (a := i) (b := j))).symm Iff.rfl
  rw [heq]
  change (∃ C : G.ConnectedComponent, C.supp = s) ↔ _
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun t : Set ι => (G.induce t).Connected) hC).mp
        C.connected_toSimpleGraph
    intro i j
    apply lt_of_not_ge
    intro h
    have hij : (i : ι) ≠ (j : ι) := fun e => j.property (e ▸ i.property)
    have hi : (i : ι) ∈ C.supp := by
      rw [hC]
      exact i.property
    have hj := C.mem_supp_of_adj_mem_supp hi (show G.Adj i j from ⟨hij, h⟩)
    rw [hC] at hj
    exact j.property hj
  · rintro ⟨hconn, hsep⟩
    obtain ⟨u⟩ := hconn.nonempty
    refine ⟨G.connectedComponentMk u, Set.Subset.antisymm ?_ ?_⟩
    · intro v hv
      have hr : G.Reachable u v := SimpleGraph.ConnectedComponent.exact hv.symm
      rw [SimpleGraph.reachable_eq_reflTransGen] at hr
      clear hv
      induction hr with
      | refl => exact u.property
      | @tail a b _ hab ha =>
        by_contra hb
        exact (not_le_of_gt (hsep ⟨a, ha⟩ ⟨b, hb⟩)) hab.2
    · intro v hv
      have hr := (hconn.preconnected u ⟨v, hv⟩).map (SimpleGraph.Embedding.induce s).toHom
      exact (SimpleGraph.ConnectedComponent.sound hr).symm

private theorem avoidance_measure {ι κ : Type} [Fintype κ] (μ : Measure Plane)
    [IsProbabilityMeasure μ] (D : ℝ) (y : ι → Plane) :
    Measure.pi (fun _ : κ => μ) {z : κ → Plane | ∀ i j, D < dist (y i) (z j)} =
      μ (avoidance D y) ^ Fintype.card κ := by
  have hset :
      {z : κ → Plane | ∀ i j, D < dist (y i) (z j)} =
        Set.univ.pi (fun _ : κ => avoidance D y) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, avoidance]
    exact ⟨fun h j i => h i j, fun h i j => h j i⟩
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ]

private theorem component_probability {N : ℕ} (R D : ℝ) (hR : 0 < R) (S : Finset (Fin N)) :
    Measure.pi (fun _ : Fin N => uniformDisk R) {x | isComponent D x S} =
      ∫⁻ y, Set.indicator {y : (↑S : Type) → Plane | (geometricGraph D y).Connected}
          (fun y => uniformDisk R (avoidance D y) ^ (N - S.card)) y
        ∂Measure.pi (fun _ : (↑S : Type) => uniformDisk R) := by
  classical
  let μ := uniformDisk R
  let : IsProbabilityMeasure μ := uniformDisk_probability hR
  let μin := Measure.pi (fun _ : (↑S : Type) => μ)
  let μout := Measure.pi (fun _ : {j : Fin N // j ∉ S} => μ)
  let p : Fin N → Prop := (· ∈ S)
  let : DecidablePred p := fun i => Finset.decidableMem i S
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Plane) p
  have hpres := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) p
  let A := {x : Fin N → Plane | isComponent D x S}
  let B := e.symm ⁻¹' A
  have hB : MeasurableSet B := e.symm.measurable (measurableSet_component D S)
  have hpre : e ⁻¹' B = A := by ext x; simp [B]
  calc
    _ = (μin.prod μout) B := by
      have hmap : (Measure.pi (fun _ : Fin N => μ)).map e = μin.prod μout := by
        convert hpres.map_eq using 2
        unfold μin
        congr 1
        exact Subsingleton.elim _ _
      rw [← hmap, Measure.map_apply e.measurable hB, hpre]
    _ = ∫⁻ y, μout (Prod.mk y ⁻¹' B) ∂μin := Measure.prod_apply hB
    _ = _ := by
      apply lintegral_congr fun y => ?_
      have hsection :
          Prod.mk y ⁻¹' B =
            {z | (geometricGraph D y).Connected ∧ ∀ i j, D < dist (y i) (z j)} := by
        ext z
        change isComponent D (e.symm (y, z)) S ↔ _
        rw [component_iff]
        have hin (i : ↑S) : e.symm (y, z) i = y i := by
          simp [e, p, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
            i.property]
        have hout (j : {j : Fin N // j ∉ S}) : e.symm (y, z) j = z j := by
          simp [e, p, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
            j.property]
        rw [show (fun i : ↑S => e.symm (y, z) i) = y from funext hin]
        simp only [hin, hout, Set.mem_ofPred_eq]
        rfl
      rw [hsection]
      by_cases hy : (geometricGraph D y).Connected
      · simp only [hy, true_and, Set.indicator_of_mem (show y ∈ {y : (↑S : Type) → Plane |
          (geometricGraph D y).Connected} from hy)]
        rw [avoidance_measure]
        congr 1
        simp [Fintype.card_subtype_compl]
      · simp [hy]

end OMA.S_mo_88503

open OMA.S_mo_88503 in
theorem OMA.solution : type_of% @OMA.S_mo_88503.main := by
  intro N k R D hR _
  classical
  unfold smallVertexCount
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S _
    rw [lintegral_const_mul, lintegral_indicator_one (measurableSet_component D S),
      component_probability R D hR S]
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_component D S)
  · intro S _
    exact (measurable_const (a := (S.card : ℝ≥0∞))).mul
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_component D S))
