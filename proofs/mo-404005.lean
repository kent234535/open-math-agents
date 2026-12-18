import OMAStatements.S_mo_404005
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open OMA.S_mo_404005 MeasureTheory

/-!
### Section 1: Obstruction to Translation-Invariant Locally Finite Borel Measures in Infinite Dimensions
-/

private lemma exists_separated_in_ball {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) {r : ℝ} (hr : 0 < r) :
    ∀ N : ℕ, ∃ f : Fin N → X,
      (∀ i, ‖f i‖ ≤ r / 2) ∧ (∀ i j, i ≠ j → r / 3 ≤ ‖f i - f j‖) := by
  intro N
  induction N with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f, hnorm, hsep⟩ := ih
    let F : Submodule ℝ X := Submodule.span ℝ (Set.range f)
    have hF_fd : FiniteDimensional ℝ F :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    have hF_closed : IsClosed (F : Set X) := Submodule.closed_of_finiteDimensional F
    have hF_ne_top : F ≠ ⊤ := by
      intro htop
      apply hinf
      have heq : (F : Set X) = Set.univ := by rw [htop]; rfl
      exact Module.Finite.equiv (LinearEquiv.ofTop F htop)
    have hF_ex : ∃ x : X, x ∉ F := by
      by_contra hall
      push Not at hall
      apply hF_ne_top
      exact eq_top_iff.mpr (fun x _ => hall x)
    obtain ⟨x₀, hx₀F, hx₀_dist⟩ :=
      riesz_lemma hF_closed hF_ex (show (2 / 3 : ℝ) < 1 by norm_num)
    have hx₀_ne : x₀ ≠ 0 := fun h0 => hx₀F (h0 ▸ F.zero_mem)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    let u₀ : X := ‖x₀‖⁻¹ • x₀
    have hu₀_norm : ‖u₀‖ = 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ hx₀_pos.ne']
    have hu₀_dist : ∀ y ∈ F, 2 / 3 ≤ ‖u₀ - y‖ := by
      intro y hy
      have h1 := hx₀_dist (‖x₀‖ • y) (F.smul_mem ‖x₀‖ hy)
      have hsub : u₀ - y = ‖x₀‖⁻¹ • (x₀ - ‖x₀‖ • y) := by
        simp only [u₀, smul_sub, smul_smul, inv_mul_cancel₀ hx₀_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le)]
      have h2 : (2 / 3 : ℝ) = ‖x₀‖⁻¹ * (2 / 3 * ‖x₀‖) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hx₀_pos.le)
    let x : X := (r / 2) • u₀
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => hnorm j) i
      simp only [Fin.cons_zero, x, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2), hu₀_norm]
      linarith
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hjF : (2 / r) • f j' ∈ F :=
          F.smul_mem (2 / r) (Submodule.subset_span ⟨j', rfl⟩)
        have hdist := hu₀_dist ((2 / r) • f j') hjF
        have hsub : x - f j' = (r / 2) • (u₀ - (2 / r) • f j') := by
          simp only [x, smul_sub, smul_smul]
          have h1 : r / 2 * (2 / r) = 1 := by field_simp
          rw [h1, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2)]
        nlinarith
      · refine Fin.cases (fun _ => ?_) (fun j' hij => ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [norm_sub_rev]
          have hiF : (2 / r) • f i' ∈ F :=
            F.smul_mem (2 / r) (Submodule.subset_span ⟨i', rfl⟩)
          have hdist := hu₀_dist ((2 / r) • f i') hiF
          have hsub : x - f i' = (r / 2) • (u₀ - (2 / r) • f i') := by
            simp only [x, smul_sub, smul_smul]
            have h1 : r / 2 * (2 / r) = 1 := by field_simp
            rw [h1, one_smul]
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2)]
          nlinarith
        · exact hsep i' j' (fun h => hij (congrArg Fin.succ h))

private lemma no_trans_inv_locally_finite_of_inf_dim
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (hinf : ¬ FiniteDimensional ℝ X) (μ : Measure X)
    (hinv : ∀ (x : X) (s : Set X), μ ((fun y => y + x) ⁻¹' s) = μ s)
    (hloc : ∃ r : ℝ, 0 < r ∧ μ (Metric.ball (0 : X) r) < ⊤) :
    μ = 0 := by
  obtain ⟨r, hr0, hball_fin⟩ := hloc
  have hball_eq : ∀ x : X, μ (Metric.ball x (r / 6)) = μ (Metric.ball (0 : X) (r / 6)) := by
    intro x
    have hpre : Metric.ball x (r / 6) = (fun y => y + (-x)) ⁻¹' Metric.ball (0 : X) (r / 6) := by
      ext y
      simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
    rw [hpre, hinv]
  have hmul_le : ∀ N : ℕ, (N : ENNReal) * μ (Metric.ball (0 : X) (r / 6)) ≤
      μ (Metric.ball (0 : X) r) := by
    intro N
    obtain ⟨f, hnorm, hsep⟩ := exists_separated_in_ball hinf hr0 N
    have hdisj : Pairwise (fun i j : Fin N =>
        Disjoint (Metric.ball (f i) (r / 6)) (Metric.ball (f j) (r / 6))) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hzi hzj
      have h1 : dist z (f i) < r / 6 := hzi
      have h2 : dist z (f j) < r / 6 := hzj
      have htri : dist (f i) (f j) < r / 3 := by
        have := dist_triangle_left (f i) (f j) z
        linarith
      have hge := hsep i j hij
      rw [dist_eq_norm] at htri
      linarith
    have hsub : (⋃ i : Fin N, Metric.ball (f i) (r / 6)) ⊆ Metric.ball (0 : X) r := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
      have h1 : ‖z - f i‖ < r / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hzi
      have h2 : ‖f i‖ ≤ r / 2 := hnorm i
      have h3 : ‖z‖ ≤ ‖z - f i‖ + ‖f i‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - f i) (f i)
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
    have hmeas : ∀ i : Fin N, MeasurableSet (Metric.ball (f i) (r / 6)) :=
      fun _ => Metric.isOpen_ball.measurableSet
    calc
      (N : ENNReal) * μ (Metric.ball (0 : X) (r / 6))
          = ∑ _i : Fin N, μ (Metric.ball (0 : X) (r / 6)) := by simp
      _ = ∑ i : Fin N, μ (Metric.ball (f i) (r / 6)) := by
            refine Finset.sum_congr rfl (fun i _ => (hball_eq (f i)).symm)
      _ = μ (⋃ i : Fin N, Metric.ball (f i) (r / 6)) := by
            rw [measure_iUnion hdisj hmeas, tsum_fintype]
      _ ≤ μ (Metric.ball (0 : X) r) := measure_mono hsub
  have hsmall0 : μ (Metric.ball (0 : X) (r / 6)) = 0 := by
    by_contra hne
    have hfin : μ (Metric.ball (0 : X) (r / 6)) ≠ ⊤ := by
      have h1 := hmul_le 1
      simp only [Nat.cast_one, one_mul] at h1
      exact ne_top_of_le_ne_top hball_fin.ne h1
    have hpos : 0 < (μ (Metric.ball (0 : X) (r / 6))).toReal :=
      ENNReal.toReal_pos hne hfin
    obtain ⟨N, hN⟩ := exists_nat_gt ((μ (Metric.ball (0 : X) r)).toReal /
      (μ (Metric.ball (0 : X) (r / 6))).toReal)
    have hle := ENNReal.toReal_mono hball_fin.ne (hmul_le N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
    have hgt : (μ (Metric.ball (0 : X) r)).toReal <
        (N : ℝ) * (μ (Metric.ball (0 : X) (r / 6))).toReal :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have huniv : (Set.univ : Set X) ⊆ ⋃ d ∈ D, Metric.ball d (r / 6) := by
    intro x _
    have hne : (Metric.ball x (r / 6) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball x (r / 6)) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (by linarith)⟩
    rcases hne with ⟨d, hdx, hdD⟩
    exact Set.mem_biUnion hdD (by simpa [Metric.mem_ball, dist_comm] using hdx)
  have huniv0 : μ Set.univ = 0 := by
    refine measure_mono_null huniv ?_
    rw [measure_biUnion_null_iff hD_count]
    intro d _
    rw [hball_eq d, hsmall0]
  exact Measure.measure_univ_eq_zero.mp huniv0

/-!
### Section 2: Christensen's Haar Null Sets on Separable Real Banach Spaces
-/

private lemma haar_null_empty {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] :
    IsHaarNull (∅ : Set X) :=
  ⟨∅, MeasurableSet.empty, Set.Subset.rfl, Measure.dirac 0, inferInstance, fun _ => by simp⟩

private lemma haar_null_mono {X : Type} [AddCommGroup X] [MeasurableSpace X]
    {A B : Set X} (hAB : A ⊆ B) (hB : IsHaarNull B) : IsHaarNull A := by
  rcases hB with ⟨C, hCm, hBC, μ, hμ, hnull⟩
  exact ⟨C, hCm, hAB.trans hBC, μ, hμ, hnull⟩

private lemma haar_null_preimage_add {X : Type} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} (x : X) (hA : IsHaarNull A) :
    IsHaarNull ((fun y => y + x) ⁻¹' A) := by
  rcases hA with ⟨B, hBm, hAB, μ, hμ, hnull⟩
  refine ⟨(fun y => y + x) ⁻¹' B, hBm.preimage (continuous_add_const x).measurable,
    Set.preimage_mono hAB, μ, hμ, fun z => ?_⟩
  have heq : (fun y => y + z) ⁻¹' ((fun y => y + x) ⁻¹' B) = (fun y => y + (z + x)) ⁻¹' B := by
    ext y
    simp [add_assoc]
  rw [heq]
  exact hnull (z + x)

private lemma haar_null_union {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {A₁ A₂ : Set X} (h₁ : IsHaarNull A₁) (h₂ : IsHaarNull A₂) :
    IsHaarNull (A₁ ∪ A₂) := by
  rcases h₁ with ⟨B₁, hB₁m, hA₁B₁, μ₁, hμ₁, hnull₁⟩
  rcases h₂ with ⟨B₂, hB₂m, hA₂B₂, μ₂, hμ₂, hnull₂⟩
  have : IsProbabilityMeasure μ₁ := hμ₁
  have : IsProbabilityMeasure μ₂ := hμ₂
  let addMap : X × X → X := fun p => p.1 + p.2
  have hadd_meas : Measurable addMap := continuous_add.measurable
  let μ : Measure X := Measure.map addMap (μ₁.prod μ₂)
  have hμ_prob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hadd_meas.aemeasurable
  refine ⟨B₁ ∪ B₂, hB₁m.union hB₂m, Set.union_subset_union hA₁B₁ hA₂B₂, μ, hμ_prob, fun x => ?_⟩
  have h1 : μ ((fun y => y + x) ⁻¹' B₁) = 0 := by
    have hm : MeasurableSet ((fun y => y + x) ⁻¹' B₁) :=
      hB₁m.preimage (continuous_add_const x).measurable
    rw [Measure.map_apply hadd_meas hm]
    have hpre_m : MeasurableSet (addMap ⁻¹' ((fun y => y + x) ⁻¹' B₁)) :=
      hm.preimage hadd_meas
    rw [Measure.prod_apply_symm hpre_m]
    have hsec : ∀ y : X,
        μ₁ ((fun z : X => (z, y)) ⁻¹' (addMap ⁻¹' ((fun z => z + x) ⁻¹' B₁))) = 0 := by
      intro y
      have heq : ((fun z : X => (z, y)) ⁻¹' (addMap ⁻¹' ((fun z => z + x) ⁻¹' B₁))) =
          (fun z => z + (y + x)) ⁻¹' B₁ := by
        ext z
        simp [addMap, add_assoc]
      rw [heq]
      exact hnull₁ (y + x)
    simp [hsec]
  have h2 : μ ((fun y => y + x) ⁻¹' B₂) = 0 := by
    have hm : MeasurableSet ((fun y => y + x) ⁻¹' B₂) :=
      hB₂m.preimage (continuous_add_const x).measurable
    rw [Measure.map_apply hadd_meas hm]
    have hpre_m : MeasurableSet (addMap ⁻¹' ((fun y => y + x) ⁻¹' B₂)) :=
      hm.preimage hadd_meas
    rw [Measure.prod_apply hpre_m]
    have hsec : ∀ z : X,
        μ₂ (Prod.mk z ⁻¹' (addMap ⁻¹' ((fun y => y + x) ⁻¹' B₂))) = 0 := by
      intro z
      have heq : (Prod.mk z ⁻¹' (addMap ⁻¹' ((fun y => y + x) ⁻¹' B₂))) =
          (fun y => y + (z + x)) ⁻¹' B₂ := by
        ext y
        simp only [Set.mem_preimage, addMap]
        have : z + y + x = y + (z + x) := by abel
        rw [this]
      rw [heq]
      exact hnull₂ (z + x)
    simp [hsec]
  have hsub : (fun y => y + x) ⁻¹' (B₁ ∪ B₂) =
      ((fun y => y + x) ⁻¹' B₁) ∪ ((fun y => y + x) ⁻¹' B₂) := rfl
  rw [hsub]
  exact measure_union_null h1 h2

private lemma not_haar_null_of_open_nonempty {X : Type} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty) : ¬ IsHaarNull U := by
  rintro ⟨B, _, hUB, μ, hμ, hnull⟩
  have : IsProbabilityMeasure μ := hμ
  rcases hU_ne with ⟨u₀, hu₀⟩
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hU_open u₀ hu₀
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have huniv : (Set.univ : Set X) ⊆ ⋃ d ∈ D, (fun y => y + (u₀ - d)) ⁻¹' B := by
    intro y _
    have hne : (Metric.ball y ε ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball y ε) Metric.isOpen_ball
        ⟨y, Metric.mem_ball_self hε0⟩
    rcases hne with ⟨d, hdy, hdD⟩
    refine Set.mem_biUnion hdD ?_
    apply hUB
    apply hball
    simp only [Metric.mem_ball, dist_eq_norm] at hdy ⊢
    have heq : y + (u₀ - d) - u₀ = -(d - y) := by abel
    rw [heq, norm_neg]
    exact hdy
  have h0 : μ Set.univ = 0 := by
    refine measure_mono_null huniv ?_
    rw [measure_biUnion_null_iff hD_count]
    intro d _
    exact hnull (u₀ - d)
  rw [measure_univ] at h0
  exact one_ne_zero h0

/-!
### Section 3: Finite-Dimensional Consistency (`IsHaarNull ↔ volume = 0` on `Fin n → ℝ`)
-/

private lemma haar_null_iff_volume_zero (n : ℕ) (A : Set (Fin n → ℝ)) :
    IsHaarNull A ↔ volume A = 0 := by
  constructor
  · rintro ⟨B, hBm, hAB, μ, hμ, hnull⟩
    have : IsProbabilityMeasure μ := hμ
    let addMap : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p => p.1 + p.2
    have hpre_m : MeasurableSet (addMap ⁻¹' B) := hBm.preimage continuous_add.measurable
    have h1 : (volume.prod μ) (addMap ⁻¹' B) = 0 := by
      rw [Measure.prod_apply hpre_m]
      have hsec : ∀ x : Fin n → ℝ, μ (Prod.mk x ⁻¹' (addMap ⁻¹' B)) = 0 := by
        intro x
        have heq : Prod.mk x ⁻¹' (addMap ⁻¹' B) = (fun y => y + x) ⁻¹' B := by
          ext y
          simp [addMap, add_comm]
        rw [heq]
        exact hnull x
      simp [hsec]
    have h2 : (volume.prod μ) (addMap ⁻¹' B) = volume B := by
      rw [Measure.prod_apply_symm hpre_m]
      have hsec : ∀ y : Fin n → ℝ, volume ((fun x : Fin n → ℝ => (x, y)) ⁻¹' (addMap ⁻¹' B)) = volume B := by
        intro y
        have heq : (fun x : Fin n → ℝ => (x, y)) ⁻¹' (addMap ⁻¹' B) = (fun x => x + y) ⁻¹' B := rfl
        rw [heq]
        exact measure_preimage_add_right volume y B
      simp [hsec]
    have hB0 : volume B = 0 := h2.symm.trans h1
    exact measure_mono_null hAB hB0
  · intro hA0
    obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA0
    let Q : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hvolQ : volume Q = 1 := by
      change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) Q = 1
      rw [Measure.pi_pi]
      simp
    let μ : Measure (Fin n → ℝ) := volume.restrict Q
    have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, hvolQ]⟩
    refine ⟨B, hBm, hAB, μ, hμ_prob, fun x => ?_⟩
    have hle : μ ((fun y => y + x) ⁻¹' B) ≤ volume ((fun y => y + x) ⁻¹' B) :=
      Measure.restrict_apply_le _ _
    rw [measure_preimage_add_right volume x B, hB0] at hle
    exact le_zero_iff.mp hle

/-!
### Section 4: Line-Null Sets and Proper Closed Linear Subspaces
-/

private lemma line_null_imp_haar_null {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {v : X} {A : Set X} (h : IsLineNull v A) :
    IsHaarNull A := by
  rcases h with ⟨_, B, hBm, hAB, hline⟩
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hvolI : volume I = 1 := by simp [I]
  let ν : Measure ℝ := volume.restrict I
  have : IsProbabilityMeasure ν := ⟨by simp [ν, hvolI]⟩
  let f : ℝ → X := fun t => t • v
  have hf_meas : Measurable f := (continuous_id.smul continuous_const).measurable
  let μ : Measure X := Measure.map f ν
  have hμ_prob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hf_meas.aemeasurable
  refine ⟨B, hBm, hAB, μ, hμ_prob, fun x => ?_⟩
  have hm : MeasurableSet ((fun y => y + x) ⁻¹' B) :=
    hBm.preimage (continuous_add_const x).measurable
  rw [Measure.map_apply hf_meas hm]
  have hle : ν (f ⁻¹' ((fun y => y + x) ⁻¹' B)) ≤ volume (f ⁻¹' ((fun y => y + x) ⁻¹' B)) :=
    Measure.restrict_apply_le _ _
  have heq : f ⁻¹' ((fun y => y + x) ⁻¹' B) = {t : ℝ | x + t • v ∈ B} := by
    ext t
    simp [f, add_comm]
  rw [heq, hline x] at hle
  rw [heq]
  exact le_zero_iff.mp hle

private lemma proper_closed_subspace_line_null_of_not_mem {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (M : Submodule ℝ X) (hMc : IsClosed (M : Set X)) {v : X} (hv : v ∉ M) :
    IsLineNull v (M : Set X) := by
  refine ⟨fun h0 => hv (h0 ▸ M.zero_mem), (M : Set X), hMc.measurableSet, Set.Subset.rfl, fun x => ?_⟩
  have hsub : {t : ℝ | x + t • v ∈ (M : Set X)}.Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    have hdiff : (t₁ - t₂) • v ∈ M := by
      have h1 : (x + t₁ • v) - (x + t₂ • v) ∈ M := M.sub_mem ht₁ ht₂
      have heq : (x + t₁ • v) - (x + t₂ • v) = (t₁ - t₂) • v := by
        rw [sub_smul]
        abel
      rwa [heq] at h1
    have hvM : v ∈ M := by
      have hsm := M.smul_mem (t₁ - t₂)⁻¹ hdiff
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsm
      exact hsm
    exact hv hvM
  exact hsub.countable.measure_zero volume

private lemma proper_closed_subspace_null {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (M : Submodule ℝ X) (hMc : IsClosed (M : Set X))
    (hMne : M ≠ ⊤) :
    (∃ v : X, IsLineNull v (M : Set X)) ∧ IsHaarNull (M : Set X) := by
  have hex : ∃ v : X, v ∉ M := by
    by_contra hall
    push Not at hall
    exact hMne (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨v, hv⟩ := hex
  have hln := proper_closed_subspace_line_null_of_not_mem M hMc hv
  exact ⟨⟨v, hln⟩, line_null_imp_haar_null hln⟩

/-!
### Section 5: Aronszajn Null σ-Ideal
-/

private lemma line_null_iUnion {X : Type} [AddCommGroup X] [Module ℝ X] [MeasurableSpace X]
    {v : X} (hv : v ≠ 0) {S : ℕ → Set X} (hS : ∀ m, IsLineNull v (S m)) :
    IsLineNull v (⋃ m, S m) := by
  choose B hBm hSB hline using fun m => (hS m).2
  refine ⟨hv, ⋃ m, B m, MeasurableSet.iUnion hBm, Set.iUnion_mono hSB, fun x => ?_⟩
  have heq : {t : ℝ | x + t • v ∈ ⋃ m, B m} = ⋃ m, {t : ℝ | x + t • v ∈ B m} := by
    ext t
    simp
  rw [heq]
  exact measure_iUnion_null (fun m => hline m x)

private lemma aronszajn_null_sigma_ideal (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsAronszajnNull (∅ : Set X) ∧
    (∀ A B : Set X, A ⊆ B → IsAronszajnNull B → IsAronszajnNull A) ∧
    (∀ (A : Set X) (x : X), IsAronszajnNull A → IsAronszajnNull ((fun y => y + x) ⁻¹' A)) ∧
    (∀ A : ℕ → Set X, (∀ n, IsAronszajnNull (A n)) → IsAronszajnNull (⋃ n, A n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv _
    refine ⟨fun _ => ∅, Set.empty_subset _, fun n => ⟨hv n, ∅, MeasurableSet.empty, Set.Subset.rfl, ?_⟩⟩
    intro x
    simp
  · intro A B hAB hB v hv hdense
    obtain ⟨S, hBS, hS⟩ := hB v hv hdense
    exact ⟨S, hAB.trans hBS, hS⟩
  · intro A x hA v hv hdense
    obtain ⟨S, hAS, hS⟩ := hA v hv hdense
    refine ⟨fun n => (fun y => y + x) ⁻¹' (S n), ?_, fun n => ?_⟩
    · intro y hy
      rcases Set.mem_iUnion.mp (hAS hy) with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    · rcases hS n with ⟨hvn, B, hBm, hSB, hline⟩
      refine ⟨hvn, (fun y => y + x) ⁻¹' B, hBm.preimage (continuous_add_const x).measurable,
        Set.preimage_mono hSB, fun y => ?_⟩
      have heq : {t : ℝ | y + t • v n ∈ (fun z => z + x) ⁻¹' B} =
          {t : ℝ | (y + x) + t • v n ∈ B} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        have : y + t • v n + x = y + x + t • v n := by abel
        rw [this]
      rw [heq]
      exact hline (y + x)
  · intro A hA v hv hdense
    choose S hAS hS using fun m => hA m v hv hdense
    refine ⟨fun n => ⋃ m, S m n, ?_, fun n => line_null_iUnion (hv n) (fun m => hS m n)⟩
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
    rcases Set.mem_iUnion.mp (hAS m hxm) with ⟨n, hxn⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, hxn⟩⟩

/-!
### Section 6: Strict Separation on `Fin 2 → ℝ` (Union of Coordinate Axes)
-/

private lemma axes_separation :
    let axes : Set (Fin 2 → ℝ) := {p | p 0 = 0 ∨ p 1 = 0};
    IsHaarNull axes ∧
    IsAronszajnNull axes ∧
    ¬ IsLineNull (Pi.single 0 (1 : ℝ)) axes ∧
    ¬ IsLineNull (Pi.single 1 (1 : ℝ)) axes := by
  dsimp only
  let L₀ : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (0 : Fin 2))
  let L₁ : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (1 : Fin 2))
  have hL₀_closed : IsClosed (L₀ : Set (Fin 2 → ℝ)) := Submodule.closed_of_finiteDimensional L₀
  have hL₁_closed : IsClosed (L₁ : Set (Fin 2 → ℝ)) := Submodule.closed_of_finiteDimensional L₁
  have haxes_eq : ({p : Fin 2 → ℝ | p 0 = 0 ∨ p 1 = 0} : Set (Fin 2 → ℝ)) =
      (L₀ : Set (Fin 2 → ℝ)) ∪ (L₁ : Set (Fin 2 → ℝ)) := by
    ext p
    simp [L₀, L₁]
  have hL₀_ne : L₀ ≠ ⊤ := by
    intro htop
    have hmem : Pi.single (0 : Fin 2) (1 : ℝ) ∈ L₀ := by rw [htop]; trivial
    simp [L₀] at hmem
  have hL₁_ne : L₁ ≠ ⊤ := by
    intro htop
    have hmem : Pi.single (1 : Fin 2) (1 : ℝ) ∈ L₁ := by rw [htop]; trivial
    simp [L₁] at hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [haxes_eq]
    exact haar_null_union (proper_closed_subspace_null L₀ hL₀_closed hL₀_ne).2
      (proper_closed_subspace_null L₁ hL₁_closed hL₁_ne).2
  · intro v hv hdense
    have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ := by
      have hcl : IsClosed (Submodule.span ℝ (Set.range v) : Set (Fin 2 → ℝ)) :=
        Submodule.closed_of_finiteDimensional _
      have huniv : (Submodule.span ℝ (Set.range v) : Set (Fin 2 → ℝ)) = Set.univ := by
        rw [← hcl.closure_eq, hdense.closure_eq]
      exact eq_top_iff.mpr fun x _ => by rw [← SetLike.mem_coe, huniv]; trivial
    have hex₀ : ∃ n₀ : ℕ, v n₀ ∉ L₀ := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span ℝ (Set.range v) ≤ L₀ :=
        Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hall n)
      rw [hspan_top] at hle
      exact hL₀_ne (top_le_iff.mp hle)
    have hex₁ : ∃ n₁ : ℕ, v n₁ ∉ L₁ := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span ℝ (Set.range v) ≤ L₁ :=
        Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hall n)
      rw [hspan_top] at hle
      exact hL₁_ne (top_le_iff.mp hle)
    obtain ⟨n₀, hn₀⟩ := hex₀
    obtain ⟨n₁, hn₁⟩ := hex₁
    let S : ℕ → Set (Fin 2 → ℝ) := fun n =>
      (if n = n₀ then (L₀ : Set (Fin 2 → ℝ)) else ∅) ∪
      (if n = n₁ then (L₁ : Set (Fin 2 → ℝ)) else ∅)
    refine ⟨S, ?_, fun n => ?_⟩
    · rw [haxes_eq]
      rintro p (hp₀ | hp₁)
      · exact Set.mem_iUnion.mpr ⟨n₀, Or.inl (by simp [hp₀])⟩
      · exact Set.mem_iUnion.mpr ⟨n₁, Or.inr (by simp [hp₁])⟩
    · have hln_empty : IsLineNull (v n) (∅ : Set (Fin 2 → ℝ)) :=
        ⟨hv n, ∅, MeasurableSet.empty, Set.Subset.rfl, fun _ => by simp⟩
      have hpart₀ : IsLineNull (v n) (if n = n₀ then (L₀ : Set (Fin 2 → ℝ)) else ∅) := by
        split_ifs with h
        · subst h
          exact proper_closed_subspace_line_null_of_not_mem L₀ hL₀_closed hn₀
        · exact hln_empty
      have hpart₁ : IsLineNull (v n) (if n = n₁ then (L₁ : Set (Fin 2 → ℝ)) else ∅) := by
        split_ifs with h
        · subst h
          exact proper_closed_subspace_line_null_of_not_mem L₁ hL₁_closed hn₁
        · exact hln_empty
      rcases hpart₀ with ⟨_, B₀, hB₀m, hS₀B₀, hl₀⟩
      rcases hpart₁ with ⟨_, B₁, hB₁m, hS₁B₁, hl₁⟩
      refine ⟨hv n, B₀ ∪ B₁, hB₀m.union hB₁m, Set.union_subset_union hS₀B₀ hS₁B₁, fun x => ?_⟩
      have heq : {t : ℝ | x + t • v n ∈ B₀ ∪ B₁} =
          {t : ℝ | x + t • v n ∈ B₀} ∪ {t : ℝ | x + t • v n ∈ B₁} := rfl
      rw [heq]
      exact measure_union_null (hl₀ x) (hl₁ x)
  · rintro ⟨_, B, _, hAB, hline⟩
    have huniv : (Set.univ : Set ℝ) ⊆ {t : ℝ | (0 : Fin 2 → ℝ) + t • Pi.single (0 : Fin 2) (1 : ℝ) ∈ B} := by
      intro t _
      apply hAB
      right
      simp
    have h0 : volume (Set.univ : Set ℝ) = 0 := measure_mono_null huniv (hline 0)
    rw [Real.volume_univ] at h0
    exact ENNReal.top_ne_zero h0
  · rintro ⟨_, B, _, hAB, hline⟩
    have huniv : (Set.univ : Set ℝ) ⊆ {t : ℝ | (0 : Fin 2 → ℝ) + t • Pi.single (1 : Fin 2) (1 : ℝ) ∈ B} := by
      intro t _
      apply hAB
      left
      simp
    have h0 : volume (Set.univ : Set ℝ) = 0 := measure_mono_null huniv (hline 0)
    rw [Real.volume_univ] at h0
    exact ENNReal.top_ne_zero h0

/-!
### Section 7: Assembly of `OMA.solution`
-/

theorem OMA.solution : type_of% @OMA.S_mo_404005.main :=
  ⟨fun X _ _ _ _ _ _ hinf μ hinv hloc =>
      no_trans_inv_locally_finite_of_inf_dim X hinf μ hinv hloc,
   fun _ _ _ _ _ _ _ =>
      ⟨haar_null_empty,
       fun _ _ hAB hB => haar_null_mono hAB hB,
       fun _ x hA => haar_null_preimage_add x hA,
       fun _ _ h₁ h₂ => haar_null_union h₁ h₂,
       fun _ hU hne => not_haar_null_of_open_nonempty hU hne⟩,
   fun n A => haar_null_iff_volume_zero n A,
   fun _ _ _ _ _ _ _ =>
      ⟨fun _ _ h => line_null_imp_haar_null h,
       fun M hMc hMne => proper_closed_subspace_null M hMc hMne⟩,
   fun X _ _ _ _ _ => aronszajn_null_sigma_ideal X,
   axes_separation⟩
