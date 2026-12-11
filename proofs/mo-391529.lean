import OMAStatements.S_mo_391529

open MeasureTheory
open scoped ENNReal NNReal Pointwise ContDiff

namespace OMA.S_mo_391529

private theorem changedHausdorff_apply {n : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (d : ℕ) (a : ℝ≥0) (s : Set (E n)) :
    changedHausdorff e d a s = hausdorff V d a (e '' s) := by
  let m := e.toHomeomorph.toMeasurableEquiv
  change ((hausdorff V d a).map m.symm) s = _
  rw [m.symm.map_apply]
  congr 1
  ext z
  constructor
  · intro hz
    exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ s
    simpa only [e.symm_apply_apply] using hx

private theorem measure_domination {n : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (d : ℕ) (a : ℝ≥0) :
    ∃ K L : ℝ≥0, changedHausdorff e d a ≤ K • hausdorff (E n) d a ∧
      hausdorff (E n) d a ≤ L • changedHausdorff e d a := by
  let K := ‖e.toContinuousLinearMap‖₊ ^ d
  let L := ‖e.symm.toContinuousLinearMap‖₊ ^ d
  refine ⟨K, L, Measure.le_iff'.mpr fun s => ?_, Measure.le_iff'.mpr fun s => ?_⟩
  · rw [changedHausdorff_apply]
    have he : LipschitzWith ‖e.toContinuousLinearMap‖₊ (e : E n → V) :=
      e.toContinuousLinearMap.lipschitz
    have h := he.hausdorffMeasure_image_le (Nat.cast_nonneg d) s
    have hk : (μH[(d : ℝ)] : Measure V) (e '' s) ≤
        (K : ℝ≥0∞) * (μH[(d : ℝ)] : Measure (E n)) s := by
      simpa only [K, ENNReal.coe_pow, ENNReal.rpow_natCast] using h
    change (a : ℝ≥0∞) * (μH[(d : ℝ)] : Measure V) (e '' s) ≤
      (K : ℝ≥0∞) * ((a : ℝ≥0∞) * (μH[(d : ℝ)] : Measure (E n)) s)
    rw [mul_left_comm (K : ℝ≥0∞)]
    gcongr
  · rw [Measure.smul_apply, changedHausdorff_apply]
    have he : LipschitzWith ‖e.symm.toContinuousLinearMap‖₊ (e.symm : V → E n) :=
      e.symm.toContinuousLinearMap.lipschitz
    have h := he.hausdorffMeasure_image_le (Nat.cast_nonneg d) (e '' s)
    rw [e.symm_image_image] at h
    have hl : (μH[(d : ℝ)] : Measure (E n)) s ≤
        (L : ℝ≥0∞) * (μH[(d : ℝ)] : Measure V) (e '' s) := by
      simpa only [L, ENNReal.coe_pow, ENNReal.rpow_natCast] using h
    change (a : ℝ≥0∞) * (μH[(d : ℝ)] : Measure (E n)) s ≤
      (L : ℝ≥0∞) * ((a : ℝ≥0∞) * (μH[(d : ℝ)] : Measure V) (e '' s))
    rw [mul_left_comm (L : ℝ≥0∞)]
    gcongr

private theorem volume_factor {n : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (a : ℝ≥0) :
    ∃ c : ℝ≥0, 0 < c ∧ changedHausdorff e n a = c • hausdorff (E n) n a := by
  let : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank ℝ V = n :=
    e.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  let m₀ : Measure (E n) := μH[(n : ℝ)]
  let mV : Measure V := μH[(n : ℝ)]
  have : m₀.IsAddHaarMeasure := by
    simpa only [m₀, finrank_euclideanSpace_fin] using
      (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E n))
  have : mV.IsAddHaarMeasure := by
    simpa only [mV, hdim] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := V))
  let m := mV.map e.symm
  have : m.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map mV
  let c := Measure.addHaarScalarFactor m m₀
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m m₀
  have h : m = c • m₀ := Measure.isAddLeftInvariant_eq_smul m m₀
  refine ⟨c, hc, ?_⟩
  change (a • mV).map e.symm = c • a • m₀
  rw [Measure.map_smul]
  change a • m = c • a • m₀
  rw [h, smul_comm a c]

private theorem absolutelyContinuous_of_domination {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {K : ℝ≥0} (h : μ ≤ K • ν) : μ ≪ ν := by
  intro s hs
  have hle := Measure.le_iff'.mp h s
  simpa only [Measure.smul_apply, hs, smul_zero, nonpos_iff_eq_zero] using hle

private theorem greenTransport : GreenTransport := by
  intro n V _ _ _ _ e a b _ _ Ω normal
  dsimp only
  intro hfinite hGreen
  let I := E (n + 1)
  let Γ := frontier Ω
  let μ₀ := (hausdorff I (n + 1) a).restrict Ω
  let ν₀ := (hausdorff I n b).restrict Γ
  let μ := (changedHausdorff e (n + 1) a).restrict Ω
  let ν := (changedHausdorff e n b).restrict Γ
  let : SigmaFinite ν₀ := hfinite
  obtain ⟨c, hc, hvol⟩ := volume_factor e a
  have hμ : μ = c • μ₀ := by simp [μ, μ₀, I, hvol, Measure.restrict_smul]
  obtain ⟨K, L, hK, hL⟩ := measure_domination e n b
  have hν : ν ≤ K • ν₀ := by
    simpa only [ν, ν₀, I, Measure.restrict_smul] using Measure.restrict_mono_measure hK Γ
  have hν₀ : ν₀ ≤ L • ν := by
    simpa only [ν, ν₀, I, Measure.restrict_smul] using Measure.restrict_mono_measure hL Γ
  let : SigmaFinite ν := Measure.sigmaFinite_of_le (K • ν₀) hν
  have h01 : ν₀ ≪ ν := absolutelyContinuous_of_domination hν₀
  have h10 : ν ≪ ν₀ := absolutelyContinuous_of_domination hν
  let w := fun x => (c : ℝ) * (ν₀.rnDeriv ν x).toReal
  have hw : ∀ᵐ x ∂ν, 0 < w x := by
    filter_upwards [h10.ae_le (Measure.rnDeriv_pos h01), ν₀.rnDeriv_lt_top ν] with x hx hx'
    exact mul_pos (by exact_mod_cast hc) (ENNReal.toReal_pos hx.ne' hx'.ne)
  refine ⟨c, hc, hμ, h01, h10, hw, ?_⟩
  intro f g hf hg
  change
    (∫ x, inner ℝ (grad (closure Ω) f x) (grad (closure Ω) g x) ∂μ) =
      (∫ x, f x * inner ℝ (grad (closure Ω) g x) (w x • normal x) ∂ν) -
        (∫ x, f x * laplacian (closure Ω) g x ∂μ)
  have hflux :
      (∫ x, f x * inner ℝ (grad (closure Ω) g x) (w x • normal x) ∂ν) =
        (c : ℝ) * (∫ x, f x * inner ℝ (grad (closure Ω) g x) (normal x) ∂ν₀) := by
    calc
      _ = ∫ x, (c : ℝ) * ((ν₀.rnDeriv ν x).toReal *
          (f x * inner ℝ (grad (closure Ω) g x) (normal x))) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp only [w, real_inner_smul_right]
          ring
      _ = _ := by rw [integral_const_mul, integral_toReal_rnDeriv_mul h01]
  rw [hflux, hμ, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  change
    (c : ℝ) * (∫ x, inner ℝ (grad (closure Ω) f x) (grad (closure Ω) g x) ∂μ₀) =
      (c : ℝ) * (∫ x, f x * inner ℝ (grad (closure Ω) g x) (normal x) ∂ν₀) -
        (c : ℝ) * (∫ x, f x * laplacian (closure Ω) g x ∂μ₀)
  rw [hGreen f g hf hg, mul_sub]

private theorem diskDilation_measure (d : ℕ) (a : ℝ≥0) :
    changedHausdorff diskDilation d a = (2 : ℝ≥0) ^ d • hausdorff (E 2) d a := by
  ext s _
  rw [changedHausdorff_apply]
  have hset : diskDilation '' s = (2 : ℝ) • s := by
    rw [← Set.image_smul]
    rfl
  rw [hset]
  have hnorm : ‖(2 : ℝ)‖₊ = (2 : ℝ≥0) := by
    apply NNReal.eq
    norm_num
  have hscale := Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg d) (E := E 2)
    (r := (2 : ℝ)) (by norm_num) s
  simp only [hausdorff, Measure.smul_apply, hscale, NNReal.rpow_natCast, hnorm, smul_comm a]

private theorem diskQuadratic_fderiv (x : E 2) :
    HasFDerivAt diskQuadratic (innerSL ℝ x) x := by
  apply ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
  rw [two_nsmul, ← two_smul ℝ, smul_smul]
  norm_num

private theorem unitDisk_uniqueDiff : UniqueDiffOn ℝ (closure unitDisk) := by
  apply uniqueDiffOn_convex (convex_ball (0 : E 2) 1).closure
  exact ⟨0, interior_maximal subset_closure Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩

private theorem diskQuadratic_grad {x : E 2} (hx : x ∈ closure unitDisk) :
    grad (closure unitDisk) diskQuadratic x = x := by
  ext i
  change fderivWithin ℝ diskQuadratic (closure unitDisk) x (EuclideanSpace.single i 1) = x i
  rw [(diskQuadratic_fderiv x).hasFDerivWithinAt.fderivWithin (unitDisk_uniqueDiff x hx)]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

private theorem diskQuadratic_laplacian {x : E 2} (hx : x ∈ closure unitDisk) :
    laplacian (closure unitDisk) diskQuadratic x = 2 := by
  have heq : Set.EqOn (grad (closure unitDisk) diskQuadratic) id (closure unitDisk) :=
    fun _ hy => diskQuadratic_grad hy
  rw [laplacian, fderivWithin_congr' heq hx,
    (hasFDerivWithinAt_id x _).fderivWithin (unitDisk_uniqueDiff x hx)]
  simp

private theorem diskFrontier_norm {x : E 2} (hx : x ∈ frontier unitDisk) : ‖x‖ = 1 := by
  have hclosed : x ∈ Metric.closedBall (0 : E 2) 1 :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      (frontier_subset_closure hx)
  have hopen : x ∉ unitDisk := by
    change x ∈ closure unitDisk \ interior unitDisk at hx
    have hi : interior unitDisk = unitDisk :=
      (Metric.isOpen_ball : IsOpen (Metric.ball (0 : E 2) 1)).interior_eq
    exact fun h => hx.2 (hi.symm ▸ h)
  have hle : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hclosed
  have hge : 1 ≤ ‖x‖ := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hopen
  exact le_antisymm hle hge

private theorem diskVolume_pos (a : ℝ≥0) (ha : 0 < a) :
    0 < (((hausdorff (E 2) 2 a).restrict unitDisk) Set.univ).toReal := by
  let m : Measure (E 2) := μH[(2 : ℝ)]
  let : m.IsAddHaarMeasure := by
    simpa only [m, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
      (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E 2))
  have hpos : 0 < m unitDisk := Metric.measure_ball_pos m _ zero_lt_one
  have hfinite : m unitDisk < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      ((isCompact_closedBall (0 : E 2) 1).measure_lt_top (μ := m))
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  change 0 < ((a : ℝ≥0∞) * m unitDisk).toReal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  exact mul_pos (by exact_mod_cast ha) (ENNReal.toReal_pos hpos.ne' hfinite.ne)

private theorem diskFluxObstruction : UnitDiskFluxObstruction := by
  refine ⟨?_, fun x hx => ⟨diskFrontier_norm hx, diskQuadratic_grad (frontier_subset_closure hx)⟩, ?_⟩
  · exact contDiff_const.mul (contDiff_norm_sq ℝ)
  intro a b ha _
  dsimp only
  let μ₀ := (hausdorff (E 2) 2 a).restrict unitDisk
  let ν₀ := (hausdorff (E 2) 1 b).restrict (frontier unitDisk)
  let μ := (changedHausdorff diskDilation 2 a).restrict unitDisk
  let ν := (changedHausdorff diskDilation 1 b).restrict (frontier unitDisk)
  have hμ : μ = (4 : ℝ≥0) • μ₀ := by
    norm_num [μ, μ₀, diskDilation_measure, Measure.restrict_smul]
  have hν : ν = (2 : ℝ≥0) • ν₀ := by
    simp [ν, ν₀, diskDilation_measure, Measure.restrict_smul]
  have hgrad (x : E 2) : grad (closure unitDisk) (fun _ => 1) x = 0 := by
    ext i
    change fderivWithin ℝ (fun _ : E 2 => (1 : ℝ)) (closure unitDisk) x
      (EuclideanSpace.single i 1) = 0
    simp
  have hlap : 0 < ∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ₀ := by
    have hconst : (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ₀) =
        ∫ _ : E 2, (2 : ℝ) ∂μ₀ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := hausdorff (E 2) 2 a)]
        with x hx using diskQuadratic_laplacian (subset_closure hx)
    rw [hconst, integral_const, smul_eq_mul]
    exact mul_pos (diskVolume_pos a ha) (by norm_num)
  refine ⟨hμ, hν, hlap, ?_⟩
  intro hGreen hUnchanged
  simp only [hgrad, inner_zero_left, integral_zero] at hGreen hUnchanged
  change 0 = (∫ x, inner ℝ (grad (closure unitDisk) diskQuadratic x) x ∂ν₀) -
    (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ₀) at hGreen
  change 0 = (∫ x, inner ℝ (grad (closure unitDisk) diskQuadratic x) x ∂ν) -
    (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ) at hUnchanged
  rw [hν, hμ, integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hUnchanged
  change 0 = 2 * (∫ x, inner ℝ (grad (closure unitDisk) diskQuadratic x) x ∂ν₀) -
    4 * (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ₀) at hUnchanged
  linarith

end OMA.S_mo_391529

theorem OMA.solution : type_of% @OMA.S_mo_391529.main :=
  ⟨OMA.S_mo_391529.greenTransport, OMA.S_mo_391529.diskFluxObstruction⟩
