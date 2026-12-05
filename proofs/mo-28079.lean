import OMAStatements.S_mo_28079

/-!
Disproof of OMA.S_mo_28079 (Points on binary hemispheres of the n-sphere) at `n = 3`, `p = 2`.

We show `stringProb 3 2 = 7 / 8` and `7 / 8 < sphereProb 3 2`.
Decomposing `S^2 x S^2` by Tonelli, for any `x` on `S^2` the set of points `y` sharing no
binary hemisphere with `x` is contained in an isometric copy of either the spherical square
`{y : S^2 | |y 1| + |y 2| < y 0}` (whose measure is bounded above via slice integration
against `(49 / 32) < (4 * pi) / 8`) or the positive octant `{y : S^2 | forall k, 0 < y k}`
(whose measure is `<= (1 / 8) * sigma univ` by the eight congruent disjoint octants).
Because the spherical square has positive measure (`>= 3 / 64`), averaging gives
`1 - sphereProb 3 2 < 1 / 8`, hence `sphereProb 3 2 > 7 / 8 = stringProb 3 2`.
-/

namespace OMA.S_mo_28079_disproof

open MeasureTheory Pointwise

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := Metric.sphere (0 : E3) 1

noncomputable abbrev σ : Measure S2 :=
  (volume : Measure E3).toSphere

private def dot3 (x : S2) (s : Fin 3 → Bool) : ℝ :=
  ∑ k : Fin 3, (x : E3) k * (if s k then (1 : ℝ) else -1)

private noncomputable def eps3 (x : S2) : Fin 3 → Bool :=
  fun k => decide (0 ≤ (x : E3) k)

private def Sq : Set S2 :=
  {y : S2 | |(y : E3) 1| + |(y : E3) 2| < (y : E3) 0}

private def OctB (b : Fin 3 → Bool) : Set S2 :=
  {y : S2 | ∀ k : Fin 3, 0 < (if b k then (1 : ℝ) else -1) * (y : E3) k}

private def Oct : Set S2 :=
  OctB (fun _ => true)

private lemma stringProb_3_2 : OMA.S_mo_28079.stringProb 3 2 = 7 / 8 := by
  unfold OMA.S_mo_28079.stringProb
  have hcomp :
      Fintype.card {f : Fin 2 → Fin 3 → Bool // ¬ ∃ k : Fin 3, ∀ i j : Fin 2, f i k = f j k} = 8 := by
    let e : {f : Fin 2 → Fin 3 → Bool // ¬ ∃ k : Fin 3, ∀ i j : Fin 2, f i k = f j k} ≃
        (Fin 3 → Bool) :=
      { toFun := fun f k => f.1 0 k
        invFun := fun g =>
          ⟨![g, fun k => !(g k)], by
            intro ⟨k, hk⟩
            have h01 := hk 0 1
            cases g k <;> simp at h01⟩
        left_inv := by
          intro ⟨f, hf⟩
          ext i k
          fin_cases i
          · rfl
          · have hk : ¬ ∀ a b : Fin 2, f a k = f b k := fun h => hf ⟨k, h⟩
            have h01 : f 0 k ≠ f 1 k := by
              intro heq
              apply hk
              intro a b
              fin_cases a <;> fin_cases b <;> simp [heq]
            cases h0 : f 0 k <;> cases h1 : f 1 k <;> simp_all
        right_inv := by
          intro g
          ext k
          rfl }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hsub := Fintype.card_subtype_compl
    (p := fun f : Fin 2 → Fin 3 → Bool => ∃ k : Fin 3, ∀ i j : Fin 2, f i k = f j k)
  have htot : Fintype.card (Fin 2 → Fin 3 → Bool) = 64 := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [hcomp, htot] at hsub
  have hcard :
      Nat.card {f : Fin 2 → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j : Fin 2, f i k = f j k} = 56 := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [hcard]
  norm_num

private def signedPerm (π : Equiv.Perm (Fin 3)) (sgn : Fin 3 → Bool) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun k => (if sgn k then (1 : ℝ) else -1) * x (π k))
  invFun x := WithLp.toLp 2 (fun k => (if sgn (π.symm k) then (1 : ℝ) else -1) * x (π.symm k))
  left_inv x := by
    ext k
    dsimp only
    rw [π.apply_symm_apply]
    cases sgn (π.symm k) <;> simp
  right_inv x := by
    ext k
    dsimp only
    rw [π.symm_apply_apply]
    cases sgn k <;> simp
  map_add' x y := by
    ext k
    change (if sgn k then (1 : ℝ) else -1) * (x.ofLp (π k) + y.ofLp (π k)) =
      (if sgn k then (1 : ℝ) else -1) * x.ofLp (π k) +
      (if sgn k then (1 : ℝ) else -1) * y.ofLp (π k)
    ring
  map_smul' c x := by
    ext k
    change (if sgn k then (1 : ℝ) else -1) * (c * x.ofLp (π k)) =
      c * ((if sgn k then (1 : ℝ) else -1) * x.ofLp (π k))
    ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq : ∀ k : Fin 3,
        (WithLp.toLp 2 (fun j => (if sgn j then (1 : ℝ) else -1) * x (π j))).ofLp k ^ 2 =
          (x (π k)) ^ 2 := by
      intro k
      change ((if sgn k then (1 : ℝ) else -1) * x.ofLp (π k)) ^ 2 = (x.ofLp (π k)) ^ 2
      cases sgn k <;> simp
    trans ∑ k : Fin 3, (x.ofLp (π k)) ^ 2
    · exact Finset.sum_congr rfl fun k _ => hsq k
    · exact Equiv.sum_comp (π : Fin 3 ≃ Fin 3) (fun k => (x.ofLp k) ^ 2)

private lemma toSphere_congr_open (P Q : E3 → Prop)
    (hPo : IsOpen {x : E3 | P x}) (hQo : IsOpen {x : E3 | Q x})
    (hP0 : ¬ P 0) (hQ0 : ¬ Q 0)
    (hPhom : ∀ r : ℝ, 0 < r → ∀ x : E3, P (r • x) ↔ P x)
    (hQhom : ∀ r : ℝ, 0 < r → ∀ x : E3, Q (r • x) ↔ Q x)
    (f : E3 ≃ₗᵢ[ℝ] E3) (hf : ∀ x : E3, P x ↔ Q (f x)) :
    σ {y : S2 | P y.1} = σ {y : S2 | Q y.1} := by
  let UP : Set S2 := {y : S2 | P y.1}
  let UQ : Set S2 := {y : S2 | Q y.1}
  have hUPm : MeasurableSet UP := (isOpen_induced hPo).measurableSet
  have hUQm : MeasurableSet UQ := (isOpen_induced hQo).measurableSet
  have hconeP :
      Set.Ioo (0 : ℝ) 1 • Subtype.val '' UP = Metric.ball (0 : E3) 1 ∩ {x : E3 | P x} := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨y', hy', rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
          mem_sphere_zero_iff_norm.mp y'.2] using hr.2
      · exact (hPhom r hr.1 y'.1).mpr hy'
    · rintro ⟨hxball, hxP⟩
      have hx0 : x ≠ 0 := fun h => hP0 (h ▸ hxP)
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
      refine ⟨‖x‖, ⟨hxpos, hxlt⟩, ‖x‖⁻¹ • x,
        ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩,
          (hPhom ‖x‖⁻¹ (inv_pos.mpr hxpos) x).mpr hxP, rfl⟩,
        smul_inv_smul₀ hxpos.ne' x⟩
  have hconeQ :
      Set.Ioo (0 : ℝ) 1 • Subtype.val '' UQ = Metric.ball (0 : E3) 1 ∩ {x : E3 | Q x} := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨y', hy', rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
          mem_sphere_zero_iff_norm.mp y'.2] using hr.2
      · exact (hQhom r hr.1 y'.1).mpr hy'
    · rintro ⟨hxball, hxQ⟩
      have hx0 : x ≠ 0 := fun h => hQ0 (h ▸ hxQ)
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
      refine ⟨‖x‖, ⟨hxpos, hxlt⟩, ‖x‖⁻¹ • x,
        ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩,
          (hQhom ‖x‖⁻¹ (inv_pos.mpr hxpos) x).mpr hxQ, rfl⟩,
        smul_inv_smul₀ hxpos.ne' x⟩
  have hpre :
      f ⁻¹' (Metric.ball (0 : E3) 1 ∩ {x : E3 | Q x}) = Metric.ball (0 : E3) 1 ∩ {x : E3 | P x} := by
    ext x
    simp [Metric.mem_ball, dist_zero_right, hf x]
  have hmeasQ : MeasurableSet (Metric.ball (0 : E3) 1 ∩ {x : E3 | Q x}) :=
    (Metric.isOpen_ball.inter hQo).measurableSet
  rw [Measure.toSphere_apply' volume hUPm, Measure.toSphere_apply' volume hUQm, hconeP, hconeQ,
    ← hpre, f.measurePreserving.measure_preimage hmeasQ.nullMeasurableSet]

private lemma σ_univ_eq : σ Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  have hcone :
      Set.Ioo (0 : ℝ) 1 • Subtype.val '' (Set.univ : Set S2) = Metric.ball (0 : E3) 1 \ {0} := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨y', _, rfl⟩, rfl⟩
      have hnorm : ‖r • y'.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.mp y'.2, mul_one]
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right, hnorm] using hr.2
      · intro hx0
        have heq : r • y'.1 = 0 := hx0
        have hzero : ‖r • y'.1‖ = 0 := by rw [heq, norm_zero]
        linarith [hr.1, hnorm]
    · rintro ⟨hxball, hx0⟩
      have hxne : x ≠ 0 := by simpa using hx0
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
      refine ⟨‖x‖, ⟨hxpos, hxlt⟩, ‖x‖⁻¹ • x,
        ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hxne)⟩, trivial, rfl⟩,
        smul_inv_smul₀ hxpos.ne' x⟩
  rw [Measure.toSphere_apply' volume MeasurableSet.univ, hcone,
    measure_sdiff_null (measure_singleton (0 : E3)), EuclideanSpace.volume_ball]
  have hrank : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [hrank, Fintype.card_fin]
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * √Real.pi := by
    have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      have : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [h1, h2, Real.Gamma_one_half_eq]
    ring
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hquot : √Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [hgamma]
    have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
    have hpow3 : √Real.pi ^ 3 = √Real.pi * Real.pi := by
      calc √Real.pi ^ 3 = √Real.pi * √Real.pi ^ 2 := by ring
        _ = √Real.pi * Real.pi := by rw [hsq]
    have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hpow3]
    field_simp
  simp only [Nat.cast_ofNat]
  rw [hquot, ENNReal.ofReal_one, one_pow, one_mul,
    show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private lemma Oct_measurableSet (b : Fin 3 → Bool) : MeasurableSet (OctB b) := by
  have hopen : IsOpen {x : E3 | ∀ k : Fin 3, 0 < (if b k then (1 : ℝ) else -1) * x k} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k => isOpen_lt continuous_const ?_
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k)
  exact (isOpen_induced hopen).measurableSet

private lemma σ_OctB_eq (b : Fin 3 → Bool) : σ (OctB b) = σ Oct := by
  have hOct_eq : {y : S2 | ∀ k : Fin 3, 0 < (y : E3) k} = Oct := by
    ext y; simp [Oct, OctB]
  rw [← hOct_eq]
  refine toSphere_congr_open
    (fun x : E3 => ∀ k : Fin 3, 0 < (if b k then (1 : ℝ) else -1) * x k)
    (fun x : E3 => ∀ k : Fin 3, 0 < x k)
    ?_ ?_ ?_ ?_ ?_ ?_ (signedPerm (Equiv.refl (Fin 3)) b) ?_
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k))
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k)
  · intro h
    have := h 0
    simp at this
  · intro h
    have := h 0
    simp at this
  · intro r hr x
    refine forall_congr' fun k => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_pos_iff_of_pos_left hr
  · intro r hr x
    refine forall_congr' fun k => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_pos_iff_of_pos_left hr
  · intro x
    refine forall_congr' fun k => ?_
    simp [signedPerm]

private lemma σ_Oct_le : σ Oct ≤ ENNReal.ofReal (Real.pi / 2) := by
  have hdisj : Pairwise (fun b₁ b₂ : Fin 3 → Bool => Disjoint (OctB b₁) (OctB b₂)) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hdiff : ∃ k : Fin 3, b₁ k ≠ b₂ k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k, hk⟩ := hdiff
    have h1 := hy₁ k
    have h2 := hy₂ k
    cases hb₁ : b₁ k <;> cases hb₂ : b₂ k <;> simp_all <;> linarith
  have hsum : (∑ b : Fin 3 → Bool, σ (OctB b)) = σ (⋃ b : Fin 3 → Bool, OctB b) := by
    rw [measure_iUnion hdisj Oct_measurableSet, tsum_fintype]
  have hle_univ : σ (⋃ b : Fin 3 → Bool, OctB b) ≤ σ Set.univ := measure_mono (Set.subset_univ _)
  rw [← hsum] at hle_univ
  have hconst : ∑ _b : Fin 3 → Bool, σ Oct = σ Oct * 8 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_eq : (∑ b : Fin 3 → Bool, σ (OctB b)) = σ Oct * 8 := by
    simp_rw [σ_OctB_eq]
    exact hconst
  rw [hsum_eq, σ_univ_eq] at hle_univ
  have hdiv : σ Oct ≤ ENNReal.ofReal (4 * Real.pi) / 8 :=
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)) |>.mpr hle_univ
  refine hdiv.trans_eq ?_
  rw [show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1
  ring

private noncomputable def packR3 : ℝ × ℝ × ℝ ≃ᵐ E3 where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, (x 1, x 2))
  left_inv p := by ext <;> rfl
  right_inv x := by
    ext k
    fin_cases k <;> rfl
  measurable_toFun := by
    apply Continuous.measurable
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hcont
  measurable_invFun := by
    apply Continuous.measurable
    refine (PiLp.continuous_apply 2 _ 0).prodMk
      ((PiLp.continuous_apply 2 _ 1).prodMk (PiLp.continuous_apply 2 _ 2))

private lemma measurePreserving_packR3 :
    MeasurePreserving packR3 (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure E3) := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm volume volume :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).symm
  have h4 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) := by
    have hm : Measurable (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm) :=
      measurable_id.prodMap h3.measurable
    refine ⟨hm, ?_⟩
    ext (s : Set (ℝ × (Fin 2 → ℝ))) hs
    rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm), Measure.prod_apply hs]
    refine lintegral_congr fun x => ?_
    exact h3.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet
  have h4' : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm) volume volume := by
    simpa only [← Measure.volume_eq_prod] using h4
  have heq : (packR3 : ℝ × ℝ × ℝ → E3) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ∘
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm) ∘
      (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm) := by
    ext p k
    fin_cases k <;> rfl
  rw [heq]
  exact h1.comp (h2.comp h4')

private lemma Sq_isOpen : IsOpen {x : E3 | |x 1| + |x 2| < x 0} := by
  refine isOpen_lt ?_ (PiLp.continuous_apply 2 _ 0)
  exact ((PiLp.continuous_apply 2 _ 1).abs).add ((PiLp.continuous_apply 2 _ 2).abs)

private lemma Sq_measurableSet : MeasurableSet Sq :=
  (isOpen_induced Sq_isOpen).measurableSet

private lemma volume_ball_coneSq_le :
    volume (Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0}) ≤ ENNReal.ofReal (49 / 96) := by
  let S0 : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ∧ |p.2.1| + |p.2.2| < p.1}
  let B1 : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ |p.2.1| + |p.2.2| ≤ p.1}
  let B2 : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (3 / 4 : ℝ) 1 ∧ p.2.1 ^ 2 ≤ 1 - p.1 ^ 2 ∧ p.2.2 ^ 2 ≤ 1 - p.1 ^ 2}
  have hpre :
      packR3 ⁻¹' (Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0}) = S0 := by
    ext ⟨t, y, z⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq, S0, packR3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnorm : ‖WithLp.toLp 2 ![t, y, z]‖ < 1 ↔ t ^ 2 + y ^ 2 + z ^ 2 < 1 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    exact and_congr hnorm Iff.rfl
  have hsub : S0 ⊆ B1 ∪ B2 := by
    intro ⟨t, y, z⟩ ⟨hball, hcone⟩
    have ht0 : 0 ≤ t := le_trans (add_nonneg (abs_nonneg y) (abs_nonneg z)) hcone.le
    have htle1 : t ≤ 1 := by
      have : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
      nlinarith
    by_cases h34 : t ≤ 3 / 4
    · exact Or.inl ⟨⟨ht0, h34⟩, hcone.le⟩
    · have hge34 : 3 / 4 ≤ t := le_of_not_ge h34
      refine Or.inr ⟨⟨hge34, htle1⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg y, sq_nonneg z]
  have hB1m : MeasurableSet B1 := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurable_fst measurableSet_Icc
    · exact measurableSet_le
        (((continuous_fst.comp continuous_snd).abs).add
          ((continuous_snd.comp continuous_snd).abs)).measurable continuous_fst.measurable
  have hB2m : MeasurableSet B2 := by
    refine MeasurableSet.inter (measurable_fst measurableSet_Icc) (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_le ((continuous_fst.comp continuous_snd).pow 2).measurable
        (continuous_const.sub (continuous_fst.pow 2)).measurable
    · exact measurableSet_le ((continuous_snd.comp continuous_snd).pow 2).measurable
        (continuous_const.sub (continuous_fst.pow 2)).measurable
  have hvol_eq :
      volume (Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0}) = volume S0 := by
    have hm : MeasurableSet (Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0}) :=
      (Metric.isOpen_ball.inter Sq_isOpen).measurableSet
    rw [← hpre, measurePreserving_packR3.measure_preimage hm.nullMeasurableSet]
  have hvol_B1 : volume B1 ≤ ENNReal.ofReal (9 / 32) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hB1m]
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' B1) ≤
          Set.indicator (Set.Icc (0 : ℝ) (3 / 4)) (fun t => ENNReal.ofReal (2 * t ^ 2)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) (3 / 4)
      · rw [Set.indicator_of_mem ht]
        have hpre_t : Prod.mk t ⁻¹' B1 = {p : ℝ × ℝ | |p.1| + |p.2| ≤ t} := by
          ext ⟨y, z⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B1]
          exact and_iff_right ht
        have hpm : MeasurableSet {p : ℝ × ℝ | |p.1| + |p.2| ≤ t} :=
          measurableSet_le (continuous_fst.abs.add continuous_snd.abs).measurable measurable_const
        rw [hpre_t, Measure.volume_eq_prod, Measure.prod_apply hpm]
        have hinner : ∀ y : ℝ,
            volume (Prod.mk y ⁻¹' {p : ℝ × ℝ | |p.1| + |p.2| ≤ t}) =
              Set.indicator (Set.Icc (-t) t) (fun y => ENNReal.ofReal (2 * (t - |y|))) y := by
          intro y
          by_cases hy : y ∈ Set.Icc (-t) t
          · rw [Set.indicator_of_mem hy]
            have hz : Prod.mk y ⁻¹' {p : ℝ × ℝ | |p.1| + |p.2| ≤ t} =
                Set.Icc (-(t - |y|)) (t - |y|) := by
              ext z
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
              rw [← le_sub_iff_add_le', abs_le]
            rw [hz, Real.volume_Icc]
            congr 1
            linarith
          · rw [Set.indicator_of_notMem hy]
            have hz : Prod.mk y ⁻¹' {p : ℝ × ℝ | |p.1| + |p.2| ≤ t} = ∅ := by
              ext z
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro h
              apply hy
              exact ⟨by linarith [abs_nonneg z, neg_abs_le y],
                by linarith [abs_nonneg z, le_abs_self y]⟩
            rw [hz, measure_empty]
        simp_rw [hinner]
        have hle1 :
            (∫⁻ y : ℝ, Set.indicator (Set.Icc (-t) t) (fun y => ENNReal.ofReal (2 * (t - |y|))) y) ≤
            (∫⁻ y in Set.Icc (-t) 0, ENNReal.ofReal (2 * (t + y))) +
            (∫⁻ y in Set.Icc 0 t, ENNReal.ofReal (2 * (t - y))) := by
          rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
          have hpt : ∀ y : ℝ,
              Set.indicator (Set.Icc (-t) t) (fun y => ENNReal.ofReal (2 * (t - |y|))) y ≤
              Set.indicator (Set.Icc (-t) 0) (fun y => ENNReal.ofReal (2 * (t + y))) y +
              Set.indicator (Set.Icc 0 t) (fun y => ENNReal.ofReal (2 * (t - y))) y := by
            intro y
            by_cases hy : y ∈ Set.Icc (-t) t
            · rw [Set.indicator_of_mem hy]
              rcases le_total y 0 with hy0 | hy0
              · rw [Set.indicator_of_mem (s := Set.Icc (-t) 0) ⟨hy.1, hy0⟩, abs_of_nonpos hy0,
                  show (2 : ℝ) * (t - -y) = 2 * (t + y) by ring]
                exact le_self_add (a := ENNReal.ofReal (2 * (t + y)))
              · rw [Set.indicator_of_mem (s := Set.Icc 0 t) ⟨hy0, hy.2⟩, abs_of_nonneg hy0]
                exact le_add_self (a := ENNReal.ofReal (2 * (t - y)))
            · rw [Set.indicator_of_notMem hy]
              exact bot_le
          exact (lintegral_mono hpt).trans_eq (lintegral_add_left
            (Measurable.indicator (by fun_prop) measurableSet_Icc) _)
        have hneg : (∫⁻ y in Set.Icc (-t) 0, ENNReal.ofReal (2 * (t + y))) = ENNReal.ofReal (t ^ 2) := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
          have hfi : Integrable (fun y : ℝ => 2 * (t + y)) (volume.restrict (Set.Ioc (-t) 0)) :=
            (by fun_prop : Continuous fun y : ℝ => 2 * (t + y)).integrableOn_Ioc
          have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-t) 0)] (fun y : ℝ => 2 * (t + y)) := by
            change ∀ᵐ y ∂(volume.restrict (Set.Ioc (-t) 0)), 0 ≤ 2 * (t + y)
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Filter.Eventually.of_forall fun y hy => ?_
            linarith [hy.1]
          rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
            ← intervalIntegral.integral_of_le (neg_nonpos.mpr ht.1)]
          have hint : ∫ y in (-t)..0, 2 * (t + y) = t ^ 2 := by
            have hadd : ∫ y in (-t)..0, (2 * t + 2 * y) =
                (∫ _ in (-t)..0, (2 * t : ℝ)) + ∫ y in (-t)..0, 2 * y :=
              intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _)
            have heq : (fun y : ℝ => 2 * (t + y)) = fun y : ℝ => 2 * t + 2 * y := by
              ext y; ring
            rw [heq, hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
              show (fun y : ℝ => y) = (fun y : ℝ => y ^ 1) by ext y; simp, integral_pow]
            simp only [smul_eq_mul]
            ring
          rw [hint]
        have hpos : (∫⁻ y in Set.Icc 0 t, ENNReal.ofReal (2 * (t - y))) = ENNReal.ofReal (t ^ 2) := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
          have hfi : Integrable (fun y : ℝ => 2 * (t - y)) (volume.restrict (Set.Ioc 0 t)) :=
            (by fun_prop : Continuous fun y : ℝ => 2 * (t - y)).integrableOn_Ioc
          have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] (fun y : ℝ => 2 * (t - y)) := by
            change ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 t)), 0 ≤ 2 * (t - y)
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Filter.Eventually.of_forall fun y hy => ?_
            linarith [hy.2]
          rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
            ← intervalIntegral.integral_of_le ht.1]
          have hint : ∫ y in (0 : ℝ)..t, 2 * (t - y) = t ^ 2 := by
            have hsub : ∫ y in (0 : ℝ)..t, (2 * t - 2 * y) =
                (∫ _ in (0 : ℝ)..t, (2 * t : ℝ)) - ∫ y in (0 : ℝ)..t, 2 * y :=
              intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _)
            have heq : (fun y : ℝ => 2 * (t - y)) = fun y : ℝ => 2 * t - 2 * y := by
              ext y; ring
            rw [heq, hsub, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
              show (fun y : ℝ => y) = (fun y : ℝ => y ^ 1) by ext y; simp, integral_pow]
            simp only [smul_eq_mul]
            ring
          rw [hint]
        calc
          ∫⁻ y : ℝ, Set.indicator (Set.Icc (-t) t) (fun y => ENNReal.ofReal (2 * (t - |y|))) y
            ≤ ENNReal.ofReal (t ^ 2) + ENNReal.ofReal (t ^ 2) := hle1.trans_eq (by rw [hneg, hpos])
          _ = ENNReal.ofReal (2 * t ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg t) (sq_nonneg t)]
            congr 1; ring
      · rw [Set.indicator_of_notMem ht]
        have hpre_t : Prod.mk t ⁻¹' B1 = ∅ := by
          ext ⟨y, z⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B1, Set.mem_empty_iff_false, iff_false]
          intro h
          exact ht h.1
        rw [hpre_t, measure_empty]
    refine (lintegral_mono hslice).trans_eq ?_
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hfi : Integrable (fun t : ℝ => 2 * t ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) (3 / 4))) :=
      (by fun_prop : Continuous fun t : ℝ => 2 * t ^ 2).integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (3 / 4))] (fun t : ℝ => 2 * t ^ 2) :=
      Filter.Eventually.of_forall fun t => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hvol_B2 : volume B2 ≤ ENNReal.ofReal (11 / 48) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hB2m]
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' B2) ≤
          Set.indicator (Set.Icc (3 / 4 : ℝ) 1) (fun t => ENNReal.ofReal (4 * (1 - t ^ 2))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (3 / 4 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        let r := √(1 - t ^ 2)
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        have hpre_t : Prod.mk t ⁻¹' B2 = Set.Icc (-r) r ×ˢ Set.Icc (-r) r := by
          ext ⟨y, z⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B2, Set.mem_prod, Set.mem_Icc]
          rw [and_iff_right (show 3 / 4 ≤ t ∧ t ≤ 1 from ht)]
          have hsqy : y ^ 2 ≤ 1 - t ^ 2 ↔ -r ≤ y ∧ y ≤ r := by
            rw [← abs_le, ← sq_le_sq₀ (abs_nonneg y) hr0, sq_abs, Real.sq_sqrt h1t]
          have hsqz : z ^ 2 ≤ 1 - t ^ 2 ↔ -r ≤ z ∧ z ≤ r := by
            rw [← abs_le, ← sq_le_sq₀ (abs_nonneg z) hr0, sq_abs, Real.sq_sqrt h1t]
          exact and_congr hsqy hsqz
        rw [hpre_t, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        refine le_of_eq ?_
        congr 1
        have hrsq : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t
        calc (r - -r) * (r - -r) = 4 * r ^ 2 := by ring
          _ = 4 * (1 - t ^ 2) := by rw [hrsq]
      · rw [Set.indicator_of_notMem ht]
        have hpre_t : Prod.mk t ⁻¹' B2 = ∅ := by
          ext ⟨y, z⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B2, Set.mem_empty_iff_false, iff_false]
          intro h
          exact ht h.1
        rw [hpre_t, measure_empty]
    refine (lintegral_mono hslice).trans_eq ?_
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hfi : Integrable (fun t : ℝ => 4 * (1 - t ^ 2))
        (volume.restrict (Set.Ioc (3 / 4 : ℝ) 1)) :=
      (by fun_prop : Continuous fun t : ℝ => 4 * (1 - t ^ 2)).integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (3 / 4 : ℝ) 1)] (fun t : ℝ => 4 * (1 - t ^ 2)) := by
      change ∀ᵐ t ∂(volume.restrict (Set.Ioc (3 / 4 : ℝ) 1)), 0 ≤ 4 * (1 - t ^ 2)
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht0 : 0 ≤ t := by linarith [ht.1]
      nlinarith [ht.2]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
      ← intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  calc
    volume (Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0})
      = volume S0 := hvol_eq
    _ ≤ volume (B1 ∪ B2) := measure_mono hsub
    _ ≤ volume B1 + volume B2 := measure_union_le B1 B2
    _ ≤ ENNReal.ofReal (9 / 32) + ENNReal.ofReal (11 / 48) := add_le_add hvol_B1 hvol_B2
    _ = ENNReal.ofReal (49 / 96) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num

private lemma coneSq_eq :
    Set.Ioo (0 : ℝ) 1 • Subtype.val '' Sq =
      Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0} := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨y', hy', rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
        mem_sphere_zero_iff_norm.mp y'.2] using hr.2
    · simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr.1]
      nlinarith [hr.1, show |(y' : E3) 1| + |(y' : E3) 2| < (y' : E3) 0 from hy']
  · rintro ⟨hxball, hxSq⟩
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxSq
      simp at hxSq
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
    refine ⟨‖x‖, ⟨hxpos, hxlt⟩, ‖x‖⁻¹ • x,
      ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩, ?_, rfl⟩,
      smul_inv_smul₀ hxpos.ne' x⟩
    simp only [Sq, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hxpos)]
    have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hxpos
    nlinarith [show |x 1| + |x 2| < x 0 from hxSq]

private lemma σ_Sq_le : σ Sq ≤ ENNReal.ofReal (49 / 32) := by
  rw [Measure.toSphere_apply' volume Sq_measurableSet, coneSq_eq]
  have hrank : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [hrank]
  calc
    (3 : ENNReal) * volume (Metric.ball (0 : E3) 1 ∩ {x : E3 | |x 1| + |x 2| < x 0})
      ≤ 3 * ENNReal.ofReal (49 / 96) := by gcongr; exact volume_ball_coneSq_le
    _ = ENNReal.ofReal (49 / 32) := by
      rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num

private lemma σ_Sq_pos : ENNReal.ofReal (3 / 64) ≤ σ Sq := by
  let Box : Set (ℝ × ℝ × ℝ) :=
    Set.Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ
      (Set.Ioo (-(1 / 8) : ℝ) (1 / 8) ×ˢ Set.Ioo (-(1 / 8) : ℝ) (1 / 8))
  have hsub : Box ⊆ packR3 ⁻¹' (Set.Ioo (0 : ℝ) 1 • Subtype.val '' Sq) := by
    intro ⟨t, y, z⟩ ⟨ht, hy, hz⟩
    dsimp only [Set.mem_Ioo] at ht hy hz
    rw [Set.mem_preimage, coneSq_eq]
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [packR3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      nlinarith [ht.1, ht.2, hy.1, hy.2, hz.1, hz.2]
    · simp only [Set.mem_ofPred_eq, packR3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hyabs : |y| < 1 / 8 := abs_lt.mpr hy
      have hzabs : |z| < 1 / 8 := abs_lt.mpr hz
      linarith [ht.1]
  have hvol_box : volume Box = ENNReal.ofReal (1 / 64) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Ioo]
    rw [show (3 / 4 - 1 / 2 : ℝ) = 1 / 4 by norm_num,
      show (1 / 8 - -(1 / 8) : ℝ) = 1 / 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hcone_m : MeasurableSet (Set.Ioo (0 : ℝ) 1 • Subtype.val '' Sq) := by
    rw [coneSq_eq]
    exact (Metric.isOpen_ball.inter Sq_isOpen).measurableSet
  have hle : ENNReal.ofReal (1 / 64) ≤ volume (Set.Ioo (0 : ℝ) 1 • Subtype.val '' Sq) := by
    rw [← hvol_box, ← measurePreserving_packR3.measure_preimage hcone_m.nullMeasurableSet]
    exact measure_mono hsub
  rw [Measure.toSphere_apply' volume Sq_measurableSet]
  have hrank : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [hrank]
  calc
    ENNReal.ofReal (3 / 64) = 3 * ENNReal.ofReal (1 / 64) := by
      rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    _ ≤ 3 * volume (Set.Ioo (0 : ℝ) 1 • Subtype.val '' Sq) := by gcongr

private lemma fiber_bound_sq {x : S2} {k : Fin 3}
    (hk : ∑ m ∈ Finset.univ.erase k, |(x : E3) m| ≤ |(x : E3) k|) :
    σ {y : S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 x s → dot3 y s < 0} ≤ ENNReal.ofReal (49 / 32) := by
  let f : E3 ≃ₗᵢ[ℝ] E3 := signedPerm (Equiv.swap 0 k) (fun i => if i = 0 then !(eps3 x k) else true)
  have hsub : {y : S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 x s → dot3 y s < 0} ⊆
      {y : S2 | |(f y.1) 1| + |(f y.1) 2| < (f y.1) 0} := by
    intro y hy
    let s0 : Fin 3 → Bool := fun m => if m = k then eps3 x k else decide (0 ≤ (y : E3) m)
    have hxs0 : 0 ≤ dot3 x s0 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
        (fun m => (x : E3) m * (if s0 m then (1 : ℝ) else -1)) (Finset.mem_univ k)
      rw [dot3, ← hsplit]
      have htk : (x : E3) k * (if s0 k then (1 : ℝ) else -1) = |(x : E3) k| := by
        simp only [s0, ↓reduceIte, eps3]
        by_cases h : 0 ≤ (x : E3) k
        · simp [h, abs_of_nonneg h]
        · simp [h, abs_of_neg (lt_of_not_ge h)]
      have hrest :
          ∑ m ∈ Finset.univ.erase k, (x : E3) m * (if s0 m then (1 : ℝ) else -1) ≥
          - ∑ m ∈ Finset.univ.erase k, |(x : E3) m| := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hs : s0 m = true
        · simp [hs, neg_abs_le]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_le_neg_iff]
          exact le_abs_self _
      linarith
    have hys0 : dot3 y s0 < 0 := hy s0 hxs0
    have hsplit_y := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
      (fun m => (y : E3) m * (if s0 m then (1 : ℝ) else -1)) (Finset.mem_univ k)
    rw [dot3, ← hsplit_y] at hys0
    have hrest_y :
        ∑ m ∈ Finset.univ.erase k, (y : E3) m * (if s0 m then (1 : ℝ) else -1) =
        ∑ m ∈ Finset.univ.erase k, |(y : E3) m| := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      simp only [s0, hmk, ↓reduceIte]
      by_cases h : 0 ≤ (y : E3) m
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    have hfk0 : (f y.1) 0 = -(if eps3 x k then (1 : ℝ) else -1) * (y : E3) k := by
      simp only [f, signedPerm, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Equiv.swap_apply_left]
      change (if !eps3 x k then (1 : ℝ) else -1) * (y : E3) k = _
      cases eps3 x k <;> simp
    have hfsum : |(f y.1) 1| + |(f y.1) 2| = ∑ m ∈ Finset.univ.erase k, |(y : E3) m| := by
      have hf1 : |(f y.1) 1| = |(y : E3) (Equiv.swap 0 k 1)| := by
        simp [f, signedPerm]
      have hf2 : |(f y.1) 2| = |(y : E3) (Equiv.swap 0 k 2)| := by
        simp [f, signedPerm]
      rw [hf1, hf2]
      fin_cases k
      · simp [Fin.isValue, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
        ring
      · simp [Fin.isValue, Finset.sum_erase_eq_sub, Fin.sum_univ_three, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne]
        ring
      · simp [Fin.isValue, Finset.sum_erase_eq_sub, Fin.sum_univ_three, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne]
        ring
    have htyk : (y : E3) k * (if s0 k then (1 : ℝ) else -1) = -(f y.1) 0 := by
      rw [hfk0]
      simp only [s0, ↓reduceIte]
      ring
    rw [hrest_y, htyk, ← hfsum] at hys0
    dsimp only [Set.mem_ofPred_eq] at hys0 ⊢
    linarith
  have hcongr : σ {y : S2 | |(f y.1) 1| + |(f y.1) 2| < (f y.1) 0} = σ Sq := by
    refine toSphere_congr_open
      (fun z : E3 => |(f z) 1| + |(f z) 2| < (f z) 0)
      (fun z : E3 => |z 1| + |z 2| < z 0)
      ?_ Sq_isOpen ?_ ?_ ?_ ?_ f (fun _ => Iff.rfl)
    · refine isOpen_lt ?_ ((PiLp.continuous_apply 2 _ 0).comp f.continuous)
      exact (((PiLp.continuous_apply 2 _ 1).comp f.continuous).abs).add
        (((PiLp.continuous_apply 2 _ 2).comp f.continuous).abs)
    · intro h; simp at h
    · intro h; simp at h
    · intro r hr z
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      constructor <;> intro h <;> nlinarith
    · intro r hr z
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      constructor <;> intro h <;> nlinarith
  exact (measure_mono hsub).trans (hcongr.symm ▸ σ_Sq_le)

private lemma fiber_bound_all (x : S2) :
    σ {y : S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 x s → dot3 y s < 0} ≤ ENNReal.ofReal (Real.pi / 2) := by
  by_cases hsq : ∃ k : Fin 3, ∑ m ∈ Finset.univ.erase k, |(x : E3) m| ≤ |(x : E3) k|
  · obtain ⟨k, hk⟩ := hsq
    refine (fiber_bound_sq hk).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_d2])
  · push Not at hsq
    let f : E3 ≃ₗᵢ[ℝ] E3 := signedPerm (Equiv.refl (Fin 3)) (fun k => !(eps3 x k))
    have hsub : {y : S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 x s → dot3 y s < 0} ⊆
        {y : S2 | ∀ k : Fin 3, 0 < (f y.1) k} := by
      intro y hy k
      let sFor : Fin 3 → Fin 3 → Bool := fun j m => if m = j then !(eps3 x j) else eps3 x m
      have hxs : ∀ j : Fin 3, 0 ≤ dot3 x (sFor j) := by
        intro j
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
          (fun m => (x : E3) m * (if sFor j m then (1 : ℝ) else -1)) (Finset.mem_univ j)
        rw [dot3, ← hsplit]
        have htj : (x : E3) j * (if sFor j j then (1 : ℝ) else -1) = -|(x : E3) j| := by
          simp only [sFor, ↓reduceIte, eps3]
          by_cases h : 0 ≤ (x : E3) j
          · simp [h, abs_of_nonneg h]
          · simp [h, abs_of_neg (lt_of_not_ge h)]
        have hrest :
            ∑ m ∈ Finset.univ.erase j, (x : E3) m * (if sFor j m then (1 : ℝ) else -1) =
            ∑ m ∈ Finset.univ.erase j, |(x : E3) m| := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmj : m ≠ j := Finset.ne_of_mem_erase hm
          simp only [sFor, hmj, ↓reduceIte, eps3]
          by_cases h : 0 ≤ (x : E3) m
          · simp [h, abs_of_nonneg h]
          · simp [h, abs_of_neg (lt_of_not_ge h)]
        linarith [hsq j]
      have hy0 := hy (sFor 0) (hxs 0)
      have hy1 := hy (sFor 1) (hxs 1)
      have hy2 := hy (sFor 2) (hxs 2)
      have hflip : ∀ b : Bool, (if !b then (1 : ℝ) else -1) = -(if b then (1 : ℝ) else -1) := by
        intro b; cases b <;> simp
      have hfk : (f y.1) k = -(if eps3 x k then (1 : ℝ) else -1) * (y : E3) k := by
        change (if !eps3 x k then (1 : ℝ) else -1) * (y : E3) k = _
        rw [hflip]
      rw [hfk]
      fin_cases k
      · have hsum : dot3 y (sFor 1) + dot3 y (sFor 2) =
            2 * ((if eps3 x 0 then (1 : ℝ) else -1) * (y : E3) 0) := by
          simp only [dot3, Fin.sum_univ_three, sFor, ↓reduceIte, Fin.isValue, Fin.reduceEq,
            hflip]
          ring
        change 0 < -(if eps3 x 0 then (1 : ℝ) else -1) * (y : E3) 0
        linarith
      · have hsum : dot3 y (sFor 0) + dot3 y (sFor 2) =
            2 * ((if eps3 x 1 then (1 : ℝ) else -1) * (y : E3) 1) := by
          simp only [dot3, Fin.sum_univ_three, sFor, ↓reduceIte, Fin.isValue, Fin.reduceEq,
            hflip]
          ring
        change 0 < -(if eps3 x 1 then (1 : ℝ) else -1) * (y : E3) 1
        linarith
      · have hsum : dot3 y (sFor 0) + dot3 y (sFor 1) =
            2 * ((if eps3 x 2 then (1 : ℝ) else -1) * (y : E3) 2) := by
          simp only [dot3, Fin.sum_univ_three, sFor, ↓reduceIte, Fin.isValue, Fin.reduceEq,
            hflip]
          ring
        change 0 < -(if eps3 x 2 then (1 : ℝ) else -1) * (y : E3) 2
        linarith
    have hOct_eq : {y : S2 | ∀ k : Fin 3, 0 < (y : E3) k} = Oct := by
      ext y; simp [Oct, OctB]
    have hcongr : σ {y : S2 | ∀ k : Fin 3, 0 < (f y.1) k} = σ {y : S2 | ∀ k : Fin 3, 0 < (y : E3) k} := by
      refine toSphere_congr_open
        (fun z : E3 => ∀ k : Fin 3, 0 < (f z) k)
        (fun z : E3 => ∀ k : Fin 3, 0 < z k)
        ?_ ?_ ?_ ?_ ?_ ?_ f (fun _ => Iff.rfl)
      · rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
          ((PiLp.continuous_apply 2 _ k).comp f.continuous)
      · rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun k =>
          isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k)
      · intro h; have := h 0; simp at this
      · intro h; have := h 0; simp at this
      · intro r hr z
        refine forall_congr' fun k => ?_
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        exact mul_pos_iff_of_pos_left hr
      · intro r hr z
        refine forall_congr' fun k => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_pos_iff_of_pos_left hr
    exact (measure_mono hsub).trans ((hcongr.trans (congrArg σ hOct_eq)).trans_le σ_Oct_le)

private lemma sphereProb_3_2_gt : 7 / 8 < OMA.S_mo_28079.sphereProb 3 2 := by
  unfold OMA.S_mo_28079.sphereProb
  dsimp only
  let G : Set (S2 × S2) := {p : S2 × S2 | ∃ s : Fin 3 → Bool, 0 ≤ dot3 p.1 s ∧ 0 ≤ dot3 p.2 s}
  have hGc_eq : Gᶜ = {p : S2 × S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 p.1 s → dot3 p.2 s < 0} := by
    ext ⟨x, y⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_exists, not_and, not_le]
  have hG_closed : IsClosed G := by
    have : G = ⋃ s : Fin 3 → Bool, {p : S2 × S2 | 0 ≤ dot3 p.1 s ∧ 0 ≤ dot3 p.2 s} := by
      ext p; simp [G]
    rw [this]
    refine isClosed_iUnion_of_finite fun s => ?_
    have hdot : Continuous (fun u : S2 => dot3 u s) := by
      unfold dot3
      exact continuous_finsetSum _ fun k _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp continuous_subtype_val).mul
          continuous_const
    exact (isClosed_le continuous_const (hdot.comp continuous_fst)).inter
      (isClosed_le continuous_const (hdot.comp continuous_snd))
  have hG_meas : MeasurableSet G := hG_closed.measurableSet
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => σ)
  have hnum_eq :
      (Measure.pi fun _ : Fin 2 => σ)
        {x : Fin 2 → S2 | ∃ s : Fin 3 → Bool, ∀ j : Fin 2,
          0 ≤ ∑ k : Fin 3, (x j : E3) k * (if s k then (1 : ℝ) else -1)} =
      (σ.prod σ) G := by
    have hpre :
        MeasurableEquiv.piFinTwo (fun _ : Fin 2 => S2) ⁻¹' G =
          {x : Fin 2 → S2 | ∃ s : Fin 3 → Bool, ∀ j : Fin 2,
            0 ≤ ∑ k : Fin 3, (x j : E3) k * (if s k then (1 : ℝ) else -1)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, MeasurableEquiv.piFinTwo_apply, dot3,
        Fin.forall_fin_two]
    rw [← hpre, hmp.measure_preimage hG_meas.nullMeasurableSet]
  have hden_eq :
      (Measure.pi fun _ : Fin 2 => σ) Set.univ = (σ.prod σ) Set.univ := by
    rw [← Set.preimage_univ (f := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => S2)),
      hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  change ((Measure.pi fun _ : Fin 2 => σ) _).toReal / ((Measure.pi fun _ : Fin 2 => σ) Set.univ).toReal > 7 / 8
  rw [hnum_eq, hden_eq]
  have hprod_univ : (σ.prod σ) Set.univ = ENNReal.ofReal (4 * Real.pi) ^ 2 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, σ_univ_eq, sq]
  have hGc_bound :
      (σ.prod σ) Gᶜ ≤
        σ Sq * ENNReal.ofReal (49 / 32) + σ Sqᶜ * ENNReal.ofReal (Real.pi / 2) := by
    rw [Measure.prod_apply hG_meas.compl]
    have hfib : ∀ x : S2, Prod.mk x ⁻¹' Gᶜ =
        {y : S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 x s → dot3 y s < 0} := by
      intro x
      ext y
      simp [hGc_eq]
    simp_rw [hfib]
    let f : S2 → ENNReal := fun x => σ {y : S2 | ∀ s : Fin 3 → Bool, 0 ≤ dot3 x s → dot3 y s < 0}
    rw [← lintegral_add_compl f Sq_measurableSet]
    have h1 : (∫⁻ x in Sq, f x ∂σ) ≤ σ Sq * ENNReal.ofReal (49 / 32) := by
      refine (setLIntegral_mono_ae' Sq_measurableSet ?_).trans_eq
        ((setLIntegral_const Sq _).trans (mul_comm _ _))
      refine ae_of_all _ fun x hx => ?_
      have hx0 : |(x : E3) 1| + |(x : E3) 2| ≤ |(x : E3) 0| := by
        have hx' : |(x : E3) 1| + |(x : E3) 2| < (x : E3) 0 := hx
        exact hx'.le.trans (le_abs_self _)
      have hsum : ∑ m ∈ Finset.univ.erase (0 : Fin 3), |(x : E3) m| ≤ |(x : E3) 0| := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
          (fun m => |(x : E3) m|) (Finset.mem_univ (0 : Fin 3))
        rw [Fin.sum_univ_three] at hsplit
        linarith
      exact fiber_bound_sq hsum
    have h2 : (∫⁻ x in Sqᶜ, f x ∂σ) ≤ σ Sqᶜ * ENNReal.ofReal (Real.pi / 2) := by
      refine (setLIntegral_mono_ae' Sq_measurableSet.compl ?_).trans_eq
        ((setLIntegral_const Sqᶜ _).trans (mul_comm _ _))
      exact ae_of_all _ fun x _ => fiber_bound_all x
    exact add_le_add h1 h2
  have hcompl_add : (σ.prod σ) G + (σ.prod σ) Gᶜ = (σ.prod σ) Set.univ :=
    measure_add_measure_compl hG_meas
  have hG_lt : (σ.prod σ) G < ⊤ := measure_lt_top _ _
  have hGc_lt : (σ.prod σ) Gᶜ < ⊤ := measure_lt_top _ _
  have hadd_real :
      ((σ.prod σ) G).toReal + ((σ.prod σ) Gᶜ).toReal = (4 * Real.pi) ^ 2 := by
    rw [← ENNReal.toReal_add hG_lt.ne hGc_lt.ne, hcompl_add, hprod_univ,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have ha_add : (σ Sq).toReal + (σ Sqᶜ).toReal = 4 * Real.pi := by
    have h1 : σ Sq < ⊤ := measure_lt_top _ _
    have h2 : σ Sqᶜ < ⊤ := measure_lt_top _ _
    rw [← ENNReal.toReal_add h1.ne h2.ne, measure_add_measure_compl Sq_measurableSet,
      σ_univ_eq, ENNReal.toReal_ofReal (by positivity)]
  have ha_ge : 3 / 64 ≤ (σ Sq).toReal := by
    have h := ENNReal.toReal_mono (measure_lt_top σ Sq).ne σ_Sq_pos
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 64)] using h
  have hGc_real :
      ((σ.prod σ) Gᶜ).toReal ≤
        (σ Sq).toReal * (49 / 32) + (σ Sqᶜ).toReal * (Real.pi / 2) := by
    have hrhs_ne :
        σ Sq * ENNReal.ofReal (49 / 32) + σ Sqᶜ * ENNReal.ofReal (Real.pi / 2) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (measure_lt_top _ _).ne ENNReal.ofReal_ne_top,
         ENNReal.mul_ne_top (measure_lt_top _ _).ne ENNReal.ofReal_ne_top⟩
    have hle := ENNReal.toReal_mono hrhs_ne hGc_bound
    rwa [ENNReal.toReal_add
        (ENNReal.mul_ne_top (measure_lt_top _ _).ne ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_lt_top _ _).ne ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)] at hle
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hGc_strict : ((σ.prod σ) Gᶜ).toReal < (1 / 8 : ℝ) * (4 * Real.pi) ^ 2 := by
    have h1 : (σ Sq).toReal * (49 / 32) + (σ Sqᶜ).toReal * (Real.pi / 2) =
        ((σ Sq).toReal + (σ Sqᶜ).toReal) * (Real.pi / 2) -
        (σ Sq).toReal * (Real.pi / 2 - 49 / 32) := by ring
    have hlin : ((σ Sq).toReal + (σ Sqᶜ).toReal) * (Real.pi / 2) = (4 * Real.pi) * (Real.pi / 2) := by
      rw [ha_add]
    have h2 : (1 / 8 : ℝ) * (4 * Real.pi) ^ 2 = (4 * Real.pi) * (Real.pi / 2) := by ring
    have hdiff : 0 < Real.pi / 2 - 49 / 32 := by linarith
    have hprod_pos : 0 < (σ Sq).toReal * (Real.pi / 2 - 49 / 32) :=
      mul_pos (by linarith) hdiff
    linarith
  have hden_real : ((σ.prod σ) Set.univ).toReal = (4 * Real.pi) ^ 2 := by
    rw [hprod_univ, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [hden_real]
  have hden_pos : 0 < (4 * Real.pi) ^ 2 := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden_pos]
  linarith

end OMA.S_mo_28079_disproof

/-- Refutation of the main statement at `n = 3`, `p = 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28079.main) := by
  intro h
  have heq := h 3 2 (by norm_num)
  linarith [OMA.S_mo_28079_disproof.stringProb_3_2, OMA.S_mo_28079_disproof.sphereProb_3_2_gt]
