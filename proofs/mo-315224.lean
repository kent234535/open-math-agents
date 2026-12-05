import OMAStatements.S_mo_315224

/-!
# Disproof for MathOverflow 315224

We refute the statement at `n = 1` and `M = Circle`: for any `t : C(Circle, Circle)`, taking the
gauge transformation `g = ContinuousMap.id Circle` gives `g * t ∉ connectedComponent t`.
Indeed, `Circle`-valued maps on `Circle` within uniform distance `< 1` are linearly homotopic,
so homotopy classes are clopen in `C(Circle, Circle)`, forcing `g * t` to be homotopic to `t`
and hence `ContinuousMap.id Circle` to be nullhomotopic. A uniform-continuity `N`-gon partition
of the nullhomotopy pulls back to a continuous integer-valued discrete winding number on `[0, 1]`
taking value `0` at `0` and `2π` at `1`, a contradiction.
-/

namespace OMA.S_mo_315224_Proof

private abbrev UnitI := Set.Icc (0 : ℝ) 1

private noncomputable def I0 : UnitI := ⟨0, le_rfl, zero_le_one⟩
private noncomputable def I1 : UnitI := ⟨1, zero_le_one, le_rfl⟩

private def HomotopicRel (s f : C(Circle, Circle)) : Prop :=
  ∃ H : C(UnitI × Circle, Circle), (∀ z, H (I0, z) = s z) ∧ (∀ z, H (I1, z) = f z)

private lemma homotopicRel_refl (s : C(Circle, Circle)) : HomotopicRel s s :=
  ⟨⟨fun p => s p.2, s.continuous.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl⟩

private lemma homotopicRel_symm {s f : C(Circle, Circle)} (h : HomotopicRel s f) :
    HomotopicRel f s := by
  rcases h with ⟨H, h0, h1⟩
  refine ⟨⟨fun p => H (⟨1 - p.1.1, sub_nonneg.mpr p.1.2.2, sub_le_self 1 p.1.2.1⟩, p.2), ?_⟩,
    fun z => ?_, fun z => ?_⟩
  · exact H.continuous.comp ((Continuous.subtype_mk
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd)
  · have heq : (⟨1 - I0.1, sub_nonneg.mpr I0.2.2, sub_le_self 1 I0.2.1⟩ : UnitI) = I1 := by
      ext; simp [I0, I1]
    exact (congrArg (fun r => H (r, z)) heq).trans (h1 z)
  · have heq : (⟨1 - I1.1, sub_nonneg.mpr I1.2.2, sub_le_self 1 I1.2.1⟩ : UnitI) = I0 := by
      ext; simp [I0, I1]
    exact (congrArg (fun r => H (r, z)) heq).trans (h0 z)

private lemma circle_norm (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (show (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 from z.2)

private lemma circle_dist_eq (a b : Circle) : dist a b = ‖(a : ℂ) - (b : ℂ)‖ :=
  (show dist a b = dist (a : ℂ) (b : ℂ) from rfl).trans (Complex.dist_eq _ _)

private lemma homotopicRel_trans {s₁ s₂ s₃ : C(Circle, Circle)}
    (h₁ : HomotopicRel s₁ s₂) (h₂ : HomotopicRel s₂ s₃) : HomotopicRel s₁ s₃ := by
  rcases h₁ with ⟨H₁, h10, h11⟩
  rcases h₂ with ⟨H₂, h20, h21⟩
  let u₁ : UnitI × Circle → UnitI := fun p =>
    ⟨min 1 (2 * p.1.1), le_min zero_le_one (mul_nonneg (by norm_num) p.1.2.1), min_le_left _ _⟩
  let u₂ : UnitI × Circle → UnitI := fun p =>
    ⟨max 0 (2 * p.1.1 - 1), le_max_left _ _,
      max_le zero_le_one (by linarith [p.1.2.2])⟩
  have hu₁ : Continuous u₁ :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) _
  have hu₂ : Continuous u₂ :=
    Continuous.subtype_mk (continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)) _
  let F : UnitI × Circle → Circle := fun p =>
    if p.1.1 ≤ (1 / 2 : ℝ) then H₁ (u₁ p, p.2) else H₂ (u₂ p, p.2)
  have hF : Continuous F := by
    refine Continuous.if_le (H₁.continuous.comp (hu₁.prodMk continuous_snd))
      (H₂.continuous.comp (hu₂.prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have hp1 : u₁ p = I1 := by ext; simp [u₁, I1, hp]
    have hp2 : u₂ p = I0 := by ext; simp [u₂, I0, hp]
    rw [hp1, hp2, h11, h20]
  refine ⟨⟨F, hF⟩, fun z => ?_, fun z => ?_⟩
  · have heq : F (I0, z) = H₁ (u₁ (I0, z), z) := if_pos (by simp [I0])
    have hu : u₁ (I0, z) = I0 := by ext; simp [u₁, I0]
    change F (I0, z) = s₁ z
    rw [heq, hu, h10]
  · have heq : F (I1, z) = H₂ (u₂ (I1, z), z) := if_neg (by simp [I1]; norm_num)
    have hu : u₂ (I1, z) = I1 := by ext; simp [u₂, I1]; norm_num
    change F (I1, z) = s₃ z
    rw [heq, hu, h21]

private lemma isOpen_ball_one (s : C(Circle, Circle)) :
    IsOpen {f : C(Circle, Circle) | ∀ z : Circle, dist (f z) (s z) < 1} := by
  have heval : Continuous (fun p : C(Circle, Circle) × Circle => dist (p.1 p.2) (s p.2)) :=
    continuous_eval.dist (s.continuous.comp continuous_snd)
  have hclosed_prod : IsClosed {p : C(Circle, Circle) × Circle | 1 ≤ dist (p.1 p.2) (s p.2)} :=
    isClosed_le continuous_const heval
  have hclosed_fst : IsClosed (Prod.fst '' {p : C(Circle, Circle) × Circle | 1 ≤ dist (p.1 p.2) (s p.2)}) :=
    isClosedMap_fst_of_compactSpace _ hclosed_prod
  have hcompl : {f : C(Circle, Circle) | ∀ z : Circle, dist (f z) (s z) < 1} =
      (Prod.fst '' {p : C(Circle, Circle) × Circle | 1 ≤ dist (p.1 p.2) (s p.2)})ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, not_le]
  rw [hcompl]
  exact hclosed_fst.isOpen_compl

private lemma homotopicRel_of_dist_lt_one {s f : C(Circle, Circle)}
    (hdist : ∀ z : Circle, dist (f z) (s z) < 1) : HomotopicRel s f := by
  let v : UnitI × Circle → ℂ := fun p =>
    (1 - p.1.1) • (s p.2 : ℂ) + p.1.1 • (f p.2 : ℂ)
  have hv_cont : Continuous v := by
    have h1 : Continuous fun p : UnitI × Circle => (1 - p.1.1) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun p : UnitI × Circle => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact (h1.smul (continuous_subtype_val.comp (s.continuous.comp continuous_snd))).add
      (h2.smul (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))
  have hv_ne : ∀ p : UnitI × Circle, v p ≠ 0 := by
    intro p
    have hs1 : ‖(s p.2 : ℂ)‖ = 1 := circle_norm (s p.2)
    have hdf : ‖(f p.2 : ℂ) - (s p.2 : ℂ)‖ < 1 := by
      rw [← circle_dist_eq]
      exact hdist p.2
    have hsub : v p - (s p.2 : ℂ) = p.1.1 • ((f p.2 : ℂ) - (s p.2 : ℂ)) := by
      simp [v]
      ring
    have hnorm_sub : ‖v p - (s p.2 : ℂ)‖ < 1 := by
      rw [hsub, norm_smul, Real.norm_of_nonneg p.1.2.1]
      calc p.1.1 * ‖(f p.2 : ℂ) - (s p.2 : ℂ)‖
          ≤ 1 * ‖(f p.2 : ℂ) - (s p.2 : ℂ)‖ := mul_le_mul_of_nonneg_right p.1.2.2 (norm_nonneg _)
        _ < 1 := by linarith
    intro hv0
    rw [hv0, zero_sub, norm_neg, hs1] at hnorm_sub
    linarith
  let H : UnitI × Circle → Circle := fun p =>
    ⟨‖v p‖⁻¹ • v p, show ‖v p‖⁻¹ • v p ∈ Metric.sphere (0 : ℂ) 1 by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne p))⟩
  have hH : Continuous H :=
    Continuous.subtype_mk ((hv_cont.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hv_ne p)).smul hv_cont) _
  refine ⟨⟨H, hH⟩, fun z => ?_, fun z => ?_⟩
  · apply Subtype.ext
    have hv0 : v (I0, z) = (s z : ℂ) := by simp [v, I0]
    have hnorm : ‖(s z : ℂ)‖ = 1 := circle_norm (s z)
    change (H (I0, z) : ℂ) = (s z : ℂ)
    simp [H, hv0, hnorm]
  · apply Subtype.ext
    have hv1 : v (I1, z) = (f z : ℂ) := by simp [v, I1]
    have hnorm : ‖(f z : ℂ)‖ = 1 := circle_norm (f z)
    change (H (I1, z) : ℂ) = (f z : ℂ)
    simp [H, hv1, hnorm]

private lemma not_homotopic_one_id : ¬ HomotopicRel (1 : C(Circle, Circle)) (ContinuousMap.id Circle) := by
  rintro ⟨H, h0, h1⟩
  let φ : UnitI × UnitI → Circle := fun p => H (p.1, Circle.exp (2 * Real.pi * p.2.1))
  have hφ : Continuous φ :=
    H.continuous.comp (continuous_fst.prodMk (Circle.exp.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous hφ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := max (N₀ + 1) 5
  have hN_ge5 : 5 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt_δ : (1 : ℝ) / (N : ℝ) < δ := by
    have hN1 : (N₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_left (N₀ + 1) 5
    calc (1 : ℝ) / (N : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hN1
      _ < δ := hN₀
  let pt (j : ℕ) (hj : j ≤ N) : UnitI :=
    ⟨(j : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast hj)⟩
  let u (r : UnitI) (j : ℕ) : ℂ :=
    if hj : j ≤ N then (φ (r, pt j hj) : ℂ) else 1
  have hu_mem : ∀ r j, ‖u r j‖ = 1 := by
    intro r j
    by_cases hj : j ≤ N
    · simp only [u, dif_pos hj]
      exact circle_norm (φ (r, pt j hj))
    · simp [u, dif_neg hj]
  have hu_step_dist : ∀ (r : UnitI) (j : ℕ) (hj : j + 1 ≤ N),
      ‖u r (j + 1) - u r j‖ < 1 := by
    intro r j hj
    have hj0 : j ≤ N := Nat.le_of_succ_le hj
    have hd : dist (r, pt (j + 1) hj) (r, pt j hj0) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
      have hsub : |(j + 1 : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
        have : (j + 1 : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        rw [this, abs_of_pos (one_div_pos.mpr hN_pos)]
      simpa [Subtype.dist_eq, Real.dist_eq, pt, hsub] using hinv_lt_δ
    have hdf := hδ hd
    simp only [u, dif_pos hj, dif_pos hj0]
    rw [← circle_dist_eq]
    exact hdf
  have hu_slit : ∀ (r : UnitI) (j : ℕ) (hj : j + 1 ≤ N),
      u r (j + 1) / u r j ∈ Complex.slitPlane := by
    intro r j hj
    have hnorm1 : ‖u r j‖ = 1 := hu_mem r j
    have hne : u r j ≠ 0 := by intro h; rw [h, norm_zero] at hnorm1; norm_num at hnorm1
    have hq_norm : ‖u r (j + 1) / u r j - 1‖ < 1 := by
      have heq : u r (j + 1) / u r j - 1 = (u r (j + 1) - u r j) / u r j := by
        field_simp [hne]
      rw [heq, norm_div, hnorm1, div_one]
      exact hu_step_dist r j hj
    have hre : 0 < (u r (j + 1) / u r j).re := by
      have h1 : |(u r (j + 1) / u r j - 1).re| ≤ ‖u r (j + 1) / u r j - 1‖ :=
        Complex.abs_re_le_norm _
      have h2 : 1 - (u r (j + 1) / u r j).re ≤ |(u r (j + 1) / u r j - 1).re| := by
        have hsub_re : (u r (j + 1) / u r j - 1).re = (u r (j + 1) / u r j).re - 1 := by simp
        rw [hsub_re]
        linarith [neg_le_abs ((u r (j + 1) / u r j).re - 1)]
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  let W : UnitI → ℝ := fun r =>
    ∑ j ∈ Finset.range N, Complex.arg (u r (j + 1) / u r j)
  have hW_cont : Continuous W := by
    refine continuous_finsetSum _ fun j hj => ?_
    have hj1 : j + 1 ≤ N := Finset.mem_range.mp hj
    have hj0 : j ≤ N := Nat.le_of_succ_le hj1
    have hu1_cont : Continuous (fun r : UnitI => u r (j + 1)) := by
      simp only [u, dif_pos hj1]
      exact continuous_subtype_val.comp (hφ.comp (continuous_id.prodMk continuous_const))
    have hu0_cont : Continuous (fun r : UnitI => u r j) := by
      simp only [u, dif_pos hj0]
      exact continuous_subtype_val.comp (hφ.comp (continuous_id.prodMk continuous_const))
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hne : u r j ≠ 0 := by intro h; have := hu_mem r j; rw [h, norm_zero] at this; norm_num at this
    have hdiv_at : ContinuousAt (fun t : UnitI => u t (j + 1) / u t j) r :=
      hu1_cont.continuousAt.div hu0_cont.continuousAt hne
    exact (Complex.continuousAt_arg (hu_slit r j hj1)).comp
      (f := fun t : UnitI => u t (j + 1) / u t j) hdiv_at
  have hW_exp : ∀ r : UnitI, Complex.exp ((W r : ℂ) * Complex.I) = 1 := by
    intro r
    have hterm : ∀ j ∈ Finset.range N,
        Complex.exp ((Complex.arg (u r (j + 1) / u r j) : ℂ) * Complex.I) = u r (j + 1) / u r j := by
      intro j _
      have hnorm : ‖u r (j + 1) / u r j‖ = 1 := by
        rw [norm_div, hu_mem r (j + 1), hu_mem r j, div_one]
      have hmain := Complex.norm_mul_exp_arg_mul_I (u r (j + 1) / u r j)
      rw [hnorm, Complex.ofReal_one, one_mul] at hmain
      exact hmain
    have hprod_exp : Complex.exp ((W r : ℂ) * Complex.I) =
        ∏ j ∈ Finset.range N, (u r (j + 1) / u r j) := by
      calc Complex.exp ((W r : ℂ) * Complex.I)
          = Complex.exp (∑ j ∈ Finset.range N, (Complex.arg (u r (j + 1) / u r j) : ℂ) * Complex.I) := by
            simp [W, Finset.sum_mul]
        _ = ∏ j ∈ Finset.range N, Complex.exp ((Complex.arg (u r (j + 1) / u r j) : ℂ) * Complex.I) :=
            Complex.exp_sum _ _
        _ = ∏ j ∈ Finset.range N, (u r (j + 1) / u r j) := Finset.prod_congr rfl hterm
    have htele : ∏ j ∈ Finset.range N, (u r (j + 1) / u r j) = u r N / u r 0 := by
      have hne : ∀ j, u r j ≠ 0 := fun j h => by have := hu_mem r j; rw [h, norm_zero] at this; norm_num at this
      have htele_aux : ∀ M : ℕ, ∏ j ∈ Finset.range M, (u r (j + 1) / u r j) = u r M / u r 0 := by
        intro M
        induction M with
        | zero => rw [Finset.range_zero, Finset.prod_empty, div_self (hne 0)]
        | succ k ih =>
            rw [Finset.prod_range_succ, ih]
            field_simp [hne k, hne 0]
      exact htele_aux N
    have hu_end : u r N = u r 0 := by
      simp only [u, dif_pos le_rfl, dif_pos (Nat.zero_le N)]
      have h2pi : Circle.exp (2 * Real.pi * (pt N le_rfl).1) = Circle.exp (2 * Real.pi * (pt 0 (Nat.zero_le N)).1) := by
        have hptN : (pt N le_rfl).1 = 1 := by simp [pt, div_self hN_pos.ne']
        have hpt0 : (pt 0 (Nat.zero_le N)).1 = 0 := by simp [pt]
        rw [hptN, hpt0, mul_one, mul_zero]
        apply Subtype.ext
        simp
      exact congrArg (fun z : Circle => (H (r, z) : ℂ)) h2pi
    rw [hprod_exp, htele, hu_end, div_self]
    intro h
    have := hu_mem r 0
    rw [h, norm_zero] at this
    norm_num at this
  have hZ : ∀ r : UnitI, ∃ k : ℤ, W r = k * (2 * Real.pi) := by
    intro r
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hW_exp r)
    refine ⟨k, ?_⟩
    have hk' : ((W r : ℝ) : ℂ) * Complex.I = ((k : ℤ) * (2 * Real.pi) : ℝ) * Complex.I := by
      simpa [mul_assoc] using hk
    have hmul := congrArg (· * (-Complex.I)) hk'
    have hII : Complex.I * (-Complex.I) = 1 := by ring_nf; simp
    rw [mul_assoc, mul_assoc, hII, mul_one, mul_one] at hmul
    exact_mod_cast hmul
  let kFun : UnitI → ℤ := fun r => (hZ r).choose
  have hkFun_eq : ∀ r, W r = (kFun r : ℝ) * (2 * Real.pi) := fun r => (hZ r).choose_spec
  have hkFun_cont : Continuous kFun := by
    refine continuous_iff_continuousAt.mpr fun r₀ => ?_
    have hW_at := hW_cont.continuousAt (x := r₀)
    have hlt : Filter.Tendsto (fun r => dist (W r) (W r₀)) (nhds r₀) (nhds 0) := by
      simpa [dist_self] using hW_at.dist (continuousAt_const : ContinuousAt (fun _ => W r₀) r₀)
    have hev : ∀ᶠ r in nhds r₀, kFun r = kFun r₀ := by
      filter_upwards [hlt (Iio_mem_nhds Real.pi_pos)] with r hr
      change dist (W r) (W r₀) < Real.pi at hr
      rw [Real.dist_eq, hkFun_eq r, hkFun_eq r₀, ← sub_mul, abs_mul,
        abs_of_pos Real.two_pi_pos] at hr
      have hdiff : |(kFun r - kFun r₀ : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
      have hneg : -(1 : ℝ) < (kFun r - kFun r₀ : ℝ) ∧ (kFun r - kFun r₀ : ℝ) < 1 := by
        have := abs_lt.mp hdiff
        exact ⟨by linarith, by linarith⟩
      norm_cast at hneg
      omega
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hconn : IsPreconnected (Set.univ : Set UnitI) := isPreconnected_univ
  have hk01 : kFun I0 = kFun I1 := hconn.constant hkFun_cont.continuousOn trivial trivial
  have hW01 : W I0 = W I1 := by rw [hkFun_eq I0, hkFun_eq I1, hk01]
  have hW0 : W I0 = 0 := by
    have hpt : ∀ j (hj : j ≤ N), (φ (I0, pt j hj) : ℂ) = 1 := by
      intro j hj
      change (H (I0, Circle.exp (2 * Real.pi * (pt j hj).1)) : ℂ) = 1
      rw [h0]
      rfl
    have hu0 : ∀ j, u I0 j = 1 := fun j => by
      by_cases hj : j ≤ N
      · simp [u, dif_pos hj, hpt j hj]
      · simp [u, dif_neg hj]
    simp [W, hu0]
  have hW1 : W I1 = 2 * Real.pi := by
    have hterm : ∀ j ∈ Finset.range N, Complex.arg (u I1 (j + 1) / u I1 j) = 2 * Real.pi / N := by
      intro j hj
      have hj1 : j + 1 ≤ N := Finset.mem_range.mp hj
      have hj0 : j ≤ N := Nat.le_of_succ_le hj1
      have hu_next : u I1 (j + 1) = Complex.exp ((2 * Real.pi * ((j + 1 : ℕ) / (N : ℝ)) : ℝ) * Complex.I) := by
        simp only [u, dif_pos hj1, φ]
        rw [h1]
        rfl
      have hu_curr : u I1 j = Complex.exp ((2 * Real.pi * ((j : ℕ) / (N : ℝ)) : ℝ) * Complex.I) := by
        simp only [u, dif_pos hj0, φ]
        rw [h1]
        rfl
      have hdiv : u I1 (j + 1) / u I1 j = Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I) := by
        rw [hu_next, hu_curr, ← Complex.exp_sub]
        congr 1
        push_cast
        ring
      rw [hdiv]
      have hpos : 0 < 2 * Real.pi / (N : ℝ) := div_pos Real.two_pi_pos hN_pos
      have hlt_pi : 2 * Real.pi / (N : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hN_pos]
        have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
        nlinarith [Real.pi_pos]
      rw [Complex.arg_exp]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    calc W I1 = ∑ j ∈ Finset.range N, (2 * Real.pi / N) := Finset.sum_congr rfl hterm
      _ = (N : ℝ) * (2 * Real.pi / N) := by simp
      _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
  linarith [Real.two_pi_pos]

end OMA.S_mo_315224_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro h
  obtain ⟨t, ht⟩ := h 1 Circle
  have hmem : ContinuousMap.id Circle * t ∈ connectedComponent t := ht (ContinuousMap.id Circle)
  let S : Set C(Circle, Circle) := {f | OMA.S_mo_315224_Proof.HomotopicRel t f}
  have hS_open : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr fun f hf => ?_
    refine ⟨{s | ∀ z : Circle, dist (s z) (f z) < 1}, fun s hs => ?_,
      OMA.S_mo_315224_Proof.isOpen_ball_one f, fun z => by simp⟩
    exact OMA.S_mo_315224_Proof.homotopicRel_trans hf
      (OMA.S_mo_315224_Proof.homotopicRel_of_dist_lt_one hs)
  have hSc_open : IsOpen Sᶜ := by
    refine isOpen_iff_forall_mem_open.mpr fun f hf => ?_
    refine ⟨{s | ∀ z : Circle, dist (s z) (f z) < 1}, fun s hs hsS => hf ?_,
      OMA.S_mo_315224_Proof.isOpen_ball_one f, fun z => by simp⟩
    exact OMA.S_mo_315224_Proof.homotopicRel_trans hsS
      (OMA.S_mo_315224_Proof.homotopicRel_symm
        (OMA.S_mo_315224_Proof.homotopicRel_of_dist_lt_one hs))
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp (by simpa using hSc_open), hS_open⟩
  have hsub : connectedComponent t ⊆ S :=
    IsClopen.connectedComponent_subset hS_clopen (OMA.S_mo_315224_Proof.homotopicRel_refl t)
  have hhom : OMA.S_mo_315224_Proof.HomotopicRel t (ContinuousMap.id Circle * t) := hsub hmem
  rcases hhom with ⟨H, h0, h1⟩
  refine OMA.S_mo_315224_Proof.not_homotopic_one_id ⟨⟨fun p => H p * (t p.2)⁻¹,
    H.continuous.mul (t.continuous.comp continuous_snd).inv⟩, fun z => ?_, fun z => ?_⟩
  · show H (OMA.S_mo_315224_Proof.I0, z) * (t z)⁻¹ = (1 : C(Circle, Circle)) z
    rw [h0 z]
    simp
  · show H (OMA.S_mo_315224_Proof.I1, z) * (t z)⁻¹ = (ContinuousMap.id Circle) z
    rw [h1 z]
    simp
