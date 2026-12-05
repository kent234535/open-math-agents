import OMAStatements.S_mo_408559

/-!
# Proof for MathOverflow 408559

We take `M` to be the open subset `U = ({(x, y) : ℝ × ℝ | x * y = 1} ∪ {(0, 0)})ᶜ` of
`ℝ × ℝ`, `N = ℝ`, and `f(x, y) = x`. Then `f` is a smooth submersion whose fibers `f ⁻¹' {a}`
are all `ℝ \ {c(a)}` (hence pairwise diffeomorphic via affine translations of `ℝ × ℝ`),
yet `f` is not a smooth fiber bundle around `0`: for any `ε ∈ (0, 1)`, `f ⁻¹' (-ε, ε)`
contains a continuous path from `(0, -1)` to `(0, 1)`, whereas any local trivialization at `0`
would pull back the second coordinate to a continuous nonzero function on that path,
contradicting the intermediate value theorem.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_408559_Proof

private def badSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 * p.2 = 1} ∪ {(0, 0)}

private lemma isClosed_badSet : IsClosed badSet :=
  (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).union isClosed_singleton

private lemma isOpen_U : IsOpen (badSetᶜ : Set (ℝ × ℝ)) :=
  isClosed_badSet.isOpen_compl

private def U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨badSetᶜ, isOpen_U⟩

private lemma mem_U_iff (x y : ℝ) : (x, y) ∈ U ↔ x * y ≠ 1 ∧ (x, y) ≠ (0, 0) := by
  simp only [U, badSet, TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or]

private noncomputable def center (a : ℝ) : ℝ := if a = 0 then 0 else a⁻¹

private lemma mem_U_pair (a y : ℝ) (hy : y ≠ center a) : (a, y) ∈ U := by
  rw [mem_U_iff]
  by_cases ha : a = 0
  · subst ha
    simp only [center, ↓reduceIte] at hy
    refine ⟨by norm_num, fun h => hy (congrArg Prod.snd h)⟩
  · simp only [center, if_neg ha] at hy
    refine ⟨fun h => hy ?_, fun h => ha (congrArg Prod.fst h)⟩
    calc y = a⁻¹ * (a * y) := by field_simp [ha]
      _ = a⁻¹ * 1 := by rw [h]
      _ = a⁻¹ := mul_one _

private lemma ne_center_of_mem_U {a y : ℝ} (h : (a, y) ∈ U) : y ≠ center a := by
  rw [mem_U_iff] at h
  by_cases ha : a = 0
  · subst ha
    simp only [center, ↓reduceIte]
    intro hy0
    apply h.2
    ext <;> simp [hy0]
  · simp only [center, if_neg ha]
    intro hy
    apply h.1
    rw [hy, mul_inv_cancel₀ ha]

private lemma opens_chartAt_apply (x q : ↥U) : (chartAt (ℝ × ℝ) x) q = q.1 := by
  rw [TopologicalSpace.Opens.chartAt_eq]
  rfl

private lemma mem_opens_chartAt_target (x : ↥U) :
    x.1 ∈ (chartAt (ℝ × ℝ) x).target := by
  simpa only [opens_chartAt_apply] using mem_chart_target (ℝ × ℝ) x

private lemma opens_chartAt_symm_val {x : ↥U} {y : ℝ × ℝ}
    (hy : y ∈ (chartAt (ℝ × ℝ) x).target) :
    ((chartAt (ℝ × ℝ) x).symm y).1 = y := by
  rw [← opens_chartAt_apply x ((chartAt (ℝ × ℝ) x).symm y)]
  exact (chartAt (ℝ × ℝ) x).right_inv hy

private lemma opens_chartAt_symm_self (x : ↥U) :
    (chartAt (ℝ × ℝ) x).symm x.1 = x := by
  rw [← opens_chartAt_apply x x]
  exact (chartAt (ℝ × ℝ) x).left_inv (mem_chart_source (ℝ × ℝ) x)

private lemma hasMFDerivAt_subtype_val' (x : ↥U) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : ↥U → ℝ × ℝ) x
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  dsimp [writtenInExtChartAt]
  have hself : ∀ z : ℝ × ℝ, (chartAt (ℝ × ℝ) x.1) z = z := fun _ => rfl
  simp only [Set.range_id, Function.comp_def, opens_chartAt_apply, hself]
  have hev : (fun y : ℝ × ℝ => ((chartAt (ℝ × ℝ) x).symm y).1) =ᶠ[nhds x.1] id := by
    filter_upwards [(chartAt (ℝ × ℝ) x).open_target.mem_nhds (mem_opens_chartAt_target x)] with y hy
    exact opens_chartAt_symm_val hy
  exact ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) (by rw [opens_chartAt_symm_self x]; rfl)

private lemma contMDiffAt_opens_of_eventually {x : ↥U} {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hgx : g x.1 ∈ (U : Set (ℝ × ℝ)))
    {φ : ↥U → ↥U} (hφ : ∀ q : ↥U, (g q.1 ∈ (U : Set (ℝ × ℝ))) → (φ q).1 = g q.1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ x := by
  rw [contMDiffAt_iff]
  have hV_open : IsOpen {q : ↥U | g q.1 ∈ (U : Set (ℝ × ℝ))} :=
    isOpen_U.preimage (hg.continuous.comp continuous_subtype_val)
  have hxV : x ∈ {q : ↥U | g q.1 ∈ (U : Set (ℝ × ℝ))} := hgx
  refine ⟨?_, ?_⟩
  · have hcomp_cont : ContinuousAt (fun q : ↥U => g q.1) x :=
      hg.continuous.continuousAt.comp continuous_subtype_val.continuousAt
    have hval_cont : ContinuousAt (fun q : ↥U => (φ q).1) x :=
      hcomp_cont.congr (Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun q hq => (hφ q hq).symm)
    have h_nhds : nhds (φ x) = Filter.comap Subtype.val (nhds (φ x).1) := by
      rw [nhds_subtype]
      rfl
    rw [ContinuousAt, h_nhds, Filter.tendsto_comap_iff]
    exact hval_cont
  · simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      id_eq, Set.range_id, Function.comp_def, opens_chartAt_apply]
    have hev : (fun y : ℝ × ℝ => (φ ((chartAt (ℝ × ℝ) x).symm y)).1) =ᶠ[nhds x.1] g := by
      filter_upwards [(chartAt (ℝ × ℝ) x).open_target.mem_nhds (mem_opens_chartAt_target x),
        (isOpen_U.preimage hg.continuous).mem_nhds hgx] with y hyT hyV
      have hy_eq : ((chartAt (ℝ × ℝ) x).symm y).1 = y := opens_chartAt_symm_val hyT
      rw [hφ ((chartAt (ℝ × ℝ) x).symm y) (by rw [hy_eq]; exact hyV), hy_eq]
    refine (hg.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) ?_
    rw [opens_chartAt_symm_self x, hφ x hgx]

end OMA.S_mo_408559_Proof

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance,
    ↥OMA.S_mo_408559_Proof.U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (fun p : ↥OMA.S_mo_408559_Proof.U => p.1.1), ?_, ?_, ?_, ?_⟩
  · exact contDiff_fst.contMDiff.comp contMDiff_subtype_val
  · intro x
    have hf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) x.1
        (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
        (fun p : ↥OMA.S_mo_408559_Proof.U => p.1.1) x
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
      hf.comp x (OMA.S_mo_408559_Proof.hasMFDerivAt_subtype_val' x)
    rw [hc.mfderiv]
    intro v
    refine ⟨((v : ℝ), (0 : ℝ)), ?_⟩
    change (ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((v : ℝ), (0 : ℝ)) = (v : ℝ)
    simp
    rfl
  · intro a b
    classical
    let Φ : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
      (p.1 - a + b, p.2 - OMA.S_mo_408559_Proof.center a + OMA.S_mo_408559_Proof.center b)
    let Ψ : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
      (p.1 - b + a, p.2 - OMA.S_mo_408559_Proof.center b + OMA.S_mo_408559_Proof.center a)
    let φ : ↥OMA.S_mo_408559_Proof.U → ↥OMA.S_mo_408559_Proof.U := fun p =>
      if h : Φ p.1 ∈ OMA.S_mo_408559_Proof.U then ⟨Φ p.1, h⟩ else p
    let ψ : ↥OMA.S_mo_408559_Proof.U → ↥OMA.S_mo_408559_Proof.U := fun p =>
      if h : Ψ p.1 ∈ OMA.S_mo_408559_Proof.U then ⟨Ψ p.1, h⟩ else p
    have hΦ_diff : ContDiff ℝ ∞ Φ := by
      refine ContDiff.prodMk ?_ ?_
      · exact ((contDiff_fst.sub contDiff_const).add contDiff_const)
      · exact ((contDiff_snd.sub contDiff_const).add contDiff_const)
    have hΨ_diff : ContDiff ℝ ∞ Ψ := by
      refine ContDiff.prodMk ?_ ?_
      · exact ((contDiff_fst.sub contDiff_const).add contDiff_const)
      · exact ((contDiff_snd.sub contDiff_const).add contDiff_const)
    have hmaps_ab : Set.MapsTo φ ((fun p : ↥OMA.S_mo_408559_Proof.U => p.1.1) ⁻¹' {a})
        ((fun p : ↥OMA.S_mo_408559_Proof.U => p.1.1) ⁻¹' {b}) := by
      intro p hp
      have hp1 : p.1.1 = a := hp
      have hpU : (a, p.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (a, p.1.2) = p.1 := by ext <;> [exact hp1.symm; rfl]
        exact this ▸ p.2
      have hy : p.1.2 ≠ OMA.S_mo_408559_Proof.center a :=
        OMA.S_mo_408559_Proof.ne_center_of_mem_U hpU
      have hmem : Φ p.1 ∈ OMA.S_mo_408559_Proof.U := by
        have hΦeq : Φ p.1 = (b, p.1.2 - OMA.S_mo_408559_Proof.center a + OMA.S_mo_408559_Proof.center b) := by
          ext <;> simp [Φ, hp1]
        rw [hΦeq]
        exact OMA.S_mo_408559_Proof.mem_U_pair b _ (by intro h; apply hy; linarith)
      change (φ p).1.1 = b
      dsimp only [φ]
      rw [dif_pos hmem]
      simp [Φ, hp1]
    have hmaps_ba : Set.MapsTo ψ ((fun p : ↥OMA.S_mo_408559_Proof.U => p.1.1) ⁻¹' {b})
        ((fun p : ↥OMA.S_mo_408559_Proof.U => p.1.1) ⁻¹' {a}) := by
      intro p hp
      have hp1 : p.1.1 = b := hp
      have hpU : (b, p.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (b, p.1.2) = p.1 := by ext <;> [exact hp1.symm; rfl]
        exact this ▸ p.2
      have hy : p.1.2 ≠ OMA.S_mo_408559_Proof.center b :=
        OMA.S_mo_408559_Proof.ne_center_of_mem_U hpU
      have hmem : Ψ p.1 ∈ OMA.S_mo_408559_Proof.U := by
        have hΨeq : Ψ p.1 = (a, p.1.2 - OMA.S_mo_408559_Proof.center b + OMA.S_mo_408559_Proof.center a) := by
          ext <;> simp [Ψ, hp1]
        rw [hΨeq]
        exact OMA.S_mo_408559_Proof.mem_U_pair a _ (by intro h; apply hy; linarith)
      change (ψ p).1.1 = a
      dsimp only [ψ]
      rw [dif_pos hmem]
      simp [Ψ, hp1]
    refine ⟨φ, ψ, hmaps_ab, hmaps_ba, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hp1 : p.1.1 = a := hp
      have hpU : (a, p.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (a, p.1.2) = p.1 := by ext <;> [exact hp1.symm; rfl]
        exact this ▸ p.2
      have hp2 := OMA.S_mo_408559_Proof.ne_center_of_mem_U hpU
      have hmem1 : Φ p.1 ∈ OMA.S_mo_408559_Proof.U := by
        have : Φ p.1 = (b, p.1.2 - OMA.S_mo_408559_Proof.center a + OMA.S_mo_408559_Proof.center b) := by
          ext <;> simp [Φ, hp1]
        rw [this]
        exact OMA.S_mo_408559_Proof.mem_U_pair b _ (by intro h; apply hp2; linarith)
      have hΨΦ : Ψ (Φ p.1) = p.1 := by ext <;> simp [Φ, Ψ]
      have hmem2 : Ψ (Φ p.1) ∈ OMA.S_mo_408559_Proof.U := by rw [hΨΦ]; exact p.2
      dsimp only [φ, ψ]
      rw [dif_pos hmem1, dif_pos hmem2]
      exact Subtype.ext hΨΦ
    · intro p hp
      have hp1 : p.1.1 = b := hp
      have hpU : (b, p.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (b, p.1.2) = p.1 := by ext <;> [exact hp1.symm; rfl]
        exact this ▸ p.2
      have hp2 := OMA.S_mo_408559_Proof.ne_center_of_mem_U hpU
      have hmem1 : Ψ p.1 ∈ OMA.S_mo_408559_Proof.U := by
        have : Ψ p.1 = (a, p.1.2 - OMA.S_mo_408559_Proof.center b + OMA.S_mo_408559_Proof.center a) := by
          ext <;> simp [Ψ, hp1]
        rw [this]
        exact OMA.S_mo_408559_Proof.mem_U_pair a _ (by intro h; apply hp2; linarith)
      have hΦΨ : Φ (Ψ p.1) = p.1 := by ext <;> simp [Φ, Ψ]
      have hmem2 : Φ (Ψ p.1) ∈ OMA.S_mo_408559_Proof.U := by rw [hΦΨ]; exact p.2
      dsimp only [φ, ψ]
      rw [dif_pos hmem1, dif_pos hmem2]
      exact Subtype.ext hΦΨ
    · intro p hp
      have hp1 : p.1.1 = a := hp
      have hpU : (a, p.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (a, p.1.2) = p.1 := by ext <;> [exact hp1.symm; rfl]
        exact this ▸ p.2
      have hp2 := OMA.S_mo_408559_Proof.ne_center_of_mem_U hpU
      have hmem : Φ p.1 ∈ (OMA.S_mo_408559_Proof.U : Set (ℝ × ℝ)) := by
        have : Φ p.1 = (b, p.1.2 - OMA.S_mo_408559_Proof.center a + OMA.S_mo_408559_Proof.center b) := by
          ext <;> simp [Φ, hp1]
        rw [this]
        exact OMA.S_mo_408559_Proof.mem_U_pair b _ (by intro h; apply hp2; linarith)
      refine (OMA.S_mo_408559_Proof.contMDiffAt_opens_of_eventually hΦ_diff hmem fun q hq => ?_).contMDiffWithinAt
      have hq' : Φ q.1 ∈ OMA.S_mo_408559_Proof.U := hq
      dsimp only [φ]
      rw [dif_pos hq']
    · intro p hp
      have hp1 : p.1.1 = b := hp
      have hpU : (b, p.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (b, p.1.2) = p.1 := by ext <;> [exact hp1.symm; rfl]
        exact this ▸ p.2
      have hp2 := OMA.S_mo_408559_Proof.ne_center_of_mem_U hpU
      have hmem : Ψ p.1 ∈ (OMA.S_mo_408559_Proof.U : Set (ℝ × ℝ)) := by
        have : Ψ p.1 = (a, p.1.2 - OMA.S_mo_408559_Proof.center b + OMA.S_mo_408559_Proof.center a) := by
          ext <;> simp [Ψ, hp1]
        rw [this]
        exact OMA.S_mo_408559_Proof.mem_U_pair a _ (by intro h; apply hp2; linarith)
      refine (OMA.S_mo_408559_Proof.contMDiffAt_opens_of_eventually hΨ_diff hmem fun q hq => ?_).contMDiffWithinAt
      have hq' : Ψ q.1 ∈ OMA.S_mo_408559_Proof.U := hq
      dsimp only [ψ]
      rw [dif_pos hq']
  · intro hfb
    rcases hfb (0 : ℝ) with ⟨EF, _, _, _, F, _, _, _, e, hb0, _, _⟩
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp e.open_baseSet 0 hb0
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hεpos : 0 < ε := lt_min (half_pos hδpos) (by norm_num)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    have hε_mem : ∀ x : ℝ, |x| ≤ ε → x ∈ e.baseSet := fun x hx =>
      hδsub (by simpa [Real.dist_eq] using lt_of_le_of_lt hx hε_lt_δ)
    let γFun : ℝ → ℝ × ℝ := fun t =>
      if t ≤ 1 / 3 then (3 * t * (ε / 2), -1)
      else if t ≤ 2 / 3 then (ε / 2, -1 + 6 * (t - 1 / 3))
      else ((1 - 3 * (t - 2 / 3)) * (ε / 2), 1)
    have hγFun_cont : Continuous γFun := by
      refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
        continuous_id continuous_const ?_
      · exact ((continuous_const.mul continuous_id).mul continuous_const).prodMk continuous_const
      · exact continuous_const.prodMk (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      · exact ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const).prodMk continuous_const
      · intro t ht
        have hteq : t = 2 / 3 := ht
        ext <;> (simp [hteq]; try ring)
      · intro t ht
        have hteq : t = 1 / 3 := ht
        rw [hteq]
        rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
        ext <;> (simp; try ring)
    let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hγ_mem : ∀ t : ℝ, γFun (clamp t) ∈ OMA.S_mo_408559_Proof.U ∧
        |(γFun (clamp t)).1| ≤ ε := by
      intro t
      obtain ⟨ht0, ht1⟩ := hclamp_mem t
      set s := clamp t
      by_cases hs1 : s ≤ 1 / 3
      · have hval : γFun s = (3 * s * (ε / 2), -1) := by dsimp only [γFun]; rw [if_pos hs1]
        have hx : (γFun s).1 = 3 * s * (ε / 2) := by rw [hval]
        have hy : (γFun s).2 = -1 := by rw [hval]
        have hx0 : 0 ≤ (γFun s).1 := by rw [hx]; nlinarith
        have hxe : (γFun s).1 ≤ ε / 2 := by rw [hx]; nlinarith
        refine ⟨?_, ?_⟩
        · rw [hval, OMA.S_mo_408559_Proof.mem_U_iff]
          refine ⟨by nlinarith, fun h => by have := congrArg Prod.snd h; norm_num at this⟩
        · rw [abs_of_nonneg hx0]; linarith
      · by_cases hs2 : s ≤ 2 / 3
        · have hval : γFun s = (ε / 2, -1 + 6 * (s - 1 / 3)) := by
            dsimp only [γFun]; rw [if_neg hs1, if_pos hs2]
          have hx : (γFun s).1 = ε / 2 := by rw [hval]
          have hy : (γFun s).2 = -1 + 6 * (s - 1 / 3) := by rw [hval]
          have hy_le : (γFun s).2 ≤ 1 := by rw [hy]; linarith
          refine ⟨?_, ?_⟩
          · rw [hval, OMA.S_mo_408559_Proof.mem_U_iff]
            refine ⟨by nlinarith, fun h => by have := congrArg Prod.fst h; simp at this; linarith⟩
          · rw [hx, abs_of_nonneg (by linarith)]; linarith
        · have hval : γFun s = ((1 - 3 * (s - 2 / 3)) * (ε / 2), 1) := by
            dsimp only [γFun]; rw [if_neg hs1, if_neg hs2]
          have hx : (γFun s).1 = (1 - 3 * (s - 2 / 3)) * (ε / 2) := by rw [hval]
          have hy : (γFun s).2 = 1 := by rw [hval]
          have hx0 : 0 ≤ (γFun s).1 := by rw [hx]; nlinarith
          have hxe : (γFun s).1 ≤ ε / 2 := by rw [hx]; nlinarith
          refine ⟨?_, ?_⟩
          · rw [hval, OMA.S_mo_408559_Proof.mem_U_iff]
            refine ⟨by linarith, fun h => by have := congrArg Prod.snd h; norm_num at this⟩
          · rw [abs_of_nonneg hx0]; linarith
    let γ : ℝ → ↥OMA.S_mo_408559_Proof.U :=
      fun t => ⟨γFun (clamp t), (hγ_mem t).1⟩
    have hγ_cont : Continuous γ := (hγFun_cont.comp hclamp_cont).subtype_mk _
    have hγ_src : ∀ t : ℝ, γ t ∈ e.source := by
      intro t
      rw [e.source_eq]
      exact hε_mem (γ t).1.1 (hγ_mem t).2
    let mid : ℝ → ℝ × F := fun t => (0, (e (γ t)).2)
    have hmid_cont : Continuous mid := by
      have he_cont : Continuous (fun t => e.toOpenPartialHomeomorph (γ t)) :=
        e.toOpenPartialHomeomorph.continuousOn.comp_continuous hγ_cont hγ_src
      exact continuous_const.prodMk (continuous_snd.comp he_cont)
    have hmid_tgt : ∀ t : ℝ, mid t ∈ e.target := by
      intro t
      rw [e.target_eq]
      exact ⟨hb0, Set.mem_univ _⟩
    let H : ℝ → ℝ := fun t => (e.toOpenPartialHomeomorph.symm (mid t)).1.2
    have hH_cont : Continuous H := by
      have hsym_cont : Continuous (fun t => e.toOpenPartialHomeomorph.symm (mid t)) :=
        e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hmid_cont hmid_tgt
      exact continuous_snd.comp (continuous_subtype_val.comp hsym_cont)
    have hH0 : H 0 = -1 := by
      have hγ0 : γ 0 = ⟨(0, -1), OMA.S_mo_408559_Proof.mem_U_pair 0 (-1) (by simp [OMA.S_mo_408559_Proof.center])⟩ := by
        apply Subtype.ext
        have hc0 : clamp 0 = 0 := by simp [clamp]
        dsimp only [γ]
        rw [hc0]
        dsimp only [γFun]
        rw [if_pos (by norm_num)]
        simp
      have hfst0 : (γ 0).1.1 = 0 := by rw [hγ0]
      have he0_fst : (e (γ 0)).1 = 0 := by
        rw [e.coe_fst (hγ_src 0)]
        exact hfst0
      have hmid0 : mid 0 = e (γ 0) := by
        ext
        · exact he0_fst.symm
        · rfl
      have hback : e.toOpenPartialHomeomorph.symm (mid 0) = γ 0 := by
        rw [hmid0]
        exact e.toOpenPartialHomeomorph.left_inv (hγ_src 0)
      change (e.toOpenPartialHomeomorph.symm (mid 0)).1.2 = -1
      rw [hback, hγ0]
    have hH1 : H 1 = 1 := by
      have hγ1 : γ 1 = ⟨(0, 1), OMA.S_mo_408559_Proof.mem_U_pair 0 1 (by simp [OMA.S_mo_408559_Proof.center])⟩ := by
        apply Subtype.ext
        have hc1 : clamp 1 = 1 := by simp [clamp]
        have hn13 : ¬ (1 : ℝ) ≤ 1 / 3 := by norm_num
        have hn23 : ¬ (1 : ℝ) ≤ 2 / 3 := by norm_num
        dsimp only [γ]
        rw [hc1]
        dsimp only [γFun]
        rw [if_neg hn13, if_neg hn23]
        ext
        · dsimp; ring
        · rfl
      have hfst1 : (γ 1).1.1 = 0 := by rw [hγ1]
      have he1_fst : (e (γ 1)).1 = 0 := by
        rw [e.coe_fst (hγ_src 1)]
        exact hfst1
      have hmid1 : mid 1 = e (γ 1) := by
        ext
        · exact he1_fst.symm
        · rfl
      have hback : e.toOpenPartialHomeomorph.symm (mid 1) = γ 1 := by
        rw [hmid1]
        exact e.toOpenPartialHomeomorph.left_inv (hγ_src 1)
      change (e.toOpenPartialHomeomorph.symm (mid 1)).1.2 = 1
      rw [hback, hγ1]
    have hH_ne0 : ∀ t : ℝ, H t ≠ 0 := by
      intro t
      let q := e.toOpenPartialHomeomorph.symm (mid t)
      have hq_fst : q.1.1 = 0 := e.proj_symm_apply (hmid_tgt t)
      have hqU : (0, q.1.2) ∈ OMA.S_mo_408559_Proof.U := by
        have : (0, q.1.2) = q.1 := by ext <;> [exact hq_fst.symm; rfl]
        rw [this]
        exact q.2
      simpa [OMA.S_mo_408559_Proof.center] using OMA.S_mo_408559_Proof.ne_center_of_mem_U hqU
    have h0_mem : (0 : ℝ) ∈ Set.Icc (H 0) (H 1) := by rw [hH0, hH1]; norm_num
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      hH_cont.continuousOn h0_mem
    exact hH_ne0 t₀ ht₀
