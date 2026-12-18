import OMAStatements.S_mo_62934
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open UpperHalfPlane OMA.S_mo_62934
open scoped MatrixGroups

/-! ### 1. Basic Properties of `actPattern` and `hypGroupDist` -/

private lemma actPattern_one {Λ : Type} (T : HypPattern Λ) :
    actPattern 1 T = T := by
  cases T
  simp [actPattern]

private lemma actPattern_mul {Λ : Type} (g h : SL(2, ℝ)) (T : HypPattern Λ) :
    actPattern (g * h) T = actPattern g (actPattern h T) := by
  cases T
  simp [actPattern, mul_inv_rev, mul_smul]

private lemma mem_actPattern_iff {Λ : Type} (g : SL(2, ℝ)) (T : HypPattern Λ)
    (z : UpperHalfPlane) (l : Λ) :
    (z, l) ∈ (actPattern g T).val ↔ (g⁻¹ • z, l) ∈ T.val :=
  Iff.rfl

private lemma hypGroupDist_nonneg (g h : SL(2, ℝ)) :
    0 ≤ hypGroupDist g h :=
  add_nonneg dist_nonneg dist_nonneg

private lemma hypGroupDist_self (g : SL(2, ℝ)) :
    hypGroupDist g g = 0 := by
  simp [hypGroupDist]

private lemma hypGroupDist_comm (g h : SL(2, ℝ)) :
    hypGroupDist g h = hypGroupDist h g := by
  simp only [hypGroupDist, dist_comm]

private lemma hypGroupDist_triangle (g₁ g₂ g₃ : SL(2, ℝ)) :
    hypGroupDist g₁ g₃ ≤ hypGroupDist g₁ g₂ + hypGroupDist g₂ g₃ := by
  unfold hypGroupDist
  linarith [dist_triangle (g₁ • UpperHalfPlane.I) (g₂ • UpperHalfPlane.I) (g₃ • UpperHalfPlane.I),
    dist_triangle (g₁ • hypRef2) (g₂ • hypRef2) (g₃ • hypRef2)]

private lemma hypGroupDist_mul_left (k g h : SL(2, ℝ)) :
    hypGroupDist (k * g) (k * h) = hypGroupDist g h := by
  simp only [hypGroupDist, mul_smul, dist_smul]

private lemma hypGroupDist_inv_one (g : SL(2, ℝ)) :
    hypGroupDist g⁻¹ 1 = hypGroupDist g 1 := by
  rw [← hypGroupDist_mul_left g g⁻¹ 1, mul_inv_cancel, mul_one, hypGroupDist_comm]

private lemma dist_I_le_hypGroupDist (g : SL(2, ℝ)) :
    dist (g • UpperHalfPlane.I) UpperHalfPlane.I ≤ hypGroupDist g 1 := by
  simp only [hypGroupDist, one_smul]
  linarith [dist_nonneg (x := g • hypRef2) (y := hypRef2)]

private lemma dist_inv_smul_I (g : SL(2, ℝ)) :
    dist (g⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I = dist (g • UpperHalfPlane.I) UpperHalfPlane.I := by
  rw [← dist_smul g (g⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I, smul_inv_smul, dist_comm]

private lemma continuous_hypGroupDist_left (h : SL(2, ℝ)) :
    Continuous (fun g : SL(2, ℝ) => hypGroupDist g h) := by
  unfold hypGroupDist
  fun_prop

/-! ### 2. Rigidity on `{I, 2I}`, Compactness of Displacement Balls, and Conjugation Continuity -/

private lemma smul_eq_self_of_hypGroupDist_eq_zero {g : SL(2, ℝ)}
    (hg : hypGroupDist g 1 = 0) (z : UpperHalfPlane) :
    g • z = z := by
  have hI_dist : dist (g • UpperHalfPlane.I) UpperHalfPlane.I = 0 := by
    have h1 := dist_nonneg (x := g • UpperHalfPlane.I) (y := UpperHalfPlane.I)
    have h2 := dist_nonneg (x := g • hypRef2) (y := hypRef2)
    have hsum : dist (g • UpperHalfPlane.I) UpperHalfPlane.I + dist (g • hypRef2) hypRef2 = 0 := by
      simpa [hypGroupDist] using hg
    linarith
  have h2_dist : dist (g • hypRef2) hypRef2 = 0 := by
    have h1 := dist_nonneg (x := g • UpperHalfPlane.I) (y := UpperHalfPlane.I)
    have h2 := dist_nonneg (x := g • hypRef2) (y := hypRef2)
    have hsum : dist (g • UpperHalfPlane.I) UpperHalfPlane.I + dist (g • hypRef2) hypRef2 = 0 := by
      simpa [hypGroupDist] using hg
    linarith
  have hI : ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = Complex.I := by
    have := dist_eq_zero.mp hI_dist
    exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) this
  have h2 : ((g • hypRef2 : UpperHalfPlane) : ℂ) = (2 : ℂ) * Complex.I := by
    have := dist_eq_zero.mp h2_dist
    exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) this
  rw [coe_specialLinearGroup_apply] at hI h2
  simp only [Algebra.algebraMap_self, RingHom.id_apply, coe_I] at hI
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hypRef2] at h2
  set a : ℝ := g 0 0
  set b : ℝ := g 0 1
  set c : ℝ := g 1 0
  set d : ℝ := g 1 1
  have hdenI : ((c : ℂ) * Complex.I + (d : ℂ)) ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) UpperHalfPlane.I
    simpa [UpperHalfPlane.denom, c, d] using h
  have hden2 : ((c : ℂ) * ((2 : ℂ) * Complex.I) + (d : ℂ)) ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) hypRef2
    simpa [UpperHalfPlane.denom, hypRef2, c, d] using h
  have heqI : (a : ℂ) * Complex.I + (b : ℂ) = Complex.I * ((c : ℂ) * Complex.I + (d : ℂ)) := by
    rw [div_eq_iff hdenI] at hI
    exact hI
  have heq2 : (a : ℂ) * ((2 : ℂ) * Complex.I) + (b : ℂ) =
      ((2 : ℂ) * Complex.I) * ((c : ℂ) * ((2 : ℂ) * Complex.I) + (d : ℂ)) := by
    rw [div_eq_iff hden2] at h2
    exact h2
  have hb1 : b = -c := by
    have hre := congrArg Complex.re heqI
    simp at hre
    linarith
  have had : a = d := by
    have him := congrArg Complex.im heqI
    simp at him
    linarith
  have hb2 : b = -4 * c := by
    have hre := congrArg Complex.re heq2
    simp at hre
    linarith
  have hc0 : c = 0 := by linarith
  have hb0 : b = 0 := by linarith
  have hdet : a * d - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have ha_ne : (a : ℂ) ≠ 0 := by
    intro ha0
    have ha0' : a = 0 := Complex.ofReal_eq_zero.mp ha0
    rw [ha0', hb0, hc0] at hdet
    norm_num at hdet
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = (z : ℂ)
  rw [hb0, hc0, ← had]
  push_cast
  rw [add_zero, zero_mul, zero_add, mul_div_cancel_left₀ _ ha_ne]

private lemma isCompact_dispBall (R : ℝ) :
    IsCompact {g : SL(2, ℝ) | dist (g • UpperHalfPlane.I) UpperHalfPlane.I ≤ R} := by
  have heq : {g : SL(2, ℝ) | dist (g • UpperHalfPlane.I) UpperHalfPlane.I ≤ R} =
      (fun g : SL(2, ℝ) => g • UpperHalfPlane.I) ⁻¹' Metric.closedBall UpperHalfPlane.I R := rfl
  rw [heq]
  exact UpperHalfPlane.isProperMap_smul_I.isCompact_preimage (isCompact_closedBall UpperHalfPlane.I R)

private lemma tendsto_smul_of_hypGroupDist_tendsto_zero {u : ℕ → SL(2, ℝ)}
    (hu : Filter.Tendsto (fun n => hypGroupDist (u n) 1) Filter.atTop (nhds 0))
    (z : UpperHalfPlane) :
    Filter.Tendsto (fun n => u n • z) Filter.atTop (nhds z) := by
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) := inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : FirstCountableTopology SL(2, ℝ) := Topology.IsInducing.firstCountableTopology (f := (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ)) ⟨rfl⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hstep : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ε ≤ dist (u m • z) z := hfreq
  choose next hnext_ge hnext_dist using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ (fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hnext_ge (φ k + 1)))
  have hφ_dist : ∀ k : ℕ, ε ≤ dist (u (φ k) • z) z := by
    intro k
    cases k with
    | zero => exact hnext_dist 0
    | succ k => exact hnext_dist (φ k + 1)
  have huφ : Filter.Tendsto (fun k => hypGroupDist (u (φ k)) 1) Filter.atTop (nhds 0) :=
    hu.comp hφ_strict.tendsto_atTop
  rw [Metric.tendsto_atTop] at huφ
  obtain ⟨K₀, hK₀⟩ := huφ 1 one_pos
  have hmem : ∀ k : ℕ,
      u (φ (k + K₀)) ∈ {g : SL(2, ℝ) | dist (g • UpperHalfPlane.I) UpperHalfPlane.I ≤ 1} := by
    intro k
    have hlt := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hypGroupDist_nonneg _ _)] at hlt
    exact le_trans (dist_I_le_hypGroupDist _) hlt.le
  obtain ⟨g₀, _, ψ, hψ_strict, hψ_lim⟩ := (isCompact_dispBall 1).tendsto_subseq hmem
  have hg₀_zero : hypGroupDist g₀ 1 = 0 := by
    have h1 : Filter.Tendsto (fun j => hypGroupDist (u (φ (ψ j + K₀))) 1) Filter.atTop
        (nhds (hypGroupDist g₀ 1)) :=
      (continuous_hypGroupDist_left 1).continuousAt.tendsto.comp hψ_lim
    have h2 : Filter.Tendsto (fun j => hypGroupDist (u (φ (ψ j + K₀))) 1) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun j => φ (ψ j + K₀)) Filter.atTop Filter.atTop :=
        hφ_strict.tendsto_atTop.comp
          ((Filter.tendsto_add_atTop_nat K₀).comp hψ_strict.tendsto_atTop)
      exact hu.comp hshift
    exact tendsto_nhds_unique h1 h2
  have hsmul_lim : Filter.Tendsto (fun j => u (φ (ψ j + K₀)) • z) Filter.atTop (nhds z) := by
    have hcont : Continuous (fun g : SL(2, ℝ) => g • z) := continuous_id.smul continuous_const
    have h := hcont.continuousAt.tendsto.comp hψ_lim
    rwa [smul_eq_self_of_hypGroupDist_eq_zero hg₀_zero z] at h
  rw [Metric.tendsto_atTop] at hsmul_lim
  obtain ⟨J, hJ⟩ := hsmul_lim ε hε
  linarith [hJ J le_rfl, hφ_dist (ψ J + K₀)]

private lemma conj_hypGroupDist_small (g₀ : SL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : SL(2, ℝ), hypGroupDist h 1 < δ →
      hypGroupDist (g₀ * h * g₀⁻¹) 1 < ε := by
  by_contra hnot
  push Not at hnot
  have hchoose : ∀ n : ℕ, ∃ h : SL(2, ℝ),
      hypGroupDist h 1 < 1 / ((n : ℝ) + 1) ∧ ε ≤ hypGroupDist (g₀ * h * g₀⁻¹) 1 := by
    intro n
    exact hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu_lt hu_ge using hchoose
  have hu_lim : Filter.Tendsto (fun n => hypGroupDist (u n) 1) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => hypGroupDist_nonneg (u n) 1) (fun n => (hu_lt n).le) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim1 : Filter.Tendsto (fun n => dist (u n • (g₀⁻¹ • UpperHalfPlane.I)) (g₀⁻¹ • UpperHalfPlane.I))
      Filter.atTop (nhds 0) := by
    have h := tendsto_smul_of_hypGroupDist_tendsto_zero hu_lim (g₀⁻¹ • UpperHalfPlane.I)
    simpa [dist_self] using h.dist (tendsto_const_nhds (x := g₀⁻¹ • UpperHalfPlane.I))
  have hlim2 : Filter.Tendsto (fun n => dist (u n • (g₀⁻¹ • hypRef2)) (g₀⁻¹ • hypRef2))
      Filter.atTop (nhds 0) := by
    have h := tendsto_smul_of_hypGroupDist_tendsto_zero hu_lim (g₀⁻¹ • hypRef2)
    simpa [dist_self] using h.dist (tendsto_const_nhds (x := g₀⁻¹ • hypRef2))
  have hsum_lim : Filter.Tendsto (fun n => hypGroupDist (g₀ * u n * g₀⁻¹) 1) Filter.atTop (nhds 0) := by
    have heq : ∀ n : ℕ, hypGroupDist (g₀ * u n * g₀⁻¹) 1 =
        dist (u n • (g₀⁻¹ • UpperHalfPlane.I)) (g₀⁻¹ • UpperHalfPlane.I) +
        dist (u n • (g₀⁻¹ • hypRef2)) (g₀⁻¹ • hypRef2) := by
      intro n
      unfold hypGroupDist
      simp only [one_smul, mul_smul]
      congr 1
      · rw [← dist_smul g₀⁻¹ (g₀ • u n • g₀⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I, inv_smul_smul]
      · rw [← dist_smul g₀⁻¹ (g₀ • u n • g₀⁻¹ • hypRef2) hypRef2, inv_smul_smul]
    simp_rw [heq]
    simpa using hlim1.add hlim2
  rw [Metric.tendsto_atTop] at hsum_lim
  obtain ⟨N, hN⟩ := hsum_lim ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hypGroupDist_nonneg _ _)] at hlt
  linarith [hu_ge N]

/-! ### 3. Metric Space Axioms for `tilingDist` -/

private def tilingDistSet {Λ : Type} (T₁ T₂ : HypPattern Λ) : Set ℝ :=
  {(1 : ℝ)} ∪ {ε : ℝ | 0 < ε ∧ ε < 1 ∧ ∃ g : SL(2, ℝ),
    hypGroupDist g 1 < ε ∧
    (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
      ∀ l : Λ, (z, l) ∈ (actPattern g T₁).val ↔ (z, l) ∈ T₂.val) ∧
    (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
      ∀ l : Λ, (z, l) ∈ (actPattern g⁻¹ T₂).val ↔ (z, l) ∈ T₁.val)}

private lemma tilingDistSet_bddBelow {Λ : Type} (T₁ T₂ : HypPattern Λ) :
    BddBelow (tilingDistSet T₁ T₂) := by
  refine ⟨0, ?_⟩
  rintro ε (rfl | ⟨hpos, _, _⟩)
  · norm_num
  · exact hpos.le

private lemma tilingDistSet_nonempty {Λ : Type} (T₁ T₂ : HypPattern Λ) :
    (tilingDistSet T₁ T₂).Nonempty :=
  ⟨1, Or.inl rfl⟩

private lemma tilingDist_nonneg {Λ : Type} (T₁ T₂ : HypPattern Λ) :
    0 ≤ tilingDist T₁ T₂ :=
  le_csInf (tilingDistSet_nonempty T₁ T₂) (fun ε hε => by
    rcases hε with rfl | ⟨hpos, _, _⟩
    · norm_num
    · exact hpos.le)

private lemma tilingDist_le_one {Λ : Type} (T₁ T₂ : HypPattern Λ) :
    tilingDist T₁ T₂ ≤ 1 :=
  csInf_le (tilingDistSet_bddBelow T₁ T₂) (Or.inl rfl)

private lemma tilingDist_le_of_witness {Λ : Type} {T₁ T₂ : HypPattern Λ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (g : SL(2, ℝ)) (hg : hypGroupDist g 1 < ε)
    (h1 : ∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
      ∀ l : Λ, (z, l) ∈ (actPattern g T₁).val ↔ (z, l) ∈ T₂.val)
    (h2 : ∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
      ∀ l : Λ, (z, l) ∈ (actPattern g⁻¹ T₂).val ↔ (z, l) ∈ T₁.val) :
    tilingDist T₁ T₂ ≤ ε :=
  csInf_le (tilingDistSet_bddBelow T₁ T₂) (Or.inr ⟨hε0, hε1, g, hg, h1, h2⟩)

private lemma exists_witness_of_tilingDist_lt {Λ : Type} {T₁ T₂ : HypPattern Λ} {δ : ℝ}
    (hδ1 : δ ≤ 1) (hlt : tilingDist T₁ T₂ < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ g : SL(2, ℝ),
      hypGroupDist g 1 < ε ∧
      (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
        ∀ l : Λ, (z, l) ∈ (actPattern g T₁).val ↔ (z, l) ∈ T₂.val) ∧
      (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
        ∀ l : Λ, (z, l) ∈ (actPattern g⁻¹ T₂).val ↔ (z, l) ∈ T₁.val) := by
  obtain ⟨ε, hε_mem, hε_lt⟩ := exists_lt_of_csInf_lt (tilingDistSet_nonempty T₁ T₂) hlt
  rcases hε_mem with rfl | ⟨hε0, _, g, hg, h1, h2⟩
  · linarith
  · exact ⟨ε, hε0, hε_lt, g, hg, h1, h2⟩

private lemma tilingDist_self {Λ : Type} (T : HypPattern Λ) :
    tilingDist T T = 0 := by
  refine le_antisymm ?_ (tilingDist_nonneg T T)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  rw [zero_add]
  let η : ℝ := min ε (1 / 2)
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hle : tilingDist T T ≤ η :=
    tilingDist_le_of_witness hη0 hη1 1 (by rw [hypGroupDist_self]; exact hη0)
      (fun z _ l => by simp [actPattern_one])
      (fun z _ l => by simp [actPattern_one])
  exact le_trans hle (min_le_left _ _)

private lemma tilingDist_comm {Λ : Type} (T₁ T₂ : HypPattern Λ) :
    tilingDist T₁ T₂ = tilingDist T₂ T₁ := by
  have hset : tilingDistSet T₁ T₂ = tilingDistSet T₂ T₁ := by
    ext ε
    simp only [tilingDistSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor <;> rintro (rfl | ⟨h0, h1, g, hg, ha, hb⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨h0, h1, g⁻¹, ?_, hb, ?_⟩
      · rwa [hypGroupDist_inv_one]
      · simpa using ha
    · exact Or.inl rfl
    · refine Or.inr ⟨h0, h1, g⁻¹, ?_, hb, ?_⟩
      · rwa [hypGroupDist_inv_one]
      · simpa using ha
  exact congrArg sInf hset

private lemma inv_add_lt_inv_sub {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h2 : 0 < ε₂) (hsum : ε₁ + ε₂ < 1) :
    1 / (ε₁ + ε₂) + ε₂ < 1 / ε₁ := by
  have hprod : ε₁ * (ε₁ + ε₂) < 1 := by nlinarith
  have hpos : 0 < ε₁ * (ε₁ + ε₂) := by positivity
  have hdiff : 1 / ε₁ - 1 / (ε₁ + ε₂) = ε₂ / (ε₁ * (ε₁ + ε₂)) := by
    field_simp [h1.ne', (add_pos h1 h2).ne']
    ring
  have hgt : ε₂ < ε₂ / (ε₁ * (ε₁ + ε₂)) := by
    rw [lt_div_iff₀ hpos]
    nlinarith
  linarith

private lemma tilingDist_triangle {Λ : Type} (T₁ T₂ T₃ : HypPattern Λ) :
    tilingDist T₁ T₃ ≤ tilingDist T₁ T₂ + tilingDist T₂ T₃ := by
  by_cases hge : 1 ≤ tilingDist T₁ T₂ + tilingDist T₂ T₃
  · exact le_trans (tilingDist_le_one T₁ T₃) hge
  push Not at hge
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  set δ : ℝ := min (η / 2) ((1 - (tilingDist T₁ T₂ + tilingDist T₂ T₃)) / 3)
  have hδpos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ1 : tilingDist T₁ T₂ + δ ≤ 1 := by
    have : δ ≤ (1 - (tilingDist T₁ T₂ + tilingDist T₂ T₃)) / 3 := min_le_right _ _
    linarith [tilingDist_nonneg T₂ T₃]
  have hδ2 : tilingDist T₂ T₃ + δ ≤ 1 := by
    have : δ ≤ (1 - (tilingDist T₁ T₂ + tilingDist T₂ T₃)) / 3 := min_le_right _ _
    linarith [tilingDist_nonneg T₁ T₂]
  obtain ⟨ε₁, hε₁0, hε₁_lt, g₁, hg₁, ha₁, hb₁⟩ :=
    exists_witness_of_tilingDist_lt (T₁ := T₁) (T₂ := T₂) hδ1 (by linarith)
  obtain ⟨ε₂, hε₂0, hε₂_lt, g₂, hg₂, ha₂, hb₂⟩ :=
    exists_witness_of_tilingDist_lt (T₁ := T₂) (T₂ := T₃) hδ2 (by linarith)
  have hsum1 : ε₁ + ε₂ < 1 := by
    have : δ ≤ (1 - (tilingDist T₁ T₂ + tilingDist T₂ T₃)) / 3 := min_le_right _ _
    linarith
  have hle : tilingDist T₁ T₃ ≤ ε₁ + ε₂ := by
    refine tilingDist_le_of_witness (add_pos hε₁0 hε₂0) hsum1 (g₂ * g₁) ?_ ?_ ?_
    · calc hypGroupDist (g₂ * g₁) 1
          ≤ hypGroupDist (g₂ * g₁) g₂ + hypGroupDist g₂ 1 := hypGroupDist_triangle _ _ _
        _ = hypGroupDist g₁ 1 + hypGroupDist g₂ 1 := by
            rw [show hypGroupDist (g₂ * g₁) g₂ = hypGroupDist (g₂ * g₁) (g₂ * 1) by simp,
              hypGroupDist_mul_left]
        _ < ε₁ + ε₂ := add_lt_add hg₁ hg₂
    · intro z hz l
      have hz2 : dist z UpperHalfPlane.I < 1 / ε₂ := by
        have hlt : 1 / (ε₁ + ε₂) < 1 / ε₂ :=
          one_div_lt_one_div_of_lt hε₂0 (by linarith)
        exact lt_trans hz hlt
      have hz1 : dist (g₂⁻¹ • z) UpperHalfPlane.I < 1 / ε₁ := by
        have htri : dist (g₂⁻¹ • z) UpperHalfPlane.I ≤
            dist (g₂⁻¹ • z) (g₂⁻¹ • UpperHalfPlane.I) + dist (g₂⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I :=
          dist_triangle _ _ _
        rw [dist_smul, dist_inv_smul_I] at htri
        have hgd : dist (g₂ • UpperHalfPlane.I) UpperHalfPlane.I < ε₂ :=
          lt_of_le_of_lt (dist_I_le_hypGroupDist g₂) hg₂
        have hbound := inv_add_lt_inv_sub hε₁0 hε₂0 hsum1
        linarith
      rw [actPattern_mul, mem_actPattern_iff, ha₁ (g₂⁻¹ • z) hz1 l, ← mem_actPattern_iff,
        ha₂ z hz2 l]
    · intro z hz l
      have hz1 : dist z UpperHalfPlane.I < 1 / ε₁ := by
        have hlt : 1 / (ε₁ + ε₂) < 1 / ε₁ :=
          one_div_lt_one_div_of_lt hε₁0 (by linarith)
        exact lt_trans hz hlt
      have hz2 : dist (g₁ • z) UpperHalfPlane.I < 1 / ε₂ := by
        have htri : dist (g₁ • z) UpperHalfPlane.I ≤
            dist (g₁ • z) (g₁ • UpperHalfPlane.I) + dist (g₁ • UpperHalfPlane.I) UpperHalfPlane.I :=
          dist_triangle _ _ _
        rw [dist_smul] at htri
        have hgd : dist (g₁ • UpperHalfPlane.I) UpperHalfPlane.I < ε₁ :=
          lt_of_le_of_lt (dist_I_le_hypGroupDist g₁) hg₁
        have hbound := inv_add_lt_inv_sub hε₂0 hε₁0 (by linarith)
        rw [add_comm ε₂ ε₁] at hbound
        linarith
      rw [mul_inv_rev, actPattern_mul, mem_actPattern_iff, inv_inv, hb₂ (g₁ • z) hz2 l]
      have hrewrite : (g₁ • z, l) ∈ T₂.val ↔ (z, l) ∈ (actPattern g₁⁻¹ T₂).val := by
        rw [mem_actPattern_iff, inv_inv]
      rw [hrewrite, hb₁ z hz1 l]
  have hδle : δ ≤ η / 2 := min_le_left _ _
  linarith

private lemma subset_of_tilingDist_eq_zero {Λ : Type} {T₁ T₂ : HypPattern Λ}
    (hzero : tilingDist T₁ T₂ = 0) :
    T₁.val ⊆ T₂.val := by
  rintro ⟨z, l⟩ hzl
  have hchoose : ∀ n : ℕ, ∃ g : SL(2, ℝ),
      hypGroupDist g 1 < 1 / ((n : ℝ) + 2) ∧
      (∀ w : UpperHalfPlane, dist w UpperHalfPlane.I < (n : ℝ) + 2 →
        ∀ l' : Λ, (w, l') ∈ (actPattern g⁻¹ T₂).val ↔ (w, l') ∈ T₁.val) := by
    intro n
    have hlt : tilingDist T₁ T₂ < 1 / ((n : ℝ) + 2) := by rw [hzero]; positivity
    have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    obtain ⟨ε, hε0, hε_lt, g, hg, _, hb⟩ := exists_witness_of_tilingDist_lt hle1 hlt
    refine ⟨g, lt_trans hg hε_lt, fun w hw l' => hb w ?_ l'⟩
    have hinv : (n : ℝ) + 2 < 1 / ε := by
      rw [lt_div_iff₀ hε0]
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mp hε_lt
      linarith
    exact lt_trans hw hinv
  choose u hu_dist hu_agree using hchoose
  have hu_lim : Filter.Tendsto (fun n => hypGroupDist (u n) 1) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => hypGroupDist_nonneg (u n) 1) (fun n => (hu_dist n).le) ?_
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (h.comp (Filter.tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hpt_lim : Filter.Tendsto (fun n => u n • z) Filter.atTop (nhds z) :=
    tendsto_smul_of_hypGroupDist_tendsto_zero hu_lim z
  obtain ⟨N, hN⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
  have hev : ∀ n : ℕ, N ≤ n → u n • z ∈ {w : UpperHalfPlane | (w, l) ∈ T₂.val} := by
    intro n hn
    have hz_lt : dist z UpperHalfPlane.I < (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hiff := (hu_agree n z hz_lt l).mpr hzl
    simpa [actPattern] using hiff
  exact (T₂.isClosed_slice l).mem_of_tendsto hpt_lim (Filter.eventually_atTop.mpr ⟨N, hev⟩)

private lemma eq_of_tilingDist_eq_zero {Λ : Type} {T₁ T₂ : HypPattern Λ}
    (hzero : tilingDist T₁ T₂ = 0) :
    T₁ = T₂ := by
  cases T₁; cases T₂
  congr 1
  exact Set.Subset.antisymm (subset_of_tilingDist_eq_zero hzero)
    (subset_of_tilingDist_eq_zero (by rwa [tilingDist_comm]))

private noncomputable abbrev tilingMetricSpace (Λ : Type) : MetricSpace (HypPattern Λ) where
  dist := tilingDist
  dist_self := tilingDist_self
  dist_comm := tilingDist_comm
  dist_triangle := tilingDist_triangle
  eq_of_dist_eq_zero := eq_of_tilingDist_eq_zero

/-! ### 4. Completeness of `tilingMetricSpace Λ` -/

private lemma completeSpace_tilingMetricSpace (Λ : Type) :
    @CompleteSpace (HypPattern Λ) (tilingMetricSpace Λ).toUniformSpace := by
  let : MetricSpace (HypPattern Λ) := tilingMetricSpace Λ
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) := inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : FirstCountableTopology SL(2, ℝ) := Topology.IsInducing.firstCountableTopology (f := (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ)) ⟨rfl⟩
  refine Metric.complete_of_cauchySeq_tendsto (fun T hT => ?_)
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      tilingDist (T m) (T n) < (1 / 2 : ℝ) ^ (k + 3) := by
    intro k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hT ((1 / 2 : ℝ) ^ (k + 3)) (by positivity)
    exact ⟨N, fun m n hm hn => hN m hm n hn⟩
  choose N hN using hstep
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ (fun k => lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _))
  have hφ_ge : ∀ k : ℕ, N k ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let u : ℕ → HypPattern Λ := fun k => T (φ k)
  have hu_step : ∀ k : ℕ, ∃ g : SL(2, ℝ),
      hypGroupDist g 1 < (1 / 2 : ℝ) ^ (k + 3) ∧
      (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < (2 : ℝ) ^ (k + 3) →
        ∀ l : Λ, (z, l) ∈ (actPattern g (u k)).val ↔ (z, l) ∈ (u (k + 1)).val) := by
    intro k
    have hlt : tilingDist (u k) (u (k + 1)) < (1 / 2 : ℝ) ^ (k + 3) :=
      hN k (φ k) (φ (k + 1)) (hφ_ge k) (le_trans (hφ_ge k) (hφ_strict.monotone (Nat.le_succ k)))
    have hle1 : (1 / 2 : ℝ) ^ (k + 3) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨ε, hε0, hε_lt, g, hg, ha, _⟩ := exists_witness_of_tilingDist_lt hle1 hlt
    refine ⟨g, lt_trans hg hε_lt, fun z hz l => ha z ?_ l⟩
    have hinv : (2 : ℝ) ^ (k + 3) < 1 / ε := by
      rw [lt_div_iff₀ hε0]
      have h1 : (2 : ℝ) ^ (k + 3) * (1 / 2 : ℝ) ^ (k + 3) = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 3)]
    exact lt_trans hz hinv
  choose g hg_dist hg_agree using hu_step
  let q : ℕ → SL(2, ℝ) := Nat.rec 1 (fun k prev => prev * (g k)⁻¹)
  have hq_step : ∀ k : ℕ, hypGroupDist (q k) (q (k + 1)) < (1 / 2 : ℝ) ^ (k + 3) := by
    intro k
    change hypGroupDist (q k) (q k * (g k)⁻¹) < (1 / 2 : ℝ) ^ (k + 3)
    conv_lhs => arg 1; rw [show q k = q k * 1 from (mul_one (q k)).symm]
    rw [hypGroupDist_mul_left, hypGroupDist_comm, hypGroupDist_inv_one]
    exact hg_dist k
  have hq_tail : ∀ k d : ℕ, hypGroupDist (q k) (q (k + d)) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    intro k d
    have hsum : ∀ m : ℕ, hypGroupDist (q k) (q (k + m)) ≤
        (1 / 2 : ℝ) ^ (k + 2) - (1 / 2 : ℝ) ^ (k + m + 2) := by
      intro m
      induction m with
      | zero => simp [hypGroupDist_self]
      | succ m ih =>
        have htri := hypGroupDist_triangle (q k) (q (k + m)) (q (k + m + 1))
        have hst := hq_step (k + m)
        have hpow : (1 / 2 : ℝ) ^ (k + m + 2) =
            (1 / 2 : ℝ) ^ (k + m + 1 + 2) + (1 / 2 : ℝ) ^ (k + m + 3) := by
          rw [show k + m + 1 + 2 = k + m + 3 by omega, pow_succ]; ring
        rw [show k + (m + 1) = k + m + 1 by omega]
        linarith
    linarith [hsum d, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + d + 2)]
  have hq_bd : ∀ k : ℕ, dist (q k • UpperHalfPlane.I) UpperHalfPlane.I ≤ 1 := by
    intro k
    have h0 := hq_tail 0 k
    rw [zero_add, hypGroupDist_comm] at h0
    change hypGroupDist (q k) 1 ≤ (1 / 2 : ℝ) ^ 2 at h0
    have h1 := dist_I_le_hypGroupDist (q k)
    linarith [show (1 / 2 : ℝ) ^ 2 ≤ 1 by norm_num]
  obtain ⟨q_inf, _, ψ, hψ_strict, hψ_lim⟩ := (isCompact_dispBall 1).tendsto_subseq hq_bd
  have hq_lim : Filter.Tendsto (fun k => hypGroupDist (q k) q_inf) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_lim : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) Filter.atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      exact h.comp (Filter.tendsto_add_atTop_nat 2)
    rw [Metric.tendsto_atTop] at hpow_lim
    obtain ⟨K₁, hK₁⟩ := hpow_lim (ε / 2) (by positivity)
    have hψ_dist : Filter.Tendsto (fun j => hypGroupDist (q (ψ j)) q_inf) Filter.atTop (nhds 0) := by
      have h := (continuous_hypGroupDist_left q_inf).continuousAt.tendsto.comp hψ_lim
      rwa [hypGroupDist_self] at h
    rw [Metric.tendsto_atTop] at hψ_dist
    obtain ⟨J, hJ⟩ := hψ_dist (ε / 2) (by positivity)
    refine ⟨K₁, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hypGroupDist_nonneg _ _)]
    let j := max J k
    have hkj : k ≤ ψ j := le_trans (le_max_right J k) (hψ_strict.id_le j)
    have htri := hypGroupDist_triangle (q k) (q (ψ j)) q_inf
    have h1 : hypGroupDist (q k) (q (ψ j)) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      have heq : ψ j = k + (ψ j - k) := (Nat.add_sub_of_le hkj).symm
      rw [heq]
      exact hq_tail k (ψ j - k)
    have h2 := hK₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have h3 := hJ j (le_max_left J k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hypGroupDist_nonneg _ _)] at h3
    linarith
  let S : ℕ → HypPattern Λ := fun k => actPattern (q k) (u k)
  have hS_step : ∀ k : ℕ, ∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) →
      ∀ l : Λ, (z, l) ∈ (S k).val ↔ (z, l) ∈ (S (k + 1)).val := by
    intro k z hz l
    set w : UpperHalfPlane := g k • ((q k)⁻¹ • z)
    have hw_lt : dist w UpperHalfPlane.I < (2 : ℝ) ^ (k + 3) := by
      have h1 : dist w UpperHalfPlane.I ≤
          dist (g k • ((q k)⁻¹ • z)) (g k • UpperHalfPlane.I) + dist (g k • UpperHalfPlane.I) UpperHalfPlane.I :=
        dist_triangle _ _ _
      rw [dist_smul] at h1
      have h2 : dist ((q k)⁻¹ • z) UpperHalfPlane.I ≤
          dist ((q k)⁻¹ • z) ((q k)⁻¹ • UpperHalfPlane.I) + dist ((q k)⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I :=
        dist_triangle _ _ _
      rw [dist_smul, dist_inv_smul_I] at h2
      have hgk : dist (g k • UpperHalfPlane.I) UpperHalfPlane.I < 1 := by
        have := lt_of_le_of_lt (dist_I_le_hypGroupDist (g k)) (hg_dist k)
        have hle1 : (1 / 2 : ℝ) ^ (k + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hpow : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) + (2 : ℝ) ^ (k + 2) := by
        rw [pow_succ]; ring
      have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      linarith [hq_bd k]
    have hiff := hg_agree k w hw_lt l
    simp only [S, mem_actPattern_iff] at hiff ⊢
    have hq_succ : (q (k + 1))⁻¹ • z = w := by
      change (q k * (g k)⁻¹)⁻¹ • z = g k • ((q k)⁻¹ • z)
      rw [mul_inv_rev, inv_inv, mul_smul]
    rw [hq_succ]
    simpa [w] using hiff
  have hS_stable : ∀ k m : ℕ, k ≤ m → ∀ z : UpperHalfPlane,
      dist z UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) →
      ∀ l : Λ, (z, l) ∈ (S k).val ↔ (z, l) ∈ (S m).val := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0; intro _ _ _; exact Iff.rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · intro _ _ _; exact Iff.rfl
      · intro z hz l
        have hkm' : k ≤ m := Nat.le_of_lt_succ hlt
        have hz' : dist z UpperHalfPlane.I < (2 : ℝ) ^ (m + 2) :=
          lt_of_lt_of_le hz (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hkm' 2))
        exact (ih hkm' z hz l).trans (hS_step m z hz' l)
  let S_inf : HypPattern Λ :=
    { val := {p : UpperHalfPlane × Λ | ∃ k : ℕ, dist p.1 UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) ∧ p ∈ (S k).val}
      isClosed_slice := fun l => by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and] at hz
        obtain ⟨k, hk⟩ := exists_nat_gt (dist z UpperHalfPlane.I + 1)
        have hpow_gt : dist z UpperHalfPlane.I + 1 < (2 : ℝ) ^ (k + 2) := by
          have h2 : (k : ℝ) < (2 : ℝ) ^ (k + 2) := by
            have hnat : k < 2 ^ (k + 2) :=
              lt_trans (Nat.lt_two_pow_self (n := k))
                (Nat.pow_lt_pow_right (by norm_num) (by omega))
            exact_mod_cast hnat
          linarith
        have hnotSk : z ∉ {w : UpperHalfPlane | (w, l) ∈ (S k).val} :=
          fun hmem => hz k (by linarith) hmem
        have hopenSk : IsOpen ({w : UpperHalfPlane | (w, l) ∈ (S k).val}ᶜ) :=
          (S k).isClosed_slice l |>.isOpen_compl
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenSk z hnotSk
        refine ⟨min r 1, lt_min hr_pos one_pos, fun w hw => ?_⟩
        simp only [Metric.mem_ball] at hw
        have hwr : w ∈ Metric.ball z r := lt_of_lt_of_le hw (min_le_left _ _)
        have hw1 : dist w z < 1 := lt_of_lt_of_le hw (min_le_right _ _)
        have hw_lt : dist w UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) := by
          linarith [dist_triangle w z UpperHalfPlane.I]
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
        intro m hwm hmem_m
        have hmem_k : (w, l) ∈ (S k).val := by
          rcases le_total k m with hkm | hmk
          · exact (hS_stable k m hkm w hw_lt l).mpr hmem_m
          · exact (hS_stable m k hmk w hwm l).mp hmem_m
        exact hr_sub hwr hmem_k }
  have hS_inf_agree : ∀ k : ℕ, ∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) →
      ∀ l : Λ, (z, l) ∈ (S k).val ↔ (z, l) ∈ S_inf.val := by
    intro k z hz l
    constructor
    · intro h; exact ⟨k, hz, h⟩
    · rintro ⟨m, hzm, hm⟩
      rcases le_total k m with hkm | hmk
      · exact (hS_stable k m hkm z hz l).mpr hm
      · exact (hS_stable m k hmk z hzm l).mp hm
  let T_inf : HypPattern Λ := actPattern q_inf⁻¹ S_inf
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds T_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    rw [Metric.tendsto_atTop] at hq_lim
    obtain ⟨K₁, hK₁⟩ := hq_lim η hη0
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / η + dist (q_inf • UpperHalfPlane.I) UpperHalfPlane.I + 2)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hq_lt : hypGroupDist (q k) q_inf < η := by
      have h := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hypGroupDist_nonneg _ _)] at h
    have hpow_gt : 1 / η + dist (q_inf • UpperHalfPlane.I) UpperHalfPlane.I + 2 < (2 : ℝ) ^ (k + 2) := by
      have hk2 : (K₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right K₁ K₂) hk
      have h2 : (k : ℝ) < (2 : ℝ) ^ (k + 2) := by
        have hnat : k < 2 ^ (k + 2) :=
          lt_trans (Nat.lt_two_pow_self (n := k))
            (Nat.pow_lt_pow_right (by norm_num) (by omega))
        exact_mod_cast hnat
      linarith
    have hle : tilingDist (u k) T_inf ≤ η := by
      refine tilingDist_le_of_witness hη0 hη1 (q_inf⁻¹ * q k) ?_ ?_ ?_
      · rw [show (1 : SL(2, ℝ)) = q_inf⁻¹ * q_inf from (inv_mul_cancel q_inf).symm,
          hypGroupDist_mul_left]
        exact hq_lt
      · intro z hz l
        have hqz : dist (q_inf • z) UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) := by
          have htri := dist_triangle (q_inf • z) (q_inf • UpperHalfPlane.I) UpperHalfPlane.I
          rw [dist_smul] at htri
          linarith
        rw [actPattern_mul]
        change (z, l) ∈ (actPattern q_inf⁻¹ (S k)).val ↔ (z, l) ∈ (actPattern q_inf⁻¹ S_inf).val
        simp only [mem_actPattern_iff, inv_inv]
        exact hS_inf_agree k (q_inf • z) hqz l
      · intro z hz l
        have hqz : dist (q k • z) UpperHalfPlane.I < (2 : ℝ) ^ (k + 2) := by
          have htri := dist_triangle (q k • z) (q k • UpperHalfPlane.I) UpperHalfPlane.I
          rw [dist_smul] at htri
          linarith [hq_bd k, dist_nonneg (x := q_inf • UpperHalfPlane.I) (y := UpperHalfPlane.I)]
        have hact : actPattern (q_inf⁻¹ * q k)⁻¹ T_inf = actPattern (q k)⁻¹ S_inf := by
          simp only [T_inf, mul_inv_rev, inv_inv, ← actPattern_mul, mul_assoc, mul_inv_cancel, mul_one]
        rw [hact, mem_actPattern_iff, inv_inv, ← hS_inf_agree k (q k • z) hqz l]
        simp [S, mem_actPattern_iff]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  exact ⟨T_inf, tendsto_nhds_of_cauchySeq_of_subseq hT hφ_strict.tendsto_atTop hu_lim⟩

/-! ### 5. Rudolph Compactness for Closed FLC Tiling Spaces and Hulls -/

private lemma totallyBounded_of_hasFLC {Λ : Type} {X : Set (HypPattern Λ)}
    (hFLC : HasFLC X) :
    @TotallyBounded (HypPattern Λ) (tilingMetricSpace Λ).toUniformSpace X := by
  classical
  let : MetricSpace (HypPattern Λ) := tilingMetricSpace Λ
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  rcases hFLC with ⟨R₀, hR₀, hpatches⟩
  let R : ℝ := 1 / η + R₀ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨F, hF_fin, hF_cov⟩ := hpatches R hR_pos
  let K : Set SL(2, ℝ) := {h : SL(2, ℝ) | dist (h • UpperHalfPlane.I) UpperHalfPlane.I ≤ R₀}
  have hK_comp : IsCompact K := isCompact_dispBall R₀
  have hK_cov : K ⊆ ⋃ h₀ ∈ K, {h : SL(2, ℝ) | hypGroupDist h h₀ < η / 2} := by
    intro h hh
    refine Set.mem_biUnion hh ?_
    change hypGroupDist h h < η / 2
    rw [hypGroupDist_self]
    positivity
  have hU_open : ∀ h₀ ∈ K, IsOpen {h : SL(2, ℝ) | hypGroupDist h h₀ < η / 2} := fun h₀ _ =>
    isOpen_lt (continuous_hypGroupDist_left h₀) continuous_const
  obtain ⟨H_fin, _, hH_fin, hH_cov⟩ := hK_comp.elim_finite_subcover_image hU_open hK_cov
  let cell (pair : SL(2, ℝ) × Set (UpperHalfPlane × Λ)) : Set (HypPattern Λ) :=
    {T ∈ X | ∃ h ∈ K, hypGroupDist h pair.1 < η / 2 ∧
      {p : UpperHalfPlane × Λ | p ∈ (actPattern h T).val ∧
        dist p.1 UpperHalfPlane.I < R} = pair.2}
  let active : Set (SL(2, ℝ) × Set (UpperHalfPlane × Λ)) :=
    {pair ∈ H_fin ×ˢ F | (cell pair).Nonempty}
  have hactive_fin : active.Finite := (hH_fin.prod hF_fin).subset (fun _ hp => hp.1)
  let rep : SL(2, ℝ) × Set (UpperHalfPlane × Λ) → HypPattern Λ := fun pair =>
    if hne : (cell pair).Nonempty then hne.choose else ⟨∅, fun _ => isClosed_empty⟩
  refine ⟨rep '' active, hactive_fin.image rep, ?_⟩
  intro T hT
  obtain ⟨h, hhK, hhF⟩ := hF_cov T hT
  obtain ⟨h₀, hh₀H, hh_near⟩ := Set.mem_iUnion₂.mp (hH_cov hhK)
  change hypGroupDist h h₀ < η / 2 at hh_near
  let P : Set (UpperHalfPlane × Λ) :=
    {p : UpperHalfPlane × Λ | p ∈ (actPattern h T).val ∧ dist p.1 UpperHalfPlane.I < R}
  have hT_cell : T ∈ cell (h₀, P) := ⟨hT, h, hhK, hh_near, rfl⟩
  have hne : (cell (h₀, P)).Nonempty := ⟨T, hT_cell⟩
  have hact_mem : (h₀, P) ∈ active := ⟨⟨hh₀H, hhF⟩, hne⟩
  refine Set.mem_iUnion₂.mpr ⟨rep (h₀, P), Set.mem_image_of_mem rep hact_mem, ?_⟩
  have hrep_cell : rep (h₀, P) ∈ cell (h₀, P) := by
    simp only [rep, dif_pos hne]
    exact hne.choose_spec
  rcases hrep_cell with ⟨_, h', hh'K, hh'_near, hP_eq⟩
  dsimp only at hh'_near hP_eq
  have hdist_le : tilingDist T (rep (h₀, P)) ≤ η := by
    refine tilingDist_le_of_witness hη0 hη1 (h'⁻¹ * h) ?_ ?_ ?_
    · rw [show (1 : SL(2, ℝ)) = h'⁻¹ * h' from (inv_mul_cancel h').symm, hypGroupDist_mul_left]
      have htri := hypGroupDist_triangle h h₀ h'
      rw [hypGroupDist_comm h₀ h'] at htri
      linarith
    · intro z hz l
      have hhz : dist (h' • z) UpperHalfPlane.I < R := by
        have htri := dist_triangle (h' • z) (h' • UpperHalfPlane.I) UpperHalfPlane.I
        rw [dist_smul] at htri
        have hh'R : dist (h' • UpperHalfPlane.I) UpperHalfPlane.I ≤ R₀ := hh'K
        linarith
      have hiff : (h' • z, l) ∈ {p : UpperHalfPlane × Λ | p ∈ (actPattern h' (rep (h₀, P))).val ∧
            dist p.1 UpperHalfPlane.I < R} ↔
          (h' • z, l) ∈ P := by rw [hP_eq]
      simp only [P, Set.mem_ofPred_eq, hhz, and_true] at hiff
      rw [actPattern_mul, mem_actPattern_iff, inv_inv, ← hiff, mem_actPattern_iff, inv_smul_smul]
    · intro z hz l
      have hhz : dist (h • z) UpperHalfPlane.I < R := by
        have htri := dist_triangle (h • z) (h • UpperHalfPlane.I) UpperHalfPlane.I
        rw [dist_smul] at htri
        have hhR : dist (h • UpperHalfPlane.I) UpperHalfPlane.I ≤ R₀ := hhK
        linarith
      have hiff : (h • z, l) ∈ {p : UpperHalfPlane × Λ | p ∈ (actPattern h' (rep (h₀, P))).val ∧
            dist p.1 UpperHalfPlane.I < R} ↔
          (h • z, l) ∈ P := by rw [hP_eq]
      simp only [P, Set.mem_ofPred_eq, hhz, and_true] at hiff
      rw [mul_inv_rev, inv_inv, actPattern_mul, mem_actPattern_iff, inv_inv, hiff,
        mem_actPattern_iff, inv_smul_smul]
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt hdist_le (lt_of_le_of_lt (min_le_left _ _) (by linarith))

private lemma isCompact_of_isClosed_hasFLC {Λ : Type} {X : Set (HypPattern Λ)}
    (hclosed : @IsClosed _ (tilingMetricSpace Λ).toUniformSpace.toTopologicalSpace X)
    (hFLC : HasFLC X) :
    @IsCompact _ (tilingMetricSpace Λ).toUniformSpace.toTopologicalSpace X := by
  let : MetricSpace (HypPattern Λ) := tilingMetricSpace Λ
  have : CompleteSpace (HypPattern Λ) := completeSpace_tilingMetricSpace Λ
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_of_hasFLC hFLC, hclosed.isComplete⟩

private lemma hasFLC_closure {Λ : Type} {X : Set (HypPattern Λ)} (hFLC : HasFLC X) :
    HasFLC (@closure _ (tilingMetricSpace Λ).toUniformSpace.toTopologicalSpace X) := by
  let : MetricSpace (HypPattern Λ) := tilingMetricSpace Λ
  rcases hFLC with ⟨R₀, hR₀, hpatches⟩
  refine ⟨R₀ + 1, by linarith, fun R hR => ?_⟩
  obtain ⟨F, hF_fin, hF_cov⟩ := hpatches R hR
  refine ⟨F, hF_fin, fun T_inf hT_inf => ?_⟩
  let δ : ℝ := min (1 / 2) (1 / (R + R₀ + 2))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨T, hTX, hT_lt⟩ := Metric.mem_closure_iff.mp hT_inf δ hδpos
  rw [dist_comm] at hT_lt
  obtain ⟨ε, hε0, hε_lt, g, hg, ha, _⟩ := exists_witness_of_tilingDist_lt hδ1 hT_lt
  obtain ⟨h, hhR₀, hhF⟩ := hF_cov T hTX
  refine ⟨h * g⁻¹, ?_, ?_⟩
  · have htri := dist_triangle (h • (g⁻¹ • UpperHalfPlane.I)) (h • UpperHalfPlane.I) UpperHalfPlane.I
    rw [dist_smul, dist_inv_smul_I] at htri
    rw [mul_smul]
    have hg1 : dist (g • UpperHalfPlane.I) UpperHalfPlane.I < 1 :=
      lt_of_le_of_lt (dist_I_le_hypGroupDist g) (lt_of_lt_of_le (lt_trans hg hε_lt) hδ1)
    linarith
  · have heq : {p : UpperHalfPlane × Λ | p ∈ (actPattern (h * g⁻¹) T_inf).val ∧
          dist p.1 UpperHalfPlane.I < R} =
        {p : UpperHalfPlane × Λ | p ∈ (actPattern h T).val ∧
          dist p.1 UpperHalfPlane.I < R} := by
      ext ⟨z, l⟩
      simp only [Set.mem_ofPred_eq]
      refine and_congr_left (fun hzR => ?_)
      have hdist_lt : dist (g • (h⁻¹ • z)) UpperHalfPlane.I < 1 / ε := by
        have h1 := dist_triangle (g • (h⁻¹ • z)) (g • UpperHalfPlane.I) UpperHalfPlane.I
        rw [dist_smul] at h1
        have h2 := dist_triangle (h⁻¹ • z) (h⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
        rw [dist_smul, dist_inv_smul_I] at h2
        have hg1 : dist (g • UpperHalfPlane.I) UpperHalfPlane.I < 1 :=
          lt_of_le_of_lt (dist_I_le_hypGroupDist g) (lt_of_lt_of_le (lt_trans hg hε_lt) hδ1)
        have hinv : R + R₀ + 2 < 1 / ε := by
          rw [lt_div_iff₀ hε0]
          have hε_le : ε < 1 / (R + R₀ + 2) := lt_of_lt_of_le hε_lt (min_le_right _ _)
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < R + R₀ + 2)).mp hε_le
          linarith
        linarith
      have hiff := ha (g • (h⁻¹ • z)) hdist_lt l
      simp only [mem_actPattern_iff, mul_inv_rev, inv_inv, mul_smul] at hiff ⊢
      rw [inv_smul_smul] at hiff
      exact hiff.symm
    rw [heq]
    exact hhF

/-! ### 6. Joint Continuity of the `SL(2, ℝ)` Action -/

private lemma continuous_actPattern (Λ : Type) :
    @Continuous (SL(2, ℝ) × HypPattern Λ) (HypPattern Λ)
      (@instTopologicalSpaceProd _ _ inferInstance (tilingMetricSpace Λ).toUniformSpace.toTopologicalSpace)
      (tilingMetricSpace Λ).toUniformSpace.toTopologicalSpace
      (fun p => actPattern p.1 p.2) := by
  let : MetricSpace (HypPattern Λ) := tilingMetricSpace Λ
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, T₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let η : ℝ := min (ε / 3) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcont_g : Continuous (fun g : SL(2, ℝ) => hypGroupDist (g₀ * g⁻¹) 1) :=
    (continuous_hypGroupDist_left 1).comp (continuous_const.mul continuous_inv)
  have hU_open : IsOpen {g : SL(2, ℝ) | hypGroupDist (g₀ * g⁻¹) 1 < η} :=
    isOpen_lt hcont_g continuous_const
  have hg₀_mem : g₀ ∈ {g : SL(2, ℝ) | hypGroupDist (g₀ * g⁻¹) 1 < η} := by
    simp [mul_inv_cancel, hypGroupDist_self, hη0]
  obtain ⟨δ₁, hδ₁pos, hconj⟩ := conj_hypGroupDist_small g₀ hη0
  let δ : ℝ := min δ₁ (min (1 / 2) (1 / (1 / η + dist (g₀ • UpperHalfPlane.I) UpperHalfPlane.I + 1)))
  have hδpos : 0 < δ := lt_min hδ₁pos (lt_min (by norm_num) (by positivity))
  have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
  have hprod_nhds : {g : SL(2, ℝ) | hypGroupDist (g₀ * g⁻¹) 1 < η} ×ˢ Metric.ball T₀ δ ∈
      nhds (g₀, T₀) :=
    prod_mem_nhds (hU_open.mem_nhds hg₀_mem) (Metric.ball_mem_nhds T₀ hδpos)
  refine Filter.mem_of_superset hprod_nhds ?_
  rintro ⟨g, T⟩ ⟨hg_mem, hT_mem⟩
  change tilingDist (actPattern g T) (actPattern g₀ T₀) < ε
  have hpart1 : tilingDist (actPattern g T) (actPattern g₀ T) ≤ η := by
    refine tilingDist_le_of_witness hη0 hη1 (g₀ * g⁻¹) hg_mem ?_ ?_
    · intro z _ l
      rw [← actPattern_mul, mul_assoc, inv_mul_cancel, mul_one]
    · intro z _ l
      rw [mul_inv_rev, inv_inv, ← actPattern_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hpart2 : tilingDist (actPattern g₀ T) (actPattern g₀ T₀) ≤ η := by
    rw [Metric.mem_ball] at hT_mem
    obtain ⟨δ', hδ'0, hδ'_lt, h, hh, ha, hb⟩ := exists_witness_of_tilingDist_lt hδ1 hT_mem
    have hh_δ₁ : hypGroupDist h 1 < δ₁ :=
      lt_of_lt_of_le (lt_trans hh hδ'_lt) (min_le_left _ _)
    have hconj_lt : hypGroupDist (g₀ * h * g₀⁻¹) 1 < η := hconj h hh_δ₁
    have hinv_gt : 1 / η + dist (g₀ • UpperHalfPlane.I) UpperHalfPlane.I + 1 < 1 / δ' := by
      rw [lt_div_iff₀ hδ'0]
      have hδ'_le : δ' < 1 / (1 / η + dist (g₀ • UpperHalfPlane.I) UpperHalfPlane.I + 1) :=
        lt_of_lt_of_le hδ'_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      have hmul := (lt_div_iff₀ (by positivity :
        (0 : ℝ) < 1 / η + dist (g₀ • UpperHalfPlane.I) UpperHalfPlane.I + 1)).mp hδ'_le
      linarith
    refine tilingDist_le_of_witness hη0 hη1 (g₀ * h * g₀⁻¹) hconj_lt ?_ ?_
    · intro z hz l
      have hgz : dist (g₀⁻¹ • z) UpperHalfPlane.I < 1 / δ' := by
        have htri := dist_triangle (g₀⁻¹ • z) (g₀⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
        rw [dist_smul, dist_inv_smul_I] at htri
        linarith
      rw [← actPattern_mul, mul_assoc (g₀ * h) g₀⁻¹ g₀, inv_mul_cancel, mul_one,
        actPattern_mul, mem_actPattern_iff, mem_actPattern_iff]
      exact ha (g₀⁻¹ • z) hgz l
    · intro z hz l
      have hgz : dist (g₀⁻¹ • z) UpperHalfPlane.I < 1 / δ' := by
        have htri := dist_triangle (g₀⁻¹ • z) (g₀⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
        rw [dist_smul, dist_inv_smul_I] at htri
        linarith
      have hinv_conj : (g₀ * h * g₀⁻¹)⁻¹ = g₀ * h⁻¹ * g₀⁻¹ := by group
      rw [hinv_conj, ← actPattern_mul, mul_assoc (g₀ * h⁻¹) g₀⁻¹ g₀, inv_mul_cancel, mul_one,
        actPattern_mul, mem_actPattern_iff, mem_actPattern_iff]
      exact hb (g₀⁻¹ • z) hgz l
  have htri := tilingDist_triangle (actPattern g T) (actPattern g₀ T) (actPattern g₀ T₀)
  have hηle : η ≤ ε / 3 := min_le_left _ _
  linarith

/-! ### 7. Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_62934.main := by
  intro Λ
  refine ⟨tilingMetricSpace Λ, fun _ _ => rfl, completeSpace_tilingMetricSpace Λ, ?_, ?_,
    continuous_actPattern Λ⟩
  · intro X hclosed hFLC
    exact isCompact_of_isClosed_hasFLC hclosed hFLC
  · intro T₀ hFLC
    let : MetricSpace (HypPattern Λ) := tilingMetricSpace Λ
    refine ⟨isCompact_of_isClosed_hasFLC isClosed_closure (hasFLC_closure hFLC), ?_⟩
    intro g T hT
    have hcont_g : Continuous (fun S : HypPattern Λ => actPattern g S) :=
      (continuous_actPattern Λ).comp (continuous_const.prodMk continuous_id)
    have hmem : actPattern g T ∈ closure ((fun S => actPattern g S) '' patternOrbit T₀) :=
      image_closure_subset_closure_image hcont_g ⟨T, hT, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨g * h, (actPattern_mul g h T₀).symm⟩
