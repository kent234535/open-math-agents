import OMAStatements.S_mo_408708

open OMA.S_mo_408708

/-! ### Part 1: Obstructions for discrete, finite, and positive-dimensional projective planes -/

private lemma projectivePlane_nontrivial {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : Nontrivial P := by
  rcases Configuration.ProjectivePlane.exists_config (P := P) (L := L) with
    ⟨p₁, p₂, _, _, l₂, _, hp₁l₂, _, _, hp₂l₂, _, _, _, _⟩
  exact ⟨⟨p₁, p₂, fun h => hp₁l₂ (h ▸ hp₂l₂)⟩⟩

private lemma not_connected_of_discrete {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [TopologicalSpace P] [DiscreteTopology P] :
    ¬ ConnectedSpace P := by
  intro hconn
  have : Nontrivial P := projectivePlane_nontrivial (L := L)
  rcases exists_pair_ne P with ⟨p₁, p₂, hne⟩
  have hclopen : IsClopen ({p₁} : Set P) := isClopen_discrete {p₁}
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact Set.singleton_ne_empty p₁ hemp
  · have : p₂ ∈ ({p₁} : Set P) := huniv.symm ▸ Set.mem_univ p₂
    exact hne (Set.mem_singleton_iff.mp this).symm

private lemma not_connected_of_finite_t1 {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [TopologicalSpace P] [Finite P] [T1Space P] :
    ¬ ConnectedSpace P := by
  have hdisc : DiscreteTopology P := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hfin : ({x}ᶜ : Set P).Finite := Set.toFinite _
    have hcl : IsClosed ({x}ᶜ : Set P) := hfin.isClosed
    rw [← compl_compl ({x} : Set P)]
    exact hcl.isOpen_compl
  exact not_connected_of_discrete (P := P) (L := L)

private lemma infinite_of_pos_dim_manifold {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [TopologicalSpace P] (d : ℕ)
    [ChartedSpace (Fin (d + 1) → ℝ) P] : Infinite P := by
  have : Nontrivial P := projectivePlane_nontrivial (L := L)
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  let e := chartAt (Fin (d + 1) → ℝ) p₀
  have hmem : e p₀ ∈ e.target := e.map_source (mem_chart_source _ p₀)
  rcases Metric.isOpen_iff.mp e.open_target (e p₀) hmem with ⟨r, hr, hball⟩
  let f : ℕ → Fin (d + 1) → ℝ :=
    fun n => e p₀ + Function.update (0 : Fin (d + 1) → ℝ) 0 (r / (2 * (n + 1 : ℝ)))
  have hf_mem : ∀ n : ℕ, f n ∈ e.target := by
    intro n
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [pi_norm_lt_iff hr]
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self, Real.norm_eq_abs]
      have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
      have hval : 0 < r / (2 * (n + 1 : ℝ)) := div_pos hr hpos
      rw [abs_of_pos hval, div_lt_iff₀ hpos]
      have h1 : (1 : ℝ) < 2 * (n + 1 : ℝ) := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      nlinarith
    · simp [Function.update_of_ne hi, hr]
  have hf_inj : Function.Injective (fun n : ℕ => e.symm (f n)) := by
    intro m n hmn
    have heq : f m = f n := by
      have h1 := congrArg e hmn
      rwa [e.right_inv (hf_mem m), e.right_inv (hf_mem n)] at h1
    have h0 := congrFun heq 0
    simp only [f, Pi.add_apply, Function.update_self, add_right_inj] at h0
    have hm : (2 * (m + 1 : ℝ)) ≠ 0 := by positivity
    have hn : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
    have hmul : r * (2 * (n + 1 : ℝ)) = r * (2 * (m + 1 : ℝ)) := by
      have hdiv := (div_eq_div_iff hm hn).mp h0
      linarith
    have hcast : (n : ℝ) = (m : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hr) hmul
      linarith
    exact (Nat.cast_inj.mp hcast).symm
  exact Infinite.of_injective _ hf_inj

/-! ### Part 2: Cross product algebra and synthetic projective plane `ℙ K (Fin 3 → K)` -/

private def dot3 {K : Type*} [Field K] (u v : Fin 3 → K) : K :=
  ∑ i : Fin 3, u i * v i

private def cross3 {K : Type*} [Field K] (u v : Fin 3 → K) : Fin 3 → K
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

private lemma dot3_smul_right {K : Type*} [Field K] (c : K) (u v : Fin 3 → K) :
    dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dot3_cross3_left {K : Type*} [Field K] (u v : Fin 3 → K) :
    dot3 (cross3 u v) u = 0 := by
  simp only [dot3, Fin.sum_univ_three, cross3]
  ring

private lemma dot3_cross3_right {K : Type*} [Field K] (u v : Fin 3 → K) :
    dot3 (cross3 u v) v = 0 := by
  simp only [dot3, Fin.sum_univ_three, cross3]
  ring

private lemma dot3_comm {K : Type*} [Field K] (u v : Fin 3 → K) :
    dot3 u v = dot3 v u := by
  simp only [dot3]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma cross3_bac_cab {K : Type*} [Field K] (u v w : Fin 3 → K) :
    cross3 (cross3 u v) w = dot3 u w • v - dot3 v w • u := by
  ext i
  match i with
  | 0 => simp only [cross3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 1 => simp only [cross3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 2 => simp only [cross3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot3_cross3_cycle {K : Type*} [Field K] (u v w : Fin 3 → K) :
    dot3 u (cross3 v w) = dot3 (cross3 u v) w := by
  simp only [dot3, Fin.sum_univ_three, cross3]
  ring

private lemma cross3_eq_zero_iff {K : Type*} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0) :
    cross3 u v = 0 ↔ ∃ c : K, v = c • u := by
  constructor
  · intro h
    have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
    have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
    have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
    have hex : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    rcases hex with hu0 | hu1 | hu2
    · refine ⟨v 0 / u 0, ?_⟩
      ext i; fin_cases i
      · simp [smul_eq_mul, div_mul_cancel₀ _ hu0]
      · show v 1 = (v 0 / u 0) * u 1
        field_simp [hu0]; linear_combination h2
      · show v 2 = (v 0 / u 0) * u 2
        field_simp [hu0]; linear_combination -h1
    · refine ⟨v 1 / u 1, ?_⟩
      ext i; fin_cases i
      · show v 0 = (v 1 / u 1) * u 0
        field_simp [hu1]; linear_combination -h2
      · simp [smul_eq_mul, div_mul_cancel₀ _ hu1]
      · show v 2 = (v 1 / u 1) * u 2
        field_simp [hu1]; linear_combination h0
    · refine ⟨v 2 / u 2, ?_⟩
      ext i; fin_cases i
      · show v 0 = (v 2 / u 2) * u 0
        field_simp [hu2]; linear_combination h1
      · show v 1 = (v 2 / u 2) * u 1
        field_simp [hu2]; linear_combination -h0
      · simp [smul_eq_mul, div_mul_cancel₀ _ hu2]
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;>
      simp only [cross3, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma mem_projLine_mk_iff {K : Type*} [Field K] (v x : Fin 3 → K) (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ ({ p : Projectivization K (Fin 3 → K) |
      ∑ i : Fin 3, v i * p.rep i = 0 } : Set _) ↔ dot3 v x = 0 := by
  set p := Projectivization.mk K x hx
  rcases (Projectivization.mk_eq_mk_iff K x p.rep hx (Projectivization.rep_nonzero p)).mp
      (Projectivization.mk_rep p).symm with ⟨a, ha⟩
  change dot3 v p.rep = 0 ↔ dot3 v x = 0
  rw [← ha, Units.smul_def, dot3_smul_right]
  exact (mul_eq_zero_iff_left a.ne_zero).symm

private lemma mk_eq_of_cross3_eq_zero {K : Type*} [Field K] {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : cross3 u v = 0) :
    Projectivization.mk K u hu = Projectivization.mk K v hv := by
  rcases (cross3_eq_zero_iff hu).mp h with ⟨c, rfl⟩
  have hc : c ≠ 0 := fun h0 => hv (by simp [h0])
  refine (Projectivization.mk_eq_mk_iff' K u (c • u) hu hv).mpr ⟨c⁻¹, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma projLine_eq_iff_cross3_eq_zero {K : Type*} [Field K] {v₁ v₂ : Fin 3 → K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ({ p : Projectivization K (Fin 3 → K) | ∑ i : Fin 3, v₁ i * p.rep i = 0 } : Set _) =
      { p | ∑ i : Fin 3, v₂ i * p.rep i = 0 } ↔ cross3 v₁ v₂ = 0 := by
  constructor
  · intro heq
    by_contra hne
    have hex : ∃ j : Fin 3, cross3 v₁ v₂ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    let ej : Fin 3 → K := Pi.single j 1
    let y : Fin 3 → K := cross3 v₁ ej
    have hdot2 : dot3 v₂ y ≠ 0 := by
      rw [dot3_cross3_cycle]
      have hcyc : dot3 (cross3 v₂ v₁) ej = cross3 v₂ v₁ j := by
        simp [dot3, ej, Pi.single_apply]
      rw [hcyc]
      have hskew : cross3 v₂ v₁ j = -(cross3 v₁ v₂ j) := by
        fin_cases j <;> simp [cross3] <;> ring
      rw [hskew]
      exact neg_ne_zero.mpr hj
    have hy : y ≠ 0 := fun h0 => hdot2 (by simp [dot3, h0])
    have hdot1 : dot3 v₁ y = 0 := by
      rw [dot3_comm]
      exact dot3_cross3_left v₁ ej
    have hmem1 : Projectivization.mk K y hy ∈
        ({ p : Projectivization K (Fin 3 → K) | ∑ i : Fin 3, v₁ i * p.rep i = 0 } : Set _) :=
      (mem_projLine_mk_iff v₁ y hy).mpr hdot1
    rw [heq] at hmem1
    exact hdot2 ((mem_projLine_mk_iff v₂ y hy).mp hmem1)
  · intro h
    rcases (cross3_eq_zero_iff hv₁).mp h with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => hv₂ (by simp [h0])
    ext p
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i : Fin 3, c * v₁ i * p.rep i) = c * ∑ i : Fin 3, v₁ i * p.rep i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    exact (mul_eq_zero_iff_left hc).symm

private lemma projPlane_nonempty (K : Type*) [Field K] :
    let : Membership (Projectivization K (Fin 3 → K)) (projLines K) := ⟨fun l p => p ∈ l.1⟩
    Nonempty (Configuration.ProjectivePlane (Projectivization K (Fin 3 → K)) (projLines K)) := by
  let : Membership (Projectivization K (Fin 3 → K)) (projLines K) := ⟨fun l p => p ∈ l.1⟩
  have hnondeg : Configuration.Nondegenerate (Projectivization K (Fin 3 → K)) (projLines K) :=
    { exists_point := fun l => by
        rcases l.2 with ⟨v, hv, hl⟩
        have hex : ∃ j : Fin 3, v j ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        rcases hex with ⟨j, hj⟩
        let ej : Fin 3 → K := Pi.single j 1
        have hej : ej ≠ 0 := fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa [ej] using congrFun h0 j)
        refine ⟨Projectivization.mk K ej hej, ?_⟩
        change Projectivization.mk K ej hej ∉ l.1
        rw [hl, mem_projLine_mk_iff]
        simpa [dot3, ej, Pi.single_apply] using hj
      exists_line := fun p => by
        have hp := Projectivization.rep_nonzero p
        have hex : ∃ j : Fin 3, p.rep j ≠ 0 := by
          by_contra hall; push Not at hall; exact hp (funext hall)
        rcases hex with ⟨j, hj⟩
        let ej : Fin 3 → K := Pi.single j 1
        have hej : ej ≠ 0 := fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa [ej] using congrFun h0 j)
        refine ⟨⟨{ q | ∑ i : Fin 3, ej i * q.rep i = 0 }, ⟨ej, hej, rfl⟩⟩, ?_⟩
        change p ∉ { q | ∑ i : Fin 3, ej i * q.rep i = 0 }
        simpa [ej, Pi.single_apply] using hj
      eq_or_eq := fun {p₁ p₂ l₁ l₂} h11 h21 h12 h22 => by
        by_cases hl : l₁ = l₂
        · exact Or.inr hl
        · left
          rcases l₁.2 with ⟨v₁, hv₁, hl₁⟩
          rcases l₂.2 with ⟨v₂, hv₂, hl₂⟩
          have hcross : cross3 v₁ v₂ ≠ 0 := by
            intro hc
            apply hl
            apply Subtype.ext
            rw [hl₁, hl₂]
            exact (projLine_eq_iff_cross3_eq_zero hv₁ hv₂).mpr hc
          have h11' : dot3 v₁ p₁.rep = 0 := by
            change p₁ ∈ l₁.1 at h11; rw [hl₁] at h11; exact h11
          have h21' : dot3 v₁ p₂.rep = 0 := by
            change p₂ ∈ l₁.1 at h21; rw [hl₁] at h21; exact h21
          have h12' : dot3 v₂ p₁.rep = 0 := by
            change p₁ ∈ l₂.1 at h12; rw [hl₂] at h12; exact h12
          have h22' : dot3 v₂ p₂.rep = 0 := by
            change p₂ ∈ l₂.1 at h22; rw [hl₂] at h22; exact h22
          have hc1 : cross3 (cross3 v₁ v₂) p₁.rep = 0 := by
            rw [cross3_bac_cab, h11', h12']; simp
          have hc2 : cross3 (cross3 v₁ v₂) p₂.rep = 0 := by
            rw [cross3_bac_cab, h21', h22']; simp
          have hp1 := mk_eq_of_cross3_eq_zero hcross (Projectivization.rep_nonzero p₁) hc1
          have hp2 := mk_eq_of_cross3_eq_zero hcross (Projectivization.rep_nonzero p₂) hc2
          rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, ← hp1, ← hp2] }
  have hpts : Configuration.HasPoints (Projectivization K (Fin 3 → K)) (projLines K) :=
    { toNondegenerate := hnondeg
      mkPoint := fun {l₁ l₂} hne =>
        let v₁ := Classical.choose l₁.2
        let hv₁ := (Classical.choose_spec l₁.2).1
        let hl₁ := (Classical.choose_spec l₁.2).2
        let v₂ := Classical.choose l₂.2
        let hv₂ := (Classical.choose_spec l₂.2).1
        let hl₂ := (Classical.choose_spec l₂.2).2
        Projectivization.mk K (cross3 v₁ v₂) (fun hc => hne (Subtype.ext (by
          rw [hl₁, hl₂]
          exact (projLine_eq_iff_cross3_eq_zero hv₁ hv₂).mpr hc)))
      mkPoint_ax := fun {l₁ l₂} hne => by
        dsimp only
        let v₁ := Classical.choose l₁.2
        have hv₁ : v₁ ≠ 0 := (Classical.choose_spec l₁.2).1
        have hl₁ : l₁.1 = { p | ∑ i : Fin 3, v₁ i * p.rep i = 0 } := (Classical.choose_spec l₁.2).2
        let v₂ := Classical.choose l₂.2
        have hv₂ : v₂ ≠ 0 := (Classical.choose_spec l₂.2).1
        have hl₂ : l₂.1 = { p | ∑ i : Fin 3, v₂ i * p.rep i = 0 } := (Classical.choose_spec l₂.2).2
        have hcross : cross3 v₁ v₂ ≠ 0 := fun hc => hne (Subtype.ext (by
          rw [hl₁, hl₂]; exact (projLine_eq_iff_cross3_eq_zero hv₁ hv₂).mpr hc))
        constructor
        · have hmem : Projectivization.mk K (cross3 v₁ v₂) hcross ∈
              ({ p : Projectivization K (Fin 3 → K) | ∑ i : Fin 3, v₁ i * p.rep i = 0 } : Set _) :=
            (mem_projLine_mk_iff v₁ (cross3 v₁ v₂) hcross).mpr (by rw [dot3_comm]; exact dot3_cross3_left v₁ v₂)
          change Projectivization.mk K (cross3 v₁ v₂) hcross ∈ l₁.1
          exact hl₁.symm ▸ hmem
        · have hmem : Projectivization.mk K (cross3 v₁ v₂) hcross ∈
              ({ p : Projectivization K (Fin 3 → K) | ∑ i : Fin 3, v₂ i * p.rep i = 0 } : Set _) :=
            (mem_projLine_mk_iff v₂ (cross3 v₁ v₂) hcross).mpr (by rw [dot3_comm]; exact dot3_cross3_right v₁ v₂)
          change Projectivization.mk K (cross3 v₁ v₂) hcross ∈ l₂.1
          exact hl₂.symm ▸ hmem }
  refine ⟨
    { toHasPoints := hpts
      mkLine := fun {p₁ p₂} hne =>
        ⟨{ q | ∑ i : Fin 3, cross3 p₁.rep p₂.rep i * q.rep i = 0 },
          ⟨cross3 p₁.rep p₂.rep, fun hc => hne (by
            have h := mk_eq_of_cross3_eq_zero (Projectivization.rep_nonzero p₁)
              (Projectivization.rep_nonzero p₂) hc
            rwa [Projectivization.mk_rep, Projectivization.mk_rep] at h), rfl⟩⟩
      mkLine_ax := fun {p₁ p₂} hne => by
        constructor
        · change p₁ ∈ { q | ∑ i : Fin 3, cross3 p₁.rep p₂.rep i * q.rep i = 0 }
          exact dot3_cross3_left p₁.rep p₂.rep
        · change p₂ ∈ { q | ∑ i : Fin 3, cross3 p₁.rep p₂.rep i * q.rep i = 0 }
          exact dot3_cross3_right p₁.rep p₂.rep
      exists_config := by
        let e0 : Fin 3 → K := ![1, 0, 0]
        let e1 : Fin 3 → K := ![0, 1, 0]
        let e2 : Fin 3 → K := ![1, 0, 1]
        let u12 : Fin 3 → K := ![0, 1, 1]
        have he0 : e0 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [e0] using congrFun h 0)
        have he1 : e1 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [e1] using congrFun h 1)
        have he2 : e2 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [e2] using congrFun h 2)
        have hu12 : u12 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [u12] using congrFun h 1)
        let p₁ := Projectivization.mk K e0 he0
        let p₂ := Projectivization.mk K e1 he1
        let p₃ := Projectivization.mk K u12 hu12
        let l₁ : projLines K := ⟨{ q | ∑ i : Fin 3, e1 i * q.rep i = 0 }, ⟨e1, he1, rfl⟩⟩
        let l₂ : projLines K := ⟨{ q | ∑ i : Fin 3, e0 i * q.rep i = 0 }, ⟨e0, he0, rfl⟩⟩
        let l₃ : projLines K := ⟨{ q | ∑ i : Fin 3, e2 i * q.rep i = 0 }, ⟨e2, he2, rfl⟩⟩
        refine ⟨p₁, p₂, p₃, l₁, l₂, l₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change p₁ ∉ l₂.1; rw [mem_projLine_mk_iff]; simp [dot3, e0, Fin.sum_univ_three]
        · change p₁ ∉ l₃.1; rw [mem_projLine_mk_iff]; simp [dot3, e0, e2, Fin.sum_univ_three]
        · change p₂ ∉ l₁.1; rw [mem_projLine_mk_iff]; simp [dot3, e1, Fin.sum_univ_three]
        · change p₂ ∈ l₂.1; rw [mem_projLine_mk_iff]; simp [dot3, e0, e1, Fin.sum_univ_three]
        · change p₂ ∈ l₃.1; rw [mem_projLine_mk_iff]; simp [dot3, e1, e2, Fin.sum_univ_three]
        · change p₃ ∉ l₁.1; rw [mem_projLine_mk_iff]; simp [dot3, e1, u12, Fin.sum_univ_three]
        · change p₃ ∈ l₂.1; rw [mem_projLine_mk_iff]; simp [dot3, e0, u12, Fin.sum_univ_three]
        · change p₃ ∉ l₃.1; rw [mem_projLine_mk_iff]; simp [dot3, e2, u12, Fin.sum_univ_three] }⟩

/-! ### Part 3: Quotient topology, connectedness, Hausdorffness, and smooth manifold structure -/

private def projMk (K : Type*) [Field K] (m : ℕ) :
    { v : Fin m → K // v ≠ 0 } → Projectivization K (Fin m → K) :=
  fun x => Projectivization.mk K x.1 x.2

private abbrev projTop (K : Type*) [NontriviallyNormedField K] (m : ℕ) :
    TopologicalSpace (Projectivization K (Fin m → K)) :=
  TopologicalSpace.coinduced (projMk K m) inferInstance

private lemma continuous_projMk (K : Type*) [NontriviallyNormedField K] (m : ℕ) :
    @Continuous _ _ _ (projTop K m) (projMk K m) :=
  continuous_coinduced_rng

private lemma isOpen_proj_iff {K : Type*} [NontriviallyNormedField K] (m : ℕ)
    (U : Set (Projectivization K (Fin m → K))) :
    @IsOpen _ (projTop K m) U ↔ IsOpen (projMk K m ⁻¹' U) :=
  Iff.rfl

private lemma continuousOn_proj_of_comp {K : Type*} [NontriviallyNormedField K] {m : ℕ}
    {Y : Type*} [TopologicalSpace Y]
    (U : Set (Projectivization K (Fin m → K))) (f : Projectivization K (Fin m → K) → Y)
    (hU : @IsOpen _ (projTop K m) U)
    (hcomp : ContinuousOn (f ∘ projMk K m) (projMk K m ⁻¹' U)) :
    @ContinuousOn _ _ (projTop K m) _ f U := by
  let _ : TopologicalSpace (Projectivization K (Fin m → K)) := projTop K m
  rw [continuousOn_open_iff hU]
  intro V hV
  rw [isOpen_proj_iff]
  have hpre : projMk K m ⁻¹' (U ∩ f ⁻¹' V) = (projMk K m ⁻¹' U) ∩ (f ∘ projMk K m) ⁻¹' V := rfl
  rw [hpre]
  exact (continuousOn_open_iff ((isOpen_proj_iff m U).mp hU)).mp hcomp V hV

private lemma connectedSpace_nonzero_fin {K : Type*} [NontriviallyNormedField K] [ConnectedSpace K]
    (m : ℕ) : ConnectedSpace { v : Fin (m + 2) → K // v ≠ 0 } := by
  have hne : Nonempty { v : Fin (m + 2) → K // v ≠ 0 } :=
    ⟨⟨Pi.single 0 1, fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h 0)⟩⟩
  have hstep : ∀ u v : { x : Fin (m + 2) → K // x ≠ 0 },
      (∀ a b : K, a • u.1 + b • v.1 = 0 → a = 0 ∧ b = 0) →
      connectedComponent u = connectedComponent v := by
    intro u v hli
    let γ : K → { x : Fin (m + 2) → K // x ≠ 0 } :=
      fun t => ⟨(1 - t) • u.1 + t • v.1, fun h0 => by
        rcases hli (1 - t) t h0 with ⟨h1, h2⟩
        rw [h2, sub_zero] at h1
        exact one_ne_zero h1⟩
    have hcont : Continuous γ := by
      apply Continuous.subtype_mk
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hconn : IsPreconnected (Set.range γ) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image γ hcont.continuousOn
    have hu_mem : u ∈ Set.range γ := ⟨0, by apply Subtype.ext; simp [γ]⟩
    have hv_mem : v ∈ Set.range γ := ⟨1, by apply Subtype.ext; simp [γ]⟩
    have hsub : Set.range γ ⊆ connectedComponent u :=
      hconn.subset_connectedComponent hu_mem
    exact connectedComponent_eq (hsub hv_mem)
  refine @ConnectedSpace.mk _ _ ⟨?_⟩ hne
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro s t hs ht hsub hdisj
  by_cases hs_ne : s.Nonempty
  · left
    rcases hs_ne with ⟨u, hu⟩
    intro v _
    have hcc : connectedComponent u = connectedComponent v := by
      by_cases hdep : ∃ c : K, v.1 = c • u.1
      · rcases hdep with ⟨c, hc⟩
        have hc0 : c ≠ 0 := fun h0 => v.2 (by simp [hc, h0])
        have hex : ∃ i : Fin (m + 2), u.1 i ≠ 0 := by
          by_contra hall; push Not at hall; exact u.2 (funext hall)
        rcases hex with ⟨i, hi⟩
        let j : Fin (m + 2) := if i = 0 then 1 else 0
        have hij : j ≠ i := by
          dsimp only [j]
          split_ifs with h
          · rw [h]; exact Fin.ne_of_val_ne (by simp)
          · exact Ne.symm h
        let w : { x : Fin (m + 2) → K // x ≠ 0 } :=
          ⟨Pi.single j 1, fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 j)⟩
        have hli_uw : ∀ a b : K, a • u.1 + b • w.1 = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          have hi0 := congrFun hab i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w,
            Pi.single_eq_of_ne hij.symm, mul_zero, add_zero] at hi0
          have ha : a = 0 := (mul_eq_zero.mp hi0).resolve_right hi
          have hj0 := congrFun hab j
          simp only [ha, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w,
            Pi.single_eq_same, mul_one] at hj0
          exact ⟨ha, hj0⟩
        have hli_vw : ∀ a b : K, a • v.1 + b • w.1 = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          rw [hc, smul_smul] at hab
          rcases hli_uw (a * c) b hab with ⟨hac, hb⟩
          exact ⟨(mul_eq_zero.mp hac).resolve_right hc0, hb⟩
        exact (hstep u w hli_uw).trans (hstep v w hli_vw).symm
      · apply hstep u v
        intro a b hab
        by_cases hb : b = 0
        · subst hb
          simp only [zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.mp hab).resolve_right u.2, rfl⟩
        · exfalso
          apply hdep
          refine ⟨-(a / b), ?_⟩
          have h1 : b • v.1 = (-a) • u.1 := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_right hab
          have h2 := congrArg (fun z => b⁻¹ • z) h1
          simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
          rw [h2]
          congr 1
          ring
    have hclopen : IsClopen s := by
      refine ⟨hs, ?_⟩
      have hcompl : sᶜ = t := by
        ext x
        constructor
        · intro hx
          rcases hsub (Set.mem_univ x) with h | h
          · exact (hx h).elim
          · exact h
        · intro hx hxs
          have hmem : x ∈ Set.univ ∩ (s ∩ t) := ⟨Set.mem_univ x, hxs, hx⟩
          rw [hdisj] at hmem
          exact hmem
      rw [← isClosed_compl_iff, hcompl]
      exact ht
    by_contra hvns
    rcases isPreconnected_connectedComponent s sᶜ hclopen.isOpen hclopen.isClosed.isOpen_compl
        (fun x _ => by exact em (x ∈ s))
        ⟨u, mem_connectedComponent, hu⟩
        ⟨v, hcc ▸ mem_connectedComponent, hvns⟩ with ⟨w, _, hws, hwns⟩
    exact hwns hws
  · right
    intro v _
    rcases hsub (Set.mem_univ v) with h | h
    · exact (hs_ne ⟨v, h⟩).elim
    · exact h

private lemma connectedSpace_proj {K : Type*} [NontriviallyNormedField K] [ConnectedSpace K]
    (m : ℕ) : @ConnectedSpace (Projectivization K (Fin (m + 2) → K)) (projTop K (m + 2)) := by
  let _ : TopologicalSpace (Projectivization K (Fin (m + 2) → K)) := projTop K (m + 2)
  have : ConnectedSpace { v : Fin (m + 2) → K // v ≠ 0 } := connectedSpace_nonzero_fin m
  have hsurj : Set.range (projMk K (m + 2)) = Set.univ := by
    ext p
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨⟨p.rep, Projectivization.rep_nonzero p⟩, Projectivization.mk_rep p⟩
  have hconn : IsConnected (Set.univ : Set (Projectivization K (Fin (m + 2) → K))) := by
    rw [← hsurj, ← Set.image_univ]
    exact isConnected_univ.image _ (continuous_projMk K (m + 2)).continuousOn
  exact @ConnectedSpace.mk _ (projTop K (m + 2)) ⟨hconn.isPreconnected⟩ ⟨hconn.nonempty.some⟩

private lemma proj_rep_coord_div {K : Type*} [Field K] {m : ℕ}
    (x : Fin m → K) (hx : x ≠ 0) (k j : Fin m) :
    (Projectivization.mk K x hx).rep j / (Projectivization.mk K x hx).rep k = x j / x k := by
  set p := Projectivization.mk K x hx
  rcases (Projectivization.mk_eq_mk_iff K x p.rep hx (Projectivization.rep_nonzero p)).mp
      (Projectivization.mk_rep p).symm with ⟨α, hα⟩
  rw [← hα, Units.smul_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (mul_div_mul_left _ _ α.ne_zero).symm

private lemma proj_rep_coord_ne_zero_iff {K : Type*} [Field K] {m : ℕ}
    (x : Fin m → K) (hx : x ≠ 0) (k : Fin m) :
    (Projectivization.mk K x hx).rep k ≠ 0 ↔ x k ≠ 0 := by
  set p := Projectivization.mk K x hx
  rcases (Projectivization.mk_eq_mk_iff K x p.rep hx (Projectivization.rep_nonzero p)).mp
      (Projectivization.mk_rep p).symm with ⟨α, hα⟩
  rw [← hα, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  exact (mul_ne_zero_iff_left α.ne_zero).symm

private lemma t2Space_proj3 (K : Type*) [NontriviallyNormedField K] :
    @T2Space (Projectivization K (Fin 3 → K)) (projTop K 3) := by
  let _ : TopologicalSpace (Projectivization K (Fin 3 → K)) := projTop K 3
  refine ⟨fun {p q} hpq => ?_⟩
  have hcross : cross3 p.rep q.rep ≠ 0 := by
    intro hc
    apply hpq
    have h := mk_eq_of_cross3_eq_zero (Projectivization.rep_nonzero p)
      (Projectivization.rep_nonzero q) hc
    rwa [Projectivization.mk_rep, Projectivization.mk_rep] at h
  have hex : ∃ i j : Fin 3, p.rep i * q.rep j - p.rep j * q.rep i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hcross
    ext k; fin_cases k
    · exact hall 1 2
    · exact hall 2 0
    · exact hall 0 1
  rcases hex with ⟨i, j, hij⟩
  have hsep_zero : ∀ {a b : Projectivization K (Fin 3 → K)} {r c : Fin 3},
      a.rep r ≠ 0 → b.rep r = 0 → b.rep c ≠ 0 →
      ∃ u v : Set (Projectivization K (Fin 3 → K)),
        IsOpen u ∧ IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ Disjoint u v := by
    intro a b r c har hbr hbc
    let R : ℝ := ‖a.rep c‖ / ‖a.rep r‖ + 1
    let u : Set (Projectivization K (Fin 3 → K)) := { z | ‖z.rep c‖ < R * ‖z.rep r‖ }
    let v : Set (Projectivization K (Fin 3 → K)) := { z | R * ‖z.rep r‖ < ‖z.rep c‖ }
    have hscale : ∀ (x : { w : Fin 3 → K // w ≠ 0 }),
        (‖(projMk K 3 x).rep c‖ < R * ‖(projMk K 3 x).rep r‖ ↔ ‖x.1 c‖ < R * ‖x.1 r‖) ∧
        (R * ‖(projMk K 3 x).rep r‖ < ‖(projMk K 3 x).rep c‖ ↔ R * ‖x.1 r‖ < ‖x.1 c‖) := by
      intro x
      set px := projMk K 3 x
      rcases (Projectivization.mk_eq_mk_iff K x.1 px.rep x.2
          (Projectivization.rep_nonzero px)).mp (Projectivization.mk_rep px).symm with ⟨α, hα⟩
      have hαpos : (0 : ℝ) < ‖(α : K)‖ := norm_pos_iff.mpr α.ne_zero
      have hc_eq : ‖x.1 c‖ = ‖(α : K)‖ * ‖px.rep c‖ := by
        rw [← hα, Units.smul_def, Pi.smul_apply, smul_eq_mul, norm_mul]
      have hr_eq : ‖x.1 r‖ = ‖(α : K)‖ * ‖px.rep r‖ := by
        rw [← hα, Units.smul_def, Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [hc_eq, hr_eq]
      constructor
      · rw [← mul_left_comm, mul_lt_mul_iff_right₀ hαpos]
      · rw [← mul_left_comm, mul_lt_mul_iff_right₀ hαpos]
    refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isOpen_proj_iff]
      have : projMk K 3 ⁻¹' u = { x : { w : Fin 3 → K // w ≠ 0 } | ‖x.1 c‖ < R * ‖x.1 r‖ } := by
        ext x; exact (hscale x).1
      rw [this]
      exact isOpen_lt ((continuous_apply c).comp continuous_subtype_val).norm
        (continuous_const.mul ((continuous_apply r).comp continuous_subtype_val).norm)
    · rw [isOpen_proj_iff]
      have : projMk K 3 ⁻¹' v = { x : { w : Fin 3 → K // w ≠ 0 } | R * ‖x.1 r‖ < ‖x.1 c‖ } := by
        ext x; exact (hscale x).2
      rw [this]
      exact isOpen_lt (continuous_const.mul ((continuous_apply r).comp continuous_subtype_val).norm)
        ((continuous_apply c).comp continuous_subtype_val).norm
    · show ‖a.rep c‖ < (‖a.rep c‖ / ‖a.rep r‖ + 1) * ‖a.rep r‖
      have hpos : (0 : ℝ) < ‖a.rep r‖ := norm_pos_iff.mpr har
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul]
      linarith
    · show R * ‖b.rep r‖ < ‖b.rep c‖
      rw [hbr, norm_zero, mul_zero]
      exact norm_pos_iff.mpr hbc
    · rw [Set.disjoint_left]
      intro z hzu hzv
      change ‖z.rep c‖ < R * ‖z.rep r‖ at hzu
      change R * ‖z.rep r‖ < ‖z.rep c‖ at hzv
      exact not_lt_of_gt hzu hzv
  by_cases hpi : p.rep i = 0
  · have hpj : p.rep j ≠ 0 := fun h0 => hij (by simp [hpi, h0])
    have hqi : q.rep i ≠ 0 := fun h0 => hij (by simp [hpi, h0])
    rcases hsep_zero hqi hpi hpj with ⟨u, v, hu, hv, hqu, hpv, hdisj⟩
    exact ⟨v, u, hv, hu, hpv, hqu, hdisj.symm⟩
  · by_cases hqi : q.rep i = 0
    · have hqj : q.rep j ≠ 0 := fun h0 => hij (by simp [hqi, h0])
      exact hsep_zero hpi hqi hqj
    · let U : Set (Projectivization K (Fin 3 → K)) := { z | z.rep i ≠ 0 }
      let g : Projectivization K (Fin 3 → K) → K := fun z => z.rep j / z.rep i
      have hU : IsOpen U := by
        rw [isOpen_proj_iff]
        have hpre : projMk K 3 ⁻¹' U = { x : { w : Fin 3 → K // w ≠ 0 } | x.1 i ≠ 0 } := by
          ext x
          exact proj_rep_coord_ne_zero_iff x.1 x.2 i
        rw [hpre]
        exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
      have hg_cont : ContinuousOn g U := by
        apply continuousOn_proj_of_comp U g hU
        have hcomp_eq : Set.EqOn (g ∘ projMk K 3)
            (fun x : { w : Fin 3 → K // w ≠ 0 } => x.1 j / x.1 i)
            (projMk K 3 ⁻¹' U) := by
          intro x _
          exact proj_rep_coord_div x.1 x.2 i j
        refine ContinuousOn.congr ?_ hcomp_eq
        refine ContinuousOn.div
          (((continuous_apply j).comp continuous_subtype_val).continuousOn)
          (((continuous_apply i).comp continuous_subtype_val).continuousOn) ?_
        intro x hx
        exact (proj_rep_coord_ne_zero_iff x.1 x.2 i).mp hx
      have hne_g : g p ≠ g q := by
        intro heq
        apply hij
        dsimp only [g] at heq
        field_simp [hpi, hqi] at heq
        linear_combination -heq
      rcases t2_separation hne_g with ⟨V₁, V₂, hV₁, hV₂, hpV₁, hqV₂, hdisj⟩
      refine ⟨U ∩ g ⁻¹' V₁, U ∩ g ⁻¹' V₂,
        (continuousOn_open_iff hU).mp hg_cont V₁ hV₁,
        (continuousOn_open_iff hU).mp hg_cont V₂ hV₂,
        ⟨hpi, hpV₁⟩, ⟨hqi, hqV₂⟩, ?_⟩
      exact hdisj.preimage g |>.mono Set.inter_subset_right Set.inter_subset_right

/-- Standard affine chart on `ℙ K (Fin (n + 1) → K)` centered at coordinate `k : Fin (n + 1)`. -/
private noncomputable def affineChart (K : Type*) [NontriviallyNormedField K] (n : ℕ)
    (k : Fin (n + 1)) :
    @OpenPartialHomeomorph (Projectivization K (Fin (n + 1) → K)) (Fin n → K) (projTop K (n + 1)) _ := by
  letI : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projTop K (n + 1)
  let src : Set (Projectivization K (Fin (n + 1) → K)) := { p | p.rep k ≠ 0 }
  have hsrc_open : IsOpen src := by
    rw [isOpen_proj_iff]
    have hpre : projMk K (n + 1) ⁻¹' src =
        { x : { w : Fin (n + 1) → K // w ≠ 0 } | x.1 k ≠ 0 } := by
      ext x
      exact proj_rep_coord_ne_zero_iff x.1 x.2 k
    rw [hpre]
    exact isOpen_ne_fun ((continuous_apply k).comp continuous_subtype_val) continuous_const
  let toF : Projectivization K (Fin (n + 1) → K) → Fin n → K :=
    fun p j => p.rep (k.succAbove j) / p.rep k
  let invF : (Fin n → K) → Projectivization K (Fin (n + 1) → K) :=
    fun u => Projectivization.mk K (k.insertNth (α := fun _ => K) 1 u) (fun h0 =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 k))
  refine
    { toFun := toF
      invFun := invF
      source := src
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun u _ => by
        show (invF u).rep k ≠ 0
        rw [proj_rep_coord_ne_zero_iff]
        simp
      left_inv' := fun p hp => by
        dsimp only [toF, invF]
        have hvec : k.insertNth (α := fun _ => K) (1 : K) (fun j => p.rep (k.succAbove j) / p.rep k) =
            (p.rep k)⁻¹ • p.rep := by
          ext i
          by_cases hi : i = k
          · subst hi; simp [inv_mul_cancel₀ (hp : p.rep i ≠ 0)]
          · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
            simp [div_eq_inv_mul]
        have hmk : Projectivization.mk K
            (k.insertNth (α := fun _ => K) 1 (fun j => p.rep (k.succAbove j) / p.rep k))
            (fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 k)) =
            Projectivization.mk K p.rep (Projectivization.rep_nonzero p) := by
          rw [Projectivization.mk_eq_mk_iff']
          exact ⟨(p.rep k)⁻¹, hvec.symm⟩
        rw [hmk, Projectivization.mk_rep]
      right_inv' := fun u _ => by
        ext j
        dsimp only [toF, invF]
        rw [proj_rep_coord_div]
        simp
      open_source := hsrc_open
      open_target := isOpen_univ
      continuousOn_toFun := by
        apply continuousOn_proj_of_comp src toF hsrc_open
        have hcomp_eq : Set.EqOn (toF ∘ projMk K (n + 1))
            (fun x : { w : Fin (n + 1) → K // w ≠ 0 } => fun j => x.1 (k.succAbove j) / x.1 k)
            (projMk K (n + 1) ⁻¹' src) := by
          intro x _
          ext j
          exact proj_rep_coord_div x.1 x.2 k (k.succAbove j)
        refine ContinuousOn.congr ?_ hcomp_eq
        rw [continuousOn_pi]
        intro j
        refine ContinuousOn.div
          (((continuous_apply (k.succAbove j)).comp continuous_subtype_val).continuousOn)
          (((continuous_apply k).comp continuous_subtype_val).continuousOn) ?_
        intro x hx
        exact (proj_rep_coord_ne_zero_iff x.1 x.2 k).mp hx
      continuousOn_invFun := by
        have hcont_lift : Continuous (fun u : Fin n → K =>
            (⟨k.insertNth (α := fun _ => K) (1 : K) u,
              fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 k)⟩ :
              { w : Fin (n + 1) → K // w ≠ 0 })) := by
          apply Continuous.subtype_mk
          rw [continuous_pi_iff]
          intro i
          by_cases hi : i = k
          · subst hi; simpa using (continuous_const : Continuous fun _ : Fin n → K => (1 : K))
          · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
            simpa using (continuous_apply j : Continuous fun u : Fin n → K => u j)
        exact ((continuous_projMk K (n + 1)).comp hcont_lift).continuousOn }

private lemma contDiffOn_insertNth_coord {K : Type*} [NontriviallyNormedField K] (n : ℕ)
    (k i : Fin (n + 1)) (s : Set (Fin n → K)) :
    ContDiffOn K ⊤ (fun u : Fin n → K => k.insertNth (α := fun _ => K) (1 : K) u i) s := by
  by_cases hi : i = k
  · subst hi; simpa using (contDiffOn_const : ContDiffOn K ⊤ (fun _ : Fin n → K => (1 : K)) s)
  · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
    simpa using (contDiff_apply K K j).contDiffOn

private lemma projChartedSpace_isManifold (K : Type*) [NontriviallyNormedField K] (n : ℕ) :
    let _ : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projTop K (n + 1)
    ∃ (_c : ChartedSpace (Fin n → K) (Projectivization K (Fin (n + 1) → K))),
      IsManifold (modelWithCornersSelf K (Fin n → K)) ⊤ (Projectivization K (Fin (n + 1) → K)) := by
  let _ : TopologicalSpace (Projectivization K (Fin (n + 1) → K)) := projTop K (n + 1)
  have hex : ∀ p : Projectivization K (Fin (n + 1) → K), ∃ k : Fin (n + 1), p.rep k ≠ 0 := by
    intro p
    by_contra hall
    push Not at hall
    exact Projectivization.rep_nonzero p (funext hall)
  let cP : ChartedSpace (Fin n → K) (Projectivization K (Fin (n + 1) → K)) :=
    { atlas := Set.range (affineChart K n)
      chartAt := fun p => affineChart K n (Classical.choose (hex p))
      mem_chart_source := fun p => Classical.choose_spec (hex p)
      chart_mem_atlas := fun p => ⟨Classical.choose (hex p), rfl⟩ }
  refine ⟨cP, ?_⟩
  have hgroup : @HasGroupoid (Fin n → K) _ (Projectivization K (Fin (n + 1) → K))
      (projTop K (n + 1)) cP (contDiffGroupoid ⊤ (modelWithCornersSelf K (Fin n → K))) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    rcases he₁ with ⟨k, rfl⟩
    rcases he₂ with ⟨m, rfl⟩
    have hdir : ∀ (a b : Fin (n + 1)),
        ContDiffOn K ⊤ ((affineChart K n a).symm.trans (affineChart K n b))
          ((affineChart K n a).symm.trans (affineChart K n b)).source := by
      intro a b
      rw [contDiffOn_pi]
      intro j
      have heq : Set.EqOn (fun u => ((affineChart K n a).symm.trans (affineChart K n b)) u j)
          (fun u => a.insertNth (α := fun _ => K) (1 : K) u (b.succAbove j) /
            a.insertNth (α := fun _ => K) (1 : K) u b)
          ((affineChart K n a).symm.trans (affineChart K n b)).source := by
        intro u _
        change (Projectivization.mk K (a.insertNth (α := fun _ => K) (1 : K) u) _).rep (b.succAbove j) /
            (Projectivization.mk K (a.insertNth (α := fun _ => K) (1 : K) u) _).rep b = _
        exact proj_rep_coord_div _ _ b (b.succAbove j)
      refine ContDiffOn.congr ?_ heq
      refine ContDiffOn.div (contDiffOn_insertNth_coord n a (b.succAbove j) _)
        (contDiffOn_insertNth_coord n a b _) ?_
      intro u hu
      have hmem : (affineChart K n a).symm u ∈ (affineChart K n b).source := hu.2
      exact (proj_rep_coord_ne_zero_iff _ _ b).mp hmem
    refine ⟨?_, ?_⟩
    · change ContDiffOn K ⊤ _ _
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id] using hdir k m
    · change ContDiffOn K ⊤ _ _
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id] using hdir m k
  exact @IsManifold.mk K _ (Fin n → K) _ _ (Fin n → K) _
    (modelWithCornersSelf K (Fin n → K)) ⊤ (Projectivization K (Fin (n + 1) → K))
    (projTop K (n + 1)) cP hgroup

/-! ### Part 4: Every projective line is closed, connected, infinite, and a smooth 1-manifold -/

private noncomputable def projLineHomeomorph (K : Type*) [NontriviallyNormedField K]
    (l : projLines K) :
    @Homeomorph (Projectivization K (Fin 2 → K)) { p : Projectivization K (Fin 3 → K) // p ∈ l.1 }
      (projTop K 2) (@instTopologicalSpaceSubtype _ _ (projTop K 3)) := by
  letI : TopologicalSpace (Projectivization K (Fin 2 → K)) := projTop K 2
  letI : TopologicalSpace (Projectivization K (Fin 3 → K)) := projTop K 3
  let v : Fin 3 → K := Classical.choose l.2
  have hv : v ≠ 0 := (Classical.choose_spec l.2).1
  have hl : l.1 = { p | ∑ i : Fin 3, v i * p.rep i = 0 } := (Classical.choose_spec l.2).2
  have hex : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  let k : Fin 3 := Classical.choose hex
  have hk : v k ≠ 0 := Classical.choose_spec hex
  let φ : (Fin 2 → K) → (Fin 3 → K) :=
    fun u => k.insertNth (α := fun _ => K) (-(∑ j : Fin 2, v (k.succAbove j) * u j) / v k) u
  have hφ_smul : ∀ (c : K) (u : Fin 2 → K), φ (c • u) = c • φ u := by
    intro c u
    ext i
    by_cases hi : i = k
    · subst hi
      simp only [φ, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ j : Fin 2, v (k.succAbove j) * (c * u j)) =
          c * ∑ j : Fin 2, v (k.succAbove j) * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]; ring
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      simp [φ]
  have hφ_dot : ∀ u : Fin 2 → K, dot3 v (φ u) = 0 := by
    intro u
    rw [dot3, Fin.sum_univ_succAbove _ k]
    simp only [φ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    field_simp [hk]
    ring
  have hφ_ne : ∀ u : Fin 2 → K, u ≠ 0 → φ u ≠ 0 := by
    intro u hu h0
    apply hu; ext j
    have := congrFun h0 (k.succAbove j)
    simpa [φ] using this
  let ψ : (Fin 3 → K) → (Fin 2 → K) := fun x j => x (k.succAbove j)
  have hφ_ψ : ∀ x : Fin 3 → K, dot3 v x = 0 → φ (ψ x) = x := by
    intro x hx
    ext i
    by_cases hi : i = k
    · subst hi
      simp only [φ, ψ, Fin.insertNth_apply_same]
      rw [dot3, Fin.sum_univ_succAbove _ k] at hx
      field_simp [hk]
      linear_combination -hx
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      simp [φ, ψ]
  have hψ_ne : ∀ x : Fin 3 → K, x ≠ 0 → dot3 v x = 0 → ψ x ≠ 0 := by
    intro x hx hdot h0
    apply hx
    rw [← hφ_ψ x hdot, h0]
    ext i
    by_cases hi : i = k
    · subst hi; simp [φ]
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩; simp [φ]
  let toF : Projectivization K (Fin 2 → K) → { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } :=
    Quotient.lift
      (fun u : { w : Fin 2 → K // w ≠ 0 } =>
        ⟨Projectivization.mk K (φ u.1) (hφ_ne u.1 u.2), by
          rw [hl, mem_projLine_mk_iff]; exact hφ_dot u.1⟩)
      (fun u₁ u₂ hrel => by
        rcases hrel with ⟨a, ha⟩
        apply Subtype.ext
        dsimp only
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨(a : K), ?_⟩
        rw [← hφ_smul, ← Units.smul_def]
        exact congrArg φ ha)
  let invF : { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } → Projectivization K (Fin 2 → K) :=
    fun p => Projectivization.mk K (ψ p.1.rep)
      (hψ_ne p.1.rep (Projectivization.rep_nonzero p.1) (by simpa [hl, dot3] using p.2))
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h u =>
          dsimp only [toF, invF]
          set p := Projectivization.mk K (φ u.1) (hφ_ne u.1 u.2)
          rcases (Projectivization.mk_eq_mk_iff K (φ u.1) p.rep (hφ_ne u.1 u.2)
              (Projectivization.rep_nonzero p)).mp (Projectivization.mk_rep p).symm with ⟨α, hα⟩
          refine (Projectivization.mk_eq_mk_iff' K (ψ p.rep) u.1 _ u.2).mpr ⟨(α : K)⁻¹, ?_⟩
          ext j
          have hcomp := congrFun hα (k.succAbove j)
          simp only [ψ, Units.smul_def, Pi.smul_apply, smul_eq_mul, φ,
            Fin.insertNth_apply_succAbove] at hcomp ⊢
          rw [← hcomp, inv_mul_cancel_left₀ α.ne_zero]
      right_inv := fun p => by
        apply Subtype.ext
        dsimp only [toF, invF]
        have hdot : dot3 v p.1.rep = 0 := by simpa [hl, dot3] using p.2
        have hmk : Projectivization.mk K (φ (ψ p.1.rep))
            (hφ_ne _ (hψ_ne p.1.rep (Projectivization.rep_nonzero p.1) hdot)) = p.1 := by
          have : Projectivization.mk K (φ (ψ p.1.rep))
              (hφ_ne _ (hψ_ne p.1.rep (Projectivization.rep_nonzero p.1) hdot)) =
              Projectivization.mk K p.1.rep (Projectivization.rep_nonzero p.1) := by
            congr 1; exact hφ_ψ p.1.rep hdot
          rw [this, Projectivization.mk_rep]
        exact hmk
      continuous_toFun := by
        change @Continuous _ _ (TopologicalSpace.coinduced (projMk K 2) inferInstance) _ toF
        rw [continuous_coinduced_dom]
        apply Continuous.subtype_mk
        have hφ_cont : Continuous (fun u : { w : Fin 2 → K // w ≠ 0 } =>
            (⟨φ u.1, hφ_ne u.1 u.2⟩ : { w : Fin 3 → K // w ≠ 0 })) := by
          apply Continuous.subtype_mk
          rw [continuous_pi_iff]
          intro i
          by_cases hi : i = k
          · subst hi
            simp only [φ, Fin.insertNth_apply_same]
            refine ((continuous_finsetSum _ fun j _ =>
              continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).neg).div_const _
          · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
            simp only [φ, Fin.insertNth_apply_succAbove]
            exact (continuous_apply j).comp continuous_subtype_val
        exact (continuous_projMk K 3).comp hφ_cont
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro p
        have hdot : dot3 v p.1.rep = 0 := by simpa [hl, dot3] using p.2
        have hne : ψ p.1.rep ≠ 0 := hψ_ne p.1.rep (Projectivization.rep_nonzero p.1) hdot
        have hexj : ∃ j : Fin 2, p.1.rep (k.succAbove j) ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hexj with ⟨j, hj⟩
        let U : Set (Projectivization K (Fin 3 → K)) := { q | q.rep (k.succAbove j) ≠ 0 }
        have hU_open : IsOpen U := by
          rw [isOpen_proj_iff]
          have hpre : projMk K 3 ⁻¹' U =
              { x : { w : Fin 3 → K // w ≠ 0 } | x.1 (k.succAbove j) ≠ 0 } := by
            ext x; exact proj_rep_coord_ne_zero_iff x.1 x.2 (k.succAbove j)
          rw [hpre]
          exact isOpen_ne_fun ((continuous_apply (k.succAbove j)).comp continuous_subtype_val) continuous_const
        let f_loc : Projectivization K (Fin 3 → K) → Fin 1 → K :=
          fun q r => q.rep (k.succAbove (j.succAbove r)) / q.rep (k.succAbove j)
        have hf_cont : ContinuousOn f_loc U := by
          apply continuousOn_proj_of_comp U f_loc hU_open
          have hcomp_eq : Set.EqOn (f_loc ∘ projMk K 3)
              (fun x : { w : Fin 3 → K // w ≠ 0 } => fun r =>
                x.1 (k.succAbove (j.succAbove r)) / x.1 (k.succAbove j))
              (projMk K 3 ⁻¹' U) := by
            intro x _; ext r; exact proj_rep_coord_div x.1 x.2 (k.succAbove j) (k.succAbove (j.succAbove r))
          refine ContinuousOn.congr ?_ hcomp_eq
          rw [continuousOn_pi]; intro r
          refine ContinuousOn.div
            (((continuous_apply (k.succAbove (j.succAbove r))).comp continuous_subtype_val).continuousOn)
            (((continuous_apply (k.succAbove j)).comp continuous_subtype_val).continuousOn) ?_
          intro x hx; exact (proj_rep_coord_ne_zero_iff x.1 x.2 (k.succAbove j)).mp hx
        let g_loc : { q : Projectivization K (Fin 3 → K) // q ∈ l.1 } → Projectivization K (Fin 2 → K) :=
          fun q => (affineChart K 1 j).symm (f_loc q.1)
        have hg_cont : ContinuousAt g_loc p := by
          have h1 : ContinuousAt (fun q : { q : Projectivization K (Fin 3 → K) // q ∈ l.1 } => f_loc q.1) p :=
            (hf_cont.continuousAt (hU_open.mem_nhds hj)).comp continuous_subtype_val.continuousAt
          exact ((affineChart K 1 j).continuousOn_invFun.continuousAt (isOpen_univ.mem_nhds (Set.mem_univ _))).comp h1
        have heq_nhds : g_loc =ᶠ[nhds p] invF := by
          filter_upwards [(hU_open.preimage continuous_subtype_val).mem_nhds hj] with q hq
          dsimp only [g_loc, invF, f_loc]
          change Projectivization.mk K
              (j.insertNth (α := fun _ => K) (1 : K) (fun r => q.1.rep (k.succAbove (j.succAbove r)) / q.1.rep (k.succAbove j))) _ =
            Projectivization.mk K (ψ q.1.rep) _
          rw [Projectivization.mk_eq_mk_iff']
          refine ⟨(q.1.rep (k.succAbove j))⁻¹, ?_⟩
          ext r
          by_cases hr : r = j
          · subst hr; simp [ψ, inv_mul_cancel₀ hq]
          · rcases Fin.exists_succAbove_eq hr with ⟨s, rfl⟩
            simp [ψ, div_eq_inv_mul]
        exact hg_cont.congr heq_nhds }

private lemma projLines_properties (K : Type*) [NontriviallyNormedField K] [ConnectedSpace K] :
    let : Membership (Projectivization K (Fin 3 → K)) (projLines K) := ⟨fun l p => p ∈ l.1⟩
    Nonempty (Configuration.ProjectivePlane (Projectivization K (Fin 3 → K)) (projLines K)) ∧
    (∀ l : projLines K, Infinite { p : Projectivization K (Fin 3 → K) // p ∈ l.1 }) ∧
    ∃ (_t : TopologicalSpace (Projectivization K (Fin 3 → K)))
      (_c : ChartedSpace (Fin 2 → K) (Projectivization K (Fin 3 → K))),
      T2Space (Projectivization K (Fin 3 → K)) ∧
      ConnectedSpace (Projectivization K (Fin 3 → K)) ∧
      IsManifold (modelWithCornersSelf K (Fin 2 → K)) ⊤ (Projectivization K (Fin 3 → K)) ∧
      ∀ l : projLines K,
        IsClosed l.1 ∧ IsConnected l.1 ∧
        ∃ (_cl : ChartedSpace K { p : Projectivization K (Fin 3 → K) // p ∈ l.1 }),
          IsManifold (modelWithCornersSelf K K) ⊤
            { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } := by
  let : Membership (Projectivization K (Fin 3 → K)) (projLines K) := ⟨fun l p => p ∈ l.1⟩
  let _ : TopologicalSpace (Projectivization K (Fin 3 → K)) := projTop K 3
  let _ : TopologicalSpace (Projectivization K (Fin 2 → K)) := projTop K 2
  rcases projChartedSpace_isManifold K 2 with ⟨cP, hManP⟩
  refine ⟨projPlane_nonempty K, ?_, projTop K 3, cP,
    t2Space_proj3 K, connectedSpace_proj 1, hManP, ?_⟩
  · intro l
    let h := projLineHomeomorph K l
    have _ : Infinite K := by
      rcases NormedField.exists_one_lt_norm K with ⟨a, ha⟩
      refine Infinite.of_injective (fun n : ℕ => a ^ n) ?_
      intro m n hmn
      have hnorm : ‖a‖ ^ m = ‖a‖ ^ n := by
        simpa [norm_pow] using congrArg norm hmn
      exact (StrictMono.injective (pow_right_strictMono₀ ha)) hnorm
    have _ : Infinite (Projectivization K (Fin 2 → K)) := by
      refine Infinite.of_injective (fun x : K =>
        Projectivization.mk K ![1, x] (fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 0))) ?_
      intro x y hxy
      rcases (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hxy with ⟨c, hc⟩
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one] at h0 h1
      rw [h0, one_mul] at h1
      exact h1.symm
    exact Infinite.of_injective h h.injective
  · intro l
    refine ⟨?_, ?_, ?_⟩
    · -- IsClosed l.1
      rcases l.2 with ⟨v, _, hl⟩
      rw [← isOpen_compl_iff, isOpen_proj_iff, hl]
      have hpre : projMk K 3 ⁻¹'
          ({ p : Projectivization K (Fin 3 → K) | ∑ i : Fin 3, v i * p.rep i = 0 }ᶜ) =
          { x : { w : Fin 3 → K // w ≠ 0 } | dot3 v x.1 ≠ 0 } := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        exact not_congr (mem_projLine_mk_iff v x.1 x.2)
      rw [hpre]
      have hcont : Continuous (fun x : { w : Fin 3 → K // w ≠ 0 } => dot3 v x.1) :=
        continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
      exact isOpen_ne_fun hcont continuous_const
    · -- IsConnected l.1
      have : ConnectedSpace (Projectivization K (Fin 2 → K)) := connectedSpace_proj 0
      let h := projLineHomeomorph K l
      have hrange : Set.range (Subtype.val ∘ h) = l.1 := by
        ext p
        constructor
        · rintro ⟨q, rfl⟩; exact (h q).2
        · intro hp; exact ⟨h.symm ⟨p, hp⟩, by simp⟩
      rw [← hrange, ← Set.image_univ]
      exact isConnected_univ.image _ (continuous_subtype_val.comp h.continuous).continuousOn
    · -- Smooth 1-manifold structure on `{ p // p ∈ l.1 }`
      let h := projLineHomeomorph K l
      let eK : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
      let chartL : Fin 2 → OpenPartialHomeomorph { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } K :=
        fun j => (h.symm.transOpenPartialHomeomorph (affineChart K 1 j)).transHomeomorph eK
      have hex : ∀ p : { p : Projectivization K (Fin 3 → K) // p ∈ l.1 },
          ∃ j : Fin 2, p ∈ (chartL j).source := by
        intro p
        have hrep : (h.symm p).rep ≠ 0 := Projectivization.rep_nonzero _
        have hj : ∃ j : Fin 2, (h.symm p).rep j ≠ 0 := by
          by_contra hall; push Not at hall; exact hrep (funext hall)
        rcases hj with ⟨j, hj⟩
        exact ⟨j, hj⟩
      let cL : ChartedSpace K { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } :=
        { atlas := Set.range chartL
          chartAt := fun p => chartL (Classical.choose (hex p))
          mem_chart_source := fun p => Classical.choose_spec (hex p)
          chart_mem_atlas := fun p => ⟨Classical.choose (hex p), rfl⟩ }
      refine ⟨cL, ?_⟩
      have hgroup : @HasGroupoid K _ { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } _
          cL (contDiffGroupoid ⊤ (modelWithCornersSelf K K)) := by
        refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
        rcases he₁ with ⟨j₁, rfl⟩
        rcases he₂ with ⟨j₂, rfl⟩
        have hdir : ∀ a b : Fin 2,
            ContDiffOn K ⊤ ((chartL a).symm.trans (chartL b))
              ((chartL a).symm.trans (chartL b)).source := by
          intro a b
          by_cases hab : a = b
          · subst hab
            refine contDiffOn_id.congr ?_
            intro x hx
            exact (chartL a).right_inv hx.1
          · have heq : Set.EqOn ((chartL a).symm.trans (chartL b)) Inv.inv
                ((chartL a).symm.trans (chartL b)).source := by
              intro x _
              simp only [chartL, eK, OpenPartialHomeomorph.trans_apply,
                OpenPartialHomeomorph.transHomeomorph_symm_apply,
                OpenPartialHomeomorph.transHomeomorph_apply,
                Homeomorph.transOpenPartialHomeomorph_symm_apply,
                Homeomorph.transOpenPartialHomeomorph_apply,
                Function.comp_apply, Homeomorph.symm_symm,
                Homeomorph.symm_apply_apply, Homeomorph.funUnique_apply]
              change (Projectivization.mk K
                  (a.insertNth (α := fun _ => K) (1 : K) (eK.symm x)) _).rep
                  (b.succAbove 0) /
                (Projectivization.mk K
                  (a.insertNth (α := fun _ => K) (1 : K) (eK.symm x)) _).rep b = x⁻¹
              rw [proj_rep_coord_div]
              fin_cases a <;> fin_cases b
              · exact (hab rfl).elim
              · change (0 : Fin 2).insertNth (α := fun _ => K) (1 : K) (eK.symm x) 0 /
                  (0 : Fin 2).insertNth (α := fun _ => K) (1 : K) (eK.symm x) ((0 : Fin 2).succAbove 0) = x⁻¹
                rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                simp [eK]
              · change (1 : Fin 2).insertNth (α := fun _ => K) (1 : K) (eK.symm x) 1 /
                  (1 : Fin 2).insertNth (α := fun _ => K) (1 : K) (eK.symm x) ((1 : Fin 2).succAbove 0) = x⁻¹
                rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                simp [eK]
              · exact (hab rfl).elim
            have hsub : ((chartL a).symm.trans (chartL b)).source ⊆ ({0}ᶜ : Set K) := by
              intro x hx
              have hmem : (affineChart K 1 a).symm (eK.symm x) ∈ (affineChart K 1 b).source := by
                simpa [chartL] using hx.2
              have hne : a.insertNth (α := fun _ => K) (1 : K) (eK.symm x) b ≠ 0 :=
                (proj_rep_coord_ne_zero_iff _ _ b).mp hmem
              fin_cases a <;> fin_cases b
              · exact (hab rfl).elim
              · change (0 : Fin 2).insertNth (α := fun _ => K) (1 : K) (eK.symm x) ((0 : Fin 2).succAbove 0) ≠ 0 at hne
                rw [Fin.insertNth_apply_succAbove] at hne
                simpa [eK] using hne
              · change (1 : Fin 2).insertNth (α := fun _ => K) (1 : K) (eK.symm x) ((1 : Fin 2).succAbove 0) ≠ 0 at hne
                rw [Fin.insertNth_apply_succAbove] at hne
                simpa [eK] using hne
              · exact (hab rfl).elim
            exact ((contDiffOn_inv K).mono hsub).congr heq
        refine ⟨?_, ?_⟩
        · change ContDiffOn K ⊤ _ _
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Set.range_id] using hdir j₁ j₂
        · change ContDiffOn K ⊤ _ _
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Set.range_id] using hdir j₂ j₁
      exact @IsManifold.mk K _ K _ _ K _ (modelWithCornersSelf K K) ⊤
        { p : Projectivization K (Fin 3 → K) // p ∈ l.1 } _ cL hgroup

theorem OMA.solution : type_of% @OMA.S_mo_408708.main :=
  ⟨fun P L _ _ _ _ => not_connected_of_discrete (P := P) (L := L),
   fun P L _ _ _ _ _ => not_connected_of_finite_t1 (P := P) (L := L),
   fun P L _ _ _ d _ => infinite_of_pos_dim_manifold (P := P) (L := L) d,
   fun K _ _ => projLines_properties K⟩
