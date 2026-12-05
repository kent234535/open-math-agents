import OMAStatements.S_mo_184400
import Mathlib

/-!
# Proof of mo-184400

Let `A = NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ)` and
`I = {f : C(X, ℂ) | ∀ x, (∀ g : G, g • x = x) → f x = 0}`.

1. `closure A ⊆ I`: Every `f ∈ OrbitOdd μ` vanishes on the fixed-point set `Fix`,
   because at a fixed point `x`, `∫ g, f (g • x) ∂μ = (μ Set.univ).toReal • f x = f x`
   since `μ` is a probability measure. Moreover `I` is a closed non-unital subalgebra.
2. `I ⊆ closure A`: For any real-valued `h : C(X, ℝ)` and `g₀ : G`, right-invariance
   of `μ` and commutativity of `G` put `x ↦ h x - h (g₀ • x)` in the real zero-average
   set `OrbitOddReal`. Urysohn's lemma yields such differences separating any non-fixed
   point from `0` and from any distinct point.
   - If `Fix = ∅`, real Stone–Weierstrass applies to `{c • 1 + a | a ∈ R₀}`, and
     approximating `U⁻¹ * f` for a strictly positive sum of squares `U ∈ R₀` gives
     approximations in `R₀`.
   - If `Fix.Nonempty`, collapsing `Fix` to a point gives a compact Hausdorff quotient `Q`
     on which real Stone–Weierstrass applies; subtracting the value at a fixed point
     yields approximations in `R₀`.
   Splitting each `f ∈ I` into real and imaginary parts finishes the proof.
-/

open MeasureTheory MeasureTheory.Measure ContinuousMap

namespace OMA_mo_184400

private def Fix (G X : Type*) [Monoid G] [MulAction G X] : Set X :=
  {x | ∀ g : G, g • x = x}

private lemma isClosed_Fix (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] : IsClosed (Fix G X) := by
  have heq : Fix G X = ⋂ g : G, {x : X | g • x = x} := by
    ext x
    simp [Fix]
  rw [heq]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id

private def OrbitOddReal {G X : Type*} [TopologicalSpace X] [Monoid G] [MulAction G X]
    [MeasurableSpace G] (μ : Measure G) : Set C(X, ℝ) :=
  {h | ∀ x, ∫ g, h (g • x) ∂μ = 0}

private lemma adjoin_real_subset_vanish {G X : Type*} [Monoid G] [TopologicalSpace X]
    [MulAction G X] [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    ∀ a ∈ NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ), ∀ x ∈ Fix G X, a x = 0 := by
  let I : NonUnitalSubalgebra ℝ C(X, ℝ) :=
    { carrier := {f : C(X, ℝ) | ∀ x ∈ Fix G X, f x = 0}
      zero_mem' := by intro x _; rfl
      add_mem' := by intro a b ha hb x hx; simp [ha x hx, hb x hx]
      smul_mem' := by intro r a ha x hx; simp [ha x hx]
      mul_mem' := by intro a b ha hb x hx; simp [ha x hx, hb x hx] }
  have hsub : NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ) ≤ I := by
    apply NonUnitalAlgebra.adjoin_le
    intro h hh x hx
    have hint : ∫ g : G, h (g • x) ∂μ = 0 := hh x
    have hconst : (fun g : G => h (g • x)) = fun _ : G => h x := by
      ext g
      rw [hx g]
    rw [hconst, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      at hint
    exact hint
  exact fun a ha => hsub ha

private lemma diff_mem_OrbitOddReal {G X : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [CompactSpace G] [MulAction G X] [ContinuousSMul G X] (μ : Measure G) [IsFiniteMeasure μ]
    [IsMulRightInvariant μ] (h : C(X, ℝ)) (g₀ : G) :
    (⟨fun x => h x - h (g₀ • x),
      h.continuous.sub (h.continuous.comp (continuous_const_smul g₀))⟩ : C(X, ℝ)) ∈
      OrbitOddReal (X := X) μ := by
  intro x
  have hint1 : Integrable (fun g : G => h (g • x)) μ :=
    (h.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun g : G => h (g₀ • (g • x))) μ :=
    (h.continuous.comp ((continuous_const_smul g₀).comp
      (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ∫ g : G, (h (g • x) - h (g₀ • (g • x))) ∂μ = 0
  rw [integral_sub hint1 hint2]
  have hshift : (fun g : G => h (g₀ • (g • x))) = fun g : G => h ((g * g₀) • x) := by
    ext g
    rw [← mul_smul, mul_comm]
  rw [hshift, integral_mul_right_eq_self (fun g : G => h (g • x)) g₀, sub_self]

private lemma exists_orbitOddReal_sep {G X : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [CompactSpace G] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulRightInvariant μ] {x y : X} (hne : x ≠ y)
    (hx : x ∉ Fix G X) :
    ∃ d ∈ OrbitOddReal (X := X) μ, d x = 1 ∧ d y ≤ 0 := by
  change ¬ (∀ g : G, g • x = x) at hx
  push Not at hx
  rcases hx with ⟨g₀, hg₀⟩
  have hdisj : Disjoint ({y, g₀ • x} : Set X) ({x} : Set X) := by
    rw [Set.disjoint_singleton_right]
    rintro (rfl | h)
    · exact hne rfl
    · exact hg₀ h.symm
  have hclosed1 : IsClosed ({x} : Set X) := isClosed_singleton
  have hclosed2 : IsClosed ({y, g₀ • x} : Set X) :=
    ((Set.finite_singleton (g₀ • x)).insert y).isClosed
  rcases exists_continuous_zero_one_of_isClosed hclosed2 hclosed1 hdisj with
    ⟨h, hh0, hh1, hhIcc⟩
  refine ⟨⟨fun z => h z - h (g₀ • z),
    h.continuous.sub (h.continuous.comp (continuous_const_smul g₀))⟩,
    diff_mem_OrbitOddReal μ h g₀, ?_, ?_⟩
  · have hx1 : h x = 1 := hh1 (Set.mem_singleton x)
    have hgx0 : h (g₀ • x) = 0 := hh0 (by simp)
    simp [hx1, hgx0]
  · have hy0 : h y = 0 := hh0 (by simp)
    have hge : 0 ≤ h (g₀ • y) := (hhIcc (g₀ • y)).1
    change h y - h (g₀ • y) ≤ 0
    linarith

private lemma real_case_empty {G X : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [CompactSpace G] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulRightInvariant μ]
    (hfix : Fix G X = ∅) (f : C(X, ℝ)) :
    f ∈ closure (NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ) : Set C(X, ℝ)) := by
  by_cases hX : IsEmpty X
  · exact subset_closure (by
      have hf0 : f = 0 := by ext x; exact hX.elim x
      rw [hf0]
      exact zero_mem _)
  rw [not_isEmpty_iff] at hX
  let R₀ : NonUnitalSubalgebra ℝ C(X, ℝ) := NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ)
  let S : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {s : C(X, ℝ) | ∃ c : ℝ, ∃ a ∈ R₀, s = c • 1 + a}
      mul_mem' := by
        rintro _ _ ⟨c₁, a₁, ha₁, rfl⟩ ⟨c₂, a₂, ha₂, rfl⟩
        refine ⟨c₁ * c₂, c₁ • a₂ + c₂ • a₁ + a₁ * a₂,
          R₀.add_mem (R₀.add_mem (R₀.smul_mem c₁ ha₂) (R₀.smul_mem c₂ ha₁))
            (R₀.mul_mem ha₁ ha₂), ?_⟩
        ext x
        simp
        ring
      one_mem' := ⟨1, 0, zero_mem R₀, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, a₁, ha₁, rfl⟩ ⟨c₂, a₂, ha₂, rfl⟩
        refine ⟨c₁ + c₂, a₁ + a₂, R₀.add_mem ha₁ ha₂, ?_⟩
        rw [add_smul]
        abel
      zero_mem' := ⟨0, 0, zero_mem R₀, by simp⟩
      algebraMap_mem' := fun r => ⟨r, 0, zero_mem R₀, by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hsep : S.SeparatesPoints := by
    intro x y hne
    have hx : x ∉ Fix G X := by rw [hfix]; exact Set.notMem_empty x
    rcases exists_orbitOddReal_sep μ hne hx with ⟨d, hd, hdx, hdy⟩
    refine ⟨d, ⟨d, ⟨0, d, (by apply NonUnitalAlgebra.subset_adjoin; exact hd), by simp⟩, rfl⟩, ?_⟩
    linarith
  have htop : S.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  have hcover : ∀ x : X, ∃ d ∈ OrbitOddReal (X := X) μ, d x = 1 := by
    intro x
    have hx : x ∉ Fix G X := by rw [hfix]; exact Set.notMem_empty x
    change ¬ (∀ g : G, g • x = x) at hx
    push Not at hx
    rcases hx with ⟨g₀, hg₀⟩
    have hdisj : Disjoint ({g₀ • x} : Set X) ({x} : Set X) :=
      Set.disjoint_singleton.mpr hg₀
    rcases exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj with
      ⟨h, hh0, hh1, _⟩
    refine ⟨⟨fun z => h z - h (g₀ • z),
      h.continuous.sub (h.continuous.comp (continuous_const_smul g₀))⟩,
      diff_mem_OrbitOddReal μ h g₀, ?_⟩
    have hx1 : h x = 1 := hh1 (Set.mem_singleton x)
    have hgx0 : h (g₀ • x) = 0 := hh0 (Set.mem_singleton _)
    simp [hx1, hgx0]
  have hfam : ∀ x : X, ∃ u ∈ R₀, (∀ z, 0 ≤ u z) ∧ 1 / 2 < u x := by
    intro x
    rcases hcover x with ⟨d, hd, hdx⟩
    have hdR₀ : d ∈ R₀ := by apply NonUnitalAlgebra.subset_adjoin; exact hd
    refine ⟨d * d, R₀.mul_mem hdR₀ hdR₀, fun z => mul_self_nonneg (d z), ?_⟩
    simp [hdx]
    norm_num
  choose u hu_mem hu_nonneg hu_gt using hfam
  have hopen : (Set.univ : Set X) ⊆ ⋃ x : X, {z : X | 1 / 2 < u x z} := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z, hu_gt z⟩
  rcases isCompact_univ.elim_finite_subcover (fun x => {z : X | 1 / 2 < u x z})
      (fun x => isOpen_lt continuous_const (u x).continuous) hopen with
    ⟨t, ht⟩
  let U : C(X, ℝ) := ∑ x ∈ t, u x
  have hU_mem : U ∈ R₀ := R₀.sum_mem fun x _ => hu_mem x
  have hU_pos : ∀ z : X, 1 / 2 < U z := by
    intro z
    have hz : z ∈ ⋃ x ∈ t, {w : X | 1 / 2 < u x w} := ht (Set.mem_univ z)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hz
    rcases hz with ⟨x₀, hx₀t, hx₀z⟩
    have hle : u x₀ z ≤ ∑ x ∈ t, u x z :=
      Finset.single_le_sum (fun x _ => hu_nonneg x z) hx₀t
    have hsum : (∑ x ∈ t, u x z) = U z := by
      simp [U]
    linarith
  let invU : C(X, ℝ) :=
    ⟨fun z => (U z)⁻¹, U.continuous.inv₀ fun z => ne_of_gt (lt_trans (by norm_num) (hU_pos z))⟩
  let target : C(X, ℝ) := invU * f
  have htarget : target ∈ closure (S : Set C(X, ℝ)) := by
    have : target ∈ (S.topologicalClosure : Set C(X, ℝ)) := by rw [htop]; trivial
    exact this
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hU_norm : 0 < ‖U‖ + 1 := by linarith [norm_nonneg U]
  have hδ : 0 < ε / (‖U‖ + 1) := div_pos hε hU_norm
  rw [Metric.mem_closure_iff] at htarget
  rcases htarget (ε / (‖U‖ + 1)) hδ with ⟨q, hqS, hqdist⟩
  rcases hqS with ⟨c, a, ha, rfl⟩
  have hUq_mem : U * (c • 1 + a) ∈ R₀ := by
    rw [mul_add, mul_smul_comm, mul_one]
    exact R₀.add_mem (R₀.smul_mem c hU_mem) (R₀.mul_mem hU_mem ha)
  refine ⟨U * (c • 1 + a), hUq_mem, ?_⟩
  rw [dist_eq_norm, show f - U * (c • 1 + a) = U * (target - (c • 1 + a)) by
    ext z
    have hUz : U z ≠ 0 := ne_of_gt (lt_trans (by norm_num) (hU_pos z))
    simp [target, invU, mul_sub, hUz]]
  calc
    ‖U * (target - (c • 1 + a))‖ ≤ ‖U‖ * ‖target - (c • 1 + a)‖ := norm_mul_le _ _
    _ = ‖U‖ * dist target (c • 1 + a) := by rw [dist_eq_norm]
    _ < (‖U‖ + 1) * (ε / (‖U‖ + 1)) := by
        nlinarith [norm_nonneg U, norm_nonneg (target - (c • 1 + a))]
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hU_norm)

private lemma real_case_nonempty {G X : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [CompactSpace G] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ] {x₀ : X} (hx₀ : x₀ ∈ Fix G X)
    (f : C(X, ℝ)) (hf : ∀ x ∈ Fix G X, f x = 0) :
    f ∈ closure (NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ) : Set C(X, ℝ)) := by
  let R₀ : NonUnitalSubalgebra ℝ C(X, ℝ) := NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ)
  let s : Setoid X :=
    { r := fun x y => x = y ∨ (x ∈ Fix G X ∧ y ∈ Fix G X)
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := by
            rintro x y (rfl | ⟨hx, hy⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hx⟩
          trans := by
            rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨hy', hz⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hz⟩ } }
  let Q := Quotient s
  let mkQ : X → Q := Quotient.mk s
  have hsat_disj : ∀ V : Set X, Disjoint V (Fix G X) → mkQ ⁻¹' (mkQ '' V) = V := by
    intro V hV
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases Quotient.exact hyx with rfl | ⟨hyF, _⟩
      · exact hy
      · exact False.elim (Set.disjoint_left.1 hV hy hyF)
    · exact fun hx => ⟨x, hx, rfl⟩
  have hsat_sup : ∀ V : Set X, Fix G X ⊆ V → mkQ ⁻¹' (mkQ '' V) = V := by
    intro V hV
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases Quotient.exact hyx with rfl | ⟨_, hx⟩
      · exact hy
      · exact hV hx
    · exact fun hx => ⟨x, hx, rfl⟩
  have hopen_sat : ∀ V : Set X, IsOpen V → mkQ ⁻¹' (mkQ '' V) = V → IsOpen (mkQ '' V) := by
    intro V hV hsat
    rw [isOpen_coinduced]
    change IsOpen (mkQ ⁻¹' (mkQ '' V))
    rw [hsat]
    exact hV
  have hdisj_img : ∀ V₁ V₂ : Set X, mkQ ⁻¹' (mkQ '' V₁) = V₁ → mkQ ⁻¹' (mkQ '' V₂) = V₂ →
      Disjoint V₁ V₂ → Disjoint (mkQ '' V₁) (mkQ '' V₂) := by
    intro V₁ V₂ h1 h2 hdisj
    rw [Set.disjoint_left]
    intro q hq1 hq2
    rcases q with ⟨x⟩
    have hx1 : x ∈ V₁ := by rw [← h1]; exact hq1
    have hx2 : x ∈ V₂ := by rw [← h2]; exact hq2
    exact Set.disjoint_left.1 hdisj hx1 hx2
  have hclosedFix : IsClosed (Fix G X) := isClosed_Fix G X
  have : T2Space Q := by
    refine ⟨fun q₁ q₂ hne => ?_⟩
    induction q₁ using Quotient.inductionOn with | _ x₁ =>
    induction q₂ using Quotient.inductionOn with | _ x₂ =>
    by_cases hx₁ : x₁ ∈ Fix G X <;> by_cases hx₂ : x₂ ∈ Fix G X
    · exact False.elim (hne (Quotient.sound (Or.inr ⟨hx₁, hx₂⟩)))
    · have hdisjF : Disjoint (Fix G X) ({x₂} : Set X) :=
        Set.disjoint_singleton_right.mpr hx₂
      rcases exists_continuous_zero_one_of_isClosed hclosedFix isClosed_singleton hdisjF with
        ⟨φ, hφ0, hφ1, _⟩
      let V₁ : Set X := φ ⁻¹' Set.Iio (1 / 2)
      let V₂ : Set X := φ ⁻¹' Set.Ioi (1 / 2)
      have hV₁_open : IsOpen V₁ := isOpen_Iio.preimage φ.continuous
      have hV₂_open : IsOpen V₂ := isOpen_Ioi.preimage φ.continuous
      have hF_V₁ : Fix G X ⊆ V₁ := fun y hy => by simp [V₁, hφ0 hy]
      have hV₁₂ : Disjoint V₁ V₂ := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        simp only [V₁, V₂, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at hy1 hy2
        linarith
      have hV₂_disjF : Disjoint V₂ (Fix G X) :=
        (hV₁₂.symm).mono_right hF_V₁
      refine ⟨mkQ '' V₁, mkQ '' V₂,
        hopen_sat V₁ hV₁_open (hsat_sup V₁ hF_V₁),
        hopen_sat V₂ hV₂_open (hsat_disj V₂ hV₂_disjF),
        ⟨x₁, hF_V₁ hx₁, rfl⟩,
        ⟨x₂, by simp [V₂, hφ1 (Set.mem_singleton x₂)]; norm_num, rfl⟩,
        hdisj_img V₁ V₂ (hsat_sup V₁ hF_V₁) (hsat_disj V₂ hV₂_disjF) hV₁₂⟩
    · have hdisjF : Disjoint (Fix G X) ({x₁} : Set X) :=
        Set.disjoint_singleton_right.mpr hx₁
      rcases exists_continuous_zero_one_of_isClosed hclosedFix isClosed_singleton hdisjF with
        ⟨φ, hφ0, hφ1, _⟩
      let V₁ : Set X := φ ⁻¹' Set.Ioi (1 / 2)
      let V₂ : Set X := φ ⁻¹' Set.Iio (1 / 2)
      have hV₁_open : IsOpen V₁ := isOpen_Ioi.preimage φ.continuous
      have hV₂_open : IsOpen V₂ := isOpen_Iio.preimage φ.continuous
      have hF_V₂ : Fix G X ⊆ V₂ := fun y hy => by simp [V₂, hφ0 hy]
      have hV₁₂ : Disjoint V₁ V₂ := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        simp only [V₁, V₂, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at hy1 hy2
        linarith
      have hV₁_disjF : Disjoint V₁ (Fix G X) :=
        hV₁₂.mono_right hF_V₂
      refine ⟨mkQ '' V₁, mkQ '' V₂,
        hopen_sat V₁ hV₁_open (hsat_disj V₁ hV₁_disjF),
        hopen_sat V₂ hV₂_open (hsat_sup V₂ hF_V₂),
        ⟨x₁, by simp [V₁, hφ1 (Set.mem_singleton x₁)]; norm_num, rfl⟩,
        ⟨x₂, hF_V₂ hx₂, rfl⟩,
        hdisj_img V₁ V₂ (hsat_disj V₁ hV₁_disjF) (hsat_sup V₂ hF_V₂) hV₁₂⟩
    · have hx₁₂ : x₁ ≠ x₂ := fun h => hne (by rw [h])
      rcases t2_separation hx₁₂ with ⟨U₁, U₂, hU₁, hU₂, hx₁U₁, hx₂U₂, hdisjU⟩
      let V₁ : Set X := U₁ ∩ (Fix G X)ᶜ
      let V₂ : Set X := U₂ ∩ (Fix G X)ᶜ
      have hV₁_open : IsOpen V₁ := hU₁.inter hclosedFix.isOpen_compl
      have hV₂_open : IsOpen V₂ := hU₂.inter hclosedFix.isOpen_compl
      have hV₁_disjF : Disjoint V₁ (Fix G X) := by
        rw [Set.disjoint_left]; intro y hy; exact hy.2
      have hV₂_disjF : Disjoint V₂ (Fix G X) := by
        rw [Set.disjoint_left]; intro y hy; exact hy.2
      have hV₁₂ : Disjoint V₁ V₂ := hdisjU.mono Set.inter_subset_left Set.inter_subset_left
      refine ⟨mkQ '' V₁, mkQ '' V₂,
        hopen_sat V₁ hV₁_open (hsat_disj V₁ hV₁_disjF),
        hopen_sat V₂ hV₂_open (hsat_disj V₂ hV₂_disjF),
        ⟨x₁, ⟨hx₁U₁, hx₁⟩, rfl⟩,
        ⟨x₂, ⟨hx₂U₂, hx₂⟩, rfl⟩,
        hdisj_img V₁ V₂ (hsat_disj V₁ hV₁_disjF) (hsat_disj V₂ hV₂_disjF) hV₁₂⟩
  have : CompactSpace Q := Quotient.compactSpace
  let S_Q : Subalgebra ℝ C(Q, ℝ) :=
    { carrier := {gQ : C(Q, ℝ) | ∃ c : ℝ, ∃ a ∈ R₀, ∀ x, gQ (mkQ x) = c + a x}
      mul_mem' := by
        rintro g₁ g₂ ⟨c₁, a₁, ha₁, hg₁⟩ ⟨c₂, a₂, ha₂, hg₂⟩
        refine ⟨c₁ * c₂, c₁ • a₂ + c₂ • a₁ + a₁ * a₂,
          R₀.add_mem (R₀.add_mem (R₀.smul_mem c₁ ha₂) (R₀.smul_mem c₂ ha₁))
            (R₀.mul_mem ha₁ ha₂), ?_⟩
        intro x
        simp only [ContinuousMap.mul_apply, hg₁ x, hg₂ x, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, smul_eq_mul]
        ring
      one_mem' := ⟨1, 0, zero_mem R₀, fun x => by simp⟩
      add_mem' := by
        rintro g₁ g₂ ⟨c₁, a₁, ha₁, hg₁⟩ ⟨c₂, a₂, ha₂, hg₂⟩
        refine ⟨c₁ + c₂, a₁ + a₂, R₀.add_mem ha₁ ha₂, ?_⟩
        intro x
        simp only [ContinuousMap.add_apply, hg₁ x, hg₂ x]
        ring
      zero_mem' := ⟨0, 0, zero_mem R₀, fun x => by simp⟩
      algebraMap_mem' := fun r => ⟨r, 0, zero_mem R₀, fun x => by simp⟩ }
  have hsep_Q : S_Q.SeparatesPoints := by
    intro q₁ q₂ hne
    induction q₁ using Quotient.inductionOn with | _ x₁ =>
    induction q₂ using Quotient.inductionOn with | _ x₂ =>
    have hx₁₂ : x₁ ≠ x₂ := fun h => hne (by rw [h])
    let liftOdd : ∀ (d : C(X, ℝ)), d ∈ OrbitOddReal (X := X) μ → C(Q, ℝ) := fun d hd =>
      have hd_inv : ∀ a b : X, s.r a b → d a = d b := by
        rintro x y (rfl | ⟨hx, hy⟩)
        · rfl
        · have ha : d ∈ R₀ := by apply NonUnitalAlgebra.subset_adjoin; exact hd
          rw [adjoin_real_subset_vanish μ d ha x hx, adjoin_real_subset_vanish μ d ha y hy]
      ⟨Quotient.lift d hd_inv, Continuous.quotient_lift d.continuous hd_inv⟩
    have liftOdd_mem : ∀ (d : C(X, ℝ)) (hd : d ∈ OrbitOddReal (X := X) μ),
        liftOdd d hd ∈ S_Q := fun d hd =>
      ⟨0, d, (by apply NonUnitalAlgebra.subset_adjoin; exact hd), fun x => by
        change d x = 0 + d x; ring⟩
    by_cases hx₁ : x₁ ∈ Fix G X
    · have hx₂ : x₂ ∉ Fix G X := fun hx₂' => hne (Quotient.sound (Or.inr ⟨hx₁, hx₂'⟩))
      rcases exists_orbitOddReal_sep μ hx₁₂.symm hx₂ with ⟨d, hd, hdx₂, hdx₁⟩
      refine ⟨liftOdd d hd, ⟨liftOdd d hd, liftOdd_mem d hd, rfl⟩, ?_⟩
      change d x₁ ≠ d x₂
      linarith
    · rcases exists_orbitOddReal_sep μ hx₁₂ hx₁ with ⟨d, hd, hdx₁, hdx₂⟩
      refine ⟨liftOdd d hd, ⟨liftOdd d hd, liftOdd_mem d hd, rfl⟩, ?_⟩
      change d x₁ ≠ d x₂
      linarith
  have htop_Q : S_Q.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints S_Q hsep_Q
  have hf_inv : ∀ a b : X, s.r a b → f a = f b := by
    rintro x y (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [hf x hx, hf y hy]
  let fQ : C(Q, ℝ) := ⟨Quotient.lift f hf_inv, Continuous.quotient_lift f.continuous hf_inv⟩
  have hfQ : fQ ∈ closure (S_Q : Set C(Q, ℝ)) := by
    have : fQ ∈ (S_Q.topologicalClosure : Set C(Q, ℝ)) := by rw [htop_Q]; trivial
    exact this
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [Metric.mem_closure_iff] at hfQ
  rcases hfQ (ε / 3) (by positivity) with ⟨gQ, hgQ, hdistQ⟩
  rcases hgQ with ⟨c, a, ha, hgQ_eq⟩
  have hfx₀ : f x₀ = 0 := hf x₀ hx₀
  have hax₀ : a x₀ = 0 := adjoin_real_subset_vanish μ a ha x₀ hx₀
  have hc_lt : |c| < ε / 3 := by
    have hpt : |fQ (mkQ x₀) - gQ (mkQ x₀)| ≤ dist fQ gQ := by
      rw [dist_eq_norm]
      simpa using ContinuousMap.norm_coe_le_norm (fQ - gQ) (mkQ x₀)
    have hval : fQ (mkQ x₀) - gQ (mkQ x₀) = -c := by
      simp [fQ, mkQ, hgQ_eq x₀, hfx₀, hax₀]
    rw [hval, abs_neg] at hpt
    linarith
  refine ⟨a, ha, ?_⟩
  rw [dist_eq_norm]
  have hle : ‖f - a‖ ≤ 2 * (ε / 3) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have hpt : |fQ (mkQ x) - gQ (mkQ x)| ≤ dist fQ gQ := by
      rw [dist_eq_norm]
      simpa using ContinuousMap.norm_coe_le_norm (fQ - gQ) (mkQ x)
    have hval : f x - a x = (fQ (mkQ x) - gQ (mkQ x)) + c := by
      simp [fQ, mkQ, hgQ_eq x]
      ring
    change |f x - a x| ≤ 2 * (ε / 3)
    rw [hval]
    linarith [hpt, hdistQ, hc_lt, abs_add_le (fQ (mkQ x) - gQ (mkQ x)) c]
  linarith

private lemma real_case {G X : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [CompactSpace G] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
    (f : C(X, ℝ)) (hf : ∀ x ∈ Fix G X, f x = 0) :
    f ∈ closure (NonUnitalAlgebra.adjoin ℝ (OrbitOddReal (X := X) μ) : Set C(X, ℝ)) := by
  by_cases hne : (Fix G X).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    exact real_case_nonempty μ hx₀ f hf
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact real_case_empty μ hne f

end OMA_mo_184400

theorem OMA.solution : type_of% @OMA.S_mo_184400.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ μ _ _
  let Fix : Set X := {x | ∀ g : G, g • x = x}
  let I : NonUnitalSubalgebra ℂ C(X, ℂ) :=
    { carrier := {f : C(X, ℂ) | ∀ x, (∀ g : G, g • x = x) → f x = 0}
      zero_mem' := by intro x _; rfl
      add_mem' := by intro a b ha hb x hx; simp [ha x hx, hb x hx]
      smul_mem' := by intro c a ha x hx; simp [ha x hx]
      mul_mem' := by intro a b ha hb x hx; simp [ha x hx, hb x hx] }
  have hev : ∀ x : X, Continuous (fun f : C(X, ℂ) => f x) := fun x =>
    Metric.continuous_iff.mpr fun f ε hε =>
      ⟨ε, hε, fun g hg => by
        simpa [dist_eq_norm] using
          lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (g - f) x) (dist_eq_norm g f ▸ hg)⟩
  have hI_closed : IsClosed (I : Set C(X, ℂ)) := by
    have heq : (I : Set C(X, ℂ)) = ⋂ x ∈ Fix, {f : C(X, ℂ) | f x = 0} := by
      ext f
      change (∀ x, (∀ g : G, g • x = x) → f x = 0) ↔ _
      simp [Fix]
    rw [heq]
    exact isClosed_biInter fun x _ => isClosed_eq (hev x) continuous_const
  apply Set.Subset.antisymm
  · change closure (NonUnitalAlgebra.adjoin ℂ (OMA.S_mo_184400.OrbitOdd (X := X) μ) : Set C(X, ℂ)) ⊆
        (I : Set C(X, ℂ))
    rw [hI_closed.closure_subset_iff]
    change (NonUnitalAlgebra.adjoin ℂ (OMA.S_mo_184400.OrbitOdd (X := X) μ) :
        NonUnitalSubalgebra ℂ C(X, ℂ)) ≤ I
    apply NonUnitalAlgebra.adjoin_le
    intro f hf x hx
    have hint : ∫ g : G, f (g • x) ∂μ = 0 := hf x
    have hconst : (fun g : G => f (g • x)) = fun _ : G => f x := by
      ext g
      rw [hx g]
    rw [hconst, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      at hint
    exact hint
  · intro f hf
    let ι : C(X, ℝ) →ₙₐ[ℝ] C(X, ℂ) :=
      { toFun := fun r => ⟨fun x => (r x : ℂ), Complex.continuous_ofReal.comp r.continuous⟩
        map_zero' := by ext x; simp
        map_add' := fun r₁ r₂ => by ext x; simp
        map_mul' := fun r₁ r₂ => by ext x; simp
        map_smul' := fun c r => by ext x; simp [smul_eq_mul] }
    let A := NonUnitalAlgebra.adjoin ℂ (OMA.S_mo_184400.OrbitOdd (X := X) μ)
    let A_real : NonUnitalSubalgebra ℝ C(X, ℂ) :=
      { carrier := A
        zero_mem' := A.zero_mem
        add_mem' := fun ha hb => A.add_mem ha hb
        mul_mem' := fun ha hb => A.mul_mem ha hb
        smul_mem' := by
          intro c y hy
          change c • y ∈ A
          have hcoe : c • y = (c : ℂ) • y := by ext x; simp
          rw [hcoe]
          exact A.smul_mem (c : ℂ) hy }
    have hι_mem : ∀ r ∈ NonUnitalAlgebra.adjoin ℝ (OMA_mo_184400.OrbitOddReal (X := X) μ),
        ι r ∈ A := by
      have hsub : NonUnitalAlgebra.adjoin ℝ (OMA_mo_184400.OrbitOddReal (X := X) μ) ≤
          A_real.comap ι := by
        apply NonUnitalAlgebra.adjoin_le
        intro d hd
        change ι d ∈ A
        apply NonUnitalAlgebra.subset_adjoin
        intro x
        change ∫ g : G, (d (g • x) : ℂ) ∂μ = 0
        have hint : Integrable (fun g : G => d (g • x)) μ :=
          (d.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcomm := Complex.ofRealCLM.integral_comp_comm hint
        simpa [Complex.ofRealCLM_apply, hd x] using hcomm
      exact fun r hr => hsub hr
    let fre : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
    let fim : C(X, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
    have hfre_fix : ∀ x ∈ OMA_mo_184400.Fix G X, fre x = 0 := fun x hx => by
      simp [fre, hf x hx]
    have hfim_fix : ∀ x ∈ OMA_mo_184400.Fix G X, fim x = 0 := fun x hx => by
      simp [fim, hf x hx]
    have hfre_cl := OMA_mo_184400.real_case μ fre hfre_fix
    have hfim_cl := OMA_mo_184400.real_case μ fim hfim_fix
    rw [Metric.mem_closure_iff] at hfre_cl hfim_cl ⊢
    intro ε hε
    rcases hfre_cl (ε / 3) (by positivity) with ⟨a₁, ha₁, hdist₁⟩
    rcases hfim_cl (ε / 3) (by positivity) with ⟨a₂, ha₂, hdist₂⟩
    have ha_mem : ι a₁ + Complex.I • ι a₂ ∈ (A : Set C(X, ℂ)) :=
      A.add_mem (hι_mem a₁ ha₁) (A.smul_mem Complex.I (hι_mem a₂ ha₂))
    refine ⟨ι a₁ + Complex.I • ι a₂, ha_mem, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖f - (ι a₁ + Complex.I • ι a₂)‖ ≤ 2 * (ε / 3) := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      have h1 : |fre x - a₁ x| ≤ dist fre a₁ := by
        rw [dist_eq_norm]
        simpa using ContinuousMap.norm_coe_le_norm (fre - a₁) x
      have h2 : |fim x - a₂ x| ≤ dist fim a₂ := by
        rw [dist_eq_norm]
        simpa using ContinuousMap.norm_coe_le_norm (fim - a₂) x
      have hdecomp : (f - (ι a₁ + Complex.I • ι a₂)) x =
          ((fre x - a₁ x : ℝ) : ℂ) + Complex.I * ((fim x - a₂ x : ℝ) : ℂ) := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ι, NonUnitalAlgHom.coe_mk, fre, fim, ContinuousMap.coe_mk, smul_eq_mul]
        apply Complex.ext <;> simp
      rw [hdecomp]
      calc
        ‖((fre x - a₁ x : ℝ) : ℂ) + Complex.I * ((fim x - a₂ x : ℝ) : ℂ)‖
          ≤ ‖((fre x - a₁ x : ℝ) : ℂ)‖ + ‖Complex.I * ((fim x - a₂ x : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |fre x - a₁ x| + |fim x - a₂ x| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ dist fre a₁ + dist fim a₂ := add_le_add h1 h2
        _ ≤ 2 * (ε / 3) := by linarith
    linarith
