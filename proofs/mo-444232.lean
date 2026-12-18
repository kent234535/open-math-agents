import OMAStatements.S_mo_444232
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Real.Cardinality

open OMA.S_mo_444232

/-!
## Proof of MathOverflow 444232

All auxiliary definitions and lemmas are `private`.
-/

namespace OMA.P_mo_444232

/-! ### Section 1: Smoothness and group action properties -/

private lemma kroneckerAct_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => kroneckerAct tp.1 tp.2) := by
  unfold kroneckerAct
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => tp.1) := contDiff_fst
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => tp.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => tp.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hp3 : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => tp.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hp4 : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => tp.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hst : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ × ℝ × ℝ) => Real.sqrt 2 * tp.1) :=
    contDiff_const.mul ht
  have hc1 := Real.contDiff_cos.comp ht
  have hs1 := Real.contDiff_sin.comp ht
  have hc2 := Real.contDiff_cos.comp hst
  have hs2 := Real.contDiff_sin.comp hst
  exact ((hp1.mul hc1).sub (hp2.mul hs1)).prodMk
    (((hp1.mul hs1).add (hp2.mul hc1)).prodMk
      (((hp3.mul hc2).sub (hp4.mul hs2)).prodMk
        ((hp3.mul hs2).add (hp4.mul hc2))))

private lemma kroneckerAct_zero (p : ℝ × ℝ × ℝ × ℝ) : kroneckerAct 0 p = p := by
  rcases p with ⟨a, b, c, d⟩
  simp [kroneckerAct]

private lemma kroneckerAct_add (s t : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    kroneckerAct (s + t) p = kroneckerAct s (kroneckerAct t p) := by
  rcases p with ⟨a, b, c, d⟩
  simp only [kroneckerAct, mul_add, Real.cos_add, Real.sin_add]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma kroneckerAct_mem_torus (t : ℝ) {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ Torus2) :
    kroneckerAct t p ∈ Torus2 := by
  rcases p with ⟨a, b, c, d⟩
  rcases hp with ⟨h1, h2⟩
  constructor
  · change (a * Real.cos t - b * Real.sin t) ^ 2 + (a * Real.sin t + b * Real.cos t) ^ 2 = 1
    have hc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    nlinarith
  · change (c * Real.cos (Real.sqrt 2 * t) - d * Real.sin (Real.sqrt 2 * t)) ^ 2 +
      (c * Real.sin (Real.sqrt 2 * t) + d * Real.cos (Real.sqrt 2 * t)) ^ 2 = 1
    have hc : Real.cos (Real.sqrt 2 * t) ^ 2 + Real.sin (Real.sqrt 2 * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.sqrt 2 * t)
    nlinarith

private lemma rotAct_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ) => rotAct tp.1 tp.2) := by
  unfold rotAct
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ) => tp.1) := contDiff_fst
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ) => tp.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun tp : ℝ × (ℝ × ℝ) => tp.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hc := Real.contDiff_cos.comp ht
  have hs := Real.contDiff_sin.comp ht
  exact ((hp1.mul hc).sub (hp2.mul hs)).prodMk ((hp1.mul hs).add (hp2.mul hc))

private lemma rotAct_zero (p : ℝ × ℝ) : rotAct 0 p = p := by
  rcases p with ⟨a, b⟩
  simp [rotAct]

private lemma rotAct_add (s t : ℝ) (p : ℝ × ℝ) :
    rotAct (s + t) p = rotAct s (rotAct t p) := by
  rcases p with ⟨a, b⟩
  simp only [rotAct, Real.cos_add, Real.sin_add]
  exact Prod.ext (by ring) (by ring)

/-! ### Section 2: Angle coordinates and continuous curve lifting to `S¹` -/

private lemma exists_angle_of_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hsq : Real.sqrt (1 - x ^ 2) = |y| := by
    have : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    rw [Real.sin_arccos, hsq, abs_of_nonneg hy]
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (lt_of_not_ge hy), neg_neg]

private lemma angle_eq_iff {θ₁ θ₂ : ℝ} :
    (Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂) ↔
      ∃ k : ℤ, θ₂ = θ₁ + 2 * Real.pi * k := by
  constructor
  · rintro ⟨hc, hs⟩
    have hdiff : Real.cos (θ₂ - θ₁) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs, ← sq, ← sq]
      exact Real.cos_sq_add_sin_sq θ₁
    rw [Real.cos_eq_one_iff] at hdiff
    rcases hdiff with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    have h1 : θ₁ + 2 * Real.pi * k = θ₁ + k * (2 * Real.pi) := by ring
    rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

private lemma kronecker_orbit_iff {θ₁ θ₂ φ₁ φ₂ : ℝ} :
    (Real.cos φ₁, Real.sin φ₁, Real.cos φ₂, Real.sin φ₂) ∈
        Orbit kroneckerAct (Real.cos θ₁, Real.sin θ₁, Real.cos θ₂, Real.sin θ₂) ↔
      ∃ k l : ℤ, (φ₂ - Real.sqrt 2 * φ₁) - (θ₂ - Real.sqrt 2 * θ₁) =
        2 * Real.pi * ((l : ℝ) - Real.sqrt 2 * (k : ℝ)) := by
  constructor
  · rintro ⟨t, ht⟩
    have ht' : (Real.cos (θ₁ + t), Real.sin (θ₁ + t),
        Real.cos (θ₂ + Real.sqrt 2 * t), Real.sin (θ₂ + Real.sqrt 2 * t)) =
        (Real.cos φ₁, Real.sin φ₁, Real.cos φ₂, Real.sin φ₂) := by
      rw [← ht]
      simp only [kroneckerAct, Real.cos_add, Real.sin_add]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have h1 : Real.cos (θ₁ + t) = Real.cos φ₁ ∧ Real.sin (θ₁ + t) = Real.sin φ₁ :=
      ⟨congrArg Prod.fst ht', congrArg (fun p => p.2.1) ht'⟩
    have h2 : Real.cos (θ₂ + Real.sqrt 2 * t) = Real.cos φ₂ ∧
        Real.sin (θ₂ + Real.sqrt 2 * t) = Real.sin φ₂ :=
      ⟨congrArg (fun p => p.2.2.1) ht', congrArg (fun p => p.2.2.2) ht'⟩
    rcases angle_eq_iff.mp h1 with ⟨k, hk⟩
    rcases angle_eq_iff.mp h2 with ⟨l, hl⟩
    refine ⟨k, l, ?_⟩
    rw [hk, hl]
    ring
  · rintro ⟨k, l, hkl⟩
    refine ⟨φ₁ - θ₁ - 2 * Real.pi * k, ?_⟩
    have h1 : θ₁ + (φ₁ - θ₁ - 2 * Real.pi * k) = φ₁ + (-k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    have h2 : θ₂ + Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k) = φ₂ + (-l : ℤ) * (2 * Real.pi) := by
      push_cast; linarith
    have hc1 : Real.cos θ₁ * Real.cos (φ₁ - θ₁ - 2 * Real.pi * k) -
        Real.sin θ₁ * Real.sin (φ₁ - θ₁ - 2 * Real.pi * k) = Real.cos φ₁ := by
      rw [← Real.cos_add, h1, Real.cos_add_int_mul_two_pi]
    have hs1 : Real.cos θ₁ * Real.sin (φ₁ - θ₁ - 2 * Real.pi * k) +
        Real.sin θ₁ * Real.cos (φ₁ - θ₁ - 2 * Real.pi * k) = Real.sin φ₁ := by
      have : Real.cos θ₁ * Real.sin (φ₁ - θ₁ - 2 * Real.pi * k) +
          Real.sin θ₁ * Real.cos (φ₁ - θ₁ - 2 * Real.pi * k) =
          Real.sin (θ₁ + (φ₁ - θ₁ - 2 * Real.pi * k)) := by
        rw [Real.sin_add]; ring
      rw [this, h1, Real.sin_add_int_mul_two_pi]
    have hc2 : Real.cos θ₂ * Real.cos (Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) -
        Real.sin θ₂ * Real.sin (Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) = Real.cos φ₂ := by
      rw [← Real.cos_add, h2, Real.cos_add_int_mul_two_pi]
    have hs2 : Real.cos θ₂ * Real.sin (Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) +
        Real.sin θ₂ * Real.cos (Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) = Real.sin φ₂ := by
      have : Real.cos θ₂ * Real.sin (Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) +
          Real.sin θ₂ * Real.cos (Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) =
          Real.sin (θ₂ + Real.sqrt 2 * (φ₁ - θ₁ - 2 * Real.pi * k)) := by
        rw [Real.sin_add]; ring
      rw [this, h2, Real.sin_add_int_mul_two_pi]
    exact Prod.ext hc1 (Prod.ext hs1 (Prod.ext hc2 hs2))

private lemma local_angle_step {x₀ y₀ x y θ₀ : ℝ}
    (h₀ : Real.cos θ₀ = x₀ ∧ Real.sin θ₀ = y₀)
    (hu : x ^ 2 + y ^ 2 = 1)
    (hpos : 0 < x₀ * x + y₀ * y) :
    Real.cos (θ₀ + Real.arcsin (x₀ * y - y₀ * x)) = x ∧
    Real.sin (θ₀ + Real.arcsin (x₀ * y - y₀ * x)) = y := by
  have h0sq : x₀ ^ 2 + y₀ ^ 2 = 1 := by
    rw [← h₀.1, ← h₀.2]; exact Real.cos_sq_add_sin_sq θ₀
  set C := x₀ * x + y₀ * y
  set S := x₀ * y - y₀ * x
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    change (x₀ * x + y₀ * y) ^ 2 + (x₀ * y - y₀ * x) ^ 2 = 1
    nlinarith
  have hS1 : -1 ≤ S := by nlinarith
  have hS2 : S ≤ 1 := by nlinarith
  have hcos_arc : Real.cos (Real.arcsin S) = C := by
    rw [Real.cos_arcsin]
    have h1 : 1 - S ^ 2 = C ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (le_of_lt hpos)]
  have hsin_arc : Real.sin (Real.arcsin S) = S := Real.sin_arcsin hS1 hS2
  constructor
  · rw [Real.cos_add, h₀.1, h₀.2, hcos_arc, hsin_arc]
    change x₀ * (x₀ * x + y₀ * y) - y₀ * (x₀ * y - y₀ * x) = x
    rw [show x₀ * (x₀ * x + y₀ * y) - y₀ * (x₀ * y - y₀ * x) = (x₀ ^ 2 + y₀ ^ 2) * x by ring,
      h0sq, one_mul]
  · rw [Real.sin_add, h₀.1, h₀.2, hcos_arc, hsin_arc]
    change y₀ * (x₀ * x + y₀ * y) + x₀ * (x₀ * y - y₀ * x) = y
    rw [show y₀ * (x₀ * x + y₀ * y) + x₀ * (x₀ * y - y₀ * x) = (x₀ ^ 2 + y₀ ^ 2) * y by ring,
      h0sq, one_mul]

private lemma lift_circle_curve {a b : ℝ} (hab : a ≤ b) {c : ℝ → ℝ × ℝ}
    (hc : ContinuousOn c (Set.Icc a b))
    (hunit : ∀ s ∈ Set.Icc a b, (c s).1 ^ 2 + (c s).2 ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, Real.cos (θ s) = (c s).1 ∧ Real.sin (θ s) = (c s).2 := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (1 / 2) (by norm_num) with ⟨δ, hδpos, hδ⟩
  rcases exists_nat_gt ((b - a) / δ) with ⟨N, hN⟩
  have hNpos : 0 < (N + 1 : ℝ) := by positivity
  set step : ℝ := (b - a) / (N + 1 : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hNpos)
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ hNpos]
    have h1 : (b - a) / δ < (N + 1 : ℝ) := lt_trans hN (by linarith)
    have h2 : b - a < (N + 1 : ℝ) * δ := (div_lt_iff₀ hδpos).mp h1
    linarith
  -- Induction on `k ≤ N + 1` to build the lift on `[a, a + k * step]`.
  suffices hrec : ∀ k : ℕ, k ≤ N + 1 →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc a (a + k * step)) ∧
        ∀ s ∈ Set.Icc a (a + k * step),
          Real.cos (θ s) = (c s).1 ∧ Real.sin (θ s) = (c s).2 by
    rcases hrec (N + 1) le_rfl with ⟨θ, hθc, hθv⟩
    have hend : a + (N + 1 : ℕ) * step = b := by
      push_cast
      dsimp [step]
      field_simp [ne_of_gt hNpos]
      ring
    rw [hend] at hθc hθv
    exact ⟨θ, hθc, hθv⟩
  intro k
  induction k with
  | zero =>
    intro _
    rcases exists_angle_of_unit (hunit a ⟨le_rfl, hab⟩) with ⟨θ₀, hθ₀⟩
    refine ⟨fun _ => θ₀, continuousOn_const, ?_⟩
    intro s hs
    have hsa : s = a := le_antisymm (by simpa using hs.2) hs.1
    rw [hsa]
    exact hθ₀
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨θ, hθc, hθv⟩
    set u : ℝ := a + k * step
    set v : ℝ := a + (k + 1 : ℕ) * step
    have huv : u ≤ v := by
      dsimp [u, v]; push_cast; linarith
    have hau : a ≤ u := by
      dsimp [u]; nlinarith
    have hvb : v ≤ b := by
      dsimp [v]
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hk
      have : ((k + 1 : ℕ) : ℝ) * step ≤ (N + 1 : ℝ) * step :=
        mul_le_mul_of_nonneg_right hk' hstep_nn
      have hend : (N + 1 : ℝ) * step = b - a := by
        dsimp [step]; field_simp [ne_of_gt hNpos]
      linarith
    have hub : u ≤ b := le_trans huv hvb
    set θ' : ℝ → ℝ := fun s =>
      if s ≤ u then θ s else θ u + Real.arcsin ((c u).1 * (c s).2 - (c u).2 * (c s).1)
    have hθu : Real.cos (θ u) = (c u).1 ∧ Real.sin (θ u) = (c u).2 := hθv u ⟨hau, le_rfl⟩
    have hright_eq : ∀ s ∈ Set.Icc u v,
        θ' s = θ u + Real.arcsin ((c u).1 * (c s).2 - (c u).2 * (c s).1) := by
      intro s hs
      dsimp [θ']
      split_ifs with hsu
      · have hseq : s = u := le_antisymm hsu hs.1
        rw [hseq]
        have : (c u).1 * (c u).2 - (c u).2 * (c u).1 = 0 := by ring
        rw [this, Real.arcsin_zero, add_zero]
      · rfl
    have hleft_eq : ∀ s ∈ Set.Icc a u, θ' s = θ s := by
      intro s hs
      dsimp [θ']
      rw [if_pos hs.2]
    have hcont_left : ContinuousOn θ' (Set.Icc a u) :=
      hθc.congr hleft_eq
    have hcont_right : ContinuousOn θ' (Set.Icc u v) := by
      have hc_uv : ContinuousOn c (Set.Icc u v) :=
        hc.mono (Set.Icc_subset_Icc hau hvb)
      have h1 : ContinuousOn (fun s => (c s).1) (Set.Icc u v) :=
        continuous_fst.comp_continuousOn hc_uv
      have h2 : ContinuousOn (fun s => (c s).2) (Set.Icc u v) :=
        continuous_snd.comp_continuousOn hc_uv
      have harg : ContinuousOn (fun s => (c u).1 * (c s).2 - (c u).2 * (c s).1) (Set.Icc u v) :=
        (continuousOn_const.mul h2).sub (continuousOn_const.mul h1)
      have hcont_rhs : ContinuousOn
          (fun s => θ u + Real.arcsin ((c u).1 * (c s).2 - (c u).2 * (c s).1)) (Set.Icc u v) :=
        continuousOn_const.add (Real.continuous_arcsin.comp_continuousOn harg)
      exact hcont_rhs.congr hright_eq
    have hunion : Set.Icc a v = Set.Icc a u ∪ Set.Icc u v :=
      (Set.Icc_union_Icc_eq_Icc hau huv).symm
    have hθ'c : ContinuousOn θ' (Set.Icc a v) := by
      rw [hunion]
      exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    refine ⟨θ', hθ'c, ?_⟩
    intro s hs
    by_cases hsu : s ≤ u
    · rw [hleft_eq s ⟨hs.1, hsu⟩]
      exact hθv s ⟨hs.1, hsu⟩
    · have hus : u ≤ s := le_of_not_ge hsu
      rw [hright_eq s ⟨hus, hs.2⟩]
      have hdist : dist s u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hus)]
        have hvu : v - u = step := by dsimp [u, v]; push_cast; ring
        linarith [hs.2]
      have hcdist := hδ s ⟨hs.1, le_trans hs.2 hvb⟩ u ⟨hau, hub⟩ hdist
      have hd1 : |(c s).1 - (c u).1| < 1 / 2 := by
        have := le_trans (le_max_left (dist (c s).1 (c u).1) (dist (c s).2 (c u).2)) (le_of_lt hcdist)
        -- Actually dist_le_max in Prod:
        have hle : dist (c s).1 (c u).1 ≤ dist (c s) (c u) := le_max_left _ _
        rw [Real.dist_eq] at hle
        linarith
      have hd2 : |(c s).2 - (c u).2| < 1 / 2 := by
        have hle : dist (c s).2 (c u).2 ≤ dist (c s) (c u) := le_max_right _ _
        rw [Real.dist_eq] at hle
        linarith
      have hsq1 : ((c s).1 - (c u).1) ^ 2 < 1 / 4 := by
        have h1 := abs_lt.mp hd1
        nlinarith
      have hsq2 : ((c s).2 - (c u).2) ^ 2 < 1 / 4 := by
        have h2 := abs_lt.mp hd2
        nlinarith
      have hcs : (c s).1 ^ 2 + (c s).2 ^ 2 = 1 := hunit s ⟨hs.1, le_trans hs.2 hvb⟩
      have hcu : (c u).1 ^ 2 + (c u).2 ^ 2 = 1 := hunit u ⟨hau, hub⟩
      have hpos : 0 < (c u).1 * (c s).1 + (c u).2 * (c s).2 := by nlinarith
      exact local_angle_step hθu hcs hpos

/-! ### Section 3: Density of `ℤ + √2 ℤ` in `ℝ` -/

private lemma sqrt2_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  constructor
  · have : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr h

private lemma sqrt2_sub_one_pow (n : ℕ) :
    ∃ k l : ℤ, (Real.sqrt 2 - 1) ^ n = (l : ℝ) - Real.sqrt 2 * (k : ℝ) := by
  induction n with
  | zero =>
    exact ⟨0, 1, by simp⟩
  | succ n ih =>
    rcases ih with ⟨k, l, hkl⟩
    refine ⟨-l - k, -l - 2 * k, ?_⟩
    rw [pow_succ, hkl]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination -(k : ℝ) * hsq

private lemma exists_small_pos_z_sqrt2 {ε : ℝ} (hε : 0 < ε) :
    ∃ k l : ℤ, 0 < (l : ℝ) - Real.sqrt 2 * (k : ℝ) ∧
      (l : ℝ) - Real.sqrt 2 * (k : ℝ) < ε := by
  have hb := sqrt2_bounds
  have hpos : 0 < Real.sqrt 2 - 1 := by linarith
  have hlt1 : Real.sqrt 2 - 1 < 1 := by linarith
  rcases exists_pow_lt_of_lt_one hε hlt1 with ⟨n, hn⟩
  rcases sqrt2_sub_one_pow n with ⟨k, l, hkl⟩
  exact ⟨k, l, by rw [← hkl]; exact pow_pos hpos n, by rw [← hkl]; exact hn⟩

private lemma exists_z_sqrt2_in_interval {a b : ℝ} (hab : a < b) :
    ∃ k l : ℤ, a < (l : ℝ) - Real.sqrt 2 * (k : ℝ) ∧
      (l : ℝ) - Real.sqrt 2 * (k : ℝ) < b := by
  rcases exists_small_pos_z_sqrt2 (sub_pos.mpr hab) with ⟨k₀, l₀, hpos, hlt⟩
  set δ : ℝ := (l₀ : ℝ) - Real.sqrt 2 * (k₀ : ℝ)
  set m : ℤ := Int.floor (a / δ) + 1
  have hm1 : a / δ < (m : ℝ) := by
    dsimp [m]; push_cast; exact Int.lt_floor_add_one (a / δ)
  have hm2 : (m : ℝ) ≤ a / δ + 1 := by
    dsimp [m]; push_cast; linarith [Int.floor_le (a / δ)]
  refine ⟨m * k₀, m * l₀, ?_, ?_⟩
  · have hval : ((m * l₀ : ℤ) : ℝ) - Real.sqrt 2 * ((m * k₀ : ℤ) : ℝ) = (m : ℝ) * δ := by
      dsimp [δ]; push_cast; ring
    rw [hval]
    exact (div_lt_iff₀ hpos).mp hm1
  · have hval : ((m * l₀ : ℤ) : ℝ) - Real.sqrt 2 * ((m * k₀ : ℤ) : ℝ) = (m : ℝ) * δ := by
      dsimp [δ]; push_cast; ring
    rw [hval]
    have h1 : (m : ℝ) * δ ≤ (a / δ + 1) * δ := mul_le_mul_of_nonneg_right hm2 (le_of_lt hpos)
    have h2 : (a / δ + 1) * δ = a + δ := by field_simp [ne_of_gt hpos]
    linarith

/-! ### Section 4: Part 2 — Arnold smooth modality of `T²` under `kroneckerAct` is `1` -/

private lemma kronecker_covered_smooth_one :
    CoveredBySmoothFamilies kroneckerAct Torus2 Set.univ 1 := by
  let f : (Fin 1 → ℝ) → (ℝ × ℝ × ℝ × ℝ) :=
    fun v => (1, 0, Real.cos (v 0), Real.sin (v 0))
  refine ⟨1, fun _ => 1, fun _ => f, fun _ => le_rfl, ?_, ?_⟩
  · intro _
    constructor
    · have hv0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 1 → ℝ => v 0) := contDiff_apply ℝ ℝ 0
      exact (contDiff_const.prodMk
        (contDiff_const.prodMk
          ((Real.contDiff_cos.comp hv0).prodMk (Real.contDiff_sin.comp hv0)))).contDiffOn
    · intro v _
      exact ⟨by norm_num, Real.cos_sq_add_sin_sq (v 0)⟩
  · intro x hx
    rcases x with ⟨x1, x2, x3, x4⟩
    rcases hx.2 with ⟨hx12, hx34⟩
    rcases exists_angle_of_unit hx12 with ⟨φ₁, hφ₁c, hφ₁s⟩
    rcases exists_angle_of_unit hx34 with ⟨φ₂, hφ₂c, hφ₂s⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set c : ℝ := φ₂ - Real.sqrt 2 * φ₁
    have hab : (c - 1) / (2 * Real.pi) < (c + 1) / (2 * Real.pi) :=
      div_lt_div_of_pos_right (by linarith) h2pi
    rcases exists_z_sqrt2_in_interval hab with ⟨k, l, hlt1, hlt2⟩
    set s : ℝ := c - 2 * Real.pi * ((l : ℝ) - Real.sqrt 2 * (k : ℝ))
    have hs1 : -1 < s := by
      dsimp [s]
      have h1 : c - 1 < ((l : ℝ) - Real.sqrt 2 * (k : ℝ)) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp hlt1
      have h2 : ((l : ℝ) - Real.sqrt 2 * (k : ℝ)) * (2 * Real.pi) < c + 1 :=
        (lt_div_iff₀ h2pi).mp hlt2
      linarith
    have hs2 : s < 1 := by
      dsimp [s]
      have h1 : c - 1 < ((l : ℝ) - Real.sqrt 2 * (k : ℝ)) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp hlt1
      linarith
    refine ⟨0, fun _ => s, ?_, ?_⟩
    · change ∑ i : Fin 1, (s ^ 2) < 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      nlinarith
    · change (x1, x2, x3, x4) ∈ Orbit kroneckerAct (1, 0, Real.cos s, Real.sin s)
      dsimp only at hφ₁c hφ₁s hφ₂c hφ₂s
      rw [← hφ₁c, ← hφ₁s, ← hφ₂c, ← hφ₂s]
      have h10 : (1, 0, Real.cos s, Real.sin s) = (Real.cos 0, Real.sin 0, Real.cos s, Real.sin s) := by
        simp [Real.cos_zero, Real.sin_zero]
      rw [h10, kronecker_orbit_iff]
      refine ⟨k, l, ?_⟩
      dsimp [s, c]
      ring

private lemma kronecker_not_covered_zero {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ Torus2)
    {U : Set (ℝ × ℝ × ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U) :
    ¬ CoveredBySmoothFamilies kroneckerAct Torus2 U 0 := by
  rintro ⟨N, dims, fs, hdims, hfam, hcov⟩
  rcases p with ⟨p1, p2, p3, p4⟩
  rcases hp with ⟨hp12, hp34⟩
  rcases exists_angle_of_unit hp12 with ⟨θ₁, hθ₁c, hθ₁s⟩
  rcases exists_angle_of_unit hp34 with ⟨θ₂, hθ₂c, hθ₂s⟩
  let q : ℝ → (ℝ × ℝ × ℝ × ℝ) :=
    fun s => (Real.cos θ₁, Real.sin θ₁, Real.cos (θ₂ + s), Real.sin (θ₂ + s))
  have hqc : Continuous q := by
    exact continuous_const.prodMk
      (continuous_const.prodMk
        ((Real.continuous_cos.comp (continuous_const.add continuous_id)).prodMk
          (Real.continuous_sin.comp (continuous_const.add continuous_id))))
  have hq0 : q 0 ∈ U := by
    dsimp [q]; simp only [add_zero, hθ₁c, hθ₁s, hθ₂c, hθ₂s]; exact hpU
  have hopen : IsOpen (q ⁻¹' U) := hU.preimage hqc
  rcases Metric.isOpen_iff.mp hopen 0 hq0 with ⟨δ, hδpos, hδ⟩
  -- Each `fs i` has `dims i = 0`, so `fs i` has a single value `y i ∈ Torus2`.
  have hzero_mem : ∀ i : Fin N, (0 : Fin (dims i) → ℝ) ∈ OpenDisk (dims i) := by
    intro i
    change ∑ j : Fin (dims i), ((0 : ℝ) ^ 2) < 1
    simp
  have hsingle : ∀ i : Fin N, ∃ α β : ℝ,
      fs i 0 = (Real.cos α, Real.sin α, Real.cos β, Real.sin β) := by
    intro i
    have hmem : fs i 0 ∈ Torus2 := (hfam i).2 0 (hzero_mem i)
    rcases exists_angle_of_unit hmem.1 with ⟨α, hαc, hαs⟩
    rcases exists_angle_of_unit hmem.2 with ⟨β, hβc, hβs⟩
    refine ⟨α, β, ?_⟩
    exact Prod.ext hαc.symm (Prod.ext hαs.symm (Prod.ext hβc.symm hβs.symm))
  choose α β hαβ using hsingle
  let S : Set ℝ := ⋃ i : Fin N, ⋃ k : ℤ, ⋃ l : ℤ,
    { (β i - Real.sqrt 2 * α i) - (θ₂ - Real.sqrt 2 * θ₁) +
      2 * Real.pi * ((l : ℝ) - Real.sqrt 2 * (k : ℝ)) }
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => Set.countable_singleton _
  have hsub : Set.Ioo (-δ) δ ⊆ S := by
    intro s hs
    have hqsU : q s ∈ U := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hs)
    have hqsT : q s ∈ Torus2 := ⟨Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq (θ₂ + s)⟩
    rcases hcov (q s) ⟨hqsU, hqsT⟩ with ⟨i, v, _, horb⟩
    have hv0 : v = 0 := by
      ext j
      have hd0 : dims i = 0 := Nat.eq_zero_of_le_zero (hdims i)
      exact False.elim (Nat.not_lt_zero j.val (hd0 ▸ j.isLt))
    rw [hv0, hαβ i] at horb
    rw [kronecker_orbit_iff] at horb
    rcases horb with ⟨k, l, hkl⟩
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨l, ?_⟩⟩⟩
    change s = _
    linarith
  have hIoo_cnt : (Set.Ioo (-δ) δ).Countable := hS_cnt.mono hsub
  have hIoo_unc : ¬ (Set.Ioo (-δ) δ).Countable := by
    intro hc
    have hcard : Cardinal.mk (Set.Ioo (-δ) δ) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_Ioo_real (by linarith : -δ < δ)] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  exact hIoo_unc hIoo_cnt

private lemma kronecker_has_smooth_modality {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ Torus2) :
    HasSmoothModality kroneckerAct Torus2 p 1 := by
  refine ⟨⟨Set.univ, isOpen_univ, trivial, kronecker_covered_smooth_one⟩, ?_⟩
  intro m' hm' U hU hpU
  have hm'0 : m' = 0 := Nat.lt_one_iff.mp hm'
  subst hm'0
  exact kronecker_not_covered_zero hp hU hpU

/-! ### Section 5: Parts 3 & 4 — Failure of positive-dimensional restricted embeddings -/

private lemma kronecker_no_injective_disk_section {m : ℕ} (hm : 1 ≤ m)
    {f : (Fin m → ℝ) → (ℝ × ℝ × ℝ × ℝ)}
    (hfc : ContinuousOn f (OpenDisk m))
    (hfT : ∀ v ∈ OpenDisk m, f v ∈ Torus2)
    (hfinj : Set.InjOn f (OpenDisk m)) :
    ∃ v₁ ∈ OpenDisk m, ∃ v₂ ∈ OpenDisk m,
      f v₁ ≠ f v₂ ∧ f v₂ ∈ Orbit kroneckerAct (f v₁) := by
  let γ : ℝ → (Fin m → ℝ) := fun s i => if i.val = 0 then s else 0
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i => ?_
    dsimp [γ]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have hγ_mem : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), γ s ∈ OpenDisk m := by
    intro s hs
    change ∑ i : Fin m, (γ s i) ^ 2 < 1
    have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [γ, ↓reduceIte]
      have h1 : -1 / 2 ≤ s := hs.1
      have h2 : s ≤ 1 / 2 := hs.2
      nlinarith
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [γ, hne]
    · intro h; exact False.elim (h h0)
  have hγ_inj : ∀ s₁ s₂ : ℝ, γ s₁ = γ s₂ → s₁ = s₂ := by
    intro s₁ s₂ h
    have := congrFun h ⟨0, hm⟩
    simpa [γ] using this
  have hg_cont : ContinuousOn (fun s => f (γ s)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    hfc.comp hγ_cont.continuousOn hγ_mem
  let c₁ : ℝ → ℝ × ℝ := fun s => ((f (γ s)).1, (f (γ s)).2.1)
  let c₂ : ℝ → ℝ × ℝ := fun s => ((f (γ s)).2.2.1, (f (γ s)).2.2.2)
  have hc₁ : ContinuousOn c₁ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuous_fst.comp_continuousOn hg_cont).prodMk
      (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hg_cont))
  have hc₂ : ContinuousOn c₂ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hg_cont))).prodMk
      (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hg_cont)))
  have hu₁ : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (c₁ s).1 ^ 2 + (c₁ s).2 ^ 2 = 1 :=
    fun s hs => (hfT (γ s) (hγ_mem s hs)).1
  have hu₂ : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (c₂ s).1 ^ 2 + (c₂ s).2 ^ 2 = 1 :=
    fun s hs => (hfT (γ s) (hγ_mem s hs)).2
  rcases lift_circle_curve (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hc₁ hu₁ with ⟨θ₁, hθ₁c, hθ₁v⟩
  rcases lift_circle_curve (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hc₂ hu₂ with ⟨θ₂, hθ₂c, hθ₂v⟩
  have hf_eq : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      f (γ s) = (Real.cos (θ₁ s), Real.sin (θ₁ s), Real.cos (θ₂ s), Real.sin (θ₂ s)) := by
    intro s hs
    rcases hθ₁v s hs with ⟨h1c, h1s⟩
    rcases hθ₂v s hs with ⟨h2c, h2s⟩
    exact Prod.ext h1c.symm (Prod.ext h1s.symm (Prod.ext h2c.symm h2s.symm))
  let h : ℝ → ℝ := fun s => θ₂ s - Real.sqrt 2 * θ₁ s
  have hhc : ContinuousOn h (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    hθ₂c.sub (continuousOn_const.mul hθ₁c)
  have hm_l : (-1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hm_r : (1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  by_cases heq : h (-1 / 2) = h (1 / 2)
  · refine ⟨γ (-1 / 2), hγ_mem _ hm_l, γ (1 / 2), hγ_mem _ hm_r, ?_, ?_⟩
    · intro hfeq
      have := hγ_inj _ _ (hfinj (hγ_mem _ hm_l) (hγ_mem _ hm_r) hfeq)
      norm_num at this
    · rw [hf_eq _ hm_l, hf_eq _ hm_r, kronecker_orbit_iff]
      refine ⟨0, 0, ?_⟩
      change h (1 / 2) - h (-1 / 2) = _
      rw [heq]; simp
  · have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    by_cases hlt : h (-1 / 2) < h (1 / 2)
    · have hgap : 0 < (h (1 / 2) - h (-1 / 2)) / (2 * Real.pi) :=
        div_pos (sub_pos.mpr hlt) h2pi
      rcases exists_small_pos_z_sqrt2 hgap with ⟨k, l, hkl_pos, hkl_lt⟩
      set δ : ℝ := 2 * Real.pi * ((l : ℝ) - Real.sqrt 2 * (k : ℝ))
      have hδ_pos : 0 < δ := mul_pos h2pi hkl_pos
      have hδ_lt : δ < h (1 / 2) - h (-1 / 2) := by
        have := (lt_div_iff₀ h2pi).mp hkl_lt; linarith
      have hmem : h (-1 / 2) + δ ∈ Set.Icc (h (-1 / 2)) (h (1 / 2)) :=
        ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hhc hmem with
        ⟨s₂, hs₂, hhs₂⟩
      refine ⟨γ (-1 / 2), hγ_mem _ hm_l, γ s₂, hγ_mem _ hs₂, ?_, ?_⟩
      · intro hfeq
        have hs_eq : (-1 / 2 : ℝ) = s₂ := hγ_inj _ _ (hfinj (hγ_mem _ hm_l) (hγ_mem _ hs₂) hfeq)
        rw [← hs_eq] at hhs₂
        linarith
      · rw [hf_eq _ hm_l, hf_eq _ hs₂, kronecker_orbit_iff]
        refine ⟨k, l, ?_⟩
        change h s₂ - h (-1 / 2) = δ
        linarith
    · have hgt : h (1 / 2) < h (-1 / 2) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hgap : 0 < (h (-1 / 2) - h (1 / 2)) / (2 * Real.pi) :=
        div_pos (sub_pos.mpr hgt) h2pi
      rcases exists_small_pos_z_sqrt2 hgap with ⟨k, l, hkl_pos, hkl_lt⟩
      set δ : ℝ := 2 * Real.pi * ((l : ℝ) - Real.sqrt 2 * (k : ℝ))
      have hδ_pos : 0 < δ := mul_pos h2pi hkl_pos
      have hδ_lt : δ < h (-1 / 2) - h (1 / 2) := by
        have := (lt_div_iff₀ h2pi).mp hkl_lt; linarith
      have hmem : h (1 / 2) + δ ∈ Set.Icc (h (1 / 2)) (h (-1 / 2)) :=
        ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hhc hmem with
        ⟨s₂, hs₂, hhs₂⟩
      refine ⟨γ (1 / 2), hγ_mem _ hm_r, γ s₂, hγ_mem _ hs₂, ?_, ?_⟩
      · intro hfeq
        have hs_eq : (1 / 2 : ℝ) = s₂ := hγ_inj _ _ (hfinj (hγ_mem _ hm_r) (hγ_mem _ hs₂) hfeq)
        rw [← hs_eq] at hhs₂
        linarith
      · rw [hf_eq _ hm_r, hf_eq _ hs₂, kronecker_orbit_iff]
        refine ⟨k, l, ?_⟩
        change h s₂ - h (1 / 2) = δ
        linarith

private lemma kronecker_no_restricted_modality {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ Torus2) (m : ℕ) :
    ¬ HasRestrictedModality kroneckerAct Torus2 p m := by
  rintro ⟨⟨U, hU, hpU, N, dims, fs, _, hrest, hcov⟩, _⟩
  have hdims0 : ∀ i : Fin N, dims i = 0 := by
    intro i
    by_contra hne
    have hm : 1 ≤ dims i := Nat.one_le_iff_ne_zero.mpr hne
    rcases hrest i with ⟨⟨hcd, hfT⟩, hemb, hunique⟩
    have hcont : ContinuousOn (fs i) (OpenDisk (dims i)) := hcd.continuousOn
    have hinj : Set.InjOn (fs i) (OpenDisk (dims i)) := by
      intro v₁ hv₁ v₂ hv₂ hfeq
      exact congrArg Subtype.val (hemb.injective (a₁ := ⟨v₁, hv₁⟩) (a₂ := ⟨v₂, hv₂⟩) hfeq)
    rcases kronecker_no_injective_disk_section hm hcont hfT hinj with
      ⟨v₁, hv₁, v₂, hv₂, hneq, horb⟩
    have hself : fs i v₁ ∈ Orbit kroneckerAct (fs i v₁) := ⟨0, kroneckerAct_zero _⟩
    exact hneq (hunique (fs i v₁) (hfT v₁ hv₁) v₁ hv₁ v₂ hv₂ hself horb)
  exact kronecker_not_covered_zero hp hU hpU
    ⟨N, dims, fs, fun i => le_of_eq (hdims0 i), fun i => (hrest i).1, hcov⟩

/-! ### Section 6: Part 5 — Positive contrast (`rotAct` on `ℝ²`) -/

private lemma rotAct_orbit_iff {p q : ℝ × ℝ} :
    q ∈ Orbit rotAct p ↔ q.1 ^ 2 + q.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  constructor
  · rintro ⟨t, ht⟩
    have hu : u = x * Real.cos t - y * Real.sin t := (congrArg Prod.fst ht).symm
    have hv : v = x * Real.sin t + y * Real.cos t := (congrArg Prod.snd ht).symm
    have hc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    rw [hu, hv]
    nlinarith
  · intro hsq
    by_cases hr0 : x ^ 2 + y ^ 2 = 0
    · have hx : x = 0 := by nlinarith
      have hy : y = 0 := by nlinarith
      have hu : u = 0 := by nlinarith
      have hv : v = 0 := by nlinarith
      refine ⟨0, ?_⟩
      simp [rotAct, hx, hy, hu, hv]
    · have hrpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hrpos
      have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hrpos)
      have h1 : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
        field_simp [ne_of_gt hr]; linarith
      have h2 : (u / r) ^ 2 + (v / r) ^ 2 = 1 := by
        field_simp [ne_of_gt hr]; linarith
      rcases exists_angle_of_unit h1 with ⟨θ, hθc, hθs⟩
      rcases exists_angle_of_unit h2 with ⟨φ, hφc, hφs⟩
      refine ⟨φ - θ, ?_⟩
      have hx : x = r * Real.cos θ := by rw [hθc]; field_simp [ne_of_gt hr]
      have hy : y = r * Real.sin θ := by rw [hθs]; field_simp [ne_of_gt hr]
      have hu : u = r * Real.cos φ := by rw [hφc]; field_simp [ne_of_gt hr]
      have hv : v = r * Real.sin φ := by rw [hφs]; field_simp [ne_of_gt hr]
      simp only [rotAct]
      rw [hx, hy, hu, hv]
      have hcos : r * Real.cos θ * Real.cos (φ - θ) - r * Real.sin θ * Real.sin (φ - θ) =
          r * Real.cos φ := by
        have : r * Real.cos θ * Real.cos (φ - θ) - r * Real.sin θ * Real.sin (φ - θ) =
            r * Real.cos (θ + (φ - θ)) := by rw [Real.cos_add]; ring
        rw [this, add_sub_cancel]
      have hsin : r * Real.cos θ * Real.sin (φ - θ) + r * Real.sin θ * Real.cos (φ - θ) =
          r * Real.sin φ := by
        have : r * Real.cos θ * Real.sin (φ - θ) + r * Real.sin θ * Real.cos (φ - θ) =
            r * Real.sin (θ + (φ - θ)) := by rw [Real.sin_add]; ring
        rw [this, add_sub_cancel]
      exact Prod.ext hcos hsin

private lemma rotAct_not_covered_zero (p : ℝ × ℝ) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ¬ CoveredBySmoothFamilies rotAct Set.univ U 0 := by
  rintro ⟨N, dims, fs, hdims, _, hcov⟩
  rcases Metric.isOpen_iff.mp hU p hpU with ⟨δ, hδpos, hδ⟩
  -- Define a curve `s ↦ (p.1 + s, p.2)` if `p.1 ≥ 0` else `(p.1 - s, p.2)` for `s ∈ (0, δ)`.
  -- On `(0, δ)`, `r(s) = (p.1 ± s)^2 + p.2^2` is strictly increasing, hence injective!
  let sgn : ℝ := if 0 ≤ p.1 then 1 else -1
  let q : ℝ → ℝ × ℝ := fun s => (p.1 + sgn * s, p.2)
  let rad : ℝ → ℝ := fun s => (p.1 + sgn * s) ^ 2 + p.2 ^ 2
  have hrad_inj : Set.InjOn rad (Set.Ioo 0 δ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs1 : 0 < s₁ := hs₁.1
    have hs2 : 0 < s₂ := hs₂.1
    dsimp [rad, sgn] at heq
    split_ifs at heq with hp1
    · nlinarith
    · push Not at hp1
      nlinarith
  have hhex : ∀ s : Set.Ioo 0 δ, ∃ i : Fin N, rad s.1 = (fs i 0).1 ^ 2 + (fs i 0).2 ^ 2 := by
    intro ⟨s, hs⟩
    have hqU : q s ∈ U := hδ (by
      rw [Metric.mem_ball, Prod.dist_eq]
      have h1 : dist (p.1 + sgn * s) p.1 < δ := by
        rw [Real.dist_eq, add_sub_cancel_left]
        dsimp [sgn]
        split_ifs
        · rw [one_mul, abs_of_pos hs.1]; exact hs.2
        · rw [neg_one_mul, abs_neg, abs_of_pos hs.1]; exact hs.2
      have h2 : dist p.2 p.2 < δ := by rw [dist_self]; exact hδpos
      exact max_lt h1 h2)
    rcases hcov (q s) ⟨hqU, trivial⟩ with ⟨i, v, _, horb⟩
    have hv0 : v = 0 := by
      ext j
      have hd0 : dims i = 0 := Nat.eq_zero_of_le_zero (hdims i)
      exact False.elim (Nat.not_lt_zero j.val (hd0 ▸ j.isLt))
    rw [hv0, rotAct_orbit_iff] at horb
    exact ⟨i, horb⟩
  choose g hg using hhex
  have hginj : Function.Injective g := by
    intro s₁ s₂ heq
    have hr : rad s₁.1 = rad s₂.1 := by rw [hg s₁, hg s₂, heq]
    exact Subtype.ext (hrad_inj s₁.2 s₂.2 hr)
  have hcard : Cardinal.mk (Set.Ioo 0 δ) ≤ Cardinal.mk (Fin N) :=
    Cardinal.mk_le_of_injective hginj
  rw [Cardinal.mk_Ioo_real hδpos, Cardinal.mk_fintype, Fintype.card_fin] at hcard
  exact not_le_of_gt (lt_trans (Cardinal.natCast_lt_aleph0 (n := N)) Cardinal.aleph0_lt_continuum) hcard

private lemma isRestricted_rotAct_ray {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    IsRestrictedOrbitEmbedding rotAct Set.univ 1 (fun v : Fin 1 → ℝ => (a + b * v 0, 0)) := by
  let f : (Fin 1 → ℝ) → ℝ × ℝ := fun v => (a + b * v 0, 0)
  refine ⟨⟨?_, fun _ _ => trivial⟩, ?_, ?_⟩
  · have hv0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 1 → ℝ => v 0) := contDiff_apply ℝ ℝ 0
    exact ((contDiff_const.add (contDiff_const.mul hv0)).prodMk contDiff_const).contDiffOn
  · -- Topological embedding via continuous left inverse `q ↦ fun _ => (q.1 - a) / b`.
    have hcont_f : Continuous (fun v : OpenDisk 1 => f v.1) := by
      have hv0 : Continuous (fun v : OpenDisk 1 => v.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      exact (continuous_const.add (continuous_const.mul hv0)).prodMk continuous_const
    let inv : ℝ × ℝ → (Fin 1 → ℝ) := fun q _ => (q.1 - a) / b
    have hcont_inv : Continuous inv :=
      continuous_pi fun _ => (continuous_fst.sub continuous_const).div_const b
    have hli : Function.LeftInverse inv f := by
      intro v
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      dsimp [inv, f]
      field_simp [ne_of_gt hb]
      ring
    have hind : Topology.IsInducing (fun v : OpenDisk 1 => f v.1) := by
      have hcomp : Topology.IsInducing (inv ∘ (fun v : OpenDisk 1 => f v.1)) := by
        have : inv ∘ (fun v : OpenDisk 1 => f v.1) = Subtype.val := by
          ext v i; exact congrFun (hli v.1) i
        rw [this]
        exact Topology.IsInducing.subtypeVal
      exact Topology.IsInducing.of_comp hcont_f hcont_inv hcomp
    have hinj : Function.Injective (fun v : OpenDisk 1 => f v.1) := by
      intro v₁ v₂ heq
      exact Subtype.ext (by
        have h := congrArg inv heq
        change inv (f v₁.1) = inv (f v₂.1) at h
        rwa [hli v₁.1, hli v₂.1] at h)
    exact ⟨hind, hinj⟩
  · intro x _ v₁ hv₁ v₂ hv₂ h1 h2
    rw [rotAct_orbit_iff] at h1 h2
    have hsq : (a + b * v₁ 0) ^ 2 = (a + b * v₂ 0) ^ 2 := by
      dsimp [f] at h1 h2; linarith
    have hv1_lt : v₁ 0 ^ 2 < 1 := by
      simpa [OpenDisk, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hv₁
    have hv2_lt : v₂ 0 ^ 2 < 1 := by
      simpa [OpenDisk, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hv₂
    have hv1_gt : -1 < v₁ 0 := by nlinarith
    have hv2_gt : -1 < v₂ 0 := by nlinarith
    have hpos1 : 0 < a + b * v₁ 0 := by nlinarith
    have hpos2 : 0 < a + b * v₂ 0 := by nlinarith
    have heq : a + b * v₁ 0 = a + b * v₂ 0 := by nlinarith
    exact Prod.ext heq rfl

private lemma rotAct_covered_restricted_one (p : ℝ × ℝ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ CoveredByRestrictedEmbeddings rotAct Set.univ U 1 := by
  by_cases hp0 : p = (0, 0)
  · subst hp0
    let U : Set (ℝ × ℝ) := { q | q.1 ^ 2 + q.2 ^ 2 < 4 }
    have hU : IsOpen U :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    let dims : Fin 2 → ℕ := fun i => i.val
    let fs : ∀ i : Fin 2, (Fin (dims i) → ℝ) → ℝ × ℝ := fun i =>
      match i with
      | ⟨0, _⟩ => fun _ => (0, 0)
      | ⟨1, _⟩ => fun v => (1 + 1 * v 0, 0)
    refine ⟨U, hU, by norm_num [U], 2, dims, fs, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i
      fin_cases i
      · change IsRestrictedOrbitEmbedding rotAct Set.univ 0 (fun _ => (0, 0))
        refine ⟨⟨contDiffOn_const, fun _ _ => trivial⟩, ?_, ?_⟩
        · have hsub : Subsingleton (OpenDisk 0) :=
            ⟨fun a b => Subtype.ext (funext fun j => Fin.elim0 j)⟩
          have hind : Topology.IsInducing (fun _ : OpenDisk 0 => ((0 : ℝ), (0 : ℝ))) := by
            refine ⟨TopologicalSpace.ext (funext fun s => propext ?_)⟩
            by_cases hne : s.Nonempty
            · have hsu : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x => by
                rcases hne with ⟨y, hy⟩
                rwa [hsub.elim x y]
              subst hsu
              simp
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              subst hne
              simp
          exact ⟨hind, fun a b _ => hsub.elim a b⟩
        · intro _ _ _ _ _ _ _ _; rfl
      · change IsRestrictedOrbitEmbedding rotAct Set.univ 1 (fun v : Fin 1 → ℝ => (1 + 1 * v 0, 0))
        exact isRestricted_rotAct_ray (a := 1) (b := 1) (by norm_num) (by norm_num)
    · intro q ⟨hqU, _⟩
      by_cases hq0 : q = (0, 0)
      · refine ⟨0, 0, ?_, ?_⟩
        · change ∑ i : Fin 0, ((0 : ℝ) ^ 2) < 1; simp
        · rw [hq0]; exact ⟨0, rotAct_zero _⟩
      · have hrpos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
          rcases q with ⟨qx, qy⟩
          by_contra hle
          push Not at hle
          have h1 : qx = 0 := by nlinarith
          have h2 : qy = 0 := by nlinarith
          exact hq0 (Prod.ext h1 h2)
        set r : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
        have hr0 : 0 < r := Real.sqrt_pos.mpr hrpos
        have hqU' : q.1 ^ 2 + q.2 ^ 2 < (2 : ℝ) ^ 2 := by
          have : q.1 ^ 2 + q.2 ^ 2 < 4 := hqU; linarith
        have hr2 : r < 2 := (Real.sqrt_lt' (by norm_num)).mpr hqU'
        refine ⟨1, fun _ => r - 1, ?_, ?_⟩
        · change ∑ i : Fin 1, ((r - 1) ^ 2) < 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
          nlinarith
        · change q ∈ Orbit rotAct (1 + 1 * (r - 1), 0)
          rw [rotAct_orbit_iff]
          have hsq : r ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (le_of_lt hrpos)
          linarith
  · have hrpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases p with ⟨px, py⟩
      by_contra hle
      push Not at hle
      exact hp0 (Prod.ext (by nlinarith) (by nlinarith))
    set r : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hrpos
    have hrsq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (le_of_lt hrpos)
    let U : Set (ℝ × ℝ) := { q | (r / 2) ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < (3 * r / 2) ^ 2 }
    have hU : IsOpen U :=
      (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
    have hpU : p ∈ U := ⟨by nlinarith, by nlinarith⟩
    refine ⟨U, hU, hpU, 1, fun _ => 1, fun _ v => (r + (r / 2) * v 0, 0),
      fun _ => le_rfl, fun _ => isRestricted_rotAct_ray (by linarith) (by linarith), ?_⟩
    intro q ⟨hqU, _⟩
    have hqpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_trans (by positivity) hqU.1
    set rq : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
    have hrq_sq : rq ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (le_of_lt hqpos)
    have hrq1 : r / 2 < rq := by
      have : r / 2 = Real.sqrt ((r / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      rw [this]
      exact Real.sqrt_lt_sqrt (by positivity) hqU.1
    have hrq2 : rq < 3 * r / 2 := (Real.sqrt_lt' (by linarith)).mpr hqU.2
    set s : ℝ := (rq - r) / (r / 2)
    have hs_lt : s ^ 2 < 1 := by
      have h1 : -1 < s := by
        dsimp [s]; rw [lt_div_iff₀ (by linarith : 0 < r / 2)]; linarith
      have h2 : s < 1 := by
        dsimp [s]; rw [div_lt_iff₀ (by linarith : 0 < r / 2)]; linarith
      nlinarith
    refine ⟨0, fun _ => s, ?_, ?_⟩
    · change ∑ i : Fin 1, (s ^ 2) < 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      exact hs_lt
    · change q ∈ Orbit rotAct (r + (r / 2) * s, 0)
      rw [rotAct_orbit_iff]
      have hval : r + (r / 2) * s = rq := by
        dsimp [s]; field_simp [ne_of_gt hr]; ring
      rw [hval]
      linarith

private lemma rotAct_has_both_modalities (p : ℝ × ℝ) :
    HasSmoothModality rotAct Set.univ p 1 ∧ HasRestrictedModality rotAct Set.univ p 1 := by
  rcases rotAct_covered_restricted_one p with ⟨U, hU, hpU, N, dims, fs, hdims, hrest, hcov⟩
  have hcov_smooth : CoveredBySmoothFamilies rotAct Set.univ U 1 :=
    ⟨N, dims, fs, hdims, fun i => (hrest i).1, hcov⟩
  have hcov_rest : CoveredByRestrictedEmbeddings rotAct Set.univ U 1 :=
    ⟨N, dims, fs, hdims, hrest, hcov⟩
  refine ⟨⟨⟨U, hU, hpU, hcov_smooth⟩, ?_⟩, ⟨⟨U, hU, hpU, hcov_rest⟩, ?_⟩⟩
  · intro m' hm' V hV hpV
    have hm'0 : m' = 0 := Nat.lt_one_iff.mp hm'
    subst hm'0
    exact rotAct_not_covered_zero p hV hpV
  · intro m' hm' V hV hpV hcovV
    have hm'0 : m' = 0 := Nat.lt_one_iff.mp hm'
    subst hm'0
    rcases hcovV with ⟨N', dims', fs', hdims', hrest', hcov'⟩
    exact rotAct_not_covered_zero p hV hpV
      ⟨N', dims', fs', hdims', fun i => (hrest' i).1, hcov'⟩

end OMA.P_mo_444232

open OMA.P_mo_444232 in
theorem OMA.solution : type_of% @OMA.S_mo_444232.main :=
  ⟨⟨kroneckerAct_contDiff, kroneckerAct_zero, kroneckerAct_add,
    fun t _ hp => kroneckerAct_mem_torus t hp⟩,
   fun _ hp => kronecker_has_smooth_modality hp,
   fun _ hm _ hfc hfT hfinj => kronecker_no_injective_disk_section hm hfc hfT hfinj,
   fun _ hp m => kronecker_no_restricted_modality hp m,
   ⟨rotAct_contDiff, rotAct_zero, rotAct_add, rotAct_has_both_modalities⟩⟩
