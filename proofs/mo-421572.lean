import OMAStatements.S_mo_421572
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof of MO-421572: Non-equivalence of Besov space norms at smoothness index s = 1

For every `d ≥ 1` and every `1 ≤ p, q ≤ ∞`, we show that neither `besovNorm0` nor
`besovNorm2` is dominated by a constant multiple of `besovNorm`, even on `C_c^∞(ℝ^d)`.

The proof splits into four cases using a product of 1D smooth bump functions `φ`:
1. `besovNorm0`, `q < ∞`: `f = φ` has `besovNorm < ∞` while `besovNorm0 = ∞`.
2. `besovNorm2`, `q < ∞`: `f_n(x) = 4^{-n} sin(4^n x_0) φ(x)` has uniformly bounded
   `besovNorm` while `besovNorm2 → ∞` as `n → ∞`.
3. `besovNorm0`, `q = ∞`: lacunary sums `F_N(x) = φ(x) ∑_{k=1}^N 4^{-k} sin(4^k x_0)` have
   uniformly bounded `besovNorm` while `besovNorm0 → ∞` via an elementary `L^1-L^2-L^4`
   Paley-Zygmund bound on `S_N(t) = ∑_{k=1}^N cos(4^k t)`.
4. `besovNorm2`, `q = ∞`: the same lacunary sums `F_N` have `besovNorm2 → ∞` by averaging
   `∫_0^1 ∫_0^{2π} |S_N(x) - S_N(x + t)| dx dt`.
-/

namespace OMA.P_mo_421572

open MeasureTheory Set Filter Finset
open scoped ContDiff
open OMA.S_mo_421572

/-! ### Section 1: Geometry, Boxes, Cubes, and Uniform L^p Bounds -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

noncomputable def e0 (d : ℕ) : E d := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)

lemma norm_e0 (d : ℕ) : ‖e0 d‖ = 1 := by
  simp [e0]

lemma e0_apply_zero (d : ℕ) : e0 d 0 = 1 := by
  simp [e0]

lemma e0_apply_succ (d : ℕ) (j : Fin d) : e0 d j.succ = 0 := by
  simp [e0]

lemma add_smul_e0_zero {d : ℕ} (x : E d) (t : ℝ) : (x + t • e0 d) 0 = x 0 + t := by
  simp [e0_apply_zero]

lemma add_smul_e0_succ {d : ℕ} (x : E d) (t : ℝ) (j : Fin d) :
    (x + t • e0 d) j.succ = x j.succ := by
  simp [e0_apply_succ]

def box (d : ℕ) (a b : ℝ) : Set (E d) :=
  {x | x 0 ∈ Icc a b ∧ ∀ j : Fin d, x j.succ ∈ Icc (0 : ℝ) 1}

def cube (d : ℕ) (R : ℝ) : Set (E d) :=
  {x | ∀ i : Fin (d + 1), x i ∈ Icc (-R) R}

/-- Measure-preserving equivalence splitting `E d` into its 0-th coordinate and the rest. -/
noncomputable def splitEquiv (d : ℕ) : E d ≃ᵐ ℝ × (Fin d → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)

lemma splitEquiv_apply_fst {d : ℕ} (x : E d) : (splitEquiv d x).1 = x 0 := rfl

lemma splitEquiv_apply_snd {d : ℕ} (x : E d) (j : Fin d) : (splitEquiv d x).2 j = x j.succ := rfl

lemma measurePreserving_splitEquiv (d : ℕ) :
    MeasurePreserving (splitEquiv d) volume volume := by
  unfold splitEquiv
  exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1)))

lemma box_eq_preimage (d : ℕ) (a b : ℝ) :
    box d a b = (splitEquiv d) ⁻¹' (Icc a b ×ˢ Set.univ.pi (fun _ : Fin d => Icc (0 : ℝ) 1)) := by
  ext x
  simp only [box, mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi,
    splitEquiv_apply_fst, splitEquiv_apply_snd]

lemma measurableSet_box (d : ℕ) (a b : ℝ) : MeasurableSet (box d a b) := by
  rw [box_eq_preimage]
  exact (splitEquiv d).measurable
    (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc))

lemma volume_box {d : ℕ} {a b : ℝ} :
    volume (box d a b) = ENNReal.ofReal (b - a) := by
  rw [box_eq_preimage, (measurePreserving_splitEquiv d).measure_preimage
    (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

lemma lintegral_box_comp_zero {d : ℕ} (a b : ℝ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x in box d a b, f (x 0) = ∫⁻ t in Icc a b, f t := by
  let S : Set (ℝ × (Fin d → ℝ)) := Icc a b ×ˢ Set.univ.pi (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hcomp : ∀ x : E d, f (x 0) = (fun p : ℝ × (Fin d → ℝ) => f p.1) (splitEquiv d x) :=
    fun _ => rfl
  simp_rw [hcomp]
  rw [box_eq_preimage]
  have hmp := measurePreserving_splitEquiv d
  rw [hmp.setLIntegral_comp_preimage_emb (splitEquiv d).measurableEmbedding
    (fun p : ℝ × (Fin d → ℝ) => f p.1) S]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [MeasureTheory.lintegral_prod (f := fun p : ℝ × (Fin d → ℝ) => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one]

lemma cube_eq_preimage (d : ℕ) (R : ℝ) :
    cube d R = (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin (d + 1) => Icc (-R) R) := by
  ext x
  simp only [cube, mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rfl

lemma isCompact_cube (d : ℕ) (R : ℝ) : IsCompact (cube d R) := by
  have h : cube d R = (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ''
      Set.univ.pi (fun _ : Fin (d + 1) => Icc (-R) R) := by
    ext x
    constructor
    · intro hx
      refine ⟨EuclideanSpace.equiv (Fin (d + 1)) ℝ x, ?_, by simp⟩
      intro i _
      exact hx i
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous

lemma volume_cube {d : ℕ} {R : ℝ} :
    volume (cube d R) = ENNReal.ofReal (2 * R) ^ (d + 1) := by
  rw [cube_eq_preimage,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc, two_mul, sub_neg_eq_add]

lemma rpow_le_self_of_one_le {a : ENNReal} (ha : 1 ≤ a) {r : ℝ} (hr1 : r ≤ 1) :
    a ^ r ≤ a := by
  calc a ^ r ≤ a ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le ha hr1
    _ = a := ENNReal.rpow_one a

/-- Uniform `L^p` upper bound for functions supported in `cube d R` (`R ≥ 1`), valid for all
`1 ≤ p ≤ ∞`. -/
lemma eLpNorm_le_of_support_cube {d : ℕ} {p : ENNReal} (hp : 1 ≤ p) {R M : ℝ} (hR : 1 ≤ R)
    {g : E d → ℝ} (hsupp : g.support ⊆ cube d R) (hbound : ∀ x, |g x| ≤ M) :
    eLpNorm g p volume ≤ ENNReal.ofReal (M * (2 * R) ^ (d + 1)) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  have h1 : eLpNorm g p (volume.restrict (cube d R)) ≤
      (volume.restrict (cube d R) Set.univ) ^ p.toReal⁻¹ * ENNReal.ofReal M :=
    eLpNorm_le_of_ae_bound (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x)
  rw [Measure.restrict_apply_univ, volume_cube] at h1
  have hvol1 : (1 : ENNReal) ≤ ENNReal.ofReal (2 * R) ^ (d + 1) := by
    rw [← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by linarith))
  have hinv1 : p.toReal⁻¹ ≤ 1 := by
    by_cases hpt : p = ⊤
    · simp [hpt]
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hpt hp
      exact inv_le_one_of_one_le₀ hp1
  have hpow : (ENNReal.ofReal (2 * R) ^ (d + 1)) ^ p.toReal⁻¹ ≤ ENNReal.ofReal (2 * R) ^ (d + 1) :=
    rpow_le_self_of_one_le hvol1 hinv1
  calc eLpNorm g p (volume.restrict (cube d R))
      ≤ ENNReal.ofReal (2 * R) ^ (d + 1) * ENNReal.ofReal M :=
        h1.trans (mul_le_mul' hpow le_rfl)
    _ = ENNReal.ofReal M * ENNReal.ofReal ((2 * R) ^ (d + 1)) := by
        rw [mul_comm, ENNReal.ofReal_pow (by linarith)]
    _ = ENNReal.ofReal (M * (2 * R) ^ (d + 1)) := by
        by_cases hM : 0 ≤ M
        · rw [ENNReal.ofReal_mul hM]
        · have hM0 : M ≤ 0 := le_of_not_ge hM
          have hM' : M * (2 * R) ^ (d + 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hM0 (pow_nonneg (by linarith) _)
          simp [ENNReal.ofReal_of_nonpos hM0, ENNReal.ofReal_of_nonpos hM']

/-- Uniform `L^p` lower bound via `L^1` on `box d a b`, valid for all `1 ≤ p ≤ ∞`. -/
lemma lintegral_box_le_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ENNReal}
    (hp : 1 ≤ p) {a b : ℝ} {g : E d → F}
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x in box d a b, ‖g x‖ₑ ≤ eLpNorm g p volume * max 1 (ENNReal.ofReal (b - a)) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (box d a b))
    (p := 1) (q := p) hp hg.restrict
  rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, volume_box] at h1
  have hmono : eLpNorm g p (volume.restrict (box d a b)) ≤ eLpNorm g p volume :=
    eLpNorm_mono_measure g Measure.restrict_le_self
  have hexp0 : 0 ≤ (1 : ℝ) / (1 : ENNReal).toReal - 1 / p.toReal := by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    by_cases hpt : p = ⊤
    · simp [hpt]
    · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
      exact div_le_one_of_le₀ hp1 (by linarith)
  have hexp1 : (1 : ℝ) / (1 : ENNReal).toReal - 1 / p.toReal ≤ 1 := by
    simp only [ENNReal.toReal_one, div_one, sub_le_self_iff]
    exact div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hpow : ENNReal.ofReal (b - a) ^ ((1 : ℝ) / (1 : ENNReal).toReal - 1 / p.toReal) ≤
      max 1 (ENNReal.ofReal (b - a)) := by
    calc ENNReal.ofReal (b - a) ^ ((1 : ℝ) / (1 : ENNReal).toReal - 1 / p.toReal)
        ≤ (max 1 (ENNReal.ofReal (b - a))) ^ ((1 : ℝ) / (1 : ENNReal).toReal - 1 / p.toReal) :=
          ENNReal.rpow_le_rpow (le_max_right _ _) hexp0
      _ ≤ max 1 (ENNReal.ofReal (b - a)) :=
          rpow_le_self_of_one_le (le_max_left _ _) hexp1
  exact h1.trans (mul_le_mul' hmono hpow)

/-! ### Section 2: Second-Difference Bound & Smooth Product Bump Function `φ` -/

lemma second_diff_le_of_second_deriv {γ γ' γ'' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ t, HasDerivAt γ (γ' t) t) (h2 : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hb : ∀ t, |γ'' t| ≤ K) :
    |2 * γ 0 - γ 1 - γ (-1)| ≤ 2 * K := by
  have hdiff1 : ∀ t, DifferentiableAt ℝ γ t := fun t => (h1 t).differentiableAt
  have hdiff2 : ∀ t, DifferentiableAt ℝ γ' t := fun t => (h2 t).differentiableAt
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ := exists_hasDerivAt_eq_slope γ γ' (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hdiff1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
  obtain ⟨b, ⟨hb1, hb0⟩, hb_eq⟩ := exists_hasDerivAt_eq_slope γ γ' (by norm_num : (-1 : ℝ) < 0)
    (fun t _ => (hdiff1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
  have hba : b < a := hb0.trans ha0
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope γ' γ'' hba
    (fun t _ => (hdiff2 t).continuousAt.continuousWithinAt) (fun t _ => h2 t)
  have hga : γ' a = γ 1 - γ 0 := by linarith
  have hgb : γ' b = γ 0 - γ (-1) := by linarith
  have hdiff_eq : 2 * γ 0 - γ 1 - γ (-1) = -(γ' a - γ' b) := by linarith
  have hgc : γ' a - γ' b = γ'' c * (a - b) := by
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    rw [hc, div_mul_cancel₀ _ hne]
  rw [hdiff_eq, abs_neg, hgc, abs_mul, abs_of_pos (sub_pos.mpr hba)]
  have hab2 : a - b ≤ 2 := by linarith
  calc |γ'' c| * (a - b) ≤ K * (a - b) := mul_le_mul_of_nonneg_right (hb c) (sub_pos.mpr hba).le
    _ ≤ K * 2 := mul_le_mul_of_nonneg_left hab2 hK
    _ = 2 * K := mul_comm K 2

noncomputable def ψBump : ContDiffBump (0 : ℝ) :=
  ⟨10, 12, by norm_num, by norm_num⟩

noncomputable def ψ : ℝ → ℝ := ψBump

lemma ψ_contDiff : ContDiff ℝ ∞ ψ := ψBump.contDiff

lemma ψ_hasCompactSupport : HasCompactSupport ψ := ψBump.hasCompactSupport

lemma ψ_nonneg (t : ℝ) : 0 ≤ ψ t := ψBump.nonneg

lemma ψ_le_one (t : ℝ) : ψ t ≤ 1 := ψBump.le_one

lemma abs_ψ_le_one (t : ℝ) : |ψ t| ≤ 1 := by
  rw [abs_of_nonneg (ψ_nonneg t)]
  exact ψ_le_one t

lemma ψ_eq_one {t : ℝ} (ht : |t| ≤ 10) : ψ t = 1 :=
  ψBump.one_of_mem_closedBall (by simpa [ψBump, Metric.mem_closedBall, Real.dist_eq] using ht)

lemma ψ_eq_zero {t : ℝ} (ht : 12 ≤ |t|) : ψ t = 0 :=
  ψBump.zero_of_le_dist (by simpa [ψBump, Real.dist_eq] using ht)

lemma ψ_deriv_bound : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ t, |deriv ψ t| ≤ M1 := by
  have hcont : Continuous (deriv ψ) := ψ_contDiff.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv ψ) := ψ_hasCompactSupport.deriv
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  simpa [Real.norm_eq_abs] using (hC t).trans (le_max_right 0 C)

lemma ψ_deriv2_bound : ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ t, |deriv (deriv ψ) t| ≤ M2 := by
  have hcd1 : ContDiff ℝ ∞ (deriv ψ) := ψ_contDiff.deriv'
  have hcont : Continuous (deriv (deriv ψ)) := hcd1.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv (deriv ψ)) := ψ_hasCompactSupport.deriv.deriv
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  simpa [Real.norm_eq_abs] using (hC t).trans (le_max_right 0 C)

noncomputable def φ (d : ℕ) (x : E d) : ℝ := ∏ i : Fin (d + 1), ψ (x i)

lemma proj_contDiff (d : ℕ) (i : Fin (d + 1)) : ContDiff ℝ ∞ (fun x : E d => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma φ_contDiff (d : ℕ) : ContDiff ℝ ∞ (φ d) := by
  unfold φ
  have h : ∀ s : Finset (Fin (d + 1)), ContDiff ℝ ∞ (fun x : E d => ∏ i ∈ s, ψ (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simpa [Finset.prod_insert ha] using (ψ_contDiff.comp (proj_contDiff d a)).mul ih
  exact h univ

lemma φ_nonneg {d : ℕ} (x : E d) : 0 ≤ φ d x :=
  Finset.prod_nonneg fun i _ => ψ_nonneg (x i)

lemma φ_le_one {d : ℕ} (x : E d) : φ d x ≤ 1 :=
  Finset.prod_le_one (fun i _ => ψ_nonneg (x i)) (fun i _ => ψ_le_one (x i))

lemma abs_φ_le_one {d : ℕ} (x : E d) : |φ d x| ≤ 1 := by
  rw [abs_of_nonneg (φ_nonneg x)]
  exact φ_le_one x

lemma φ_eq_one {d : ℕ} {x : E d} (hx : ∀ i, |x i| ≤ 10) : φ d x = 1 :=
  Finset.prod_eq_one fun i _ => ψ_eq_one (hx i)

lemma φ_eventuallyEq_one {d : ℕ} {x : E d} (hx : ∀ i, |x i| < 10) :
    φ d =ᶠ[nhds x] fun _ => (1 : ℝ) := by
  have hopen : IsOpen {y : E d | ∀ i : Fin (d + 1), |y i| < 10} := by
    have heq : {y : E d | ∀ i : Fin (d + 1), |y i| < 10} =
        ⋂ i : Fin (d + 1), {y : E d | |y i| < 10} := by ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs) continuous_const
  refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ?_
  exact φ_eq_one fun i => (hy i).le

lemma φ_support_subset_cube (d : ℕ) : (φ d).support ⊆ cube d 12 := by
  intro x hx i
  simp only [Function.mem_support, φ] at hx
  have hne : ψ (x i) ≠ 0 := fun h0 => hx (Finset.prod_eq_zero (mem_univ i) h0)
  have hlt : |x i| < 12 := lt_of_not_ge fun hge => hne (ψ_eq_zero hge)
  exact abs_le.mp hlt.le

lemma φ_hasCompactSupport (d : ℕ) : HasCompactSupport (φ d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_cube d 12) (φ_support_subset_cube d)

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs, Finset.sum_insert hjs]
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : |∏ i ∈ s, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i hi => ha i (mem_insert_of_mem hi))
    have hbj : |b j| ≤ 1 := hb j (mem_insert_self j s)
    calc |(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a j - b j) * ∏ i ∈ s, a i| + |b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a j - b j| * |∏ i ∈ s, a i| + |b j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a j - b j| * 1 + 1 * |∏ i ∈ s, a i - ∏ i ∈ s, b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hbj (abs_nonneg _))
      _ ≤ |a j - b j| + ∑ i ∈ s, |a i - b i| := by
          simp only [mul_one, one_mul]
          exact add_le_add le_rfl (ih (fun i hi => ha i (mem_insert_of_mem hi))
            (fun i hi => hb i (mem_insert_of_mem hi)))

lemma ψ_lipschitz : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ s t, |ψ s - ψ t| ≤ M1 * |s - t| := by
  obtain ⟨M1, hM1, hbd⟩ := ψ_deriv_bound
  refine ⟨M1, hM1, fun s t => ?_⟩
  have hdiff : ∀ u, DifferentiableAt ℝ ψ u := fun u => (ψ_contDiff.differentiable (by simp)) u
  rcases eq_or_ne s t with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hlt
        (fun u _ => (hdiff u).continuousAt.continuousWithinAt)
        (fun u _ => (hdiff u).hasDerivAt)
      have h1 : ψ t - ψ s = deriv ψ c * (t - s) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [← abs_neg (ψ s - ψ t), neg_sub, h1, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hgt
        (fun u _ => (hdiff u).continuousAt.continuousWithinAt)
        (fun u _ => (hdiff u).hasDerivAt)
      have h1 : ψ s - ψ t = deriv ψ c * (s - t) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      rw [h1, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)

lemma φ_lipschitz (d : ℕ) : ∃ L1 : ℝ, 0 ≤ L1 ∧ ∀ x v : E d, |φ d (x + v) - φ d x| ≤ L1 * ‖v‖ := by
  obtain ⟨M1, hM1, hlip⟩ := ψ_lipschitz
  refine ⟨(d + 1 : ℝ) * M1, by positivity, fun x v => ?_⟩
  unfold φ
  calc |∏ i : Fin (d + 1), ψ ((x + v) i) - ∏ i : Fin (d + 1), ψ (x i)|
      ≤ ∑ i : Fin (d + 1), |ψ ((x + v) i) - ψ (x i)| :=
        abs_prod_sub_prod_le univ _ _ (fun _ _ => abs_ψ_le_one _) (fun _ _ => abs_ψ_le_one _)
    _ ≤ ∑ _i : Fin (d + 1), M1 * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hlip (x i + v i) (x i)
        simp only [add_sub_cancel_left] at h1
        have h2 : |v i| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hM1)
    _ = (d + 1 : ℝ) * M1 * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma φ_second_diff (d : ℕ) :
    ∃ L2 : ℝ, 0 ≤ L2 ∧ ∀ x v : E d, |2 * φ d x - φ d (x + v) - φ d (x - v)| ≤ L2 * ‖v‖ ^ 2 := by
  obtain ⟨M1, hM1, hb1⟩ := ψ_deriv_bound
  obtain ⟨M2, hM2, hb2⟩ := ψ_deriv2_bound
  have hdiff1 : ∀ u, HasDerivAt ψ (deriv ψ u) u :=
    fun u => (ψ_contDiff.differentiable (by simp) u).hasDerivAt
  have hdiff2 : ∀ u, HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u := fun u =>
    ((ψ_contDiff.deriv' : ContDiff ℝ ∞ (deriv ψ)).differentiable (by simp) u).hasDerivAt
  refine ⟨2 * ((d + 1 : ℝ) * M2 + (d + 1 : ℝ) * (d + 1 : ℝ) * M1 ^ 2), by positivity, fun x v => ?_⟩
  let f : Fin (d + 1) → ℝ → ℝ := fun i t => ψ (x i + t * v i)
  let f' : Fin (d + 1) → ℝ → ℝ := fun i t => deriv ψ (x i + t * v i) * v i
  let f'' : Fin (d + 1) → ℝ → ℝ := fun i t => deriv (deriv ψ) (x i + t * v i) * v i * v i
  have hf1 : ∀ i t, HasDerivAt (f i) (f' i t) t := fun i t => by
    have hlin : HasDerivAt (fun t => x i + t * v i) (v i) t := by
      simpa using (hasDerivAt_id t |>.mul_const (v i)).const_add (x i)
    exact (hdiff1 (x i + t * v i)).comp t hlin
  have hf2 : ∀ i t, HasDerivAt (f' i) (f'' i t) t := fun i t => by
    have hlin : HasDerivAt (fun t => x i + t * v i) (v i) t := by
      simpa using (hasDerivAt_id t |>.mul_const (v i)).const_add (x i)
    exact ((hdiff2 (x i + t * v i)).comp t hlin).mul_const (v i)
  let γ : ℝ → ℝ := fun t => ∏ i : Fin (d + 1), f i t
  let γ' : ℝ → ℝ := fun t => ∑ i : Fin (d + 1), (∏ j ∈ univ.erase i, f j t) * f' i t
  let γ'' : ℝ → ℝ := fun t =>
    ∑ i : Fin (d + 1),
      ((∑ k ∈ univ.erase i, (∏ j ∈ (univ.erase i).erase k, f j t) * f' k t) * f' i t +
        (∏ j ∈ univ.erase i, f j t) * f'' i t)
  have hγ1 : ∀ t, HasDerivAt γ (γ' t) t := fun t => by
    have h0 := HasDerivAt.finsetProd (u := (univ : Finset (Fin (d + 1)))) (fun i _ => hf1 i t)
    have heq : (∏ i : Fin (d + 1), f i) = γ := by ext u; simp [γ, Finset.prod_apply]
    rw [heq] at h0
    simpa [γ', smul_eq_mul] using h0
  have hγ2 : ∀ t, HasDerivAt γ' (γ'' t) t := fun t => by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hp0 := HasDerivAt.finsetProd (u := univ.erase i) (fun k _ => hf1 k t)
    have heq : (∏ j ∈ univ.erase i, f j) = fun u => ∏ j ∈ univ.erase i, f j u := by
      ext u; simp [Finset.prod_apply]
    rw [heq] at hp0
    have hp : HasDerivAt (fun t => ∏ j ∈ univ.erase i, f j t)
        (∑ k ∈ univ.erase i, (∏ j ∈ (univ.erase i).erase k, f j t) * f' k t) t := by
      simpa [smul_eq_mul] using hp0
    exact hp.mul (hf2 i t)
  have hγ''_bd : ∀ t, |γ'' t| ≤ ((d + 1 : ℝ) * M2 + (d + 1 : ℝ) * (d + 1 : ℝ) * M1 ^ 2) * ‖v‖ ^ 2 := by
    intro t
    have hprod_le : ∀ s : Finset (Fin (d + 1)), |∏ j ∈ s, f j t| ≤ 1 := fun s => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_ψ_le_one _)
    have hvi : ∀ i : Fin (d + 1), |v i| ≤ ‖v‖ := fun i => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hf'_bd : ∀ i, |f' i t| ≤ M1 * ‖v‖ := fun i => by
      simp only [f', abs_mul]
      exact mul_le_mul (hb1 _) (hvi i) (abs_nonneg _) hM1
    have hf''_bd : ∀ i, |f'' i t| ≤ M2 * ‖v‖ ^ 2 := fun i => by
      simp only [f'', abs_mul]
      calc |deriv (deriv ψ) (x i + t * v i)| * |v i| * |v i|
          ≤ M2 * ‖v‖ * ‖v‖ :=
            mul_le_mul (mul_le_mul (hb2 _) (hvi i) (abs_nonneg _) hM2) (hvi i) (abs_nonneg _)
              (by positivity)
        _ = M2 * ‖v‖ ^ 2 := by ring
    calc |γ'' t|
        ≤ ∑ i : Fin (d + 1),
            (|(∑ k ∈ univ.erase i, (∏ j ∈ (univ.erase i).erase k, f j t) * f' k t) * f' i t| +
              |(∏ j ∈ univ.erase i, f j t) * f'' i t|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)
      _ ≤ ∑ _i : Fin (d + 1), ((d + 1 : ℝ) * M1 ^ 2 * ‖v‖ ^ 2 + M2 * ‖v‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
          · rw [abs_mul]
            have hsum_bd : |∑ k ∈ univ.erase i, (∏ j ∈ (univ.erase i).erase k, f j t) * f' k t| ≤
                (d + 1 : ℝ) * (M1 * ‖v‖) := by
              calc |∑ k ∈ univ.erase i, (∏ j ∈ (univ.erase i).erase k, f j t) * f' k t|
                  ≤ ∑ k ∈ univ.erase i, |(∏ j ∈ (univ.erase i).erase k, f j t) * f' k t| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _k ∈ univ.erase i, (M1 * ‖v‖) := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    rw [abs_mul]
                    calc |∏ j ∈ (univ.erase i).erase k, f j t| * |f' k t|
                        ≤ 1 * (M1 * ‖v‖) := mul_le_mul (hprod_le _) (hf'_bd k) (abs_nonneg _) zero_le_one
                      _ = M1 * ‖v‖ := one_mul _
                _ = ((univ.erase i).card : ℝ) * (M1 * ‖v‖) := by simp [nsmul_eq_mul]
                _ ≤ (d + 1 : ℝ) * (M1 * ‖v‖) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    have hcard : (univ.erase i).card ≤ (univ : Finset (Fin (d + 1))).card :=
                      Finset.card_le_card (Finset.erase_subset _ _)
                    have hcard' : ((univ.erase i).card : ℝ) ≤ ((univ : Finset (Fin (d + 1))).card : ℝ) :=
                      (Nat.cast_le (α := ℝ)).mpr hcard
                    exact hcard'.trans_eq (by simp)
            calc |∑ k ∈ univ.erase i, (∏ j ∈ (univ.erase i).erase k, f j t) * f' k t| * |f' i t|
                ≤ ((d + 1 : ℝ) * (M1 * ‖v‖)) * (M1 * ‖v‖) :=
                  mul_le_mul hsum_bd (hf'_bd i) (abs_nonneg _) (by positivity)
              _ = (d + 1 : ℝ) * M1 ^ 2 * ‖v‖ ^ 2 := by ring
          · rw [abs_mul]
            calc |∏ j ∈ univ.erase i, f j t| * |f'' i t|
                ≤ 1 * (M2 * ‖v‖ ^ 2) := mul_le_mul (hprod_le _) (hf''_bd i) (abs_nonneg _) zero_le_one
              _ = M2 * ‖v‖ ^ 2 := one_mul _
      _ = ((d + 1 : ℝ) * M2 + (d + 1 : ℝ) * (d + 1 : ℝ) * M1 ^ 2) * ‖v‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hres := second_diff_le_of_second_deriv (by positivity) hγ1 hγ2 hγ''_bd
  have hγ0 : γ 0 = φ d x := by simp [γ, f, φ]
  have hγ1' : γ 1 = φ d (x + v) := by simp [γ, f, φ]
  have hγm1 : γ (-1) = φ d (x - v) := by
    simp only [γ, f, φ]
    congr 1; ext i; congr 1
    change x i + (-1) * v i = x i - v i
    ring
  rw [hγ0, hγ1', hγm1] at hres
  linarith

/-! ### Section 3: Discrete Leibniz Rule, Elementary Integrals & Dyadic Bounds -/

lemma second_diff_mul_eq (g0 gp gm p0 pp pm : ℝ) :
    2 * (g0 * p0) - gp * pp - gm * pm =
      (2 * g0 - gp - gm) * p0 + g0 * (2 * p0 - pp - pm) +
      (gp - g0) * (p0 - pp) + (gm - g0) * (p0 - pm) := by
  ring

lemma second_diff_support_cube {d : ℕ} (g : ℝ → ℝ) {v : E d} (hv : ‖v‖ ≤ 1) :
    (fun x : E d => 2 * (g (x 0) * φ d x) - g ((x + v) 0) * φ d (x + v) -
      g ((x - v) 0) * φ d (x - v)).support ⊆ cube d 13 := by
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra hnot
  simp only [cube, mem_ofPred_eq, Set.mem_Icc] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hvi : |v i| ≤ 1 := by
    have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    exact h1.trans hv
  have hxi : 13 < |x i| := by
    by_cases hneg : x i < -13
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · have hpos : 13 < x i := hi (not_lt.mp hneg)
      exact lt_of_lt_of_le hpos (le_abs_self _)
  have hx0 : φ d x = 0 :=
    Finset.prod_eq_zero (mem_univ i) (ψ_eq_zero (by linarith))
  have hxp : φ d (x + v) = 0 := by
    refine Finset.prod_eq_zero (mem_univ i) (ψ_eq_zero ?_)
    have htri : |x i| ≤ |x i + v i| + |v i| := by
      have := abs_sub (x i + v i) (v i)
      simpa [add_sub_cancel_right] using this
    have htri' : 12 ≤ |x i + v i| := by linarith
    simpa using htri'
  have hxm : φ d (x - v) = 0 := by
    refine Finset.prod_eq_zero (mem_univ i) (ψ_eq_zero ?_)
    have htri : |x i| ≤ |x i - v i| + |v i| := by
      have := abs_add_le (x i - v i) (v i)
      simpa using this
    have htri' : 12 ≤ |x i - v i| := by linarith
    simpa using htri'
  apply hx
  rw [hx0, hxp, hxm]
  ring

lemma ennreal_rpow_le_self_of_le_one {u : ENNReal} (hu : u ≤ 1) {q : ℝ} (hq : 1 ≤ q) :
    u ^ q ≤ u := by
  by_cases hu0 : u = 0
  · subst hu0; rw [ENNReal.zero_rpow_of_pos (by linarith)]
  · have hut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
    rw [← ENNReal.ofReal_toReal hut, ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hu0 hut)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc u.toReal ^ q ≤ u.toReal ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (ENNReal.toReal_pos hu0 hut)
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu) hq
      _ = u.toReal := Real.rpow_one _

lemma lintegral_inv_sq_Ioc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫⁻ h in Ioc a 1, ENNReal.ofReal (a / h ^ 2) ≤ 1 := by
  have hcont : ContinuousOn (fun h : ℝ => a / h ^ 2) (uIcc a 1) := by
    rw [Set.uIcc_of_le ha1]
    refine continuousOn_const.div (continuousOn_pow 2) fun h hh => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le ha0 hh.1).ne'
  have hint : IntervalIntegrable (fun h : ℝ => a / h ^ 2) volume a 1 :=
    hcont.intervalIntegrable
  have hderiv : ∀ h ∈ uIcc a 1, HasDerivAt (fun t : ℝ => -(a / t)) (a / h ^ 2) h := by
    intro h hh
    rw [Set.uIcc_of_le ha1] at hh
    have hh0 : h ≠ 0 := (lt_of_lt_of_le ha0 hh.1).ne'
    have h1 := ((hasDerivAt_const h a).div (hasDerivAt_id h) hh0).neg
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hval : ∫ h in a..1, a / h ^ 2 = 1 - a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [ha0.ne']
    ring
  have hnonneg : ∀ h ∈ Ioc a 1, 0 ≤ a / h ^ 2 := fun h _ => by positivity
  have heq : ∫⁻ h in Ioc a 1, ENNReal.ofReal (a / h ^ 2) = ENNReal.ofReal (∫ h in a..1, a / h ^ 2) := by
    rw [intervalIntegral.integral_of_le ha1,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint.1)
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
  rw [heq, hval]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

/-- Elementary dyadic lower bound for `∫⁻ h in (b / 2^k, b], h⁻¹` without logarithms. -/
lemma lintegral_inv_Ioc_dyadic {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (k : ENNReal) / 2 ≤ ∫⁻ h in Ioc (b / 2 ^ k) b, (ENNReal.ofReal h)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Ioc (b / 2 ^ (k + 1)) b =
        Ioc (b / 2 ^ (k + 1)) (b / 2 ^ k) ∪ Ioc (b / 2 ^ k) b := by
      have h1 : b / 2 ^ (k + 1) ≤ b / 2 ^ k := by
        apply div_le_div_of_nonneg_left hb.le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      have h2 : b / 2 ^ k ≤ b := div_le_self hb.le (one_le_pow₀ (by norm_num))
      exact (Set.Ioc_union_Ioc_eq_Ioc h1 h2).symm
    have hdisj : Disjoint (Ioc (b / 2 ^ (k + 1)) (b / 2 ^ k)) (Ioc (b / 2 ^ k) b) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hblock : (1 : ENNReal) / 2 ≤
        ∫⁻ h in Ioc (b / 2 ^ (k + 1)) (b / 2 ^ k), (ENNReal.ofReal h)⁻¹ := by
      have hconst : ∀ h ∈ Ioc (b / 2 ^ (k + 1)) (b / 2 ^ k),
          (ENNReal.ofReal (b / 2 ^ k))⁻¹ ≤ (ENNReal.ofReal h)⁻¹ := fun h hh =>
        ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hh.2)
      calc (1 : ENNReal) / 2
          = (ENNReal.ofReal (b / 2 ^ k))⁻¹ * ENNReal.ofReal (b / 2 ^ k - b / 2 ^ (k + 1)) := by
            have hsub : b / 2 ^ k - b / 2 ^ (k + 1) = (b / 2 ^ k) / 2 := by
              rw [pow_succ]; ring
            rw [hsub, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
              ENNReal.ofReal_ofNat]
            simp only [div_eq_mul_inv]
            rw [← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
        _ = ∫⁻ _h in Ioc (b / 2 ^ (k + 1)) (b / 2 ^ k), (ENNReal.ofReal (b / 2 ^ k))⁻¹ := by
            rw [setLIntegral_const, Real.volume_Ioc]
        _ ≤ ∫⁻ h in Ioc (b / 2 ^ (k + 1)) (b / 2 ^ k), (ENNReal.ofReal h)⁻¹ :=
            setLIntegral_mono' measurableSet_Ioc hconst
    calc ((k + 1 : ℕ) : ENNReal) / 2
        = (1 : ENNReal) / 2 + (k : ENNReal) / 2 := by
          rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div, add_comm]
      _ ≤ _ := add_le_add hblock ih

lemma lintegral_inv_Ioc_zero_eq_top {b : ℝ} (hb : 0 < b) :
    ∫⁻ h in Ioc (0 : ℝ) b, (ENNReal.ofReal h)⁻¹ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * c.toReal)
  have h1 : c ≤ (k : ENNReal) / 2 := by
    have hct : c ≠ ⊤ := hc.ne
    rw [← ENNReal.ofReal_toReal hct]
    have h2 : c.toReal ≤ (k : ℝ) / 2 := by linarith
    calc ENNReal.ofReal c.toReal ≤ ENNReal.ofReal ((k : ℝ) / 2) := ENNReal.ofReal_le_ofReal h2
      _ = (k : ENNReal) / 2 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hsub : Ioc (b / 2 ^ k) b ⊆ Ioc 0 b := fun h hh => ⟨lt_trans (by positivity) hh.1, hh.2⟩
  exact h1.trans ((lintegral_inv_Ioc_dyadic hb k).trans (lintegral_mono_set hsub))

/-! ### Section 4: Case 1 (`besovNorm0`, `q < ∞`) using `f = φ d` -/

lemma besovNorm_φ_lt_top {d : ℕ} {p q : ENNReal} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    besovNorm (d + 1) p q (φ d) < ⊤ := by
  obtain ⟨L2, hL2, h2⟩ := φ_second_diff d
  have hLp : eLpNorm (φ d) p volume < ⊤ := by
    have h1 := eLpNorm_le_of_support_cube hp (R := 12) (M := 1) (by norm_num)
      (φ_support_subset_cube d) abs_φ_le_one
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  let C : ℝ := L2 * (2 * 13 : ℝ) ^ (d + 1)
  have hC0 : 0 ≤ C := by positivity
  have hsemi : besovSemiNorm
      (fun h =>
        (⨆ (v : E d) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => 2 * φ d x - φ d (x + v) - φ d (x - v)) p volume) /
          ENNReal.ofReal h) q < ⊤ := by
    rw [besovSemiNorm, if_neg hqt]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint : ∫⁻ h in Ioc (0 : ℝ) 1,
        ((⨆ (v : E d) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => 2 * φ d x - φ d (x + v) - φ d (x - v)) p volume) /
          ENNReal.ofReal h) ^ q.toReal / ENNReal.ofReal h ≤
        ENNReal.ofReal C ^ q.toReal := by
      calc ∫⁻ h in Ioc (0 : ℝ) 1, _
          ≤ ∫⁻ _h in Ioc (0 : ℝ) 1, ENNReal.ofReal C ^ q.toReal := by
            refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
            have hh0 : 0 < h := hh.1
            have hh1 : h ≤ 1 := hh.2
            have hsup : ⨆ (v : E d) (_ : ‖v‖ ≤ h),
                eLpNorm (fun x => 2 * φ d x - φ d (x + v) - φ d (x - v)) p volume ≤
                ENNReal.ofReal (C * h ^ 2) := by
              refine iSup₂_le fun v hv => ?_
              have hsupp : (fun x => 2 * φ d x - φ d (x + v) - φ d (x - v)).support ⊆ cube d 13 := by
                simpa using second_diff_support_cube (d := d) (fun _ => 1) (hv.trans hh1)
              have hbd : ∀ x, |2 * φ d x - φ d (x + v) - φ d (x - v)| ≤ L2 * h ^ 2 := fun x =>
                (h2 x v).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg v) hv 2) hL2)
              have hle := eLpNorm_le_of_support_cube hp (R := 13) (M := L2 * h ^ 2) (by norm_num)
                hsupp hbd
              refine hle.trans_eq ?_
              congr 1; simp only [C]; ring
            have hdiv : (⨆ (v : E d) (_ : ‖v‖ ≤ h),
                eLpNorm (fun x => 2 * φ d x - φ d (x + v) - φ d (x - v)) p volume) /
                ENNReal.ofReal h ≤ ENNReal.ofReal C * ENNReal.ofReal h := by
              rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
                (Or.inl ENNReal.ofReal_ne_top)]
              refine hsup.trans_eq ?_
              rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (mul_nonneg hC0 hh0.le)]
              congr 1; ring
            have hpow : ((⨆ (v : E d) (_ : ‖v‖ ≤ h),
                eLpNorm (fun x => 2 * φ d x - φ d (x + v) - φ d (x - v)) p volume) /
                ENNReal.ofReal h) ^ q.toReal ≤
                ENNReal.ofReal C ^ q.toReal * ENNReal.ofReal h := by
              calc _ ≤ (ENNReal.ofReal C * ENNReal.ofReal h) ^ q.toReal :=
                    ENNReal.rpow_le_rpow hdiv hq0.le
                _ = ENNReal.ofReal C ^ q.toReal * ENNReal.ofReal h ^ q.toReal :=
                    ENNReal.mul_rpow_of_nonneg _ _ hq0.le
                _ ≤ ENNReal.ofReal C ^ q.toReal * ENNReal.ofReal h :=
                    mul_le_mul' le_rfl (ennreal_rpow_le_self_of_le_one
                      (ENNReal.ofReal_le_one.mpr hh1) hq1)
            rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
              (Or.inl ENNReal.ofReal_ne_top)]
            exact hpow
        _ = ENNReal.ofReal C ^ q.toReal := by simp [Real.volume_Ioc]
    exact (hint.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)).ne
  exact ENNReal.add_lt_top.mpr ⟨hLp, hsemi⟩

lemma besovNorm0_φ_eq_top {d : ℕ} {p q : ENNReal} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    besovNorm0 (d + 1) p q (φ d) = ⊤ := by
  have hdiff : ∀ t, DifferentiableAt ℝ ψ t := fun t => (ψ_contDiff.differentiable (by simp)) t
  obtain ⟨t0, _, ht0⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) (by norm_num : (0 : ℝ) < 12)
    (fun t _ => (hdiff t).continuousAt.continuousWithinAt) (fun t _ => (hdiff t).hasDerivAt)
  have hψ0 : ψ 0 = 1 := ψ_eq_one (by norm_num)
  have hψ12 : ψ 12 = 0 := ψ_eq_zero (by norm_num)
  have hd0 : deriv ψ t0 = -1 / 12 := by rw [hψ12, hψ0] at ht0; linarith
  have hcont : Continuous (deriv ψ) := ψ_contDiff.continuous_deriv (by simp)
  have hball : ∀ᶠ t in nhds t0, |deriv ψ t - deriv ψ t0| < 1 / 24 :=
    Metric.tendsto_nhds.mp hcont.continuousAt (1 / 24) (by norm_num)
  obtain ⟨δ0, hδ0, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hball
  let δ : ℝ := min (δ0 / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hslope : ∀ t ∈ Icc (t0 - δ / 2) (t0 + δ / 2), ∀ h ∈ Ioc (0 : ℝ) (δ / 2),
      (1 / 24 : ℝ) * h ≤ |ψ (t + h) - ψ t| := by
    intro t ht h hh
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) (by linarith [hh.1] : t < t + h)
      (fun u _ => (hdiff u).continuousAt.continuousWithinAt) (fun u _ => (hdiff u).hasDerivAt)
    have hdist : dist ξ t0 < δ0 := by
      rw [Real.dist_eq, abs_lt]
      have hδ1 : δ ≤ δ0 / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2, hh.1, hh.2, hξ.1, hξ.2]
    have hderiv_bd : |deriv ψ ξ - deriv ψ t0| < 1 / 24 := by
      simpa [Real.dist_eq] using hδ_ball hdist
    have hderiv_lb : 1 / 24 ≤ |deriv ψ ξ| := by
      rw [hd0] at hderiv_bd
      have := (abs_lt.mp hderiv_bd).2
      have hneg : deriv ψ ξ ≤ -1 / 24 := by linarith
      exact (by linarith : (1 / 24 : ℝ) ≤ -deriv ψ ξ).trans (neg_le_abs _)
    have hsub : ψ (t + h) - ψ t = deriv ψ ξ * h := by
      rw [hξeq, show t + h - t = h by ring, div_mul_cancel₀ _ hh.1.ne']
    rw [hsub, abs_mul, abs_of_pos hh.1]
    exact mul_le_mul_of_nonneg_right hderiv_lb hh.1.le
  let B := box d (t0 - δ / 2) (t0 + δ / 2)
  have hφ_eq : ∀ x ∈ B, ∀ h : ℝ, φ d (x + h • e0 d) - φ d x = ψ (x 0 + h) - ψ (x 0) := by
    intro x hx h
    have hprod1 : ∀ y : E d, (∀ j : Fin d, y j.succ ∈ Icc (0 : ℝ) 1) → φ d y = ψ (y 0) := by
      intro y hy
      unfold φ
      rw [Fin.prod_univ_succ]
      have h1 : ∏ j : Fin d, ψ (y j.succ) = 1 :=
        Finset.prod_eq_one fun j _ => ψ_eq_one (by
          rw [abs_le]; constructor <;> linarith [(hy j).1, (hy j).2])
      rw [h1, mul_one]
    rw [hprod1 (x + h • e0 d) (fun j => by rw [add_smul_e0_succ]; exact hx.2 j),
      hprod1 x hx.2, add_smul_e0_zero]
  let c0 : ENNReal := ENNReal.ofReal ((1 / 24) * δ)
  have hc0_pos : 0 < c0 := ENNReal.ofReal_pos.mpr (by positivity)
  have hω_lb : ∀ h ∈ Ioc (0 : ℝ) (δ / 2),
      c0 ≤ (⨆ (v : E d) (_ : ‖v‖ ≤ h),
        eLpNorm (fun x => φ d (x + v) - φ d x) p volume) / ENNReal.ofReal h := by
    intro h hh
    have hvh : ‖h • e0 d‖ ≤ h := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hh.1]
    have hge : eLpNorm (fun x => φ d (x + h • e0 d) - φ d x) p volume ≤
        ⨆ (v : E d) (_ : ‖v‖ ≤ h), eLpNorm (fun x => φ d (x + v) - φ d x) p volume :=
      le_iSup₂_of_le (h • e0 d) hvh le_rfl
    have hmeas : AEStronglyMeasurable (fun x : E d => φ d (x + h • e0 d) - φ d x) volume :=
      ((φ_contDiff d).continuous.comp (continuous_id.add continuous_const) |>.sub
        (φ_contDiff d).continuous).aestronglyMeasurable
    have hlp := lintegral_box_le_eLpNorm hp (a := t0 - δ / 2) (b := t0 + δ / 2) hmeas
    have hmax : max 1 (ENNReal.ofReal ((t0 + δ / 2) - (t0 - δ / 2))) = 1 := by
      rw [max_eq_left]
      exact ENNReal.ofReal_le_one.mpr (by linarith)
    rw [hmax, mul_one] at hlp
    have hbox_lb : c0 * ENNReal.ofReal h ≤
        ∫⁻ x in B, ‖φ d (x + h • e0 d) - φ d x‖ₑ := by
      calc c0 * ENNReal.ofReal h
          = ∫⁻ _x in B, ENNReal.ofReal ((1 / 24) * h) := by
            rw [setLIntegral_const, volume_box]
            have hsub : (t0 + δ / 2) - (t0 - δ / 2) = δ := by ring
            have hh0 := hh.1
            rw [hsub, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 24 * δ),
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 24 * h)]
            congr 1; ring
        _ ≤ ∫⁻ x in B, ‖φ d (x + h • e0 d) - φ d x‖ₑ := by
            refine setLIntegral_mono' (measurableSet_box d _ _) fun x hx => ?_
            rw [hφ_eq x hx h, Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hslope (x 0) hx.1 h hh)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hh.1).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact hbox_lb.trans (hlp.trans hge)
  rw [besovNorm0, besovSemiNorm, if_neg hqt]
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
  have hint_top : ∫⁻ h in Ioc (0 : ℝ) 1,
      ((⨆ (v : E d) (_ : ‖v‖ ≤ h),
        eLpNorm (fun x => φ d (x + v) - φ d x) p volume) / ENNReal.ofReal h) ^ q.toReal /
        ENNReal.ofReal h = ⊤ := by
    rw [eq_top_iff]
    have hsub : Ioc (0 : ℝ) (δ / 2) ⊆ Ioc 0 1 := fun h hh => ⟨hh.1, hh.2.trans (by linarith)⟩
    have hc0q : c0 ^ q.toReal ≠ 0 := (ENNReal.rpow_pos hc0_pos ENNReal.ofReal_ne_top).ne'
    calc (⊤ : ENNReal)
        = c0 ^ q.toReal * ⊤ := (ENNReal.mul_top hc0q).symm
      _ = c0 ^ q.toReal * ∫⁻ h in Ioc (0 : ℝ) (δ / 2), (ENNReal.ofReal h)⁻¹ := by
          rw [lintegral_inv_Ioc_zero_eq_top (by linarith)]
      _ = ∫⁻ h in Ioc (0 : ℝ) (δ / 2), c0 ^ q.toReal / ENNReal.ofReal h := by
          simp_rw [div_eq_mul_inv]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne]
      _ ≤ ∫⁻ h in Ioc (0 : ℝ) (δ / 2), _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
          exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (hω_lb h hh) hq0.le) _
      _ ≤ ∫⁻ h in Ioc (0 : ℝ) 1, _ := lintegral_mono_set hsub
  rw [hint_top, ENNReal.top_rpow_of_pos (by positivity), add_top]

/-! ### Section 5: Case 2 (`besovNorm2`, `q < ∞`) using Single Waves `f_n` -/

noncomputable def wave1D (n : ℕ) (t : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * t)

lemma abs_wave1D_le (n : ℕ) (t : ℝ) : |wave1D n t| ≤ (4 : ℝ)⁻¹ ^ n := by
  unfold wave1D
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (4 : ℝ)⁻¹ ^ n * |Real.sin ((4 : ℝ) ^ n * t)|
      ≤ (4 : ℝ)⁻¹ ^ n * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = (4 : ℝ)⁻¹ ^ n := mul_one _

lemma hasDerivAt_wave1D (n : ℕ) (t : ℝ) :
    HasDerivAt (wave1D n) (Real.cos ((4 : ℝ) ^ n * t)) t := by
  have h1 : HasDerivAt (fun t => (4 : ℝ) ^ n * t) ((4 : ℝ) ^ n) t := by
    simpa using (hasDerivAt_id t).const_mul ((4 : ℝ) ^ n)
  have h2 := (Real.hasDerivAt_sin ((4 : ℝ) ^ n * t)).comp t h1
  have h3 := h2.const_mul ((4 : ℝ)⁻¹ ^ n)
  have hcancel : (4 : ℝ)⁻¹ ^ n * (Real.cos ((4 : ℝ) ^ n * t) * (4 : ℝ) ^ n) =
      Real.cos ((4 : ℝ) ^ n * t) := by
    rw [mul_comm (Real.cos _), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  rw [hcancel] at h3
  exact h3

lemma wave1D_lipschitz (n : ℕ) (t s : ℝ) : |wave1D n (t + s) - wave1D n t| ≤ |s| := by
  rcases eq_or_ne s 0 with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (wave1D n) (fun u => Real.cos ((4 : ℝ) ^ n * u))
        (by linarith : t + s < t)
        (fun u _ => (hasDerivAt_wave1D n u).continuousAt.continuousWithinAt)
        (fun u _ => hasDerivAt_wave1D n u)
      have h1 : wave1D n t - wave1D n (t + s) = Real.cos ((4 : ℝ) ^ n * c) * (-s) := by
        rw [hc, show t - (t + s) = -s by ring, div_mul_cancel₀ _ (neg_ne_zero.mpr hlt.ne)]
      rw [← abs_neg (wave1D n (t + s) - wave1D n t), neg_sub, h1, abs_mul, abs_neg]
      calc |Real.cos ((4 : ℝ) ^ n * c)| * |s| ≤ 1 * |s| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |s| := one_mul _
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (wave1D n) (fun u => Real.cos ((4 : ℝ) ^ n * u))
        (by linarith : t < t + s)
        (fun u _ => (hasDerivAt_wave1D n u).continuousAt.continuousWithinAt)
        (fun u _ => hasDerivAt_wave1D n u)
      have h1 : wave1D n (t + s) - wave1D n t = Real.cos ((4 : ℝ) ^ n * c) * s := by
        rw [hc, show t + s - t = s by ring, div_mul_cancel₀ _ hgt.ne']
      rw [h1, abs_mul]
      calc |Real.cos ((4 : ℝ) ^ n * c)| * |s| ≤ 1 * |s| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |s| := one_mul _

lemma wave1D_second_diff_le (n : ℕ) (t s : ℝ) :
    |2 * wave1D n t - wave1D n (t + s) - wave1D n (t - s)| ≤
      min (4 * (4 : ℝ)⁻¹ ^ n) (2 * (4 : ℝ) ^ n * s ^ 2) := by
  refine le_min ?_ ?_
  · calc |2 * wave1D n t - wave1D n (t + s) - wave1D n (t - s)|
        ≤ |2 * wave1D n t - wave1D n (t + s)| + |wave1D n (t - s)| := abs_sub _ _
      _ ≤ (|2 * wave1D n t| + |wave1D n (t + s)|) + |wave1D n (t - s)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ 2 * (4 : ℝ)⁻¹ ^ n + (4 : ℝ)⁻¹ ^ n + (4 : ℝ)⁻¹ ^ n := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (abs_wave1D_le n t) (by norm_num))
            (abs_wave1D_le n _)) (abs_wave1D_le n _)
      _ = 4 * (4 : ℝ)⁻¹ ^ n := by ring
  · let γ : ℝ → ℝ := fun u => wave1D n (t + u * s)
    let γ' : ℝ → ℝ := fun u => Real.cos ((4 : ℝ) ^ n * (t + u * s)) * s
    let γ'' : ℝ → ℝ := fun u => -(Real.sin ((4 : ℝ) ^ n * (t + u * s)) * (4 : ℝ) ^ n * s * s)
    have h1 : ∀ u, HasDerivAt γ (γ' u) u := fun u => by
      have hlin : HasDerivAt (fun u => t + u * s) s u := by
        simpa using ((hasDerivAt_id u).mul_const s).const_add t
      have hc := (hasDerivAt_wave1D n (t + u * s)).comp u hlin
      exact hc
    have h2 : ∀ u, HasDerivAt γ' (γ'' u) u := fun u => by
      have hlin : HasDerivAt (fun u => (4 : ℝ) ^ n * (t + u * s)) ((4 : ℝ) ^ n * s) u := by
        have := ((hasDerivAt_id u).mul_const s).const_add t |>.const_mul ((4 : ℝ) ^ n)
        simpa using this
      have hc := ((Real.hasDerivAt_cos ((4 : ℝ) ^ n * (t + u * s))).comp u hlin).mul_const s
      have hval : -(Real.sin ((4 : ℝ) ^ n * (t + u * s))) * ((4 : ℝ) ^ n * s) * s = γ'' u := by
        simp only [γ'']; ring
      rw [hval] at hc
      exact hc
    have hbd : ∀ u, |γ'' u| ≤ (4 : ℝ) ^ n * s ^ 2 := fun u => by
      simp only [γ'', abs_neg, abs_mul]
      calc |Real.sin ((4 : ℝ) ^ n * (t + u * s))| * |(4 : ℝ) ^ n| * |s| * |s|
          ≤ 1 * (4 : ℝ) ^ n * |s| * |s| := by
            rw [abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
                (abs_nonneg _)) (abs_nonneg _)
        _ = (4 : ℝ) ^ n * s ^ 2 := by rw [one_mul, mul_assoc, ← sq, sq_abs]
    have hres := second_diff_le_of_second_deriv (by positivity) h1 h2 hbd
    have hγ0 : γ 0 = wave1D n t := by simp [γ]
    have hγ1 : γ 1 = wave1D n (t + s) := by simp [γ]
    have hγm1 : γ (-1) = wave1D n (t - s) := by simp [γ, sub_eq_add_neg]
    rw [hγ0, hγ1, hγm1] at hres
    linarith

noncomputable def waveFn (d n : ℕ) (x : E d) : ℝ := wave1D n (x 0) * φ d x

lemma waveFn_contDiff (d n : ℕ) : ContDiff ℝ ∞ (waveFn d n) := by
  unfold waveFn wave1D
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (proj_contDiff d 0)))).mul
    (φ_contDiff d)

lemma waveFn_hasCompactSupport (d n : ℕ) : HasCompactSupport (waveFn d n) :=
  (φ_hasCompactSupport d).mul_left

lemma besovNorm_waveFn_uniform_bound (d : ℕ) (p q : ENNReal) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hqt : q ≠ ⊤) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ n : ℕ, besovNorm (d + 1) p q (waveFn d n) ≤ K := by
  obtain ⟨L1, hL1, hlip⟩ := φ_lipschitz d
  obtain ⟨L2, hL2, h2⟩ := φ_second_diff d
  let V : ℝ := (2 * 13 : ℝ) ^ (d + 1)
  let A0 : ℝ := 2 * (L2 + 2 * L1 + 4)
  have hV : 0 < V := by positivity
  have hA0 : 0 < A0 := by positivity
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  let K : ENNReal :=
    ENNReal.ofReal V + (ENNReal.ofReal (A0 * V) ^ q.toReal * 3) ^ (1 / q.toReal)
  refine ⟨K, ?_, fun n => ?_⟩
  · refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne
        (by norm_num))
  · rw [besovNorm, besovSemiNorm, if_neg hqt]
    refine add_le_add ?_ ?_
    · have hsupp : (waveFn d n).support ⊆ cube d 13 :=
        (Function.support_mul_subset_right _ _).trans
          ((φ_support_subset_cube d).trans fun x hx i =>
            ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩)
      have hbd : ∀ x, |waveFn d n x| ≤ 1 := fun x => by
        unfold waveFn
        rw [abs_mul]
        calc |wave1D n (x 0)| * |φ d x|
            ≤ (4 : ℝ)⁻¹ ^ n * 1 := mul_le_mul (abs_wave1D_le n _) (abs_φ_le_one _) (abs_nonneg _)
              (by positivity)
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) zero_le_one
          _ = 1 := one_mul 1
      simpa [V] using eLpNorm_le_of_support_cube hp (R := 13) (M := 1) (by norm_num) hsupp hbd
    · refine ENNReal.rpow_le_rpow ?_ (by positivity)
      let a : ℝ := (4 : ℝ)⁻¹ ^ n
      have ha0 : 0 < a := by positivity
      have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      let u : ℝ → ℝ := fun h => if h ≤ a then (4 : ℝ) ^ n * h else a / h
      have hu_nonneg : ∀ h ∈ Ioc (0 : ℝ) 1, 0 ≤ u h := fun h hh => by
        have hh0 : 0 < h := hh.1
        simp only [u]; split_ifs <;> positivity
      have hu_le_one : ∀ h ∈ Ioc (0 : ℝ) 1, u h ≤ 1 := fun h hh => by
        simp only [u]
        split_ifs with hle
        · calc (4 : ℝ) ^ n * h ≤ (4 : ℝ) ^ n * a := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = 1 := by simp only [a, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow]
        · push Not at hle
          exact (div_le_one hh.1).mpr hle.le
      have hpt : ∀ h ∈ Ioc (0 : ℝ) 1,
          ((⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * waveFn d n x - waveFn d n (x + v) - waveFn d n (x - v)) p volume) /
            ENNReal.ofReal h) ^ q.toReal / ENNReal.ofReal h ≤
          ENNReal.ofReal (A0 * V) ^ q.toReal * (ENNReal.ofReal (u h / h) + 1) := by
        intro h hh
        have hh0 : 0 < h := hh.1
        have hh1 : h ≤ 1 := hh.2
        have hsup : ⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * waveFn d n x - waveFn d n (x + v) - waveFn d n (x - v)) p volume ≤
            ENNReal.ofReal (A0 * ((u h + h) / 2) * h * V) := by
          refine iSup₂_le fun v hv => ?_
          have hsupp : (fun x => 2 * waveFn d n x - waveFn d n (x + v) - waveFn d n (x - v)).support ⊆
              cube d 13 := second_diff_support_cube (wave1D n) (hv.trans hh1)
          have hbd : ∀ x, |2 * waveFn d n x - waveFn d n (x + v) - waveFn d n (x - v)| ≤
              A0 * ((u h + h) / 2) * h := by
            intro x
            have hleib := second_diff_mul_eq (wave1D n (x 0)) (wave1D n ((x + v) 0))
              (wave1D n ((x - v) 0)) (φ d x) (φ d (x + v)) (φ d (x - v))
            change |2 * (wave1D n (x 0) * φ d x) - wave1D n ((x + v) 0) * φ d (x + v) -
              wave1D n ((x - v) 0) * φ d (x - v)| ≤ _
            rw [hleib]
            have hv0 : |v 0| ≤ h :=
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0 : |v 0| ≤ ‖v‖).trans hv
            have ht1 : |(2 * wave1D n (x 0) - wave1D n ((x + v) 0) - wave1D n ((x - v) 0)) * φ d x| ≤
                4 * u h * h := by
              rw [abs_mul]
              have hsd := wave1D_second_diff_le n (x 0) (v 0)
              have hsd' : |2 * wave1D n (x 0) - wave1D n ((x + v) 0) - wave1D n ((x - v) 0)| ≤
                  4 * u h * h := by
                have hmin : min (4 * a) (2 * (4 : ℝ) ^ n * (v 0) ^ 2) ≤ 4 * u h * h := by
                  simp only [u]
                  split_ifs with hle
                  · refine (min_le_right _ _).trans ?_
                    have hvsq : (v 0) ^ 2 ≤ h ^ 2 := by nlinarith [abs_nonneg (v 0), sq_abs (v 0)]
                    have : 2 * (4 : ℝ) ^ n * (v 0) ^ 2 ≤ 2 * (4 : ℝ) ^ n * h ^ 2 :=
                      mul_le_mul_of_nonneg_left hvsq (by positivity)
                    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
                  · refine (min_le_left _ _).trans ?_
                    rw [show 4 * (a / h) * h = 4 * a by field_simp [hh0.ne']]
                exact hsd.trans hmin
              calc _ ≤ (4 * u h * h) * 1 := mul_le_mul hsd' (abs_φ_le_one x) (abs_nonneg _) (by positivity)
                _ = 4 * u h * h := mul_one _
            have ht2 : |wave1D n (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v))| ≤ L2 * h ^ 2 := by
              rw [abs_mul]
              have ha_le : |wave1D n (x 0)| ≤ 1 := (abs_wave1D_le n _).trans ha1
              have h2v : |2 * φ d x - φ d (x + v) - φ d (x - v)| ≤ L2 * h ^ 2 :=
                (h2 x v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hL2)
              calc _ ≤ 1 * (L2 * h ^ 2) := mul_le_mul ha_le h2v (abs_nonneg _) zero_le_one
                _ = L2 * h ^ 2 := one_mul _
            have ht3 : |(wave1D n ((x + v) 0) - wave1D n (x 0)) * (φ d x - φ d (x + v))| ≤ L1 * h ^ 2 := by
              rw [abs_mul, abs_sub_comm (φ d x)]
              have hg := (wave1D_lipschitz n (x 0) (v 0)).trans hv0
              have hp' := (hlip x v).trans (mul_le_mul_of_nonneg_left hv hL1)
              calc _ ≤ h * (L1 * h) := mul_le_mul hg hp' (abs_nonneg _) hh0.le
                _ = L1 * h ^ 2 := by ring
            have ht4 : |(wave1D n ((x - v) 0) - wave1D n (x 0)) * (φ d x - φ d (x - v))| ≤ L1 * h ^ 2 := by
              rw [abs_mul, abs_sub_comm (φ d x)]
              have hg : |wave1D n ((x - v) 0) - wave1D n (x 0)| ≤ h := by
                have := wave1D_lipschitz n (x 0) (-v 0)
                rw [abs_neg] at this
                simpa [sub_eq_add_neg] using this.trans hv0
              have hp' : |φ d (x - v) - φ d x| ≤ L1 * h := by
                have := hlip x (-v)
                rw [norm_neg] at this
                simpa [sub_eq_add_neg] using this.trans (mul_le_mul_of_nonneg_left hv hL1)
              calc _ ≤ h * (L1 * h) := mul_le_mul hg hp' (abs_nonneg _) hh0.le
                _ = L1 * h ^ 2 := by ring
            have htri1 : |(2 * wave1D n (x 0) - wave1D n ((x + v) 0) - wave1D n ((x - v) 0)) * φ d x +
                wave1D n (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v)) +
                (wave1D n ((x + v) 0) - wave1D n (x 0)) * (φ d x - φ d (x + v)) +
                (wave1D n ((x - v) 0) - wave1D n (x 0)) * (φ d x - φ d (x - v))| ≤
                |(2 * wave1D n (x 0) - wave1D n ((x + v) 0) - wave1D n ((x - v) 0)) * φ d x| +
                |wave1D n (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v))| +
                |(wave1D n ((x + v) 0) - wave1D n (x 0)) * (φ d x - φ d (x + v))| +
                |(wave1D n ((x - v) 0) - wave1D n (x 0)) * (φ d x - φ d (x - v))| :=
              (abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
            have hsum_le : |(2 * wave1D n (x 0) - wave1D n ((x + v) 0) - wave1D n ((x - v) 0)) * φ d x +
                wave1D n (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v)) +
                (wave1D n ((x + v) 0) - wave1D n (x 0)) * (φ d x - φ d (x + v)) +
                (wave1D n ((x - v) 0) - wave1D n (x 0)) * (φ d x - φ d (x - v))| ≤
                4 * u h * h + (L2 + 2 * L1) * h ^ 2 := by linarith
            refine hsum_le.trans ?_
            have hu0 := hu_nonneg h hh
            have hcmp : 4 * u h * h + (L2 + 2 * L1) * h ^ 2 ≤ (L2 + 2 * L1 + 4) * (u h + h) * h := by
              have hdiff_eq : (L2 + 2 * L1 + 4) * (u h + h) * h - (4 * u h * h + (L2 + 2 * L1) * h ^ 2) =
                  (L2 + 2 * L1) * u h * h + 4 * h ^ 2 := by ring
              have hdiff_nn : 0 ≤ (L2 + 2 * L1) * u h * h + 4 * h ^ 2 := by positivity
              linarith
            have hA0eq : A0 * ((u h + h) / 2) * h = (L2 + 2 * L1 + 4) * (u h + h) * h := by
              simp only [A0]; ring
            linarith
          exact eLpNorm_le_of_support_cube hp (R := 13) (M := A0 * ((u h + h) / 2) * h)
            (by norm_num) hsupp hbd
        have hdiv : (⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * waveFn d n x - waveFn d n (x + v) - waveFn d n (x - v)) p volume) /
            ENNReal.ofReal h ≤
            ENNReal.ofReal (A0 * V) * ENNReal.ofReal ((u h + h) / 2) := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
          refine hsup.trans_eq ?_
          have havg0 : 0 ≤ (u h + h) / 2 := by linarith [hu_nonneg h hh]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have havg_le1 : ENNReal.ofReal ((u h + h) / 2) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (by linarith [hu_le_one h hh])
        have hpow : ((⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => 2 * waveFn d n x - waveFn d n (x + v) - waveFn d n (x - v)) p volume) /
            ENNReal.ofReal h) ^ q.toReal ≤
            ENNReal.ofReal (A0 * V) ^ q.toReal * ENNReal.ofReal (u h + h) := by
          calc _ ≤ (ENNReal.ofReal (A0 * V) * ENNReal.ofReal ((u h + h) / 2)) ^ q.toReal :=
                ENNReal.rpow_le_rpow hdiv hq0.le
            _ = ENNReal.ofReal (A0 * V) ^ q.toReal * ENNReal.ofReal ((u h + h) / 2) ^ q.toReal :=
                ENNReal.mul_rpow_of_nonneg _ _ hq0.le
            _ ≤ ENNReal.ofReal (A0 * V) ^ q.toReal * ENNReal.ofReal ((u h + h) / 2) :=
                mul_le_mul' le_rfl (ennreal_rpow_le_self_of_le_one havg_le1 hq1)
            _ ≤ ENNReal.ofReal (A0 * V) ^ q.toReal * ENNReal.ofReal (u h + h) :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith [hu_nonneg h hh]))
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
        refine hpow.trans_eq ?_
        rw [mul_assoc (ENNReal.ofReal (A0 * V) ^ q.toReal)]
        congr 1
        rw [add_mul, one_mul, ← ENNReal.ofReal_mul (div_nonneg (hu_nonneg h hh) hh0.le),
          div_mul_cancel₀ _ hh0.ne', ← ENNReal.ofReal_add (hu_nonneg h hh) hh0.le]
      have hint_u : ∫⁻ h in Ioc (0 : ℝ) 1, (ENNReal.ofReal (u h / h) + 1) ≤ 3 := by
        have hsplit : Ioc (0 : ℝ) 1 = Ioc 0 a ∪ Ioc a 1 :=
          (Set.Ioc_union_Ioc_eq_Ioc ha0.le ha1).symm
        have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
        have h1 : ∫⁻ h in Ioc (0 : ℝ) a, ENNReal.ofReal (u h / h) ≤ 1 := by
          calc ∫⁻ h in Ioc (0 : ℝ) a, ENNReal.ofReal (u h / h)
              ≤ ∫⁻ _h in Ioc (0 : ℝ) a, ENNReal.ofReal ((4 : ℝ) ^ n) := by
                refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
                simp only [u, if_pos hh.2, mul_div_cancel_right₀ _ hh.1.ne']
                exact le_rfl
            _ = ENNReal.ofReal ((4 : ℝ) ^ n) * ENNReal.ofReal a := by
                simp [Real.volume_Ioc]
            _ = 1 := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                simp only [a, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow,
                  ENNReal.ofReal_one]
        have h2 : ∫⁻ h in Ioc a 1, ENNReal.ofReal (u h / h) ≤ 1 := by
          calc ∫⁻ h in Ioc a 1, ENNReal.ofReal (u h / h)
              ≤ ∫⁻ h in Ioc a 1, ENNReal.ofReal (a / h ^ 2) := by
                refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
                have hnot : ¬ h ≤ a := not_le.mpr hh.1
                simp only [u, if_neg hnot, div_div, sq]
                exact le_rfl
            _ ≤ 1 := lintegral_inv_sq_Ioc ha0 ha1
        have hsum_u : ∫⁻ h in Ioc (0 : ℝ) 1, ENNReal.ofReal (u h / h) ≤ 2 := by
          rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
          calc _ ≤ (1 : ENNReal) + 1 := add_le_add h1 h2
            _ = 2 := by norm_num
        rw [lintegral_add_right _ measurable_const]
        have hvol1 : ∫⁻ _h in Ioc (0 : ℝ) 1, (1 : ENNReal) = 1 := by simp [Real.volume_Ioc]
        rw [hvol1]
        calc _ ≤ (2 : ENNReal) + 1 := add_le_add hsum_u le_rfl
          _ = 3 := by norm_num
      calc ∫⁻ h in Ioc (0 : ℝ) 1, _
          ≤ ∫⁻ h in Ioc (0 : ℝ) 1,
              ENNReal.ofReal (A0 * V) ^ q.toReal * (ENNReal.ofReal (u h / h) + 1) :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = ENNReal.ofReal (A0 * V) ^ q.toReal *
              ∫⁻ h in Ioc (0 : ℝ) 1, (ENNReal.ofReal (u h / h) + 1) :=
            lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne
        _ ≤ ENNReal.ofReal (A0 * V) ^ q.toReal * 3 := mul_le_mul' le_rfl hint_u

lemma fderiv_mul_φ_at_e0 {d : ℕ} {g g' : ℝ → ℝ} {x : E d}
    (hx : ∀ i, |x i| < 10) (hg : HasDerivAt g (g' (x 0)) (x 0)) :
    fderiv ℝ (fun y : E d => g (y 0) * φ d y) x (e0 d) = g' (x 0) := by
  have heq : (fun y : E d => g (y 0) * φ d y) =ᶠ[nhds x] (fun y : E d => g (y 0)) :=
    (φ_eventuallyEq_one hx).mono fun y hy => by simp [hy]
  rw [heq.fderiv_eq]
  have hproj : HasFDerivAt (fun y : E d => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : E d => g (y 0)) _ x := hg.comp_hasFDerivAt x hproj
  rw [hcomp.fderiv]
  simp [e0_apply_zero]

lemma besovNorm2_waveFn_lower_bound {d n : ℕ} (hn : 2 ≤ n) {p q : ENNReal}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    ((n : ENNReal) / 2) ^ (1 / q.toReal) ≤ besovNorm2 (d + 1) p q (waveFn d n) := by
  let v0 : E d := (Real.pi * (4 : ℝ)⁻¹ ^ n) • e0 d
  have hv0_norm : ‖v0‖ = Real.pi * (4 : ℝ)⁻¹ ^ n := by
    simp only [v0, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hpi_le : Real.pi * (4 : ℝ)⁻¹ ^ n ≤ (1 : ℝ) / 2 ^ n := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h2n : (4 : ℝ) ≤ 2 ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h4eq : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.pi * 2 ^ n ≤ 4 * 2 ^ n := mul_le_mul_of_nonneg_right hpi4 (by positivity)
      _ ≤ 2 ^ n * 2 ^ n := mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = 1 * (4 : ℝ) ^ n := by rw [one_mul, h4eq]
  have hpt : ∀ x ∈ box d 0 Real.pi,
      2 * (Real.cos ((4 : ℝ) ^ n * x 0)) ^ 2 ≤
        ‖fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x‖ := by
    intro x hx
    have hx10 : ∀ i : Fin (d + 1), |x i| < 10 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [abs_of_nonneg hx.1.1]; linarith [hx.1.2, Real.pi_lt_four]
      · rw [abs_of_nonneg (hx.2 j).1]; linarith [(hx.2 j).2]
    have hxv10 : ∀ i : Fin (d + 1), |(x + v0) i| < 10 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [add_smul_e0_zero]
        have hpos : 0 ≤ x 0 + Real.pi * (4 : ℝ)⁻¹ ^ n := by
          have : 0 ≤ Real.pi * (4 : ℝ)⁻¹ ^ n := by positivity
          linarith [hx.1.1]
        rw [abs_of_nonneg hpos]
        have hle1 : Real.pi * (4 : ℝ)⁻¹ ^ n ≤ 1 :=
          hpi_le.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
        linarith [hx.1.2, Real.pi_lt_four]
      · rw [add_smul_e0_succ, abs_of_nonneg (hx.2 j).1]
        linarith [(hx.2 j).2]
    have hfx : fderiv ℝ (waveFn d n) x (e0 d) = Real.cos ((4 : ℝ) ^ n * x 0) :=
      fderiv_mul_φ_at_e0 (g := wave1D n) (g' := fun t => Real.cos ((4 : ℝ) ^ n * t))
        hx10 (hasDerivAt_wave1D n (x 0))
    have hfxv : fderiv ℝ (waveFn d n) (x + v0) (e0 d) = -Real.cos ((4 : ℝ) ^ n * x 0) := by
      have h1 := fderiv_mul_φ_at_e0 (g := wave1D n) (g' := fun t => Real.cos ((4 : ℝ) ^ n * t))
        hxv10 (hasDerivAt_wave1D n ((x + v0) 0))
      rw [add_smul_e0_zero, mul_add] at h1
      have hcancel : (4 : ℝ) ^ n * (Real.pi * (4 : ℝ)⁻¹ ^ n) = Real.pi := by
        rw [mul_comm Real.pi, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
          one_pow, one_mul]
      rw [hcancel, Real.cos_add_pi] at h1
      exact h1
    have hop : |(fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x) (e0 d)| ≤
        ‖fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x‖ := by
      have := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x) (e0 d)
      simpa [norm_e0, Real.norm_eq_abs] using this
    rw [FunLike.coe_sub, Pi.sub_apply, hfxv, hfx] at hop
    have habs : |-Real.cos ((4 : ℝ) ^ n * x 0) - Real.cos ((4 : ℝ) ^ n * x 0)| =
        2 * |Real.cos ((4 : ℝ) ^ n * x 0)| := by
      rw [show -Real.cos ((4 : ℝ) ^ n * x 0) - Real.cos ((4 : ℝ) ^ n * x 0) =
        -(2 * Real.cos ((4 : ℝ) ^ n * x 0)) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs] at hop
    have hsq : (Real.cos ((4 : ℝ) ^ n * x 0)) ^ 2 ≤ |Real.cos ((4 : ℝ) ^ n * x 0)| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    linarith
  have hint_cos2 : ∫ t in (0 : ℝ)..Real.pi, 2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2 = Real.pi := by
    have heq : ∀ t, 2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2 =
        1 + Real.cos (2 * (4 : ℝ) ^ n * t) := fun t => by
      have h := Real.cos_two_mul ((4 : ℝ) ^ n * t)
      rw [show 2 * ((4 : ℝ) ^ n * t) = 2 * (4 : ℝ) ^ n * t by ring] at h
      linarith
    simp_rw [heq]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun u : ℝ => u + Real.sin (2 * (4 : ℝ) ^ n * u) / (2 * (4 : ℝ) ^ n))
          (1 + Real.cos (2 * (4 : ℝ) ^ n * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun u => 2 * (4 : ℝ) ^ n * u) (2 * (4 : ℝ) ^ n) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (4 : ℝ) ^ n)
      have hsin := ((Real.hasDerivAt_sin (2 * (4 : ℝ) ^ n * t)).comp t hlin).div_const
        (2 * (4 : ℝ) ^ n)
      have hne : (2 : ℝ) * (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [mul_div_cancel_right₀ _ hne] at hsin
      exact (hasDerivAt_id t).add hsin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => 1 + Real.cos (2 * (4 : ℝ) ^ n * t)).intervalIntegrable _ _)]
    have hsin_pi : Real.sin (2 * (4 : ℝ) ^ n * Real.pi) = 0 := by
      have hnat : (2 * (4 : ℝ) ^ n * Real.pi) = ((2 * 4 ^ n : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [hnat]
      exact Real.sin_nat_mul_pi (2 * 4 ^ n)
    simp [hsin_pi]
  have hlp_ge_one : (1 : ENNReal) ≤
      eLpNorm (fun x => fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x) p volume := by
    have hcont : Continuous (fun x : E d => fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x) :=
      (((waveFn_contDiff d n).continuous_fderiv (by simp)).comp (continuous_id.add continuous_const)).sub
        ((waveFn_contDiff d n).continuous_fderiv (by simp))
    have hlp := lintegral_box_le_eLpNorm hp (a := 0) (b := Real.pi) hcont.aestronglyMeasurable
    have hmax : max 1 (ENNReal.ofReal (Real.pi - 0)) = ENNReal.ofReal Real.pi := by
      rw [sub_zero, max_eq_right]
      exact ENNReal.one_le_ofReal.mpr (by linarith [Real.pi_gt_three])
    rw [hmax] at hlp
    have hbox_lb : ENNReal.ofReal Real.pi ≤
        ∫⁻ x in box d 0 Real.pi,
          ‖fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x‖ₑ := by
      have hcont_c2 : Continuous (fun t : ℝ => 2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2) := by fun_prop
      have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2)) :=
        ENNReal.measurable_ofReal.comp hcont_c2.measurable
      calc ENNReal.ofReal Real.pi
          = ENNReal.ofReal (∫ t in (0 : ℝ)..Real.pi, 2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2) := by
            rw [hint_cos2]
        _ = ∫⁻ t in Ioc (0 : ℝ) Real.pi, ENNReal.ofReal (2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2) := by
            rw [intervalIntegral.integral_of_le Real.pi_pos.le,
              MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hcont_c2.integrableOn_Ioc)
                (Eventually.of_forall fun _ => by positivity)]
        _ = ∫⁻ t in Icc (0 : ℝ) Real.pi, ENNReal.ofReal (2 * (Real.cos ((4 : ℝ) ^ n * t)) ^ 2) :=
            MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc
        _ = ∫⁻ x in box d 0 Real.pi, ENNReal.ofReal (2 * (Real.cos ((4 : ℝ) ^ n * x 0)) ^ 2) :=
            (lintegral_box_comp_zero 0 Real.pi hmeas).symm
        _ ≤ ∫⁻ x in box d 0 Real.pi,
              ‖fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x‖ₑ := by
            refine setLIntegral_mono' (measurableSet_box d 0 Real.pi) fun x hx => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hpt x hx)
    have hmul : 1 * ENNReal.ofReal Real.pi ≤
        eLpNorm (fun x => fderiv ℝ (waveFn d n) (x + v0) - fderiv ℝ (waveFn d n) x) p volume *
          ENNReal.ofReal Real.pi := by
      rw [one_mul]
      exact hbox_lb.trans hlp
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
      ENNReal.ofReal_ne_top).mp hmul
  rw [besovNorm2, besovSemiNorm, if_neg hqt]
  refine le_add_of_nonneg_of_le zero_le ?_
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsub : Ioc ((1 : ℝ) / 2 ^ n) 1 ⊆ Ioc 0 1 := fun h hh => ⟨lt_trans (by positivity) hh.1, hh.2⟩
  calc (n : ENNReal) / 2
      ≤ ∫⁻ h in Ioc ((1 : ℝ) / 2 ^ n) 1, (ENNReal.ofReal h)⁻¹ :=
        lintegral_inv_Ioc_dyadic (by norm_num : (0 : ℝ) < 1) n
    _ ≤ ∫⁻ h in Ioc ((1 : ℝ) / 2 ^ n) 1,
          (⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => fderiv ℝ (waveFn d n) (x + v) - fderiv ℝ (waveFn d n) x) p volume) ^
            q.toReal / ENNReal.ofReal h := by
        refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
        have hv_le : ‖v0‖ ≤ h := by
          rw [hv0_norm]
          exact hpi_le.trans hh.1.le
        have hsup : (1 : ENNReal) ≤ ⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => fderiv ℝ (waveFn d n) (x + v) - fderiv ℝ (waveFn d n) x) p volume :=
          hlp_ge_one.trans (le_iSup₂_of_le v0 hv_le le_rfl)
        have hpow : (1 : ENNReal) ≤ (⨆ (v : E d) (_ : ‖v‖ ≤ h),
            eLpNorm (fun x => fderiv ℝ (waveFn d n) (x + v) - fderiv ℝ (waveFn d n) x) p volume) ^
            q.toReal := by
          simpa using ENNReal.rpow_le_rpow hsup hq0.le
        rw [div_eq_mul_inv]
        simpa using mul_le_mul' hpow (le_refl (ENNReal.ofReal h)⁻¹)
    _ ≤ ∫⁻ h in Ioc (0 : ℝ) 1, _ := lintegral_mono_set hsub

/-! ### Section 6: Lacunary Sums, Paley-Zygmund L^1-L^2-L^4 Bound & Cases 3–4 (`q = ∞`) -/

noncomputable def lac1D (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, wave1D (k + 1) t

noncomputable def lacDeriv1D (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, Real.cos ((4 : ℝ) ^ (k + 1) * t)

lemma hasDerivAt_lac1D (N : ℕ) (t : ℝ) : HasDerivAt (lac1D N) (lacDeriv1D N t) t := by
  unfold lac1D lacDeriv1D
  exact HasDerivAt.fun_sum fun k _ => hasDerivAt_wave1D (k + 1) t

lemma abs_lac1D_le (N : ℕ) (t : ℝ) : |lac1D N t| ≤ 1 / 3 := by
  unfold lac1D
  calc |∑ k ∈ range N, wave1D (k + 1) t|
      ≤ ∑ k ∈ range N, |wave1D (k + 1) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range N, (4 : ℝ)⁻¹ ^ (k + 1) := Finset.sum_le_sum fun k _ => abs_wave1D_le (k + 1) t
    _ = (4 : ℝ)⁻¹ * ∑ k ∈ range N, (4 : ℝ)⁻¹ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    _ = (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
        rw [geom_sum_eq (by norm_num)]; ring
    _ ≤ 1 / 3 := by
        have hpos : 0 ≤ (4 : ℝ)⁻¹ ^ N := by positivity
        linarith

lemma geom_sum_inv_four_le (N : ℕ) : ∑ k ∈ range N, (4 : ℝ)⁻¹ ^ k ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num)]
  have hpos : 0 ≤ (4 : ℝ)⁻¹ ^ N := by positivity
  have heq : ((4 : ℝ)⁻¹ ^ N - 1) / ((4 : ℝ)⁻¹ - 1) = (4 - 4 * (4 : ℝ)⁻¹ ^ N) / 3 := by ring
  rw [heq]
  linarith

lemma lac1D_second_diff_div_le (N : ℕ) (t : ℝ) {h s : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hs : |s| ≤ h) :
    |2 * lac1D N t - lac1D N (t + s) - lac1D N (t - s)| ≤ 8 * h := by
  have hsplit : 2 * lac1D N t - lac1D N (t + s) - lac1D N (t - s) =
      ∑ k ∈ range N, (2 * wave1D (k + 1) t - wave1D (k + 1) (t + s) - wave1D (k + 1) (t - s)) := by
    unfold lac1D
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  have h1 : |∑ k ∈ range N, (2 * wave1D (k + 1) t - wave1D (k + 1) (t + s) - wave1D (k + 1) (t - s))| ≤
      ∑ k ∈ range N, min (4 * (4 : ℝ)⁻¹ ^ (k + 1)) (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hsq : s ^ 2 ≤ h ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    exact (wave1D_second_diff_le (k + 1) t s).trans
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity)))
  refine h1.trans ?_
  have hex : ∃ m : ℕ, (1 : ℝ) / h < (4 : ℝ) ^ (m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / h)
    refine ⟨m, hm.trans_le ?_⟩
    have hle : (m : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4) : m < 4 ^ m).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    exact hle
  classical
  let m := Nat.find hex
  have hm_gt : 1 / h < (4 : ℝ) ^ (m + 1) := Nat.find_spec hex
  have hm_le : (4 : ℝ) ^ m ≤ 1 / h := by
    by_cases hm0 : m = 0
    · rw [hm0, pow_zero]
      exact (one_le_div hh0).mpr hh1
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hmin := Nat.find_min hex (show m' < m by omega)
      rw [hm']
      exact le_of_not_gt hmin
  have hsum_split :
      ∑ k ∈ range N, min (4 * (4 : ℝ)⁻¹ ^ (k + 1)) (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) =
        ∑ k ∈ (range N).filter (· < m), min (4 * (4 : ℝ)⁻¹ ^ (k + 1)) (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) +
        ∑ k ∈ (range N).filter (fun k => ¬ k < m),
          min (4 * (4 : ℝ)⁻¹ ^ (k + 1)) (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsum_split]
  have hlow : ∑ k ∈ (range N).filter (· < m),
      min (4 * (4 : ℝ)⁻¹ ^ (k + 1)) (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) ≤ (8 / 3 : ℝ) * h := by
    calc _ ≤ ∑ k ∈ (range N).filter (· < m), (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) :=
          Finset.sum_le_sum fun k _ => min_le_right _ _
      _ ≤ ∑ k ∈ range m, (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
          exact Finset.mem_range.mpr (mem_filter.mp hk).2
      _ = 2 * h ^ 2 * ((4 : ℝ) * ∑ k ∈ range m, (4 : ℝ) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
      _ ≤ 2 * h ^ 2 * (4 / 3 * (4 : ℝ) ^ m) := by
          have hgs : (4 : ℝ) * ∑ k ∈ range m, (4 : ℝ) ^ k ≤ 4 / 3 * (4 : ℝ) ^ m := by
            rw [geom_sum_eq (by norm_num)]
            have heq : (4 : ℝ) * (((4 : ℝ) ^ m - 1) / (4 - 1)) = 4 / 3 * (4 : ℝ) ^ m - 4 / 3 := by ring
            rw [heq]; linarith
          exact mul_le_mul_of_nonneg_left hgs (by positivity)
      _ ≤ 2 * h ^ 2 * (4 / 3 * (1 / h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le (by norm_num)) (by positivity)
      _ = (8 / 3 : ℝ) * h := by field_simp [hh0.ne']; ring
  have hhigh : ∑ k ∈ (range N).filter (fun k => ¬ k < m),
      min (4 * (4 : ℝ)⁻¹ ^ (k + 1)) (2 * (4 : ℝ) ^ (k + 1) * h ^ 2) ≤ (16 / 3 : ℝ) * h := by
    have hreidx : ∑ k ∈ (range N).filter (fun k => ¬ k < m), 4 * (4 : ℝ)⁻¹ ^ (k + 1) ≤
        ∑ j ∈ range N, (4 * (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ j) := by
      have hbound_map : ∑ k ∈ (range N).filter (fun k => ¬ k < m), 4 * (4 : ℝ)⁻¹ ^ (k + 1) =
          ∑ k ∈ (range N).filter (fun k => ¬ k < m),
            4 * (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ (k - m) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : m ≤ k := le_of_not_gt (mem_filter.mp hk).2
        rw [mul_assoc, ← pow_add, show m + 1 + (k - m) = k + 1 by omega]
      rw [hbound_map]
      have himg : ((range N).filter (fun k => ¬ k < m)).image (· - m) ⊆ range N := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k m) (Finset.mem_range.mp (mem_filter.mp hk).1))
      have hinj : Set.InjOn (· - m) ↑((range N).filter (fun k => ¬ k < m)) := by
        intro a ha b hb hab
        have ham : m ≤ a := le_of_not_gt (mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hbm : m ≤ b := le_of_not_gt (mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at hab
        omega
      rw [← Finset.sum_image (f := fun j => 4 * (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ j) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    calc _ ≤ ∑ k ∈ (range N).filter (fun k => ¬ k < m), (4 * (4 : ℝ)⁻¹ ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ => min_le_left _ _
      _ ≤ ∑ j ∈ range N, (4 * (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ j) := hreidx
      _ = 4 * (4 : ℝ)⁻¹ ^ (m + 1) * ∑ j ∈ range N, (4 : ℝ)⁻¹ ^ j := by rw [← Finset.mul_sum]
      _ ≤ 4 * h * (4 / 3) := by
          have hinv : (4 : ℝ)⁻¹ ^ (m + 1) ≤ h := by
            rw [inv_pow]
            exact (inv_le_comm₀ (by positivity) hh0).mpr (by simpa [one_div] using hm_gt.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num))
            (geom_sum_inv_four_le N) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (16 / 3 : ℝ) * h := by ring
  linarith

noncomputable def lacFn (d N : ℕ) (x : E d) : ℝ := lac1D N (x 0) * φ d x

lemma lacFn_contDiff (d N : ℕ) : ContDiff ℝ ∞ (lacFn d N) := by
  unfold lacFn lac1D
  have hsum : ContDiff ℝ ∞ (fun x : E d => ∑ k ∈ range N, wave1D (k + 1) (x 0)) := by
    refine ContDiff.sum fun k _ => ?_
    unfold wave1D
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (proj_contDiff d 0)))
  exact hsum.mul (φ_contDiff d)

lemma lacFn_hasCompactSupport (d N : ℕ) : HasCompactSupport (lacFn d N) :=
  (φ_hasCompactSupport d).mul_left

lemma besovNorm_lacFn_uniform_bound (d : ℕ) (p : ENNReal) (hp : 1 ≤ p) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ N : ℕ, besovNorm (d + 1) p ⊤ (lacFn d N) ≤ K := by
  obtain ⟨L1, hL1, hlip⟩ := φ_lipschitz d
  obtain ⟨L2, hL2, h2⟩ := φ_second_diff d
  let V : ℝ := (2 * 13 : ℝ) ^ (d + 1)
  let M : ℝ := 8 + L2 + 4 * L1
  refine ⟨ENNReal.ofReal V + ENNReal.ofReal (M * V), ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, fun N => ?_⟩
  rw [besovNorm, besovSemiNorm, if_pos rfl]
  refine add_le_add ?_ ?_
  · have hsupp : (lacFn d N).support ⊆ cube d 13 :=
      (Function.support_mul_subset_right _ _).trans
        ((φ_support_subset_cube d).trans fun x hx i =>
          ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩)
    have hbd : ∀ x, |lacFn d N x| ≤ 1 := fun x => by
      unfold lacFn; rw [abs_mul]
      calc |lac1D N (x 0)| * |φ d x| ≤ (1 / 3) * 1 :=
            mul_le_mul (abs_lac1D_le N _) (abs_φ_le_one _) (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    simpa [V] using eLpNorm_le_of_support_cube hp (R := 13) (M := 1) (by norm_num) hsupp hbd
  · refine iSup₂_le fun h hh => ?_
    have hh0 : 0 < h := hh.1
    have hh1 : h ≤ 1 := hh.2
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    refine iSup₂_le fun v hv => ?_
    have hsupp : (fun x => 2 * lacFn d N x - lacFn d N (x + v) - lacFn d N (x - v)).support ⊆
        cube d 13 := second_diff_support_cube (lac1D N) (hv.trans hh1)
    have hbd : ∀ x, |2 * lacFn d N x - lacFn d N (x + v) - lacFn d N (x - v)| ≤ M * h := by
      intro x
      have hleib := second_diff_mul_eq (lac1D N (x 0)) (lac1D N ((x + v) 0))
        (lac1D N ((x - v) 0)) (φ d x) (φ d (x + v)) (φ d (x - v))
      change |2 * (lac1D N (x 0) * φ d x) - lac1D N ((x + v) 0) * φ d (x + v) -
        lac1D N ((x - v) 0) * φ d (x - v)| ≤ _
      rw [hleib]
      have hv0 : |v 0| ≤ h :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0 : |v 0| ≤ ‖v‖).trans hv
      have ht1 : |(2 * lac1D N (x 0) - lac1D N ((x + v) 0) - lac1D N ((x - v) 0)) * φ d x| ≤
          8 * h := by
        rw [abs_mul]
        calc _ ≤ (8 * h) * 1 :=
              mul_le_mul (lac1D_second_diff_div_le N (x 0) hh0 hh1 hv0) (abs_φ_le_one x)
                (abs_nonneg _) (by positivity)
          _ = 8 * h := mul_one _
      have ht2 : |lac1D N (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v))| ≤ L2 * h := by
        rw [abs_mul]
        have h1 : |lac1D N (x 0)| ≤ 1 := (abs_lac1D_le N _).trans (by norm_num)
        have h2v : |2 * φ d x - φ d (x + v) - φ d (x - v)| ≤ L2 * h := by
          calc _ ≤ L2 * ‖v‖ ^ 2 := h2 x v
            _ ≤ L2 * h ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hL2
            _ ≤ L2 * h := mul_le_mul_of_nonneg_left (by nlinarith) hL2
        calc _ ≤ 1 * (L2 * h) := mul_le_mul h1 h2v (abs_nonneg _) zero_le_one
          _ = L2 * h := one_mul _
      have ht3 : |(lac1D N ((x + v) 0) - lac1D N (x 0)) * (φ d x - φ d (x + v))| ≤ 2 * L1 * h := by
        rw [abs_mul, abs_sub_comm (φ d x)]
        have hg : |lac1D N ((x + v) 0) - lac1D N (x 0)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [abs_lac1D_le N ((x + v) 0), abs_lac1D_le N (x 0)])
        have hp' := (hlip x v).trans (mul_le_mul_of_nonneg_left hv hL1)
        calc _ ≤ 2 * (L1 * h) := mul_le_mul hg hp' (abs_nonneg _) (by norm_num)
          _ = 2 * L1 * h := by ring
      have ht4 : |(lac1D N ((x - v) 0) - lac1D N (x 0)) * (φ d x - φ d (x - v))| ≤ 2 * L1 * h := by
        rw [abs_mul, abs_sub_comm (φ d x)]
        have hg : |lac1D N ((x - v) 0) - lac1D N (x 0)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [abs_lac1D_le N ((x - v) 0), abs_lac1D_le N (x 0)])
        have hp' : |φ d (x - v) - φ d x| ≤ L1 * h := by
          have := hlip x (-v)
          rw [norm_neg] at this
          simpa [sub_eq_add_neg] using this.trans (mul_le_mul_of_nonneg_left hv hL1)
        calc _ ≤ 2 * (L1 * h) := mul_le_mul hg hp' (abs_nonneg _) (by norm_num)
          _ = 2 * L1 * h := by ring
      have htri : |(2 * lac1D N (x 0) - lac1D N ((x + v) 0) - lac1D N ((x - v) 0)) * φ d x +
          lac1D N (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v)) +
          (lac1D N ((x + v) 0) - lac1D N (x 0)) * (φ d x - φ d (x + v)) +
          (lac1D N ((x - v) 0) - lac1D N (x 0)) * (φ d x - φ d (x - v))| ≤
          |(2 * lac1D N (x 0) - lac1D N ((x + v) 0) - lac1D N ((x - v) 0)) * φ d x| +
          |lac1D N (x 0) * (2 * φ d x - φ d (x + v) - φ d (x - v))| +
          |(lac1D N ((x + v) 0) - lac1D N (x 0)) * (φ d x - φ d (x + v))| +
          |(lac1D N ((x - v) 0) - lac1D N (x 0)) * (φ d x - φ d (x - v))| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simp only [M]
      linarith
    have hle := eLpNorm_le_of_support_cube hp (R := 13) (M := M * h) (by norm_num) hsupp hbd
    refine hle.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M * V)]
    congr 1; ring

/-! #### Elementary Paley-Zygmund L^1-L^2-L^4 Bound on `lacDeriv1D` -/

lemma integral_cos_int_two_pi (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun u : ℝ => Real.sin ((m : ℝ) * u) / (m : ℝ)) (Real.cos ((m : ℝ) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun u => (m : ℝ) * u) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      have h := ((Real.hasDerivAt_sin ((m : ℝ) * t)).comp t hlin).div_const (m : ℝ)
      rwa [mul_div_cancel_right₀ _ hmR] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Real.cos ((m : ℝ) * t)).intervalIntegrable _ _)]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * m)
    simp [hsin]

lemma pow_four_three_ne (a b c d : ℕ) : 4 ^ a + 4 ^ b + 4 ^ c ≠ 4 ^ d := by
  intro heq
  have hpa : 0 < 4 ^ a := Nat.pow_pos (by norm_num)
  have hpb : 0 < 4 ^ b := Nat.pow_pos (by norm_num)
  have hpc : 0 < 4 ^ c := Nat.pow_pos (by norm_num)
  by_cases ha : d ≤ a
  · have h1 : 4 ^ d ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  · by_cases hb : d ≤ b
    · have h1 : 4 ^ d ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      omega
    · by_cases hc : d ≤ c
      · have h1 : 4 ^ d ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) hc
        omega
      · have h1 : 4 ^ a ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 4 ^ b ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 4 ^ c ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 4 ^ d = 4 * 4 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        have hpos : 0 < 4 ^ (d - 1) := Nat.pow_pos (by norm_num)
        omega

lemma pow_four_pair_eq {a b c d : ℕ} (h : 4 ^ a + 4 ^ b = 4 ^ c + 4 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmax_le : ∀ x y z w : ℕ, 4 ^ x + 4 ^ y = 4 ^ z + 4 ^ w → x ≤ max z w := by
    intro x y z w heq
    by_contra hlt
    push Not at hlt
    have h1 : 4 ^ z ≤ 4 ^ (max z w) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 4 ^ w ≤ 4 ^ (max z w) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have h3 : 4 * 4 ^ (max z w) ≤ 4 ^ x := by
      have : max z w + 1 ≤ x := hlt
      calc 4 * 4 ^ (max z w) = 4 ^ (max z w + 1) := (pow_succ' 4 _).symm
        _ ≤ 4 ^ x := Nat.pow_le_pow_right (by norm_num) this
    have hpos : 0 < 4 ^ (max z w) := Nat.pow_pos (by norm_num)
    have hpy : 0 < 4 ^ y := Nat.pow_pos (by norm_num)
    omega
  have hab : max a b = max c d := le_antisymm
    (max_le (hmax_le a b c d h) (hmax_le b a c d (by omega)))
    (max_le (hmax_le c d a b h.symm) (hmax_le d c a b (by omega)))
  have hinj : ∀ x y : ℕ, 4 ^ x = 4 ^ y → x = y := fun x y hxy =>
    Nat.pow_right_injective (by norm_num : 2 ≤ 4) hxy
  rcases le_total a b with hle1 | hle1 <;> rcases le_total c d with hle2 | hle2
  · rw [max_eq_right hle1, max_eq_right hle2] at hab
    left; exact ⟨hinj a c (by rw [hab] at h; omega), hab⟩
  · rw [max_eq_right hle1, max_eq_left hle2] at hab
    right; exact ⟨hinj a d (by rw [hab] at h; omega), hab⟩
  · rw [max_eq_left hle1, max_eq_right hle2] at hab
    right; exact ⟨hab, hinj b c (by rw [hab] at h; omega)⟩
  · rw [max_eq_left hle1, max_eq_left hle2] at hab
    left; exact ⟨hab, hinj b d (by rw [hab] at h; omega)⟩

lemma integral_lacDeriv_sq (N : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 2 = Real.pi * N := by
  have hsq : ∀ t, (lacDeriv1D N t) ^ 2 =
      ∑ a ∈ range N, ∑ b ∈ range N,
        (1 / 2 : ℝ) * (Real.cos ((((4 : ℤ) ^ (a + 1) - (4 : ℤ) ^ (b + 1)) : ℤ) * t) +
          Real.cos ((((4 : ℤ) ^ (a + 1) + (4 : ℤ) ^ (b + 1)) : ℤ) * t)) := by
    intro t
    unfold lacDeriv1D
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcc := Real.two_mul_cos_mul_cos ((4 : ℝ) ^ (a + 1) * t) ((4 : ℝ) ^ (b + 1) * t)
    have h1 : (4 : ℝ) ^ (a + 1) * t - (4 : ℝ) ^ (b + 1) * t =
        (((4 : ℤ) ^ (a + 1) - (4 : ℤ) ^ (b + 1) : ℤ) : ℝ) * t := by push_cast; ring
    have h2 : (4 : ℝ) ^ (a + 1) * t + (4 : ℝ) ^ (b + 1) * t =
        (((4 : ℤ) ^ (a + 1) + (4 : ℤ) ^ (b + 1) : ℤ) : ℝ) * t := by push_cast; ring
    rw [h1, h2] at hcc
    linarith
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum fun a _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  have hinner : ∀ a ∈ range N,
      ∫ t in (0 : ℝ)..(2 * Real.pi), ∑ b ∈ range N,
        (1 / 2 : ℝ) * (Real.cos ((((4 : ℤ) ^ (a + 1) - (4 : ℤ) ^ (b + 1)) : ℤ) * t) +
          Real.cos ((((4 : ℤ) ^ (a + 1) + (4 : ℤ) ^ (b + 1)) : ℤ) * t)) = Real.pi := by
    intro a ha
    rw [intervalIntegral.integral_finsetSum fun b _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    have hterm : ∀ b ∈ range N,
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (1 / 2 : ℝ) * (Real.cos ((((4 : ℤ) ^ (a + 1) - (4 : ℤ) ^ (b + 1)) : ℤ) * t) +
            Real.cos ((((4 : ℤ) ^ (a + 1) + (4 : ℤ) ^ (b + 1)) : ℤ) * t)) =
          if b = a then Real.pi else 0 := by
      intro b _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        integral_cos_int_two_pi, integral_cos_int_two_pi]
      have hpos : (4 : ℤ) ^ (a + 1) + (4 : ℤ) ^ (b + 1) ≠ 0 := by positivity
      rw [if_neg hpos, add_zero]
      have hiff : (4 : ℤ) ^ (a + 1) - (4 : ℤ) ^ (b + 1) = 0 ↔ b = a := by
        constructor
        · intro hsub
          have heq : (4 : ℕ) ^ (a + 1) = 4 ^ (b + 1) := by exact_mod_cast sub_eq_zero.mp hsub
          have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) heq
          omega
        · rintro rfl; simp
      simp only [hiff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range N) a, if_pos ha]
  rw [Finset.sum_congr rfl hinner]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma cos_four_prod_eq (x y z w : ℝ) :
    Real.cos x * Real.cos y * Real.cos z * Real.cos w =
      (1 / 8 : ℝ) *
        (Real.cos (x + y + z + w) + Real.cos (x + y + z - w) +
         Real.cos (x + y - z + w) + Real.cos (x + y - z - w) +
         Real.cos (x - y + z + w) + Real.cos (x - y + z - w) +
         Real.cos (x - y - z + w) + Real.cos (x - y - z - w)) := by
  have h1 := Real.two_mul_cos_mul_cos x y
  have h2 := Real.two_mul_cos_mul_cos z w
  have h3 := Real.two_mul_cos_mul_cos (x + y) (z + w)
  have h4 := Real.two_mul_cos_mul_cos (x + y) (z - w)
  have h5 := Real.two_mul_cos_mul_cos (x - y) (z + w)
  have h6 := Real.two_mul_cos_mul_cos (x - y) (z - w)
  have heq : 8 * (Real.cos x * Real.cos y * Real.cos z * Real.cos w) =
      2 * (Real.cos (x + y) + Real.cos (x - y)) * (Real.cos (z + w) + Real.cos (z - w)) := by
    calc 8 * (Real.cos x * Real.cos y * Real.cos z * Real.cos w)
        = 2 * ((2 * Real.cos x * Real.cos y) * (2 * Real.cos z * Real.cos w)) := by ring
      _ = 2 * ((Real.cos (x - y) + Real.cos (x + y)) * (Real.cos (z - w) + Real.cos (z + w))) := by
          rw [h1, h2]
      _ = 2 * (Real.cos (x + y) + Real.cos (x - y)) * (Real.cos (z + w) + Real.cos (z - w)) := by ring
  have hexp : 2 * (Real.cos (x + y) + Real.cos (x - y)) * (Real.cos (z + w) + Real.cos (z - w)) =
      (2 * Real.cos (x + y) * Real.cos (z + w)) + (2 * Real.cos (x + y) * Real.cos (z - w)) +
      (2 * Real.cos (x - y) * Real.cos (z + w)) + (2 * Real.cos (x - y) * Real.cos (z - w)) := by ring
  rw [hexp, h3, h4, h5, h6] at heq
  have hrw1 : x + y - (z + w) = x + y - z - w := by ring
  have hrw2 : x + y + (z + w) = x + y + z + w := by ring
  have hrw3 : x + y - (z - w) = x + y - z + w := by ring
  have hrw4 : x + y + (z - w) = x + y + z - w := by ring
  have hrw5 : x - y - (z + w) = x - y - z - w := by ring
  have hrw6 : x - y + (z + w) = x - y + z + w := by ring
  have hrw7 : x - y - (z - w) = x - y - z + w := by ring
  have hrw8 : x - y + (z - w) = x - y + z - w := by ring
  rw [hrw1, hrw2, hrw3, hrw4, hrw5, hrw6, hrw7, hrw8] at heq
  linarith

lemma count_pair_eq_le (N : ℕ) :
    (((range N ×ˢ range N) ×ˢ (range N ×ˢ range N)).filter
      (fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) = 4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1))).card ≤
      2 * N ^ 2 := by
  let S := ((range N ×ˢ range N) ×ˢ (range N ×ˢ range N)).filter
    (fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) = 4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1))
  let T1 := (range N ×ˢ range N).image (fun q => (q, q))
  let T2 := (range N ×ˢ range N).image (fun q => (q, (q.2, q.1)))
  have hsub : S ⊆ T1 ∪ T2 := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [S, mem_filter, mem_product, Finset.mem_range] at hp
    rcases pow_four_pair_eq hp.2 with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · have hac' : a = c := by omega
      have hbd' : b = d := by omega
      subst hac'; subst hbd'
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(a, b), mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1.1, Finset.mem_range.mpr hp.1.1.2⟩, rfl⟩)
    · have had' : a = d := by omega
      have hbc' : b = c := by omega
      subst had'; subst hbc'
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a, b), mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1.1, Finset.mem_range.mpr hp.1.1.2⟩, rfl⟩)
  calc S.card ≤ (T1 ∪ T2).card := Finset.card_le_card hsub
    _ ≤ T1.card + T2.card := Finset.card_union_le T1 T2
    _ ≤ (range N ×ˢ range N).card + (range N ×ˢ range N).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N ^ 2 := by simp [Finset.card_product, sq]; ring

lemma integral_lacDeriv_pow_four_le (N : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 4 ≤ 3 * Real.pi * (N : ℝ) ^ 2 := by
  let P := (range N ×ˢ range N) ×ˢ (range N ×ˢ range N)
  have hpow4 : ∀ t, (lacDeriv1D N t) ^ 4 =
      ∑ p ∈ P,
        Real.cos ((4 : ℝ) ^ (p.1.1 + 1) * t) * Real.cos ((4 : ℝ) ^ (p.1.2 + 1) * t) *
        Real.cos ((4 : ℝ) ^ (p.2.1 + 1) * t) * Real.cos ((4 : ℝ) ^ (p.2.2 + 1) * t) := by
    intro t
    unfold lacDeriv1D
    have h4 : ∀ x : ℝ, x ^ 4 = (x * x) * (x * x) := fun x => by ring
    rw [h4]
    have h2 : (∑ k ∈ range N, Real.cos ((4 : ℝ) ^ (k + 1) * t)) *
        (∑ k ∈ range N, Real.cos ((4 : ℝ) ^ (k + 1) * t)) =
        ∑ p ∈ range N ×ˢ range N,
          Real.cos ((4 : ℝ) ^ (p.1 + 1) * t) * Real.cos ((4 : ℝ) ^ (p.2 + 1) * t) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [h2, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [hpow4]
  rw [intervalIntegral.integral_finsetSum fun p _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  have hterm : ∀ p ∈ P,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((4 : ℝ) ^ (p.1.1 + 1) * t) * Real.cos ((4 : ℝ) ^ (p.1.2 + 1) * t) *
        Real.cos ((4 : ℝ) ^ (p.2.1 + 1) * t) * Real.cos ((4 : ℝ) ^ (p.2.2 + 1) * t) =
      (Real.pi / 4) *
        ((if 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) = 4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1) then (1 : ℝ) else 0) +
         (if 4 ^ (p.1.1 + 1) + 4 ^ (p.2.1 + 1) = 4 ^ (p.1.2 + 1) + 4 ^ (p.2.2 + 1) then (1 : ℝ) else 0) +
         (if 4 ^ (p.1.1 + 1) + 4 ^ (p.2.2 + 1) = 4 ^ (p.1.2 + 1) + 4 ^ (p.2.1 + 1) then (1 : ℝ) else 0)) := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp_rw [cos_four_prod_eq]
    rw [intervalIntegral.integral_const_mul]
    let fa : ℤ := (4 : ℤ) ^ (a + 1)
    let fb : ℤ := (4 : ℤ) ^ (b + 1)
    let fc : ℤ := (4 : ℤ) ^ (c + 1)
    let fd : ℤ := (4 : ℤ) ^ (d + 1)
    have hrew : ∀ t : ℝ,
        Real.cos ((4 : ℝ) ^ (a + 1) * t + (4 : ℝ) ^ (b + 1) * t + (4 : ℝ) ^ (c + 1) * t + (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t + (4 : ℝ) ^ (b + 1) * t + (4 : ℝ) ^ (c + 1) * t - (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t + (4 : ℝ) ^ (b + 1) * t - (4 : ℝ) ^ (c + 1) * t + (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t + (4 : ℝ) ^ (b + 1) * t - (4 : ℝ) ^ (c + 1) * t - (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t - (4 : ℝ) ^ (b + 1) * t + (4 : ℝ) ^ (c + 1) * t + (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t - (4 : ℝ) ^ (b + 1) * t + (4 : ℝ) ^ (c + 1) * t - (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t - (4 : ℝ) ^ (b + 1) * t - (4 : ℝ) ^ (c + 1) * t + (4 : ℝ) ^ (d + 1) * t) +
        Real.cos ((4 : ℝ) ^ (a + 1) * t - (4 : ℝ) ^ (b + 1) * t - (4 : ℝ) ^ (c + 1) * t - (4 : ℝ) ^ (d + 1) * t) =
        Real.cos (((fa + fb + fc + fd : ℤ) : ℝ) * t) +
        Real.cos (((fa + fb + fc - fd : ℤ) : ℝ) * t) +
        Real.cos (((fa + fb - fc + fd : ℤ) : ℝ) * t) +
        Real.cos (((fa + fb - fc - fd : ℤ) : ℝ) * t) +
        Real.cos (((fa - fb + fc + fd : ℤ) : ℝ) * t) +
        Real.cos (((fa - fb + fc - fd : ℤ) : ℝ) * t) +
        Real.cos (((fa - fb - fc + fd : ℤ) : ℝ) * t) +
        Real.cos (((fa - fb - fc - fd : ℤ) : ℝ) * t) := fun t => by
      simp only [fa, fb, fc, fd, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      ring_nf
    simp_rw [hrew]
    repeat rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp_rw [integral_cos_int_two_pi]
    have h1 : fa + fb + fc + fd ≠ 0 := by positivity
    have h2 : fa + fb + fc - fd ≠ 0 := fun h =>
      pow_four_three_ne (a + 1) (b + 1) (c + 1) (d + 1) (by
        have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (b + 1) + 4 ^ (c + 1) = 4 ^ (d + 1) := by
          dsimp only [fa, fb, fc, fd] at h; omega
        exact_mod_cast h')
    have h3 : fa + fb - fc + fd ≠ 0 := fun h =>
      pow_four_three_ne (a + 1) (b + 1) (d + 1) (c + 1) (by
        have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (b + 1) + 4 ^ (d + 1) = 4 ^ (c + 1) := by
          dsimp only [fa, fb, fc, fd] at h; omega
        exact_mod_cast h')
    have h5 : fa - fb + fc + fd ≠ 0 := fun h =>
      pow_four_three_ne (a + 1) (c + 1) (d + 1) (b + 1) (by
        have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (c + 1) + 4 ^ (d + 1) = 4 ^ (b + 1) := by
          dsimp only [fa, fb, fc, fd] at h; omega
        exact_mod_cast h')
    have h8 : fa - fb - fc - fd ≠ 0 := fun h =>
      pow_four_three_ne (b + 1) (c + 1) (d + 1) (a + 1) (by
        have h' : (4 : ℤ) ^ (b + 1) + 4 ^ (c + 1) + 4 ^ (d + 1) = 4 ^ (a + 1) := by
          dsimp only [fa, fb, fc, fd] at h; omega
        exact_mod_cast h')
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h5, if_neg h8]
    have h4iff : fa + fb - fc - fd = 0 ↔ 4 ^ (a + 1) + 4 ^ (b + 1) = 4 ^ (c + 1) + 4 ^ (d + 1) := by
      dsimp only [fa, fb, fc, fd]
      constructor
      · intro h; have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (b + 1) = 4 ^ (c + 1) + 4 ^ (d + 1) := by omega
        exact_mod_cast h'
      · intro h; have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (b + 1) = 4 ^ (c + 1) + 4 ^ (d + 1) := by exact_mod_cast h
        omega
    have h6iff : fa - fb + fc - fd = 0 ↔ 4 ^ (a + 1) + 4 ^ (c + 1) = 4 ^ (b + 1) + 4 ^ (d + 1) := by
      dsimp only [fa, fb, fc, fd]
      constructor
      · intro h; have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (c + 1) = 4 ^ (b + 1) + 4 ^ (d + 1) := by omega
        exact_mod_cast h'
      · intro h; have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (c + 1) = 4 ^ (b + 1) + 4 ^ (d + 1) := by exact_mod_cast h
        omega
    have h7iff : fa - fb - fc + fd = 0 ↔ 4 ^ (a + 1) + 4 ^ (d + 1) = 4 ^ (b + 1) + 4 ^ (c + 1) := by
      dsimp only [fa, fb, fc, fd]
      constructor
      · intro h; have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (d + 1) = 4 ^ (b + 1) + 4 ^ (c + 1) := by omega
        exact_mod_cast h'
      · intro h; have h' : (4 : ℤ) ^ (a + 1) + 4 ^ (d + 1) = 4 ^ (b + 1) + 4 ^ (c + 1) := by exact_mod_cast h
        omega
    simp only [h4iff, h6iff, h7iff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_boole]
  have hc1 : (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) =
      4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1)).card ≤ 2 * N ^ 2 := count_pair_eq_le N
  have hc2 : (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.2.1 + 1) =
      4 ^ (p.1.2 + 1) + 4 ^ (p.2.2 + 1)).card ≤ 2 * N ^ 2 := by
    let e : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hle : (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.2.1 + 1) =
        4 ^ (p.1.2 + 1) + 4 ^ (p.2.2 + 1)).card ≤
        (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) =
        4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1)).card := by
      refine Finset.card_le_card_of_injOn e (fun p hp => ?_) (fun p _ q _ hpq => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, e] at hp ⊢
        exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, ⟨hp.1.1.2, hp.1.2.2⟩⟩, hp.2⟩
      · rcases p with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
        rcases q with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [e, Prod.mk.injEq] at hpq
        rcases hpq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rfl
    exact hle.trans hc1
  have hc3 : (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.2.2 + 1) =
      4 ^ (p.1.2 + 1) + 4 ^ (p.2.1 + 1)).card ≤ 2 * N ^ 2 := by
    let e : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1))
    have hle : (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.2.2 + 1) =
        4 ^ (p.1.2 + 1) + 4 ^ (p.2.1 + 1)).card ≤
        (P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) =
        4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1)).card := by
      refine Finset.card_le_card_of_injOn e (fun p hp => ?_) (fun p _ q _ hpq => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, e] at hp ⊢
        exact ⟨⟨⟨hp.1.1.1, hp.1.2.2⟩, ⟨hp.1.1.2, hp.1.2.1⟩⟩, hp.2⟩
      · rcases p with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
        rcases q with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [e, Prod.mk.injEq] at hpq
        rcases hpq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rfl
    exact hle.trans hc1
  have hcr1 : ((P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.1.2 + 1) =
      4 ^ (p.2.1 + 1) + 4 ^ (p.2.2 + 1)).card : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hc1
  have hcr2 : ((P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.2.1 + 1) =
      4 ^ (p.1.2 + 1) + 4 ^ (p.2.2 + 1)).card : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hc2
  have hcr3 : ((P.filter fun p => 4 ^ (p.1.1 + 1) + 4 ^ (p.2.2 + 1) =
      4 ^ (p.1.2 + 1) + 4 ^ (p.2.1 + 1)).card : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hc3
  nlinarith [Real.pi_pos]

lemma cauchy_schwarz_interval {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, f t * g t) ^ 2 ≤
      (∫ t in a..b, (f t) ^ 2) * (∫ t in a..b, (g t) ^ 2) := by
  set A := ∫ t in a..b, (f t) ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, (g t) ^ 2
  have hquad : ∀ r s : ℝ, 0 ≤ r ^ 2 * A + 2 * r * s * B + s ^ 2 * C := fun r s => by
    have hnonneg : 0 ≤ ∫ t in a..b, (r * f t + s * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : ∀ t, (r * f t + s * g t) ^ 2 =
        r ^ 2 * (f t) ^ 2 + (2 * r * s) * (f t * g t) + s ^ 2 * (g t) ^ 2 := fun t => by ring
    simp_rw [hexp] at hnonneg
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hnonneg
    exact hnonneg
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  rcases hA0.eq_or_lt with hAeq | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad (-((C + 1) / (2 * B))) 1
      rw [← hAeq] at h
      have hcalc : (-((C + 1) / (2 * B))) ^ 2 * 0 + 2 * -((C + 1) / (2 * B)) * 1 * B + 1 ^ 2 * C = -1 := by
        field_simp [hBne]; ring
      linarith
    rw [← hAeq, hB0]; norm_num
  · have h := hquad (-B) A
    have : (-B) ^ 2 * A + 2 * (-B) * A * B + A ^ 2 * C = A * (A * C - B ^ 2) := by ring
    have hAC : 0 ≤ A * (A * C - B ^ 2) := by linarith
    have : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hAC hApos
    linarith

lemma integral_abs_lacDeriv_sq_ge (N : ℕ) (hN : 1 ≤ N) :
    Real.pi ^ 2 * (N : ℝ) / 3 ≤ (∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t|) ^ 2 := by
  have hcont : Continuous (lacDeriv1D N) :=
    continuous_finsetSum _ fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcs1 := cauchy_schwarz_interval (hf := hcont.abs.sqrt)
    (hg := hcont.abs.mul hcont.abs.sqrt) h2pi
  have hf1 : ∀ t, Real.sqrt |lacDeriv1D N t| * (|lacDeriv1D N t| * Real.sqrt |lacDeriv1D N t|) =
      (lacDeriv1D N t) ^ 2 := fun t => by
    rw [mul_comm |lacDeriv1D N t|, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have hf2 : ∀ t, (Real.sqrt |lacDeriv1D N t|) ^ 2 = |lacDeriv1D N t| := fun t =>
    Real.sq_sqrt (abs_nonneg _)
  have hg2 : ∀ t, (|lacDeriv1D N t| * Real.sqrt |lacDeriv1D N t|) ^ 2 =
      |lacDeriv1D N t| ^ 3 := fun t => by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  have hcs1' : (∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 2) ^ 2 ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t|) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t| ^ 3) := by
    simpa only [Pi.mul_apply, hf1, hf2, hg2] using hcs1
  have hcs2 := cauchy_schwarz_interval (f := fun t => |lacDeriv1D N t|)
    (g := fun t => (lacDeriv1D N t) ^ 2) hcont.abs (hcont.pow 2) h2pi
  have hf3 : ∀ t, |lacDeriv1D N t| * (lacDeriv1D N t) ^ 2 = |lacDeriv1D N t| ^ 3 := fun t => by
    rw [← sq_abs (lacDeriv1D N t)]; ring
  have hf4 : ∀ t, |lacDeriv1D N t| ^ 2 = (lacDeriv1D N t) ^ 2 := fun t => sq_abs _
  have hg4 : ∀ t, ((lacDeriv1D N t) ^ 2) ^ 2 = (lacDeriv1D N t) ^ 4 := fun t => by ring
  have hcs2' : (∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t| ^ 3) ^ 2 ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 2) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 4) := by
    simpa only [hf3, hf4, hg4] using hcs2
  set I1 := ∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t|
  set I2 := ∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 2
  set I3 := ∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t| ^ 3
  set I4 := ∫ t in (0 : ℝ)..(2 * Real.pi), (lacDeriv1D N t) ^ 4
  have hI2 : I2 = Real.pi * N := integral_lacDeriv_sq N
  have hI2_pos : 0 < I2 := by
    rw [hI2]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hI4_le : I4 ≤ 3 * Real.pi * (N : ℝ) ^ 2 := integral_lacDeriv_pow_four_le N
  have hpow : I2 ^ 4 ≤ I1 ^ 2 * (I2 * I4) := by
    calc I2 ^ 4 = (I2 ^ 2) ^ 2 := by ring
      _ ≤ (I1 * I3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1' 2
      _ = I1 ^ 2 * I3 ^ 2 := mul_pow I1 I3 2
      _ ≤ I1 ^ 2 * (I2 * I4) := mul_le_mul_of_nonneg_left hcs2' (sq_nonneg _)
  have h3 : I2 ^ 3 ≤ I1 ^ 2 * I4 := by
    have : I2 * I2 ^ 3 ≤ I2 * (I1 ^ 2 * I4) := by linarith
    exact le_of_mul_le_mul_left this hI2_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have h3' : (Real.pi * N) ^ 3 ≤ I1 ^ 2 * (3 * Real.pi * (N : ℝ) ^ 2) := by
    rw [hI2] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hI4_le (sq_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hdiv : Real.pi ^ 2 * (N : ℝ) ≤ I1 ^ 2 * 3 := by
    have : (Real.pi * (N : ℝ) ^ 2) * (Real.pi ^ 2 * N) ≤ (Real.pi * (N : ℝ) ^ 2) * (I1 ^ 2 * 3) := by
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  linarith

/-! #### Case 3 (`besovNorm0`, `q = ∞`) -/

lemma besovNorm0_lacFn_lower_bound {d N : ℕ} (hN : 1 ≤ N) {p : ENNReal} (hp : 1 ≤ p) :
    ENNReal.ofReal ((Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi)) ≤
      besovNorm0 (d + 1) p ⊤ (lacFn d N) := by
  let h : ℝ := ((4 : ℝ) ^ (N + 1))⁻¹
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let v0 : E d := h • e0 d
  have hv0 : ‖v0‖ ≤ h := by
    simp only [v0, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hh0, le_refl]
  have hmvt : ∀ t : ℝ, |lacDeriv1D N t| - 1 ≤ |(lac1D N (t + h) - lac1D N t) / h| := by
    intro t
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (lac1D N) (lacDeriv1D N)
      (by linarith : t < t + h)
      (fun u _ => (hasDerivAt_lac1D N u).continuousAt.continuousWithinAt)
      (fun u _ => hasDerivAt_lac1D N u)
    have hslope : (lac1D N (t + h) - lac1D N t) / h = lacDeriv1D N ξ := by
      rw [hξeq]; congr 1; ring
    rw [hslope]
    have hdiff : |lacDeriv1D N ξ - lacDeriv1D N t| ≤ 1 := by
      unfold lacDeriv1D
      rw [← Finset.sum_sub_distrib]
      calc |∑ k ∈ range N, (Real.cos ((4 : ℝ) ^ (k + 1) * ξ) - Real.cos ((4 : ℝ) ^ (k + 1) * t))|
          ≤ ∑ k ∈ range N, |Real.cos ((4 : ℝ) ^ (k + 1) * ξ) - Real.cos ((4 : ℝ) ^ (k + 1) * t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range N, (4 : ℝ) ^ (k + 1) * h := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hlip := Real.lipschitzWith_cos.dist_le_mul ((4 : ℝ) ^ (k + 1) * ξ)
              ((4 : ℝ) ^ (k + 1) * t)
            simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))] at hlip
            exact hlip.trans (mul_le_mul_of_nonneg_left (by rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2])
              (by positivity))
        _ ≤ (4 : ℝ) ^ (N + 1) * h := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hh0.le
            have hgs : ∑ k ∈ range N, (4 : ℝ) ^ (k + 1) = 4 * ∑ k ∈ range N, (4 : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
            rw [hgs, geom_sum_eq (by norm_num), pow_succ']
            have : (1 : ℝ) ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
            linarith
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have htri := abs_sub_abs_le_abs_sub (lacDeriv1D N t) (lacDeriv1D N ξ)
    rw [abs_sub_comm] at htri
    linarith
  have hbox_eq : ∀ x ∈ box d 0 (2 * Real.pi),
      lacFn d N (x + v0) - lacFn d N x = lac1D N (x 0 + h) - lac1D N (x 0) := by
    intro x hx
    have hx10 : ∀ i : Fin (d + 1), |x i| ≤ 10 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [abs_of_nonneg hx.1.1]; linarith [hx.1.2, Real.pi_lt_four]
      · rw [abs_of_nonneg (hx.2 j).1]; linarith [(hx.2 j).2]
    have hxv10 : ∀ i : Fin (d + 1), |(x + v0) i| ≤ 10 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [show (x + v0) 0 = x 0 + h from add_smul_e0_zero x h,
          abs_of_nonneg (by linarith [hx.1.1])]
        linarith [hx.1.2, Real.pi_lt_four]
      · rw [show (x + v0) j.succ = x j.succ from add_smul_e0_succ x h j,
          abs_of_nonneg (hx.2 j).1]
        linarith [(hx.2 j).2]
    simp only [lacFn, φ_eq_one hx10, φ_eq_one hxv10, mul_one]
    rw [show (x + v0) 0 = x 0 + h from add_smul_e0_zero x h]
  have hcont_diff : Continuous (fun x : E d => lacFn d N (x + v0) - lacFn d N x) :=
    ((lacFn_contDiff d N).continuous.comp (continuous_id.add continuous_const)).sub
      (lacFn_contDiff d N).continuous
  have hlp := lintegral_box_le_eLpNorm hp (a := 0) (b := 2 * Real.pi)
    hcont_diff.aestronglyMeasurable
  have hmax : max 1 (ENNReal.ofReal (2 * Real.pi - 0)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [sub_zero, max_eq_right]
    exact ENNReal.one_le_ofReal.mpr (by linarith [Real.pi_gt_three])
  rw [hmax] at hlp
  have hbox_lb : ENNReal.ofReal ((Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) * h) ≤
      ∫⁻ x in box d 0 (2 * Real.pi), ‖lacFn d N (x + v0) - lacFn d N x‖ₑ := by
    have hI1 : Real.sqrt (Real.pi ^ 2 * N / 3) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t| := by
      have hsq := integral_abs_lacDeriv_sq_ge N hN
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t| :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _
      exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩
    have hcontS : Continuous (lacDeriv1D N) :=
      continuous_finsetSum _ fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hcont_g : Continuous (fun t : ℝ => |lac1D N (t + h) - lac1D N t|) :=
      ((continuous_finsetSum _ fun k _ => continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const)))).sub
        (continuous_finsetSum _ fun k _ => continuous_const.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).abs
    have hint_lb : (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) * h ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), |lac1D N (t + h) - lac1D N t| := by
      have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), (|lacDeriv1D N t| - 1) * h ≤
          ∫ t in (0 : ℝ)..(2 * Real.pi), |lac1D N (t + h) - lac1D N t| := by
        refine intervalIntegral.integral_mono_on (by positivity)
          ((hcontS.abs.sub continuous_const |>.mul continuous_const).intervalIntegrable _ _)
          (hcont_g.intervalIntegrable _ _) fun t _ => ?_
        have hm := hmvt t
        rw [abs_div, abs_of_pos hh0, le_div_iff₀ hh0] at hm
        exact hm
      have h2 : ∫ t in (0 : ℝ)..(2 * Real.pi), (|lacDeriv1D N t| - 1) * h =
          ((∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N t|) - 2 * Real.pi) * h := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub (hcontS.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
        simp
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_right (by linarith) hh0.le).trans h1
    calc ENNReal.ofReal ((Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) * h)
        ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), |lac1D N (t + h) - lac1D N t|) :=
          ENNReal.ofReal_le_ofReal hint_lb
      _ = ∫⁻ t in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |lac1D N (t + h) - lac1D N t| := by
          rw [intervalIntegral.integral_of_le (by positivity),
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hcont_g.integrableOn_Ioc)
              (Eventually.of_forall fun _ => abs_nonneg _)]
      _ = ∫⁻ t in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |lac1D N (t + h) - lac1D N t| :=
          MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc
      _ = ∫⁻ x in box d 0 (2 * Real.pi), ENNReal.ofReal |lac1D N (x 0 + h) - lac1D N (x 0)| :=
          (lintegral_box_comp_zero 0 (2 * Real.pi) (ENNReal.measurable_ofReal.comp hcont_g.measurable)).symm
      _ ≤ ∫⁻ x in box d 0 (2 * Real.pi), ‖lacFn d N (x + v0) - lacFn d N x‖ₑ := by
          refine setLIntegral_mono' (measurableSet_box d 0 (2 * Real.pi)) fun x hx => ?_
          rw [hbox_eq x hx, Real.enorm_eq_ofReal_abs]
  rw [besovNorm0, besovSemiNorm, if_pos rfl]
  refine le_add_of_nonneg_of_le zero_le ?_
  refine le_iSup₂_of_le h ⟨hh0, hh1⟩ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hh0).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  refine (le_iSup₂_of_le v0 hv0 le_rfl).trans' ?_
  have hmul : ENNReal.ofReal ((Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi)) *
      ENNReal.ofReal h * ENNReal.ofReal (2 * Real.pi) ≤
      eLpNorm (fun x => lacFn d N (x + v0) - lacFn d N x) p volume * ENNReal.ofReal (2 * Real.pi) := by
    refine (hbox_lb.trans hlp).trans' ?_
    by_cases hpos : 0 ≤ Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi
    · rw [← ENNReal.ofReal_mul (div_nonneg hpos (by positivity)),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hpos (by positivity)) hh0.le)]
      apply ENNReal.ofReal_le_ofReal
      have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpi_ne]
      exact le_rfl
    · have hneg : Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi ≤ 0 := le_of_not_ge hpos
      have hdiv_neg : (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
      rw [ENNReal.ofReal_of_nonpos hdiv_neg]; simp
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hmul

/-! #### Case 4 (`besovNorm2`, `q = ∞`) -/

lemma exists_shift_integral_ge (N : ℕ) (hN : 1 ≤ N) :
    ∃ t0 ∈ Icc (0 : ℝ) 1,
      Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi ≤
        ∫ x in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N (x + t0) - lacDeriv1D N x| := by
  let F : ℝ × ℝ → ℝ := fun p => |lacDeriv1D N (p.2 + p.1) - lacDeriv1D N p.2|
  have hcontS : Continuous (lacDeriv1D N) :=
    continuous_finsetSum _ fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcontF : Continuous F :=
    ((hcontS.comp (continuous_snd.add continuous_fst)).sub (hcontS.comp continuous_snd)).abs
  have hinner : ∀ x : ℝ, |lacDeriv1D N x| - 1 ≤
      ∫ t in (0 : ℝ)..1, |lacDeriv1D N (x + t) - lacDeriv1D N x| := by
    intro x
    have habs_int : |∫ t in (0 : ℝ)..1, (lacDeriv1D N (x + t) - lacDeriv1D N x)| ≤
        ∫ t in (0 : ℝ)..1, |lacDeriv1D N (x + t) - lacDeriv1D N x| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have hftc : ∫ t in (0 : ℝ)..1, (lacDeriv1D N (x + t) - lacDeriv1D N x) =
        (lac1D N (x + 1) - lac1D N x) - lacDeriv1D N x := by
      have h1 : ∫ t in (0 : ℝ)..1, lacDeriv1D N (x + t) = lac1D N (x + 1) - lac1D N x := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => lac1D N (x + u)) (lacDeriv1D N (x + t)) t := by
          intro t _
          have hd1 := (hasDerivAt_lac1D N (x + t)).comp t ((hasDerivAt_id t).const_add x)
          simpa [Function.comp_def] using hd1
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((hcontS.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ => lacDeriv1D N (x + t)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), h1]
      simp
    rw [hftc] at habs_int
    have hdiff_le : |lac1D N (x + 1) - lac1D N x| ≤ 1 :=
      (abs_sub _ _).trans (by linarith [abs_lac1D_le N (x + 1), abs_lac1D_le N x])
    have htri := abs_sub_abs_le_abs_sub (lacDeriv1D N x) (lac1D N (x + 1) - lac1D N x)
    rw [abs_sub_comm (lacDeriv1D N x)] at htri
    linarith
  have hI1 : Real.sqrt (Real.pi ^ 2 * N / 3) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N x| := by
    have hsq := integral_abs_lacDeriv_sq_ge N hN
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N x| :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩
  have hdouble_lb : Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi ≤
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N (x + t) - lacDeriv1D N x| := by
    have hcomp_cont : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..1, F (t, x)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => F (t, x)) (hcontF.comp continuous_swap) 0 1
    have hint1 : Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi ≤
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F (t, x) := by
      have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), (|lacDeriv1D N x| - 1) ≤
          ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F (t, x) :=
        intervalIntegral.integral_mono_on (by positivity)
          ((hcontS.abs.sub continuous_const).intervalIntegrable _ _)
          (hcomp_cont.intervalIntegrable _ _) fun x _ => hinner x
      rw [intervalIntegral.integral_sub (hcontS.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)] at h1
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
      linarith
    have hswap : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, F (t, x)) =
        ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi), F (t, x) := by
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hintF : Integrable (Function.uncurry fun t x => F (t, x))
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi) ⊆
            Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
          Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
        exact (hcontF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
      exact (MeasureTheory.integral_integral_swap hintF).symm
    rw [← hswap]
    exact hint1
  by_contra hnot
  push Not at hnot
  let g : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N (x + t) - lacDeriv1D N x|
  have hcont_g : Continuous g := by
    have hF' : Continuous (fun p : ℝ × ℝ => |lacDeriv1D N (p.2 + p.1) - lacDeriv1D N p.2|) :=
      ((hcontS.comp (continuous_snd.add continuous_fst)).sub (hcontS.comp continuous_snd)).abs
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF' 0 (2 * Real.pi)
  have hmax_ex : ∃ t0 ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ g t0 :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont_g.continuousOn
  obtain ⟨t0, ht0, hmax⟩ := hmax_ex
  have hlt : g t0 < Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi := hnot t0 ht0
  have hint_le : ∫ t in (0 : ℝ)..1, g t ≤ g t0 := by
    calc ∫ t in (0 : ℝ)..1, g t ≤ ∫ _t in (0 : ℝ)..1, g t0 :=
          intervalIntegral.integral_mono_on zero_le_one (hcont_g.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) hmax
      _ = g t0 := by simp
  linarith

lemma besovNorm2_lacFn_lower_bound {d N : ℕ} (hN : 1 ≤ N) {p : ENNReal} (hp : 1 ≤ p) :
    ENNReal.ofReal ((Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi)) ≤
      besovNorm2 (d + 1) p ⊤ (lacFn d N) := by
  obtain ⟨t0, ht0, hint_lb⟩ := exists_shift_integral_ge N hN
  let v0 : E d := t0 • e0 d
  have hv0 : ‖v0‖ ≤ 1 := by
    simp only [v0, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0.1]
    exact ht0.2
  have hpt : ∀ x ∈ box d 0 (2 * Real.pi),
      |lacDeriv1D N (x 0 + t0) - lacDeriv1D N (x 0)| ≤
        ‖fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x‖ := by
    intro x hx
    have hx10 : ∀ i : Fin (d + 1), |x i| < 10 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [abs_of_nonneg hx.1.1]; linarith [hx.1.2, Real.pi_lt_four]
      · rw [abs_of_nonneg (hx.2 j).1]; linarith [(hx.2 j).2]
    have hxv10 : ∀ i : Fin (d + 1), |(x + v0) i| < 10 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [show (x + v0) 0 = x 0 + t0 from add_smul_e0_zero x t0,
          abs_of_nonneg (by linarith [hx.1.1, ht0.1])]
        linarith [hx.1.2, ht0.2, Real.pi_lt_four]
      · rw [show (x + v0) j.succ = x j.succ from add_smul_e0_succ x t0 j,
          abs_of_nonneg (hx.2 j).1]
        linarith [(hx.2 j).2]
    have hfx : fderiv ℝ (lacFn d N) x (e0 d) = lacDeriv1D N (x 0) :=
      fderiv_mul_φ_at_e0 (g := lac1D N) (g' := lacDeriv1D N) hx10 (hasDerivAt_lac1D N (x 0))
    have hfxv : fderiv ℝ (lacFn d N) (x + v0) (e0 d) = lacDeriv1D N (x 0 + t0) := by
      have h1 := fderiv_mul_φ_at_e0 (g := lac1D N) (g' := lacDeriv1D N)
        hxv10 (hasDerivAt_lac1D N ((x + v0) 0))
      rwa [show (x + v0) 0 = x 0 + t0 from add_smul_e0_zero x t0] at h1
    have hop : |(fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x) (e0 d)| ≤
        ‖fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x‖ := by
      have := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x) (e0 d)
      simpa [norm_e0, Real.norm_eq_abs] using this
    rw [FunLike.coe_sub, Pi.sub_apply, hfxv, hfx] at hop
    exact hop
  have hcont_df : Continuous (fun x : E d => fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x) :=
    (((lacFn_contDiff d N).continuous_fderiv (by simp)).comp (continuous_id.add continuous_const)).sub
      ((lacFn_contDiff d N).continuous_fderiv (by simp))
  have hlp := lintegral_box_le_eLpNorm hp (a := 0) (b := 2 * Real.pi)
    hcont_df.aestronglyMeasurable
  have hmax : max 1 (ENNReal.ofReal (2 * Real.pi - 0)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [sub_zero, max_eq_right]
    exact ENNReal.one_le_ofReal.mpr (by linarith [Real.pi_gt_three])
  rw [hmax] at hlp
  have hcont_g : Continuous (fun t : ℝ => |lacDeriv1D N (t + t0) - lacDeriv1D N t|) := by
    have hS : Continuous (lacDeriv1D N) :=
      continuous_finsetSum _ fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact ((hS.comp (continuous_id.add continuous_const)).sub hS).abs
  have hbox_lb : ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) ≤
      ∫⁻ x in box d 0 (2 * Real.pi), ‖fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x‖ₑ := by
    calc ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi)
        ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), |lacDeriv1D N (t + t0) - lacDeriv1D N t|) :=
          ENNReal.ofReal_le_ofReal hint_lb
      _ = ∫⁻ t in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |lacDeriv1D N (t + t0) - lacDeriv1D N t| := by
          rw [intervalIntegral.integral_of_le (by positivity),
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hcont_g.integrableOn_Ioc)
              (Eventually.of_forall fun _ => abs_nonneg _)]
      _ = ∫⁻ t in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |lacDeriv1D N (t + t0) - lacDeriv1D N t| :=
          MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc
      _ = ∫⁻ x in box d 0 (2 * Real.pi), ENNReal.ofReal |lacDeriv1D N (x 0 + t0) - lacDeriv1D N (x 0)| :=
          (lintegral_box_comp_zero 0 (2 * Real.pi) (ENNReal.measurable_ofReal.comp hcont_g.measurable)).symm
      _ ≤ ∫⁻ x in box d 0 (2 * Real.pi),
            ‖fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x‖ₑ := by
          refine setLIntegral_mono' (measurableSet_box d 0 (2 * Real.pi)) fun x hx => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hpt x hx)
  rw [besovNorm2, besovSemiNorm, if_pos rfl]
  refine le_add_of_nonneg_of_le zero_le ?_
  refine le_iSup₂_of_le (1 : ℝ) ⟨zero_lt_one, le_rfl⟩ ?_
  refine le_iSup₂_of_le v0 hv0 ?_
  have hmul : ENNReal.ofReal ((Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi)) *
      ENNReal.ofReal (2 * Real.pi) ≤
      eLpNorm (fun x => fderiv ℝ (lacFn d N) (x + v0) - fderiv ℝ (lacFn d N) x) p volume *
        ENNReal.ofReal (2 * Real.pi) := by
    refine (hbox_lb.trans hlp).trans' ?_
    by_cases hpos : 0 ≤ Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi
    · rw [← ENNReal.ofReal_mul (div_nonneg hpos (by positivity)),
        div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
    · have hneg : Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi ≤ 0 := le_of_not_ge hpos
      have hdiv_neg : (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
      rw [ENNReal.ofReal_of_nonpos hdiv_neg]; simp
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hmul

/-! ### Section 7: Combining All Four Cases -/

lemma main_succ (d : ℕ) (p q : ENNReal) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (¬ ∃ C : NNReal, ∀ f : E d → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f →
      besovNorm0 (d + 1) p q f ≤ (C : ENNReal) * besovNorm (d + 1) p q f) ∧
    (¬ ∃ C : NNReal, ∀ f : E d → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f →
      besovNorm2 (d + 1) p q f ≤ (C : ENNReal) * besovNorm (d + 1) p q f) := by
  by_cases hqt : q = ⊤
  · subst hqt
    obtain ⟨K, hK_lt, hK_bd⟩ := besovNorm_lacFn_uniform_bound d p hp
    constructor
    · rintro ⟨C, hC⟩
      let M : ℝ := (C : ℝ) * K.toReal
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (3 * (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 / Real.pi ^ 2))
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
        exact_mod_cast this.le
      have hN_big : 3 * (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 / Real.pi ^ 2 < N :=
        lt_of_le_of_lt (le_max_right _ _) hN_gt
      have hM_lt : M < (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi) := by
        have hM_nn : 0 ≤ M := by positivity
        have hsq : (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 < Real.pi ^ 2 * N / 3 := by
          have h1 : 3 * (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 < Real.pi ^ 2 * N := by
            rw [div_lt_iff₀ (by positivity)] at hN_big; linarith
          linarith
        have hrt : 2 * Real.pi * (M + 1) + 2 * Real.pi < Real.sqrt (Real.pi ^ 2 * N / 3) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * (M + 1) + 2 * Real.pi)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rw [lt_div_iff₀ (by positivity)]
        linarith [Real.pi_pos]
      have hle := (besovNorm0_lacFn_lower_bound (d := d) hN1 hp).trans
        ((hC (lacFn d N) (lacFn_contDiff d N) (lacFn_hasCompactSupport d N)).trans
          (mul_le_mul' le_rfl (hK_bd N)))
      have hCK : (C : ENNReal) * K = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal hK_lt.ne, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      rw [hCK] at hle
      have hleR := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M)).mp hle
      linarith
    · rintro ⟨C, hC⟩
      let M : ℝ := (C : ℝ) * K.toReal
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (3 * (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 / Real.pi ^ 2))
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
        exact_mod_cast this.le
      have hN_big : 3 * (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 / Real.pi ^ 2 < N :=
        lt_of_le_of_lt (le_max_right _ _) hN_gt
      have hM_lt : M < (Real.sqrt (Real.pi ^ 2 * N / 3) - 2 * Real.pi) / (2 * Real.pi) := by
        have hM_nn : 0 ≤ M := by positivity
        have hsq : (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 < Real.pi ^ 2 * N / 3 := by
          have h1 : 3 * (2 * Real.pi * (M + 1) + 2 * Real.pi) ^ 2 < Real.pi ^ 2 * N := by
            rw [div_lt_iff₀ (by positivity)] at hN_big; linarith
          linarith
        have hrt : 2 * Real.pi * (M + 1) + 2 * Real.pi < Real.sqrt (Real.pi ^ 2 * N / 3) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * (M + 1) + 2 * Real.pi)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rw [lt_div_iff₀ (by positivity)]
        linarith [Real.pi_pos]
      have hle := (besovNorm2_lacFn_lower_bound (d := d) hN1 hp).trans
        ((hC (lacFn d N) (lacFn_contDiff d N) (lacFn_hasCompactSupport d N)).trans
          (mul_le_mul' le_rfl (hK_bd N)))
      have hCK : (C : ENNReal) * K = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal hK_lt.ne, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      rw [hCK] at hle
      have hleR := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M)).mp hle
      linarith
  · constructor
    · rintro ⟨C, hC⟩
      have hle := hC (φ d) (φ_contDiff d) (φ_hasCompactSupport d)
      rw [besovNorm0_φ_eq_top hp hq hqt] at hle
      have hlt : (C : ENNReal) * besovNorm (d + 1) p q (φ d) < ⊤ :=
        ENNReal.mul_lt_top ENNReal.coe_lt_top (besovNorm_φ_lt_top hp hq hqt)
      exact not_lt_of_ge hle hlt
    · rintro ⟨C, hC⟩
      obtain ⟨K, hK_lt, hK_bd⟩ := besovNorm_waveFn_uniform_bound d p q hp hq hqt
      have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
      let M : ℝ := (C : ℝ) * K.toReal
      obtain ⟨n, hn_gt⟩ := exists_nat_gt (max 2 (2 * (M + 1) ^ q.toReal))
      have hn2 : 2 ≤ n := by
        have : (2 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn_gt
        exact_mod_cast this.le
      have hn_big : 2 * (M + 1) ^ q.toReal < n := lt_of_le_of_lt (le_max_right _ _) hn_gt
      have hle := (besovNorm2_waveFn_lower_bound (d := d) hn2 hp hq hqt).trans
        ((hC (waveFn d n) (waveFn_contDiff d n) (waveFn_hasCompactSupport d n)).trans
          (mul_le_mul' le_rfl (hK_bd n)))
      have hCK : (C : ENNReal) * K = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal hK_lt.ne, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      rw [hCK] at hle
      have hpow : ENNReal.ofReal ((n : ℝ) / 2) ^ (1 / q.toReal) ≤ ENNReal.ofReal M := by
        have heq : (n : ENNReal) / 2 = ENNReal.ofReal ((n : ℝ) / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        rwa [heq] at hle
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow
      have hleR : ((n : ℝ) / 2) ^ (1 / q.toReal) ≤ M :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow
      have hltR : M < ((n : ℝ) / 2) ^ (1 / q.toReal) := by
        have hM_nn : 0 ≤ M := by positivity
        have h1 : (M + 1) ^ q.toReal < (n : ℝ) / 2 := by linarith
        have h2 : ((M + 1) ^ q.toReal) ^ (1 / q.toReal) < ((n : ℝ) / 2) ^ (1 / q.toReal) :=
          Real.rpow_lt_rpow (by positivity) h1 (by positivity)
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at h2
        linarith
      linarith

end OMA.P_mo_421572

theorem OMA.solution : type_of% @OMA.S_mo_421572.main := by
  intro d hd p q hp hq
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact OMA.P_mo_421572.main_succ d' p q hp hq
