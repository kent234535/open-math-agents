import OMAStatements.S_mo_421899
import Mathlib

namespace OMA.S_mo_421899.Proof

open MeasureTheory

/-!
Proof of `OMA.S_mo_421899.main`: uniform L∞ boundedness and uniform Lipschitz
(1-Hölder) continuity in `b` of the hyperplane Radon transform of any Schwartz
function `f ∈ 𝒮(ℝ^(n+1))`.
-/

/-- Orthogonal decomposition gives `‖y‖ ≤ ‖s • w + ι y‖` when `ι` is a linear isometry
orthogonal to `w`. -/
private lemma norm_le_norm_smul_add_iso {n : ℕ}
    {w : EuclideanSpace ℝ (Fin (n + 1))}
    {ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ∀ y, inner ℝ (ι y) w = 0) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖s • w + ι y‖ := by
  have hinner : inner ℝ (s • w) (ι y) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hι y, mul_zero]
  have hsq : ‖y‖ ^ 2 ≤ ‖s • w + ι y‖ ^ 2 := by
    rw [norm_add_sq_real, hinner, mul_zero, add_zero, ι.norm_map]
    linarith [sq_nonneg ‖s • w‖]
  nlinarith [norm_nonneg y, norm_nonneg (s • w + ι y)]

/-- Weight comparison `(1 + ‖x‖)^(-(n+1)) ≤ (1 + ‖y‖)^(-(n+1))` whenever `‖y‖ ≤ ‖x‖`. -/
private lemma one_add_norm_rpow_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (k : ℕ) {x : E} {y : F} (h : ‖y‖ ≤ ‖x‖) :
    (1 + ‖x‖) ^ (-(k : ℝ)) ≤ (1 + ‖y‖) ^ (-(k : ℝ)) := by
  have hy_pos : 0 < 1 + ‖y‖ := by positivity
  exact Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by simp)

/-- Uniform Schwartz decay bound on `|f x|` and `‖fderiv ℝ f x‖` in terms of `(1 + ‖x‖)^(-(n+1))`. -/
private lemma schwartz_decay_rpow {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    let C := 2 ^ (n + 1) * (Finset.Iic (n + 1, 1)).sup
      (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f
    0 ≤ C ∧
    (∀ x, |f x| ≤ C * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))) ∧
    (∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
  intro C
  have hC0 : 0 ≤ C := by
    have hle : SchwartzMap.seminorm ℝ 0 0 f ≤
        (Finset.Iic (n + 1, 1)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f := by
      exact Seminorm.le_def.mp
        (Finset.le_sup (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩))) f
    have hnn : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ f
    exact mul_nonneg (by positivity) (hnn.trans hle)
  have hrpow : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      0 < (1 + ‖x‖) ^ (n + 1) ∧
      (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ)) = ((1 + ‖x‖) ^ (n + 1))⁻¹ := by
    intro x
    have hx : 0 < 1 + ‖x‖ := by positivity
    refine ⟨pow_pos hx _, ?_⟩
    rw [Real.rpow_neg hx.le, Real.rpow_natCast]
  refine ⟨hC0, ?_, ?_⟩
  · intro x
    have hs := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (n + 1, 1)) (k := n + 1) (n := 0) le_rfl (Nat.zero_le 1) f x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hs
    obtain ⟨hpos, heq⟩ := hrpow x
    rw [heq, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hs)
  · intro x
    have hs := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (n + 1, 1)) (k := n + 1) (n := 1) le_rfl le_rfl f x
    rw [norm_iteratedFDeriv_one] at hs
    obtain ⟨hpos, heq⟩ := hrpow x
    rw [heq, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hs)

/-- Proof of both parts of `OMA.S_mo_421899.main`. -/
private lemma main_proof :
    ∀ (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ),
      (∃ M : ℝ,
        ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
          ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (∀ y, inner ℝ (ι y) w = 0) →
            ∀ b : ℝ, |radonTransform f w ι b| ≤ M) ∧
      (∃ α C : ℝ, 0 < α ∧ 0 < C ∧
        ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
          ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (∀ y, inner ℝ (ι y) w = 0) →
            ∀ b b' : ℝ,
              |radonTransform f w ι b' - radonTransform f w ι b| ≤ C * |b' - b| ^ α) := by
  intro n f
  let W : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => (1 + ‖y‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hW_nn : ∀ y, 0 ≤ W y := fun y => Real.rpow_nonneg (by positivity) _
  have hW_int : Integrable W := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨hC0, hf0, hf1⟩ := schwartz_decay_rpow f
  set C := 2 ^ (n + 1) * (Finset.Iic (n + 1, 1)).sup
    (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f
  have hslice_bound :
      ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
        (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
        (∀ y, inner ℝ (ι y) w = 0) →
        ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin n)),
          |f (s • w + ι y)| ≤ C * W y := by
    intro w ι hι s y
    exact (hf0 _).trans (mul_le_mul_of_nonneg_left
      (one_add_norm_rpow_le (n + 1) (norm_le_norm_smul_add_iso hι s y)) hC0)
  have hslice_int :
      ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
        (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
        (∀ y, inner ℝ (ι y) w = 0) →
        ∀ s : ℝ, Integrable (fun y => f (s • w + ι y)) := by
    intro w ι hι s
    refine (hW_int.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hslice_bound w ι hι s y
  refine ⟨⟨C * ∫ y, W y, ?_⟩, ⟨1, C * (∫ y, W y) + 1, zero_lt_one, ?_, ?_⟩⟩
  · intro w _ ι hι b
    rw [radonTransform, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hW_int.const_mul C)
      (Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hslice_bound w ι hι b y)).trans ?_
    rw [integral_const_mul]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hC0 (MeasureTheory.integral_nonneg hW_nn)) zero_lt_one
  · intro w hw ι hι b b'
    rw [radonTransform, radonTransform, ← integral_sub (hslice_int w ι hι b')
      (hslice_int w ι hι b), Real.rpow_one, ← Real.norm_eq_abs]
    have hdiff_pt : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ (C * |b' - b|) * W y := by
      intro y
      have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => f (s • w + ι y))
        (f' := fun s : ℝ => (fderiv ℝ f (s • w + ι y)) w)
        (C := C * W y)
        (fun s _ => by
          have hs : HasDerivAt (fun t : ℝ => t • w + ι y) w s := by
            simpa using ((hasDerivAt_id s).smul_const w).add_const (ι y)
          exact ((f.hasFDerivAt (s • w + ι y)).comp_hasDerivAt s hs).hasDerivWithinAt)
        (fun s _ => by
          rw [Real.norm_eq_abs]
          calc |(fderiv ℝ f (s • w + ι y)) w|
              = ‖(fderiv ℝ f (s • w + ι y)) w‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (s • w + ι y)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ f (s • w + ι y)‖ := by rw [hw, mul_one]
            _ ≤ C * (1 + ‖s • w + ι y‖) ^ (-((n + 1 : ℕ) : ℝ)) := hf1 _
            _ ≤ C * W y := mul_le_mul_of_nonneg_left
                (one_add_norm_rpow_le (n + 1) (norm_le_norm_smul_add_iso hι s y)) hC0)
        (Set.mem_univ b) (Set.mem_univ b')
      simpa [Real.norm_eq_abs, mul_right_comm] using hmvt
    refine (norm_integral_le_of_norm_le (hW_int.const_mul (C * |b' - b|))
      (Filter.Eventually.of_forall hdiff_pt)).trans ?_
    rw [integral_const_mul]
    have hint_nn : 0 ≤ ∫ y, W y := MeasureTheory.integral_nonneg hW_nn
    have heq : (C * |b' - b|) * ∫ y, W y = (C * ∫ y, W y) * |b' - b| := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end OMA.S_mo_421899.Proof

theorem OMA.solution : type_of% @OMA.S_mo_421899.main :=
  OMA.S_mo_421899.Proof.main_proof
