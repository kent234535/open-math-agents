import OMAStatements.S_mo_363035
import Mathlib

/-!
# Counterexample to bounded exterior derivative from a bounded smooth 1-form on ℂ

We disprove `OMA.S_mo_363035.main` on `E = ℂ`, `k = 1`, via the smooth bounded
1-form `α z = exp(i * (Re z)²) dy`. We have `‖α z‖ ≤ ‖dy‖` everywhere, while
`‖dα (r : ℂ) (![1, i])‖ = 2 * |r| → ∞` as `r → ∞`.
-/

namespace OMA.P_mo_363035

open scoped ContDiff

private noncomputable def f (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((z.re ^ 2 : ℝ) : ℂ))

private lemma f_norm (z : ℂ) : ‖f z‖ = 1 := by
  dsimp [f]
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (z.re ^ 2)

private lemma f_contDiff : ContDiff ℝ ∞ f := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2) :=
    Complex.reCLM.contDiff.pow 2
  have harg : ContDiff ℝ ∞ (fun z : ℂ => Complex.I * ((z.re ^ 2 : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hre)
  exact Complex.contDiff_exp.comp harg

private lemma fderiv_f_one (r : ℝ) :
    fderiv ℝ f (r : ℂ) 1 = f (r : ℂ) * (Complex.I * ((2 * r : ℝ) : ℂ)) := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hreal : HasDerivAt (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) ((2 * r : ℝ) : ℂ) r :=
    hpow.ofReal_comp
  have hmul : HasDerivAt (fun t : ℝ => Complex.I * ((t ^ 2 : ℝ) : ℂ))
      (Complex.I * ((2 * r : ℝ) : ℂ)) r :=
    hreal.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ => f (t : ℂ))
      (f (r : ℂ) * (Complex.I * ((2 * r : ℝ) : ℂ))) r :=
    hmul.cexp
  have hf_diff : DifferentiableAt ℝ f (r : ℂ) :=
    f_contDiff.differentiable (by simp) (r : ℂ)
  have hcomp : HasFDerivAt (fun t : ℝ => f (t : ℂ))
      ((fderiv ℝ f (r : ℂ)).comp Complex.ofRealCLM) r :=
    hf_diff.hasFDerivAt.comp r Complex.ofRealCLM.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ => f (t : ℂ)) (fderiv ℝ f (r : ℂ) 1) r := by
    simpa [Complex.ofRealCLM_apply] using hcomp.hasDerivAt
  exact hderiv.unique hexp

private noncomputable def dyForm : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  { toFun := fun v => ((v 0).im : ℂ)
    map_update_add' := fun m i x y => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp
    map_update_smul' := fun m i c x => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp
    map_eq_zero_of_eq' := fun v i j _ hij => False.elim (hij (Subsingleton.elim i j))
    cont := Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_apply 0)) }

private lemma dyForm_apply (v : Fin 1 → ℂ) : dyForm v = ((v 0).im : ℂ) := rfl

private noncomputable def smulDy : ℂ →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c => c • dyForm
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ dyForm
      map_smul' := fun r c => by
        ext v
        simp [smul_eq_mul, mul_assoc] }
    ‖dyForm‖
    fun c => by rw [mul_comm]; exact norm_smul_le c dyForm

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro hmain
  let α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ := fun z => smulDy (f z)
  have hα_smooth : ContDiff ℝ ∞ α := smulDy.contDiff.comp f_contDiff
  have hα_bd : ∃ C : ℝ, ∀ z, ‖α z‖ ≤ C := ⟨‖dyForm‖, fun z => by
    dsimp [α, smulDy]
    calc
      ‖f z • dyForm‖ ≤ ‖f z‖ * ‖dyForm‖ := norm_smul_le (f z) dyForm
      _ = ‖dyForm‖ := by rw [f_norm, one_mul]⟩
  obtain ⟨C, hC⟩ := hmain ℂ 1 α hα_smooth hα_bd
  let r : ℝ := max C 0 + 1
  have hr_pos : 0 < r := by positivity
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hnorm_v : (∏ i : Fin 2, ‖v i‖) = 1 := by
    rw [Fin.prod_univ_two]
    simp [v]
  have hle : ‖extDeriv α (r : ℂ) v‖ ≤ C := by
    calc
      ‖extDeriv α (r : ℂ) v‖ ≤ ‖extDeriv α (r : ℂ)‖ * ∏ i : Fin 2, ‖v i‖ :=
        ContinuousAlternatingMap.le_opNorm (extDeriv α (r : ℂ)) v
      _ = ‖extDeriv α (r : ℂ)‖ := by rw [hnorm_v, mul_one]
      _ ≤ C := hC (r : ℂ)
  have hrem0 : Fin.removeNth 0 v = ![Complex.I] := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [v]
  have hrem1 : Fin.removeNth 1 v = ![1] := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [Fin.removeNth, Fin.succAbove, v]
  have heval : extDeriv α (r : ℂ) v = fderiv ℝ f (r : ℂ) 1 := by
    rw [extDeriv_apply (hα_smooth.differentiable (by simp) (r : ℂ)),
      Fin.sum_univ_succ, Fin.sum_univ_one]
    have hv0 : v 0 = 1 := rfl
    have hv1 : v (Fin.succ 0) = Complex.I := rfl
    have hfin1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    rw [hv0, hv1, hfin1, hrem0, hrem1]
    have hfun0 : (fun x : ℂ => (α x) ![Complex.I]) = f := by
      funext x
      change (f x • dyForm) ![Complex.I] = f x
      simp [dyForm_apply, smul_eq_mul]
    have hfun1 : (fun x : ℂ => (α x) ![1]) = 0 := by
      funext x
      change (f x • dyForm) ![1] = 0
      simp [dyForm_apply, smul_eq_mul]
    rw [hfun0, hfun1]
    simp
  have hnorm_val : ‖extDeriv α (r : ℂ) v‖ = 2 * r := by
    rw [heval, fderiv_f_one r, norm_mul, norm_mul, f_norm, one_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * r)]
  rw [hnorm_val] at hle
  dsimp [r] at hle
  linarith [le_max_left C 0]

end OMA.P_mo_363035

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := OMA.P_mo_363035.disproof_aux
