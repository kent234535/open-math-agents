import OMAStatements.S_mo_495855
import Mathlib

/-!
# Proof of `OMA.S_mo_495855.main`

For `g t = G (x t)`, the chain rule gives `HasDerivAt g (fderiv ℝ G (x t) (F (x t))) t`.
1. If `‖fderiv ℝ G p (F p)‖ ≤ C * ‖G p‖` with `0 ≤ C`, then `ψ u = exp (-2 * C * u) * g u ^ 2`
   has nonpositive derivative everywhere on `ℝ` (hence is antitone, giving `g t = 0` for `t ≥ 0`),
   and `χ u = exp (2 * C * u) * g u ^ 2` has nonnegative derivative everywhere on `ℝ` (hence is
   monotone, giving `g t = 0` for `t ≤ 0`).
2. If `fderiv ℝ G x₀ (F x₀) ≠ 0`, any global solution staying in `G⁻¹(0)` would satisfy
   `g ≡ 0` and hence `0 = g' 0 = fderiv ℝ G x₀ (F x₀)`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  have hchain : ∀ (x : ℝ → OMA.S_mo_495855.V n),
      (∀ t : ℝ, HasDerivAt x (F (x t)) t) →
      ∀ t : ℝ, HasDerivAt (fun u => G (x u)) (fderiv ℝ G (x t) (F (x t))) t := by
    intro x hx t
    exact (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)
  constructor
  · rintro ⟨x, hx⟩ ⟨C, hC, hbound⟩
    refine ⟨x, hx, fun t => ?_⟩
    let g : ℝ → ℝ := fun u => G (x u)
    let g' : ℝ → ℝ := fun u => fderiv ℝ G (x u) (F (x u))
    have hg : ∀ u : ℝ, HasDerivAt g (g' u) u := hchain x hx.2
    have hg0 : g 0 = 0 := by simp [g, hx.1, hG0]
    have hgb : ∀ u : ℝ, |g' u| ≤ C * |g u| := by
      intro u
      simpa [g, g', Real.norm_eq_abs] using hbound (x u)
    have hsq : ∀ u : ℝ, |2 * g u * g' u| ≤ 2 * C * g u ^ 2 := by
      intro u
      calc
        |2 * g u * g' u| = 2 * |g u| * |g' u| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |g u| * (C * |g u|) := by
          refine mul_le_mul_of_nonneg_left (hgb u) (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = 2 * C * |g u| ^ 2 := by ring
        _ = 2 * C * g u ^ 2 := by rw [sq_abs]
    have hpow : ∀ u : ℝ, HasDerivAt (fun s => g s ^ 2) (2 * g u * g' u) u := by
      intro u
      have hm : HasDerivAt (fun s => g s * g s) (g' u * g u + g u * g' u) u :=
        (hg u).mul (hg u)
      have hfun : (fun s => g s ^ 2) = fun s => g s * g s := by
        ext s
        exact sq (g s)
      rw [hfun]
      exact hm.congr_deriv (by ring)
    by_cases ht : 0 ≤ t
    · let ψ : ℝ → ℝ := fun u => Real.exp (-2 * C * u) * g u ^ 2
      have hψ : ∀ u : ℝ, HasDerivAt ψ
          (Real.exp (-2 * C * u) * (2 * g u * g' u - 2 * C * g u ^ 2)) u := by
        intro u
        have hexp : HasDerivAt (fun s => Real.exp (-2 * C * s))
            (Real.exp (-2 * C * u) * (-2 * C)) u := by
          have hlin : HasDerivAt (fun s => -2 * C * s) (-2 * C) u := by
            simpa using (hasDerivAt_id u).const_mul (-2 * C)
          exact hlin.exp
        refine (hexp.mul (hpow u)).congr_deriv ?_
        ring
      have hanti : Antitone ψ := by
        refine antitone_of_deriv_nonpos (fun u => (hψ u).differentiableAt) fun u => ?_
        rw [(hψ u).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        linarith [(le_abs_self (2 * g u * g' u)).trans (hsq u)]
      have hψt : ψ t ≤ 0 := by
        calc
          ψ t ≤ ψ 0 := hanti ht
          _ = 0 := by simp [ψ, hg0]
      have hψ_nonneg : 0 ≤ ψ t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hψ0 : ψ t = 0 := le_antisymm hψt hψ_nonneg
      have hsq0 : g t ^ 2 = 0 := by
        rcases mul_eq_zero.mp hψ0 with hexp0 | hgt0
        · exact absurd hexp0 (Real.exp_ne_zero _)
        · exact hgt0
      exact sq_eq_zero_iff.mp hsq0
    · have ht' : t ≤ 0 := le_of_not_ge ht
      let χ : ℝ → ℝ := fun u => Real.exp (2 * C * u) * g u ^ 2
      have hχ : ∀ u : ℝ, HasDerivAt χ
          (Real.exp (2 * C * u) * (2 * g u * g' u + 2 * C * g u ^ 2)) u := by
        intro u
        have hexp : HasDerivAt (fun s => Real.exp (2 * C * s))
            (Real.exp (2 * C * u) * (2 * C)) u := by
          have hlin : HasDerivAt (fun s => 2 * C * s) (2 * C) u := by
            simpa using (hasDerivAt_id u).const_mul (2 * C)
          exact hlin.exp
        refine (hexp.mul (hpow u)).congr_deriv ?_
        ring
      have hmono : Monotone χ := by
        refine monotone_of_deriv_nonneg (fun u => (hχ u).differentiableAt) fun u => ?_
        rw [(hχ u).deriv]
        refine mul_nonneg (Real.exp_pos _).le ?_
        linarith [(neg_le_abs (2 * g u * g' u)).trans (hsq u)]
      have hχt : χ t ≤ 0 := by
        calc
          χ t ≤ χ 0 := hmono ht'
          _ = 0 := by simp [χ, hg0]
      have hχ_nonneg : 0 ≤ χ t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hχ0 : χ t = 0 := le_antisymm hχt hχ_nonneg
      have hsq0 : g t ^ 2 = 0 := by
        rcases mul_eq_zero.mp hχ0 with hexp0 | hgt0
        · exact absurd hexp0 (Real.exp_ne_zero _)
        · exact hgt0
      exact sq_eq_zero_iff.mp hsq0
  · intro hneq ⟨x, hx, hzero⟩
    have hg' : HasDerivAt (fun u => G (x u)) (fderiv ℝ G (x 0) (F (x 0))) 0 :=
      hchain x hx.2 0
    have h0 : HasDerivAt (fun u => G (x u)) 0 0 := by
      simpa [hzero] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have heq := hg'.unique h0
    rw [hx.1] at heq
    exact hneq heq
