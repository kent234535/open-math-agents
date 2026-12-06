import OMAStatements.S_mo_157293

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq_cont hq0 hq_mul
    have hq_inv : ∀ x : G, q x * q (-x) = 1 := fun x => by
      rw [← hq_mul, add_neg_cancel, hq0]
    have hq_ne : ∀ x : G, q x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (hq_inv x)
    have hint : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ := fun f hf_cont hf_supp =>
      (hf_cont.mul (hq_cont.comp continuous_neg)).integrable_of_hasCompactSupport hf_supp.mul_right
    refine ⟨hq_ne, hint, ?_, ?_⟩
    · intro f g hf_cont hf_supp hg_cont hg_supp a b
      have h1 : Integrable (fun x => a * (f x * q (-x))) μ :=
        (hint f hf_cont hf_supp).const_mul a
      have h2 : Integrable (fun x => b * (g x * q (-x))) μ :=
        (hint g hg_cont hg_supp).const_mul b
      have hfun : (fun x => (a * f x + b * g x) * q (-x)) =
          fun x => a * (f x * q (-x)) + b * (g x * q (-x)) := by
        ext x
        ring
      dsimp only [OMA.S_mo_157293.laplace]
      rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul]
    · intro hunit f
      dsimp only [OMA.S_mo_157293.laplace]
      congr 1
      ext x
      congr 1
      have hstar : q x * star (q x) = 1 := by
        rw [Complex.star_def, RCLike.mul_conj, hunit x]
        simp
      exact mul_left_cancel₀ (hq_ne x) ((hq_inv x).trans hstar.symm)
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Complex.continuous_exp.comp
        (continuous_finsetSum _ fun i _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))
    · simp [OMA.S_mo_157293.weight]
    · intro x y
      simp only [OMA.S_mo_157293.weight, ← Complex.exp_add, ← Finset.sum_add_distrib,
        Pi.add_apply, Complex.ofReal_add, mul_add]
    · intro f
      simp only [OMA.S_mo_157293.laplace, OMA.S_mo_157293.weight, Pi.neg_apply,
        Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  · intro s f
    simp only [OMA.S_mo_157293.laplace, Complex.ofReal_neg, mul_neg]
