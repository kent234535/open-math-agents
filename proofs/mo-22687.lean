import OMAStatements.S_mo_22687

open OMA.S_mo_22687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  let f : ℝ → ℝ := fun x => x ^ 2
  let g : ℝ → ℝ := fun x => 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    simpa [f, g] using hasDerivAt_pow 2 x
  have hbdd : ∃ m : ℝ, ∀ x : ℝ, m ≤ f x := ⟨0, fun x => sq_nonneg x⟩
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |g x - g y| ≤ L * |x - y| := by
    refine ⟨2, by norm_num, fun x y => ?_⟩
    have heq : g x - g y = 2 * (x - y) := by dsimp [g]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsw : StrongWolfe f g (1 / 4) (1 / 2) 1 (-g 1) (1 / 4) := by
    refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [f, g]
  have hres := h f g hderiv hbdd hlip (1 / 4) (1 / 2) 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [g]) hsw (-1 / 2)
  rcases hres with h0 | ⟨a₁, -, hne⟩
  · norm_num [g] at h0
  · apply hne
    norm_num [g]
