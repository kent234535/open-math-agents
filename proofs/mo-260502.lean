import OMAStatements.S_mo_260502

/-!
# Proof of MathOverflow 260502

For `c : ℤ → ℂ` with `Summable (fun n => ‖c n‖)` and any `x : ℝ`, each term
`c n * Complex.exp ((2 * π * n * x : ℝ) * I)` has norm `‖c n‖`, since `‖exp(r * I)‖ = 1`.
Thus the series is norm-summable with `‖∑' n, ...‖ ≤ ∑' n, ‖c n‖` by `norm_tsum_le_tsum_norm`,
and any function equal to this series almost everywhere satisfies the same bound a.e.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have hnorm : ∀ x : ℝ, ∀ n : ℤ,
      ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
    intro x n
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbound : ∀ x : ℝ,
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hs : Summable (fun n : ℤ =>
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [hnorm x] using hc
    calc ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑' n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ :=
          norm_tsum_le_tsum_norm hs
      _ = ∑' n : ℤ, ‖c n‖ := by simp only [hnorm x]
  refine ⟨hbound, ?_⟩
  intro f hf
  filter_upwards [hf] with x hx
  rw [hx]
  exact hbound x
