import OMAStatements.S_mo_277864

/-!
# Exponential polynomial geometric sum and sine ratio norm identity

We prove `OMA.S_mo_277864.main`: for `0 < k < n` and any `ℓ`,
`‖∑ j < ℓ, exp(2πi/n)^(jk)‖² = (sin(πℓk/n) / sin(πk/n))²`.

Setting `θ = π k / n` and `w = exp(2 i θ)`, we evaluate `(w - 1) * S = w^ℓ - 1` and
compute `‖exp(2 i φ) - 1‖² = 4 sin² φ` via `exp(i φ) * (exp(i φ) - exp(-i φ))`.
-/

namespace OMA.P_mo_277864

private lemma geom_sum_mul_sub (w : ℂ) (ℓ : ℕ) :
    (w - 1) * ∑ j ∈ Finset.range ℓ, w ^ j = w ^ ℓ - 1 := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma norm_sq_exp_two_mul_I_sub_one (φ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (φ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin φ ^ 2 := by
  have hfac : Complex.exp (2 * Complex.I * (φ : ℂ)) - 1 =
      Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 2 * Complex.I * (φ : ℂ) := by ring
    have h2 : Complex.I * (φ : ℂ) + -(Complex.I * (φ : ℂ)) = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))) =
      2 * (Real.sin φ : ℂ) * Complex.I := by
    have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
    have h2 : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  have hnorm1 : ‖Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hnorm2 : ‖(2 : ℂ) * (Real.sin φ : ℂ) * Complex.I‖ ^ 2 = 4 * Real.sin φ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [sq_abs (Real.sin φ)]
  rw [hfac, hdiff, norm_mul, mul_pow, hnorm1, hnorm2, one_mul]

end OMA.P_mo_277864

/-- Proof of `OMA.S_mo_277864.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi * k / n
  let w : ℂ := Complex.exp (2 * Complex.I * (θ : ℂ))
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) = w ^ j := by
    intro j
    dsimp [w, θ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : (w - 1) * ∑ j ∈ Finset.range ℓ,
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) = w ^ ℓ - 1 := by
    simp_rw [hterm]
    exact OMA.P_mo_277864.geom_sum_mul_sub w ℓ
  have hwl : w ^ ℓ = Complex.exp (2 * Complex.I * ((ℓ * θ : ℝ) : ℂ)) := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm_lhs :
      4 * Real.sin θ ^ 2 *
        ‖∑ j ∈ Finset.range ℓ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k)‖ ^ 2 =
        4 * Real.sin (ℓ * θ) ^ 2 := by
    have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hsum
    rw [norm_mul, mul_pow] at h1
    dsimp [w] at h1
    rw [OMA.P_mo_277864.norm_sq_exp_two_mul_I_sub_one θ] at h1
    rw [h1, hwl, OMA.P_mo_277864.norm_sq_exp_two_mul_I_sub_one (ℓ * θ)]
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpi := Real.pi_pos
    positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))]
    have hknr : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have harg : (ℓ : ℝ) * θ = Real.pi * ℓ * k / n := by
    dsimp [θ]
    ring
  rw [← harg]
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hsin_ne)]
  nlinarith
