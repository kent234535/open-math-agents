import OMAStatements.S_mo_509401

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := by
  intro s k hs
  dsimp only
  have hReal : (1 : ℝ) < (↑(s + k) : ℝ) := by exact_mod_cast hs
  have hRe : 1 < ((↑(s + k) : ℂ)).re := by simpa using hReal
  have hshift := iteratedDeriv_comp_add_const k (fun z : ℂ => z ^ (-(s : ℤ))) 1
  rw [hshift, zeta_eq_tsum_one_div_nat_add_one_cpow hRe, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [iteratedDeriv_eq_iterate]
  rw [iter_deriv_zpow (-(s : ℤ)) ((n : ℂ) + 1) k]
  have he : -(s : ℤ) - (k : ℤ) = -(↑(s + k) : ℤ) := by omega
  simp only [he, Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast,
    Complex.cpow_natCast, one_div]
