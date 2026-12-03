import OMAStatements.S_mo_23556

open OMA.S_mo_23556

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23556.main) := by
  intro claim
  let X : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![2, 1]]
  let y : Fin 2 → ℝ := ![4 / 3, 4 / 3]
  let b : Fin 2 → ℝ := ![2 / 5, 0]
  let c : Fin 2 → ℝ := ![0, 2 / 5]
  have labels : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hX : LinearIndependent ℝ X := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have h0 := congrFun ha (0 : Fin 2)
    have h1 := congrFun ha (1 : Fin 2)
    norm_num [Fin.sum_univ_two, X, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0 h1
    rcases labels i with rfl | rfl <;> linarith
  have eraseZero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have eraseOne : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have sqrtQuarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb (i : Fin 2) : coefficient X y 3 (1 / 2) b i = b i := by
    rcases labels i with rfl | rfl <;>
      norm_num [coefficient, X, y, b, Fin.sum_univ_two, eraseZero, eraseOne, ← Real.sqrt_eq_rpow,
        sqrtQuarter]
  have hc (i : Fin 2) : coefficient X y 3 (1 / 2) c i = c i := by
    rcases labels i with rfl | rfl <;>
      norm_num [coefficient, X, y, c, Fin.sum_univ_two, eraseZero, eraseOne, ← Real.sqrt_eq_rpow,
        sqrtQuarter]
  have heq := (claim 2 1 X y 3 (1 / 2) hX (by norm_num) (by norm_num)).2 b c hb hc
  have h0 := congrFun heq (0 : Fin 2)
  norm_num [b, c] at h0
