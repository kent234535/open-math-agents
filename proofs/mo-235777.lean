import OMAStatements.S_mo_235777

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hzm
  have hpow : ∀ j : ℕ, z ^ j = z ^ (j % m) := by
    intro j
    conv_lhs => rw [← Nat.div_add_mod j m]
    rw [pow_add, pow_mul, hzm, one_pow, one_mul]
  have heval : (Polynomial.bernoulli n).eval₂ (Rat.castHom ℂ) z =
      ∑ j ∈ Finset.range (n + 1),
        ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ) * z ^ j := by
    rw [Polynomial.bernoulli_def, Polynomial.eval₂_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.eval₂_monomial]
  rw [heval]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.range m)
    (g := fun j => j % m)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))
    (f := fun j => ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ) * z ^ j)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hr : j % m = r := (Finset.mem_filter.mp hj).2
  rw [hpow j, hr]
