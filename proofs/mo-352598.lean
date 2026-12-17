import OMAStatements.S_mo_352598

namespace OMA.S_mo_352598

/-! ### Part 1: Root system, non-criticality, Weyl reflections & dot-action -/

private theorem roots_and_rho :
    bilin2 alpha1 alpha1 = 4 ∧ bilin2 alpha0 alpha0 = 4 ∧ bilin2 alpha0 alpha1 = -4 ∧
    bilin2 delta delta = 0 ∧ bilin2 delta alpha1 = 0 ∧ bilin2 delta alpha0 = 0 ∧
    2 * bilin2 rho alpha1 = bilin2 alpha1 alpha1 ∧
    2 * bilin2 rho alpha0 = bilin2 alpha0 alpha0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nonCritical_iff (lam : Wt) : IsNonCritical lam ↔ lam.1 ≠ -2 := by
  rcases lam with ⟨k, ell, d⟩
  simp only [IsNonCritical, bilin2, wtAdd, wtSmul, rho, delta]
  constructor
  · intro h hk
    have h1 := h 1 (by omega)
    rw [hk] at h1
    exact h1 (by omega)
  · intro hk m hm heq
    have hsimp : 2 * (2 * ((k + 2) * (m * 1) + (d + 0) * (m * 0)) + (ell + 1) * (m * 0)) =
        4 * ((k + 2) * m) := by
      simp only [Int.mul_zero, Int.mul_one, Int.add_zero]
      omega
    have hzero : 2 * (m * 0 * (m * 1) + m * 1 * (m * 0)) + m * 0 * (m * 0) = 0 := by
      simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]
    rw [hsimp, hzero] at heq
    have hkm : (k + 2) * m = 0 := by omega
    rcases Int.mul_eq_zero.mp hkm with h1 | h2
    · omega
    · exact hm h2

private theorem refl_props (μ ν : Wt) :
    refl1 (refl1 μ) = μ ∧ refl0 (refl0 μ) = μ ∧
    bilin2 (refl1 μ) (refl1 ν) = bilin2 μ ν ∧
    bilin2 (refl0 μ) (refl0 ν) = bilin2 μ ν := by
  rcases μ with ⟨k₁, l₁, d₁⟩
  rcases ν with ⟨k₂, l₂, d₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [refl1, Int.neg_neg]
  · simp only [refl0, Prod.mk.injEq]
    exact ⟨trivial, by omega, by omega⟩
  · simp only [refl1, bilin2, Int.neg_mul_neg]
  · simp only [refl0, bilin2]
    have h1 : k₁ * (d₂ - k₂ + l₂) = k₁ * d₂ - k₁ * k₂ + k₁ * l₂ := by
      rw [Int.mul_add, Int.mul_sub]
    have h2 : (d₁ - k₁ + l₁) * k₂ = d₁ * k₂ - k₁ * k₂ + l₁ * k₂ := by
      rw [Int.add_mul, Int.sub_mul]
    have h3 : (2 * k₁ - l₁) * (2 * k₂ - l₂) =
        4 * (k₁ * k₂) - 2 * (k₁ * l₂) - 2 * (l₁ * k₂) + l₁ * l₂ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : 2 * k₁ * (2 * k₂) = 4 * (k₁ * k₂) := by
        calc 2 * k₁ * (2 * k₂)
            = (2 * 2) * (k₁ * k₂) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 4 * (k₁ * k₂) := rfl
      have hb : 2 * k₁ * l₂ = 2 * (k₁ * l₂) := Int.mul_assoc 2 k₁ l₂
      have hc : l₁ * (2 * k₂) = 2 * (l₁ * k₂) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [ha, hb, hc]
      omega
    rw [h1, h2, h3]
    omega

private theorem iterTrans_closed (m : Nat) (k ell d : Int) :
    iterTrans m (k, ell, d) =
      (k, ell + 2 * (m : Int) * k, d - (m : Int) * (m : Int) * k - (m : Int) * ell) := by
  induction m with
  | zero =>
    simp only [iterTrans, Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
  | succ m ih =>
    simp only [iterTrans, ih, refl1, refl0, Prod.mk.injEq]
    have hnat : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hnat]
    refine ⟨trivial, ?_, ?_⟩
    · rw [Int.mul_add, Int.mul_one, Int.add_mul]
      omega
    · have hsq : ((m : Int) + 1) * ((m : Int) + 1) * k =
          (m : Int) * (m : Int) * k + 2 * (m : Int) * k + k := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
            Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
        have h2 : 2 * (m : Int) = (m : Int) + (m : Int) := by omega
        rw [h2, Int.add_mul]
        omega
      have hmell : ((m : Int) + 1) * ell = (m : Int) * ell + ell := by
        rw [Int.add_mul, Int.one_mul]
      rw [hsq, hmell]
      omega

private theorem dotIterTrans_closed (m : Nat) (k ell d : Int) :
    dotIterTrans m (k, ell, d) =
      (k, ell + 2 * (m : Int) * (k + 2),
       d - (m : Int) * (m : Int) * (k + 2) - (m : Int) * (ell + 1)) := by
  simp only [dotIterTrans, wtAdd, wtSub, rho, iterTrans_closed, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

private theorem nonCritical_no_imag_shift (lam : Wt) (hnc : IsNonCritical lam)
    (m : Nat) (hm : 1 ≤ m) (r : Int) :
    dotIterTrans m lam ≠ wtSub lam (wtSmul r delta) := by
  have hk : lam.1 ≠ -2 := (nonCritical_iff lam).mp hnc
  rcases lam with ⟨k, ell, d⟩
  simp only at hk
  rw [dotIterTrans_closed]
  intro heq
  simp only [wtSub, wtSmul, delta, Int.mul_zero, Int.sub_zero, Prod.mk.injEq] at heq
  have h0 : 2 * (m : Int) * (k + 2) = 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · omega
  · omega

private theorem critical_imag_shift (m : Nat) :
    dotIterTrans m (-2, 0, 0) = wtSub (-2, 0, 0) (wtSmul (m : Int) delta) := by
  rw [dotIterTrans_closed]
  simp only [wtSub, wtSmul, delta, Int.mul_zero, Int.mul_one, Prod.mk.injEq]
  have h0 : (-2 : Int) + 2 = 0 := rfl
  rw [h0, Int.mul_zero, Int.mul_zero]
  exact ⟨rfl, by omega, by omega⟩

/-! ### Part 2: Non-critical injectivity of `(e₁, e₀)` on `M(λ)_{λ-δ}` and `M(λ)_{λ-2δ}` -/

private theorem singOp1_injective (k ell : Int) (hk : k ≠ -2) (v : Vec2)
    (h : singOp1 k ell v = (0, 0)) : v = (0, 0) := by
  rcases v with ⟨v0, v1⟩
  simp only [singOp1, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩
  have hsum : (k + 2) * v1 = 0 := by
    have ha : (ell + 2) * v1 + (k - ell) * v1 = (k + 2) * v1 := by
      rw [← Int.add_mul]
      have : ell + 2 + (k - ell) = k + 2 := by omega
      rw [this]
    omega
  have hv1 : v1 = 0 := by
    rcases Int.mul_eq_zero.mp hsum with hk0 | hv
    · omega
    · exact hv
  rw [hv1, Int.mul_zero] at h1
  exact ⟨by omega, hv1⟩

private theorem singOp2_injective (k ell : Int) (hk : k ≠ -2) (v : Vec6)
    (h : singOp2 k ell v = (0, 0, 0, 0, 0, 0)) : v = (0, 0, 0, 0, 0, 0) := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [singOp2, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hsum5 : (2 * k + 4) * v5 = 0 := by
    have ha : (2 * ell + 6) * v5 + (2 * k - 2 * ell - 2) * v5 = (2 * k + 4) * v5 := by
      rw [← Int.add_mul]
      have : 2 * ell + 6 + (2 * k - 2 * ell - 2) = 2 * k + 4 := by omega
      rw [this]
    omega
  have hv5 : v5 = 0 := by
    rcases Int.mul_eq_zero.mp hsum5 with hk0 | hv
    · omega
    · exact hv
  rw [hv5, Int.mul_zero] at h3
  have hv4 : v4 = 0 := by omega
  rw [hv4, Int.mul_zero] at h2 h5
  have hv3 : v3 = 4 * v1 := by omega
  have hv2 : v2 = 4 * v1 := by omega
  rw [hv2] at h1
  rw [hv3] at h4
  have hsum1 : (k + 2) * (4 * v1) = 0 := by
    have ha : (ell + 2) * (4 * v1) + (k - ell) * (4 * v1) = (k + 2) * (4 * v1) := by
      rw [← Int.add_mul]
      have : ell + 2 + (k - ell) = k + 2 := by omega
      rw [this]
    omega
  have hv1 : v1 = 0 := by
    rcases Int.mul_eq_zero.mp hsum1 with hk0 | hv
    · omega
    · omega
  rw [hv1] at hv2 hv3 h1
  simp only [Int.mul_zero] at hv2 hv3 h1
  exact ⟨by omega, hv1, hv2, hv3, hv4, hv5⟩

/-! ### Part 3: Explicit critical-level counterexample (`dim Hom ≥ 2 > 1`) -/

private theorem critical_not_nonCritical : ¬ IsNonCritical (-2, 0, 0) := by
  rw [nonCritical_iff]
  decide

private theorem critical_sing1_exists :
    ∃ u : Vec2, u ≠ (0, 0) ∧ singOp1 (-2) 0 u = (0, 0) := by
  refine ⟨(1, 1), by decide, by decide⟩

private theorem critical_sing2_two_indep :
    ∃ v₁ v₂ : Vec6,
      singOp2 (-2) 0 v₁ = (0, 0, 0, 0, 0, 0) ∧
      singOp2 (-2) 0 v₂ = (0, 0, 0, 0, 0, 0) ∧
      ∀ c₁ c₂ : Int, linComb6 c₁ v₁ c₂ v₂ = (0, 0, 0, 0, 0, 0) → c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨(6, 1, 4, 4, 0, 0), (6, 3, 0, 0, 6, 2), by decide, by decide, ?_⟩
  intro c₁ c₂ h
  simp only [linComb6, Prod.mk.injEq] at h
  omega

end OMA.S_mo_352598

theorem OMA.solution : type_of% @OMA.S_mo_352598.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨OMA.S_mo_352598.roots_and_rho,
      OMA.S_mo_352598.nonCritical_iff,
      OMA.S_mo_352598.refl_props,
      OMA.S_mo_352598.dotIterTrans_closed,
      OMA.S_mo_352598.nonCritical_no_imag_shift,
      OMA.S_mo_352598.critical_imag_shift⟩
  · exact ⟨OMA.S_mo_352598.singOp1_injective,
      OMA.S_mo_352598.singOp2_injective⟩
  · exact ⟨OMA.S_mo_352598.critical_not_nonCritical,
      OMA.S_mo_352598.critical_sing1_exists,
      OMA.S_mo_352598.critical_sing2_two_indep⟩
