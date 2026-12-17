import OMAStatements.S_mo_138306

namespace OMA.S_mo_138306

/-! ### Part 1: Universal Weierstrass duplication, smoothness, and group-law closure -/

private theorem duplication_poly_id (A B x : ℚ) :
    omega2 A B x ^ 2 =
      phi2 A B x ^ 3 +
      16 * A * (x ^ 3 + A * x + B) ^ 2 * phi2 A B x +
      64 * B * (x ^ 3 + A * x + B) ^ 3 := by
  simp only [omega2, phi2]
  ring

private theorem disc_bezout_id (A B x : ℚ) :
    (27 * B - 18 * A * x) * (x ^ 3 + A * x + B) +
    (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
      4 * A ^ 3 + 27 * B ^ 2 := by
  ring

private theorem parshin_smooth (A B x z : ℚ)
    (hdisc : weierstrassDisc A B ≠ 0)
    (hcur : z ^ 4 = x ^ 3 + A * x + B)
    (hdx : 3 * x ^ 2 + A = 0)
    (hdz : -4 * z ^ 3 = 0) : False := by
  have hz3 : z ^ 3 = 0 := by
    have h4 : (-4 : ℚ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hdz).resolve_left h4
  have hz : z = 0 := by
    have hpow : z * (z * z) = 0 := by
      have : z ^ 3 = z * (z * z) := by ring
      rw [← this]
      exact hz3
    rcases mul_eq_zero.mp hpow with h0 | h0
    · exact h0
    · rcases mul_eq_zero.mp h0 with h1 | h1 <;> exact h1
  have hfx : x ^ 3 + A * x + B = 0 := by
    rw [← hcur, hz]
    norm_num
  have hbez := disc_bezout_id A B x
  rw [hfx, hdx] at hbez
  have h427 : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
    have h0 : (27 * B - 18 * A * x) * 0 + (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * 0 = 0 := by ring
    rw [h0] at hbez
    exact hbez.symm
  apply hdisc
  simp only [weierstrassDisc, h427]
  norm_num

private theorem cleared_eq_zero {D r : ℚ} (hD : D ≠ 0) (h : D ^ 6 * r = 0) : r = 0 := by
  have hD6 : D ^ 6 ≠ 0 := pow_ne_zero 6 hD
  exact (mul_eq_zero.mp h).resolve_left hD6

private theorem ecAdd_onEC (A B : ℚ) (P Q : Option (ℚ × ℚ))
    (hP : OnEC A B P) (hQ : OnEC A B Q) : OnEC A B (ecAdd A P Q) := by
  cases P with
  | none => exact hQ
  | some p =>
    rcases p with ⟨x₁, y₁⟩
    cases Q with
    | none => exact hP
    | some q =>
      rcases q with ⟨x₂, y₂⟩
      simp only [OnEC] at hP hQ
      simp only [ecAdd]
      by_cases hx : x₁ = x₂
      · rw [if_pos hx]
        by_cases hy : y₁ + y₂ = 0
        · rw [if_pos hy]; trivial
        · rw [if_neg hy]
          simp only [OnEC]
          have hy1 : y₁ ≠ 0 := by
            intro h0
            subst hx
            rw [h0] at hP
            have hy2sq : y₂ ^ 2 = 0 := by
              rw [hQ, ← hP]; norm_num
            have hy2 : y₂ = 0 := by
              have : y₂ * y₂ = 0 := by
                have hsq : y₂ ^ 2 = y₂ * y₂ := by ring
                rw [← hsq]; exact hy2sq
              rcases mul_eq_zero.mp this with h | h <;> exact h
            apply hy
            rw [h0, hy2]; norm_num
          have hD : 2 * y₁ ≠ 0 := by
            intro h0
            have h2 : (2 : ℚ) ≠ 0 := by norm_num
            exact hy1 ((mul_eq_zero.mp h0).resolve_left h2)
          let D : ℚ := 2 * y₁
          let L : ℚ := 3 * x₁ ^ 2 + A
          let lam : ℚ := L / D
          let x₃ : ℚ := lam ^ 2 - 2 * x₁
          let y₃ : ℚ := lam * (x₁ - x₃) - y₁
          have hlam : D * lam = L := mul_div_cancel₀ L hD
          have hX3 : D ^ 2 * x₃ = L ^ 2 - 2 * x₁ * D ^ 2 := by
            calc D ^ 2 * x₃ = (D * lam) ^ 2 - 2 * x₁ * D ^ 2 := by simp only [x₃]; ring
              _ = L ^ 2 - 2 * x₁ * D ^ 2 := by rw [hlam]
          have hY3 : D ^ 3 * y₃ = L * (D ^ 2 * x₁ - (L ^ 2 - 2 * x₁ * D ^ 2)) - D ^ 3 * y₁ := by
            calc D ^ 3 * y₃ = (D * lam) * (D ^ 2 * x₁ - D ^ 2 * x₃) - D ^ 3 * y₁ := by
                  simp only [y₃]; ring
              _ = L * (D ^ 2 * x₁ - (L ^ 2 - 2 * x₁ * D ^ 2)) - D ^ 3 * y₁ := by
                  rw [hlam, hX3]
          have hdiff : y₃ ^ 2 - (x₃ ^ 3 + A * x₃ + B) = 0 := by
            apply cleared_eq_zero hD
            have h1 : y₁ ^ 2 - (x₁ ^ 3 + A * x₁ + B) = 0 := sub_eq_zero.mpr hP
            calc D ^ 6 * (y₃ ^ 2 - (x₃ ^ 3 + A * x₃ + B))
                = (D ^ 3 * y₃) ^ 2 - ((D ^ 2 * x₃) ^ 3 + A * D ^ 4 * (D ^ 2 * x₃) + B * D ^ 6) := by ring
              _ = (L * (D ^ 2 * x₁ - (L ^ 2 - 2 * x₁ * D ^ 2)) - D ^ 3 * y₁) ^ 2 -
                  ((L ^ 2 - 2 * x₁ * D ^ 2) ^ 3 + A * D ^ 4 * (L ^ 2 - 2 * x₁ * D ^ 2) + B * D ^ 6) := by
                  rw [hY3, hX3]
              _ = 64 * y₁ ^ 6 * (y₁ ^ 2 - (x₁ ^ 3 + A * x₁ + B)) := by
                  simp only [D, L]; ring
              _ = 0 := by rw [h1]; ring
          exact sub_eq_zero.mp hdiff
      · rw [if_neg hx]
        simp only [OnEC]
        have hD : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        let D : ℚ := x₂ - x₁
        let L : ℚ := y₂ - y₁
        let lam : ℚ := L / D
        let x₃ : ℚ := lam ^ 2 - x₁ - x₂
        let y₃ : ℚ := lam * (x₁ - x₃) - y₁
        have hlam : D * lam = L := mul_div_cancel₀ L hD
        have hX3 : D ^ 2 * x₃ = L ^ 2 - D ^ 2 * (x₁ + x₂) := by
          calc D ^ 2 * x₃ = (D * lam) ^ 2 - D ^ 2 * (x₁ + x₂) := by simp only [x₃]; ring
            _ = L ^ 2 - D ^ 2 * (x₁ + x₂) := by rw [hlam]
        have hY3 : D ^ 3 * y₃ = L * (D ^ 2 * x₁ - (L ^ 2 - D ^ 2 * (x₁ + x₂))) - D ^ 3 * y₁ := by
          calc D ^ 3 * y₃ = (D * lam) * (D ^ 2 * x₁ - D ^ 2 * x₃) - D ^ 3 * y₁ := by
                simp only [y₃]; ring
            _ = L * (D ^ 2 * x₁ - (L ^ 2 - D ^ 2 * (x₁ + x₂))) - D ^ 3 * y₁ := by
                rw [hlam, hX3]
        have hdiff : y₃ ^ 2 - (x₃ ^ 3 + A * x₃ + B) = 0 := by
          apply cleared_eq_zero hD
          have h1 : y₁ ^ 2 - (x₁ ^ 3 + A * x₁ + B) = 0 := sub_eq_zero.mpr hP
          have h2 : y₂ ^ 2 - (x₂ ^ 3 + A * x₂ + B) = 0 := sub_eq_zero.mpr hQ
          calc D ^ 6 * (y₃ ^ 2 - (x₃ ^ 3 + A * x₃ + B))
              = (D ^ 3 * y₃) ^ 2 - ((D ^ 2 * x₃) ^ 3 + A * D ^ 4 * (D ^ 2 * x₃) + B * D ^ 6) := by ring
            _ = (L * (D ^ 2 * x₁ - (L ^ 2 - D ^ 2 * (x₁ + x₂))) - D ^ 3 * y₁) ^ 2 -
                ((L ^ 2 - D ^ 2 * (x₁ + x₂)) ^ 3 + A * D ^ 4 * (L ^ 2 - D ^ 2 * (x₁ + x₂)) + B * D ^ 6) := by
                rw [hY3, hX3]
            _ = (x₁ - x₂) ^ 6 * (y₁ ^ 2 - (x₁ ^ 3 + A * x₁ + B)) +
                (x₁ - x₂) ^ 3 * (2 * x₁ ^ 3 - 3 * x₁ ^ 2 * x₂ + x₂ ^ 3 - y₁ ^ 2 + 2 * y₁ * y₂ - y₂ ^ 2) *
                  ((y₂ ^ 2 - (x₂ ^ 3 + A * x₂ + B)) - (y₁ ^ 2 - (x₁ ^ 3 + A * x₁ + B))) := by
                simp only [D, L]; ring
            _ = 0 := by rw [h1, h2]; ring
        exact sub_eq_zero.mp hdiff

/-! ### Part 2: Exact branching of `π : C_{A, B} → E_{A, B}` -/

private theorem parshinPi_onEC (A B : ℚ) (R : Option (ℚ × ℚ))
    (hR : OnParshin A B R) : OnEC A B (parshinPi R) := by
  cases R with
  | none => trivial
  | some p =>
    rcases p with ⟨x, z⟩
    simp only [OnParshin] at hR
    simp only [parshinPi, OnEC]
    calc (z ^ 2) ^ 2 = z ^ 4 := by ring
      _ = x ^ 3 + A * x + B := hR

private theorem parshinPi_ramified_fibre (A B x : ℚ) (hfx : x ^ 3 + A * x + B = 0)
    (R : Option (ℚ × ℚ)) :
    (OnParshin A B R ∧ parshinPi R = some (x, 0)) ↔ R = some (x, 0) := by
  constructor
  · rintro ⟨_, hpi⟩
    cases R with
    | none => simp [parshinPi] at hpi
    | some p =>
      rcases p with ⟨x', z'⟩
      simp only [parshinPi, Option.some.injEq, Prod.mk.injEq] at hpi
      rcases hpi with ⟨rfl, hz2⟩
      have hz : z' = 0 := by
        have : z' * z' = 0 := by
          have hsq : z' ^ 2 = z' * z' := by ring
          rw [← hsq]; exact hz2
        rcases mul_eq_zero.mp this with h | h <;> exact h
      rw [hz]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [OnParshin, hfx]; norm_num
    · simp only [parshinPi]; norm_num

private theorem parshinPi_unramified_fibre (A B x z₀ : ℚ)
    (hz0 : z₀ ≠ 0) (hcur : z₀ ^ 4 = x ^ 3 + A * x + B) :
    some (x, z₀) ≠ some (x, -z₀) ∧
    ∀ R : Option (ℚ × ℚ),
      (OnParshin A B R ∧ parshinPi R = some (x, z₀ ^ 2)) ↔
        (R = some (x, z₀) ∨ R = some (x, -z₀)) := by
  constructor
  · intro heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    have h2z : 2 * z₀ = 0 := by
      have : z₀ + z₀ = 0 := by
        calc z₀ + z₀ = z₀ + (-z₀) := by rw [← heq.2]
          _ = 0 := by ring
      calc 2 * z₀ = z₀ + z₀ := by ring
        _ = 0 := this
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    exact hz0 ((mul_eq_zero.mp h2z).resolve_left h2)
  · intro R
    constructor
    · rintro ⟨_, hpi⟩
      cases R with
      | none => simp [parshinPi] at hpi
      | some p =>
        rcases p with ⟨x', z'⟩
        simp only [parshinPi, Option.some.injEq, Prod.mk.injEq] at hpi
        rcases hpi with ⟨rfl, hz2⟩
        have hfac : (z' - z₀) * (z' + z₀) = 0 := by
          calc (z' - z₀) * (z' + z₀) = z' ^ 2 - z₀ ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hz2
        rcases mul_eq_zero.mp hfac with hm | hp
        · left
          have : z' = z₀ := sub_eq_zero.mp hm
          rw [this]
        · right
          have : z' = -z₀ := eq_neg_of_add_eq_zero_left hp
          rw [this]
    · rintro (rfl | rfl)
      · exact ⟨hcur, rfl⟩
      · refine ⟨?_, ?_⟩
        · simp only [OnParshin]
          calc (-z₀) ^ 4 = z₀ ^ 4 := by ring
            _ = x ^ 3 + A * x + B := hcur
        · simp [parshinPi]

/-! ### Part 3: Exact 2-torsion group and Parshin zero-sum on `E : y² = x³ - 25 x` -/

private theorem disc_cong5 : weierstrassDisc (-25) 0 = 1000000 := by
  simp only [weierstrassDisc]; norm_num

private theorem torsion2_cong5 (R : Option (ℚ × ℚ)) (hR : OnEC (-25) 0 R) :
    ecDouble (-25) R = none ↔
      R = none ∨ R = some (0, 0) ∨ R = some (5, 0) ∨ R = some (-5, 0) := by
  constructor
  · intro hdbl
    cases R with
    | none => left; rfl
    | some p =>
      rcases p with ⟨x, y⟩
      simp only [OnEC] at hR
      simp only [ecDouble, ecAdd, ↓reduceIte] at hdbl
      by_cases hy : y + y = 0
      · have hy0 : y = 0 := by
          have h2y : 2 * y = 0 := by
            calc 2 * y = y + y := by ring
              _ = 0 := hy
          have h2 : (2 : ℚ) ≠ 0 := by norm_num
          exact (mul_eq_zero.mp h2y).resolve_left h2
        rw [hy0] at hR
        have hfac : x * (x - 5) * (x + 5) = 0 := by
          calc x * (x - 5) * (x + 5) = x ^ 3 + -25 * x + 0 := by ring
            _ = 0 ^ 2 := hR.symm
            _ = 0 := by norm_num
        rcases mul_eq_zero.mp hfac with hx12 | hx3
        · rcases mul_eq_zero.mp hx12 with hx0 | hx5
          · right; left; rw [hx0, hy0]
          · right; right; left; rw [sub_eq_zero.mp hx5, hy0]
        · right; right; right; rw [eq_neg_of_add_eq_zero_left hx3, hy0]
      · rw [if_neg hy] at hdbl
        simp at hdbl
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · simp only [ecDouble, ecAdd]; norm_num
    · simp only [ecDouble, ecAdd]; norm_num
    · simp only [ecDouble, ecAdd]; norm_num

private theorem torsion2_add_cong5 :
    ecAdd (-25) (some (0, 0)) (some (5, 0)) = some (-5, 0) := by
  simp only [ecAdd]; norm_num

private theorem torsion2_zerosum_cong5 :
    ecAdd (-25) (ecAdd (-25) (some (0, 0)) (some (5, 0))) (some (-5, 0)) = none := by
  rw [torsion2_add_cong5]
  simp only [ecAdd]; norm_num

/-! ### Part 4: Explicit degree-8 rational Parshin covering `p_{Q₀}` for `P₀` -/

private theorem baseQ0_onEC : OnEC (-25) 0 baseQ0 := by
  simp only [OnEC, baseQ0]; norm_num

private theorem targetP0_onEC : OnEC (-25) 0 targetP0 := by
  simp only [OnEC, targetP0]; norm_num

private theorem double_baseQ0 : ecDouble (-25) baseQ0 = targetP0 := by
  simp only [ecDouble, ecAdd, baseQ0, targetP0]; norm_num

private theorem parshinCover_onEC (R : Option (ℚ × ℚ)) (hR : OnParshin (-25) 0 R) :
    OnEC (-25) 0 (parshinCover (-25) baseQ0 R) := by
  simp only [parshinCover, ecDouble]
  have h1 : OnEC (-25) 0 (parshinPi R) := parshinPi_onEC (-25) 0 R hR
  have h2 : OnEC (-25) 0 (ecAdd (-25) (parshinPi R) baseQ0) :=
    ecAdd_onEC (-25) 0 (parshinPi R) baseQ0 h1 baseQ0_onEC
  exact ecAdd_onEC (-25) 0 _ _ h2 h2

private theorem branch_pts_onParshin :
    OnParshin (-25) 0 none ∧
    OnParshin (-25) 0 (some (0, 0)) ∧
    OnParshin (-25) 0 (some (5, 0)) ∧
    OnParshin (-25) 0 (some (-5, 0)) := by
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> (simp only [OnParshin]; norm_num)

private theorem branch_shift_0 :
    ecAdd (-25) (parshinPi none) baseQ0 = some (-4, 6) := by
  simp only [parshinPi, ecAdd, baseQ0]

private theorem branch_shift_1 :
    ecAdd (-25) (parshinPi (some (0, 0))) baseQ0 = some (25 / 4, 75 / 8) := by
  simp only [parshinPi, ecAdd, baseQ0]; norm_num

private theorem branch_shift_2 :
    ecAdd (-25) (parshinPi (some (5, 0))) baseQ0 = some (-5 / 9, -100 / 27) := by
  simp only [parshinPi, ecAdd, baseQ0]
  have h5 : (5 : ℚ) ≠ -4 := by
    intro h
    have h9 : (5 : ℚ) + 4 = 0 := by rw [h]; ring
    norm_num at h9
  rw [if_neg h5]; norm_num

private theorem branch_shift_3 :
    ecAdd (-25) (parshinPi (some (-5, 0))) baseQ0 = some (45, -300) := by
  simp only [parshinPi, ecAdd, baseQ0]; norm_num

private theorem branch_cover_0 :
    parshinCover (-25) baseQ0 none = targetP0 := by
  simp only [parshinCover, branch_shift_0]
  exact double_baseQ0

private theorem branch_cover_1 :
    parshinCover (-25) baseQ0 (some (0, 0)) = targetP0 := by
  rw [parshinCover, branch_shift_1]; simp only [ecDouble, ecAdd, targetP0]; norm_num

private theorem branch_cover_2 :
    parshinCover (-25) baseQ0 (some (5, 0)) = targetP0 := by
  rw [parshinCover, branch_shift_2]; simp only [ecDouble, ecAdd, targetP0]; norm_num

private theorem branch_cover_3 :
    parshinCover (-25) baseQ0 (some (-5, 0)) = targetP0 := by
  rw [parshinCover, branch_shift_3]; simp only [ecDouble, ecAdd, targetP0]; norm_num

/-! ### Part 5: Riemann–Hurwitz genus `g = 3` -/

private theorem riemann_hurwitz_genus (g : Nat) :
    (2 * g - 2 = 8 * (2 * 1 - 2) + 4 * (2 - 1) ∧ 1 ≤ g) ↔ g = 3 := by
  omega

end OMA.S_mo_138306

theorem OMA.solution : type_of% @OMA.S_mo_138306.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_138306.duplication_poly_id
  · exact OMA.S_mo_138306.disc_bezout_id
  · exact OMA.S_mo_138306.parshin_smooth
  · exact OMA.S_mo_138306.ecAdd_onEC
  · exact OMA.S_mo_138306.parshinPi_onEC
  · exact OMA.S_mo_138306.parshinPi_ramified_fibre
  · exact OMA.S_mo_138306.parshinPi_unramified_fibre
  · exact ⟨OMA.S_mo_138306.disc_cong5,
           OMA.S_mo_138306.torsion2_cong5,
           OMA.S_mo_138306.torsion2_add_cong5,
           OMA.S_mo_138306.torsion2_zerosum_cong5⟩
  · exact ⟨OMA.S_mo_138306.baseQ0_onEC,
           OMA.S_mo_138306.targetP0_onEC,
           OMA.S_mo_138306.double_baseQ0,
           OMA.S_mo_138306.parshinCover_onEC,
           OMA.S_mo_138306.branch_pts_onParshin.1,
           OMA.S_mo_138306.branch_pts_onParshin.2.1,
           OMA.S_mo_138306.branch_pts_onParshin.2.2.1,
           OMA.S_mo_138306.branch_pts_onParshin.2.2.2,
           OMA.S_mo_138306.branch_shift_0,
           OMA.S_mo_138306.branch_shift_1,
           OMA.S_mo_138306.branch_shift_2,
           OMA.S_mo_138306.branch_shift_3,
           OMA.S_mo_138306.branch_cover_0,
           OMA.S_mo_138306.branch_cover_1,
           OMA.S_mo_138306.branch_cover_2,
           OMA.S_mo_138306.branch_cover_3⟩
  · exact OMA.S_mo_138306.riemann_hurwitz_genus
