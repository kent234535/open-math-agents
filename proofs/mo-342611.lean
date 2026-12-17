import OMAStatements.S_mo_342611

open OMA.S_mo_342611

private theorem qMul_assoc (a b : Int) (x y z : Quat) :
    qMul a b (qMul a b x y) z = qMul a b x (qMul a b y z) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases z with ⟨z0, z1, z2, z3⟩
  simp only [qMul, Prod.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem qConj_props (a b : Int) (x y : Quat) :
    qConj (qConj x) = x ∧ qConj (qMul a b x y) = qMul a b (qConj y) (qConj x) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  simp only [qConj, qMul, Prod.mk.injEq]
  refine ⟨⟨trivial, by omega, by omega, by omega⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

private theorem qNrd_mul (a b : Int) (x y : Quat) :
    qNrd a b (qMul a b x y) = qNrd a b x * qNrd a b y := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  simp only [qNrd, qMul]
  grind

private theorem prime_eq_two_of_even {p : Nat} (hp : isPrimeNat p) (heven : p % 2 = 0) :
    p = 2 := by
  by_cases h2 : p = 2
  · exact h2
  · have hlt : 2 < p := by
      have := hp.1
      omega
    exact absurd heven (hp.2 2 (Nat.le_refl 2) hlt)

private theorem prime_eq_three_of_mod3 {p : Nat} (hp : isPrimeNat p) (h3 : p % 3 = 0) :
    p = 3 := by
  by_cases h2 : p = 2
  · omega
  · by_cases h3' : p = 3
    · exact h3'
    · have hlt : 3 < p := by
        have := hp.1
        omega
      exact absurd h3 (hp.2 3 (by omega) hlt)

private theorem genusNum_mod4 (p q : Nat) (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q % 4 = 0 := by
  have hqodd : q % 2 ≠ 0 := by
    intro hqev
    have hq2 := prime_eq_two_of_even hq hqev
    have := hp.1
    omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hp4 : p % 4 = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
    by_cases hpev : p % 2 = 0
    · have hp2 := prime_eq_two_of_even hp hpev
      omega
    · omega
  unfold genusNum e2Pair kronNeg4
  rcases hp4 with hp4 | hp4 | hp4 <;> rcases hq4 with hq4 | hq4
  · have hp2 : p % 2 = 0 := by omega
    simp only [if_pos hp2, if_neg hqodd, if_pos hq4]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 4 = 0 := by
      let qp := (p : Int) / 4
      let qq := (q : Int) / 4
      have hp_eq : (p : Int) = 4 * qp + 2 := by omega
      have hq_eq : (q : Int) = 4 * qq + 1 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (4 * qp + 2 - 1) * (4 * qq + 1 - 1) = 4 * ((4 * qp + 1) * qq) := by grind
      rw [hexp]; omega
    omega
  · have hp2 : p % 2 = 0 := by omega
    have hq1 : q % 4 ≠ 1 := by omega
    simp only [if_pos hp2, if_neg hqodd, if_neg hq1]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 4 = 2 := by
      let qp := (p : Int) / 4
      let qq := (q : Int) / 4
      have hp_eq : (p : Int) = 4 * qp + 2 := by omega
      have hq_eq : (q : Int) = 4 * qq + 3 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (4 * qp + 2 - 1) * (4 * qq + 3 - 1) = 4 * (4 * qp * qq + 2 * qp + qq) + 2 := by grind
      rw [hexp]; omega
    omega
  · have hpodd : p % 2 ≠ 0 := by omega
    simp only [if_neg hpodd, if_neg hqodd, if_pos hp4, if_pos hq4]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 4 = 0 := by
      let qp := (p : Int) / 4
      let qq := (q : Int) / 4
      have hp_eq : (p : Int) = 4 * qp + 1 := by omega
      have hq_eq : (q : Int) = 4 * qq + 1 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (4 * qp + 1 - 1) * (4 * qq + 1 - 1) = 4 * (4 * qp * qq) := by grind
      rw [hexp]; omega
    omega
  · have hpodd : p % 2 ≠ 0 := by omega
    have hq1 : q % 4 ≠ 1 := by omega
    simp only [if_neg hpodd, if_neg hqodd, if_pos hp4, if_neg hq1]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 4 = 0 := by
      let qp := (p : Int) / 4
      let qq := (q : Int) / 4
      have hp_eq : (p : Int) = 4 * qp + 1 := by omega
      have hq_eq : (q : Int) = 4 * qq + 3 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (4 * qp + 1 - 1) * (4 * qq + 3 - 1) = 4 * (qp * (4 * qq + 2)) := by grind
      rw [hexp]; omega
    omega
  · have hpodd : p % 2 ≠ 0 := by omega
    have hp1 : p % 4 ≠ 1 := by omega
    simp only [if_neg hpodd, if_neg hqodd, if_neg hp1, if_pos hq4]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 4 = 0 := by
      let qp := (p : Int) / 4
      let qq := (q : Int) / 4
      have hp_eq : (p : Int) = 4 * qp + 3 := by omega
      have hq_eq : (q : Int) = 4 * qq + 1 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (4 * qp + 3 - 1) * (4 * qq + 1 - 1) = 4 * ((4 * qp + 2) * qq) := by grind
      rw [hexp]; omega
    omega
  · have hpodd : p % 2 ≠ 0 := by omega
    have hp1 : p % 4 ≠ 1 := by omega
    have hq1 : q % 4 ≠ 1 := by omega
    simp only [if_neg hpodd, if_neg hqodd, if_neg hp1, if_neg hq1]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 4 = 0 := by
      let qp := (p : Int) / 4
      let qq := (q : Int) / 4
      have hp_eq : (p : Int) = 4 * qp + 3 := by omega
      have hq_eq : (q : Int) = 4 * qq + 3 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (4 * qp + 3 - 1) * (4 * qq + 3 - 1) = 4 * ((2 * qp + 1) * (2 * qq + 1)) := by grind
      rw [hexp]; omega
    omega

private theorem genusNum_mod3 (p q : Nat) (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q % 3 = 0 := by
  have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  unfold genusNum e3Pair kronNeg3
  rcases hp3 with hp3 | hp3 | hp3 <;> rcases hq3 with hq3 | hq3 | hq3
  · have hp_eq := prime_eq_three_of_mod3 hp hp3
    have hq_eq := prime_eq_three_of_mod3 hq hq3
    omega
  · have hq0 : q % 3 ≠ 0 := by omega
    simp only [if_pos hp3, if_neg hq0, if_pos hq3]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 0 := by
      let qq := (q : Int) / 3
      have hq_eq : (q : Int) = 3 * qq + 1 := by omega
      rw [hq_eq]
      have hexp : ((p : Int) - 1) * (3 * qq + 1 - 1) = 3 * (((p : Int) - 1) * qq) := by grind
      rw [hexp]; omega
    omega
  · have hq0 : q % 3 ≠ 0 := by omega
    have hq1 : q % 3 ≠ 1 := by omega
    simp only [if_pos hp3, if_neg hq0, if_neg hq1]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 2 := by
      let qp := (p : Int) / 3
      let qq := (q : Int) / 3
      have hp_eq : (p : Int) = 3 * qp := by omega
      have hq_eq : (q : Int) = 3 * qq + 2 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (3 * qp - 1) * (3 * qq + 2 - 1) = 3 * (3 * qp * qq + qp - qq - 1) + 2 := by grind
      rw [hexp]; omega
    omega
  · have hp0 : p % 3 ≠ 0 := by omega
    simp only [if_neg hp0, if_pos hp3, if_pos hq3]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 0 := by
      let qp := (p : Int) / 3
      have hp_eq : (p : Int) = 3 * qp + 1 := by omega
      rw [hp_eq]
      have hexp : (3 * qp + 1 - 1) * ((q : Int) - 1) = 3 * (qp * ((q : Int) - 1)) := by grind
      rw [hexp]; omega
    omega
  · have hp0 : p % 3 ≠ 0 := by omega
    have hq0 : q % 3 ≠ 0 := by omega
    simp only [if_neg hp0, if_pos hp3, if_neg hq0, if_pos hq3]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 0 := by
      let qp := (p : Int) / 3
      have hp_eq : (p : Int) = 3 * qp + 1 := by omega
      rw [hp_eq]
      have hexp : (3 * qp + 1 - 1) * ((q : Int) - 1) = 3 * (qp * ((q : Int) - 1)) := by grind
      rw [hexp]; omega
    omega
  · have hp0 : p % 3 ≠ 0 := by omega
    have hq0 : q % 3 ≠ 0 := by omega
    have hq1 : q % 3 ≠ 1 := by omega
    simp only [if_neg hp0, if_pos hp3, if_neg hq0, if_neg hq1]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 0 := by
      let qp := (p : Int) / 3
      have hp_eq : (p : Int) = 3 * qp + 1 := by omega
      rw [hp_eq]
      have hexp : (3 * qp + 1 - 1) * ((q : Int) - 1) = 3 * (qp * ((q : Int) - 1)) := by grind
      rw [hexp]; omega
    omega
  · have hp0 : p % 3 ≠ 0 := by omega
    have hp1 : p % 3 ≠ 1 := by omega
    simp only [if_neg hp0, if_neg hp1, if_pos hq3]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 2 := by
      let qp := (p : Int) / 3
      let qq := (q : Int) / 3
      have hp_eq : (p : Int) = 3 * qp + 2 := by omega
      have hq_eq : (q : Int) = 3 * qq := by omega
      rw [hp_eq, hq_eq]
      have hexp : (3 * qp + 2 - 1) * (3 * qq - 1) = 3 * (3 * qp * qq + qq - qp - 1) + 2 := by grind
      rw [hexp]; omega
    omega
  · have hp0 : p % 3 ≠ 0 := by omega
    have hp1 : p % 3 ≠ 1 := by omega
    have hq0 : q % 3 ≠ 0 := by omega
    simp only [if_neg hp0, if_neg hp1, if_neg hq0, if_pos hq3]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 0 := by
      let qq := (q : Int) / 3
      have hq_eq : (q : Int) = 3 * qq + 1 := by omega
      rw [hq_eq]
      have hexp : ((p : Int) - 1) * (3 * qq + 1 - 1) = 3 * (((p : Int) - 1) * qq) := by grind
      rw [hexp]; omega
    omega
  · have hp0 : p % 3 ≠ 0 := by omega
    have hp1 : p % 3 ≠ 1 := by omega
    have hq0 : q % 3 ≠ 0 := by omega
    have hq1 : q % 3 ≠ 1 := by omega
    simp only [if_neg hp0, if_neg hp1, if_neg hq0, if_neg hq1]
    have hmul : (((p : Int) - 1) * ((q : Int) - 1)) % 3 = 1 := by
      let qp := (p : Int) / 3
      let qq := (q : Int) / 3
      have hp_eq : (p : Int) = 3 * qp + 2 := by omega
      have hq_eq : (q : Int) = 3 * qq + 2 := by omega
      rw [hp_eq, hq_eq]
      have hexp : (3 * qp + 2 - 1) * (3 * qq + 2 - 1) = 3 * (3 * qp * qq + qp + qq) + 1 := by grind
      rw [hexp]; omega
    omega

private theorem genusNum_mod12 (p q : Nat) (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q % 12 = 0 := by
  have h4 := genusNum_mod4 p q hp hq hlt
  have h3 := genusNum_mod3 p q hp hq hlt
  omega

private theorem kronNeg4_bounds (n : Nat) : 0 ≤ 1 - kronNeg4 n ∧ 1 - kronNeg4 n ≤ 2 := by
  unfold kronNeg4
  split
  · omega
  · split <;> omega

private theorem kronNeg3_bounds (n : Nat) : 0 ≤ 1 - kronNeg3 n ∧ 1 - kronNeg3 n ≤ 2 := by
  unfold kronNeg3
  split
  · omega
  · split <;> omega

private theorem e2Pair_le_four (p q : Nat) : e2Pair p q ≤ 4 := by
  have hp := kronNeg4_bounds p
  have hq := kronNeg4_bounds q
  unfold e2Pair
  have h1 : (1 - kronNeg4 p) * (1 - kronNeg4 q) ≤ 2 * (1 - kronNeg4 q) :=
    Int.mul_le_mul_of_nonneg_right hp.2 hq.1
  omega

private theorem e3Pair_le_four (p q : Nat) : e3Pair p q ≤ 4 := by
  have hp := kronNeg3_bounds p
  have hq := kronNeg3_bounds q
  unfold e3Pair
  have h1 : (1 - kronNeg3 p) * (1 - kronNeg3 q) ≤ 2 * (1 - kronNeg3 q) :=
    Int.mul_le_mul_of_nonneg_right hp.2 hq.1
  omega

private theorem genus0_classification (p q : Nat)
    (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q = 0 ↔ (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 5) ∨ (p = 2 ∧ q = 11) := by
  constructor
  · intro h0
    have he2 := e2Pair_le_four p q
    have he3 := e3Pair_le_four p q
    have hprod_int : ((p : Int) - 1) * ((q : Int) - 1) ≤ 16 := by
      unfold genusNum at h0
      omega
    have hprod : (p - 1) * (q - 1) ≤ 16 := by
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hq1 : 1 ≤ q := by have := hq.1; omega
      have hcast : (((p - 1) * (q - 1) : Nat) : Int) = ((p : Int) - 1) * ((q : Int) - 1) := by
        rw [Int.natCast_mul]
        have ha : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
        have hb : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
        rw [ha, hb]
      omega
    have hp_le4 : p ≤ 4 := by
      by_cases h5 : 5 ≤ p
      · have h6 : 6 ≤ q := by omega
        have h20 : 20 ≤ (p - 1) * (q - 1) := by
          calc 20 = 4 * 5 := rfl
            _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hp23 : p = 2 ∨ p = 3 := by
      have hp2 : 2 ≤ p := hp.1
      by_cases hp4 : p = 4
      · subst hp4
        exact absurd rfl (hp.2 2 (Nat.le_refl 2) (by omega))
      · omega
    rcases hp23 with rfl | rfl
    · have hq_le17 : q ≤ 17 := by omega
      have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
          q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd h0 (by decide)
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd rfl (hq.2 3 (by omega) (by omega))
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd h0 (by decide)
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd rfl (hq.2 3 (by omega) (by omega))
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd h0 (by decide)
    · have hq_le9 : q ≤ 9 := by omega
      have hq_cases : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd h0 (by decide)
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd h0 (by decide)
      · exact absurd rfl (hq.2 2 (by omega) (by omega))
      · exact absurd rfl (hq.2 3 (by omega) (by omega))
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
    rw [heq]
    exact Int.mul_nonneg hn hn

private theorem eq_zero_of_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl hx => exact hx
  | inr hx => exact hx

private theorem conic_aniso (a b c x y z : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * (x * x) + b * (y * y) + c * (z * z) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx0 : 0 ≤ a * (x * x) := Int.mul_nonneg (by omega) (sq_nonneg x)
  have hy0 : 0 ≤ b * (y * y) := Int.mul_nonneg (by omega) (sq_nonneg y)
  have hz0 : 0 ≤ c * (z * z) := Int.mul_nonneg (by omega) (sq_nonneg z)
  have hax : a * (x * x) = 0 := by omega
  have hby : b * (y * y) = 0 := by omega
  have hcz : c * (z * z) = 0 := by omega
  have hxx : x * x = 0 := (Int.mul_eq_zero.mp hax).resolve_left (by omega)
  have hyy : y * y = 0 := (Int.mul_eq_zero.mp hby).resolve_left (by omega)
  have hzz : z * z = 0 := (Int.mul_eq_zero.mp hcz).resolve_left (by omega)
  exact ⟨eq_zero_of_sq_eq_zero hxx, eq_zero_of_sq_eq_zero hyy, eq_zero_of_sq_eq_zero hzz⟩

private theorem stereoConic_on_curve (a b c x0 y0 z0 s t : Int)
    (h0 : a * x0 * x0 + b * y0 * y0 = c * z0 * z0) :
    let P := stereoConic a b x0 y0 z0 s t
    a * P.1 * P.1 + b * P.2.1 * P.2.1 = c * P.2.2 * P.2.2 := by
  simp only [stereoConic]
  grind

private theorem bielliptic_props (c6 c4 c2 c0 x y : Int)
    (hon : onBielliptic c6 c4 c2 c0 x y) :
    onBielliptic c6 c4 c2 c0 (hypInv (x, y)).1 (hypInv (x, y)).2 ∧
    onBielliptic c6 c4 c2 c0 (alInv (x, y)).1 (alInv (x, y)).2 ∧
    let u := x * x
    y * y = c6 * (u * u * u) + c4 * (u * u) + c2 * u + c0 ∧
    (x * y) * (x * y) = c6 * (u * u * u * u) + c4 * (u * u * u) + c2 * (u * u) + c0 * u := by
  unfold onBielliptic at hon
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold onBielliptic hypInv
    grind
  · unfold onBielliptic alInv
    grind
  · grind
  · grind

theorem OMA.solution : type_of% @OMA.S_mo_342611.main :=
  ⟨⟨qMul_assoc, qConj_props, qNrd_mul⟩,
   ⟨genusNum_mod12, genus0_classification, rfl, rfl, rfl⟩,
   ⟨fun x y z h => conic_aniso 1 1 3 x y z (by omega) (by omega) (by omega) (by grind),
    fun x y z h => conic_aniso 1 2 5 x y z (by omega) (by omega) (by omega) (by grind),
    fun x y z h => conic_aniso 1 1 11 x y z (by omega) (by omega) (by omega) (by grind),
    stereoConic_on_curve⟩,
   ⟨fun p => by
      rcases p with ⟨x, y⟩
      simp only [hypInv, alInv, Prod.mk.injEq]
      exact ⟨⟨trivial, by omega⟩, ⟨by omega, trivial⟩, trivial⟩,
    bielliptic_props⟩⟩
