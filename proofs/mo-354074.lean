import OMAStatements.S_mo_354074

namespace OMA.S_mo_354074

private lemma inv_le_inv_nat {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := by
  have haq : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hbq : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le ha hab)
  have hle : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr hab
  have h1 : (b : ℚ)⁻¹ * ((a : ℚ) * (b : ℚ)) ≤ (a : ℚ)⁻¹ * ((a : ℚ) * (b : ℚ)) := by
    have hb0 : (b : ℚ) ≠ 0 := ne_of_gt hbq
    have ha0 : (a : ℚ) ≠ 0 := ne_of_gt haq
    have lhs : (b : ℚ)⁻¹ * ((a : ℚ) * (b : ℚ)) = (a : ℚ) := by
      rw [mul_comm (a : ℚ) (b : ℚ), ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
    have rhs : (a : ℚ)⁻¹ * ((a : ℚ) * (b : ℚ)) = (b : ℚ) := by
      rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    rw [lhs, rhs]
    exact hle
  exact le_of_mul_le_mul_right h1 (mul_pos haq hbq)

private lemma inv_mul_nat {a D : ℕ} (ha : 0 < a) (hdvd : a ∣ D) :
    (a : ℚ)⁻¹ * (D : ℚ) = ((D / a : ℕ) : ℚ) := by
  rcases hdvd with ⟨q, rfl⟩
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  rw [Nat.mul_div_right q ha, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

private lemma one_div_mul_nat {a D : ℕ} (ha : 0 < a) (hdvd : a ∣ D) :
    ((1 : ℚ) / (a : ℚ)) * (D : ℚ) = ((D / a : ℕ) : ℚ) := by
  rw [one_div]
  exact inv_mul_nat ha hdvd

private lemma one_div_le_one_div_nat {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) / (b : ℚ) ≤ (1 : ℚ) / (a : ℚ) := by
  rw [one_div, one_div]
  exact inv_le_inv_nat ha hab

private lemma one_div_le_nat {a n : ℕ} (ha : 0 < a) (hn : 1 ≤ n) :
    (1 : ℚ) / (a : ℚ) ≤ (n : ℚ) := by
  have haq : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  refine le_of_mul_le_mul_right ?_ haq
  rw [one_div_mul_nat ha (dvd_refl a), Nat.div_self ha, Nat.cast_one, ← Nat.cast_mul]
  have h1 : 1 ≤ n * a := by
    have : 1 * 1 ≤ n * a := Nat.mul_le_mul hn ha
    simpa using this
  exact Nat.cast_le.mpr h1

private lemma half_nonneg : (0 : ℚ) ≤ (1 : ℚ) / 2 := by
  have h2 : (0 : ℚ) < ((2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  refine le_of_mul_le_mul_right ?_ h2
  rw [zero_mul]
  have h1' : ((1 : ℚ) / 2) * ((2 : ℕ) : ℚ) = 1 := by simp
  rw [h1']
  exact zero_le_one

private lemma one_sub_half_eq : (1 : ℚ) / 2 = 1 - ((2 : ℕ) : ℚ)⁻¹ := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ h2
  rw [sub_mul, one_mul, inv_mul_nat (by omega) (dvd_refl 2), Nat.div_self (by omega)]
  have h1' : ((1 : ℚ) / 2) * ((2 : ℕ) : ℚ) = 1 := by simp
  rw [h1', ← Nat.cast_sub (by omega)]
  simp

private lemma term_ge_half {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℚ) / 2 ≤ 1 - (m : ℚ)⁻¹ := by
  have hinv : (m : ℚ)⁻¹ ≤ ((2 : ℕ) : ℚ)⁻¹ := inv_le_inv_nat (by omega) hm
  rw [one_sub_half_eq]
  exact sub_le_sub_left hinv 1

private lemma term_le_one (m : ℕ) :
    (1 : ℚ) - (m : ℚ)⁻¹ ≤ 1 := by
  have h0 : (0 : ℚ) ≤ (m : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  exact sub_le_self 1 h0

private lemma coneContrib_ge_half_len (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) :
    (ms.length : ℚ) * ((1 : ℚ) / 2) ≤ coneContrib ms := by
  induction ms with
  | nil =>
    simp [coneContrib]
  | cons a t ih =>
    have ha : 2 ≤ a := h a (List.mem_cons_self ..)
    have ht : ∀ m ∈ t, 2 ≤ m := fun m hm => h m (List.mem_cons_of_mem a hm)
    have h1 : (1 : ℚ) / 2 ≤ 1 - (a : ℚ)⁻¹ := term_ge_half ha
    have h2 : (t.length : ℚ) * ((1 : ℚ) / 2) ≤ coneContrib t := ih ht
    simp only [coneContrib, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    rw [add_mul, one_mul, add_comm]
    exact add_le_add h1 h2

private lemma coneContrib_nonneg (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) :
    (0 : ℚ) ≤ coneContrib ms := by
  have h1 := coneContrib_ge_half_len ms h
  have h0 : (0 : ℚ) ≤ (ms.length : ℚ) * ((1 : ℚ) / 2) :=
    mul_nonneg (Nat.cast_nonneg _) half_nonneg
  exact le_trans h0 h1

private lemma coneContrib_append (ms ds : List ℕ) :
    coneContrib (ms ++ ds) = coneContrib ms + coneContrib ds := by
  simp [coneContrib, List.map_append, List.sum_append]

private lemma pair_val_eq :
    (1 : ℚ) / 6 = 1 - (((3 : ℕ) : ℚ)⁻¹ + ((2 : ℕ) : ℚ)⁻¹) := by
  have h6 : ((6 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ h6
  rw [sub_mul, one_mul, add_mul,
    inv_mul_nat (a := 3) (D := 6) (by omega) ⟨2, rfl⟩,
    inv_mul_nat (a := 2) (D := 6) (by omega) ⟨3, rfl⟩]
  have hlhs' : ((1 : ℚ) / 6) * ((6 : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by simp
  rw [hlhs', ← Nat.cast_add, ← Nat.cast_sub (by omega)]

private lemma pair_two_zero :
    (1 : ℚ) - ((2 : ℕ) : ℚ)⁻¹ - ((2 : ℕ) : ℚ)⁻¹ = 0 := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ h2
  rw [zero_mul, sub_mul, sub_mul, one_mul, inv_mul_nat (a := 2) (D := 2) (by omega) (dvd_refl 2),
    sub_sub, ← Nat.cast_add, Nat.div_self (by omega)]
  simp

private lemma pair_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hpos : (0 : ℚ) < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹) :
    (1 : ℚ) / 6 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ := by
  by_cases ha3 : 3 ≤ a
  · have h1 : (a : ℚ)⁻¹ ≤ ((3 : ℕ) : ℚ)⁻¹ := inv_le_inv_nat (by omega) ha3
    have h2 : (b : ℚ)⁻¹ ≤ ((2 : ℕ) : ℚ)⁻¹ := inv_le_inv_nat (by omega) hb
    have hsum : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ ((3 : ℕ) : ℚ)⁻¹ + ((2 : ℕ) : ℚ)⁻¹ := add_le_add h1 h2
    rw [pair_val_eq, sub_sub]
    exact sub_le_sub_left hsum 1
  · have ha2 : a = 2 := by omega
    by_cases hb3 : 3 ≤ b
    · have h1 : (a : ℚ)⁻¹ ≤ ((2 : ℕ) : ℚ)⁻¹ := inv_le_inv_nat (by omega) ha
      have h2 : (b : ℚ)⁻¹ ≤ ((3 : ℕ) : ℚ)⁻¹ := inv_le_inv_nat (by omega) hb3
      have hsum : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ ((3 : ℕ) : ℚ)⁻¹ + ((2 : ℕ) : ℚ)⁻¹ := by
        rw [add_comm ((3 : ℕ) : ℚ)⁻¹]
        exact add_le_add h1 h2
      rw [pair_val_eq, sub_sub]
      exact sub_le_sub_left hsum 1
    · have hb2 : b = 2 := by omega
      subst ha2 hb2
      rw [pair_two_zero] at hpos
      exact absurd hpos (lt_irrefl (0 : ℚ))

private lemma triple_val_le {p q r D : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hD : 0 < D)
    (h42 : 42 ∣ D) (hpd : p ∣ D) (hqd : q ∣ D) (hrd : r ∣ D)
    (hineq : D / 42 + (D / p + D / q + D / r) ≤ D) :
    (1 : ℚ) / 42 ≤ 1 - (p : ℚ)⁻¹ - (q : ℚ)⁻¹ - (r : ℚ)⁻¹ := by
  have hDq : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  refine le_of_mul_le_mul_right ?_ hDq
  have hlhs : ((1 : ℚ) / 42) * (D : ℚ) = ((D / 42 : ℕ) : ℚ) := by
    simpa using one_div_mul_nat (a := 42) (D := D) (by omega) h42
  rw [hlhs, sub_mul, sub_mul, sub_mul, one_mul,
    inv_mul_nat hp hpd, inv_mul_nat hq hqd, inv_mul_nat hr hrd,
    sub_sub, sub_sub, ← add_assoc, le_sub_iff_add_le]
  have hcast : ((D / 42 : ℕ) : ℚ) + (((D / p : ℕ) : ℚ) + ((D / q : ℕ) : ℚ) + ((D / r : ℕ) : ℚ)) =
      ((D / 42 + (D / p + D / q + D / r) : ℕ) : ℚ) := by
    simp only [Nat.cast_add]
  rw [hcast]
  exact Nat.cast_le.mpr hineq

private lemma triple_val_zero {p q r D : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hD : 0 < D)
    (hpd : p ∣ D) (hqd : q ∣ D) (hrd : r ∣ D) (heq : D / p + D / q + D / r = D) :
    (1 : ℚ) - (p : ℚ)⁻¹ - (q : ℚ)⁻¹ - (r : ℚ)⁻¹ = 0 := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  apply mul_right_cancel₀ hD0
  rw [zero_mul, sub_mul, sub_mul, sub_mul, one_mul,
    inv_mul_nat hp hpd, inv_mul_nat hq hqd, inv_mul_nat hr hrd,
    sub_sub, sub_sub, ← add_assoc, sub_eq_zero]
  have hcast : ((D / p : ℕ) : ℚ) + ((D / q : ℕ) : ℚ) + ((D / r : ℕ) : ℚ) =
      ((D / p + D / q + D / r : ℕ) : ℚ) := by
    simp only [Nat.cast_add]
  rw [hcast, heq]

private lemma triple_bound_ordered {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hpos : (0 : ℚ) < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹) :
    (1 : ℚ) / 42 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
  have sub_bound : ∀ (p q r : ℕ), 0 < p → 0 < q → 0 < r → p ≤ a → q ≤ b → r ≤ c →
      (1 : ℚ) / 42 ≤ 1 - ((p : ℕ) : ℚ)⁻¹ - ((q : ℕ) : ℚ)⁻¹ - ((r : ℕ) : ℚ)⁻¹ →
      (1 : ℚ) / 42 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
    intro p q r hp hq hr hpa hqb hrc hval
    have h1 : (a : ℚ)⁻¹ ≤ (p : ℚ)⁻¹ := inv_le_inv_nat hp hpa
    have h2 : (b : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ := inv_le_inv_nat hq hqb
    have h3 : (c : ℚ)⁻¹ ≤ (r : ℚ)⁻¹ := inv_le_inv_nat hr hrc
    exact le_trans hval (sub_le_sub (sub_le_sub (sub_le_sub_left h1 1) h2) h3)
  by_cases ha4 : 4 ≤ a
  · exact sub_bound 4 4 4 (by omega) (by omega) (by omega) ha4 (by omega) (by omega)
      (triple_val_le (D := 84) (by omega) (by omega) (by omega) (by omega)
        ⟨2, rfl⟩ ⟨21, rfl⟩ ⟨21, rfl⟩ ⟨21, rfl⟩ (by omega))
  · by_cases ha3 : a = 3
    · by_cases hc4 : 4 ≤ c
      · exact sub_bound 3 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) hc4
          (triple_val_le (D := 84) (by omega) (by omega) (by omega) (by omega)
            ⟨2, rfl⟩ ⟨28, rfl⟩ ⟨28, rfl⟩ ⟨21, rfl⟩ (by omega))
      · have hb3 : b = 3 := by omega
        have hc3 : c = 3 := by omega
        subst ha3 hb3 hc3
        have h0 := triple_val_zero (p := 3) (q := 3) (r := 3) (D := 3)
          (by omega) (by omega) (by omega) (by omega) (dvd_refl 3) (dvd_refl 3) (dvd_refl 3)
          (by omega)
        rw [h0] at hpos
        exact absurd hpos (lt_irrefl (0 : ℚ))
    · have ha2 : a = 2 := by omega
      by_cases hb5 : 5 ≤ b
      · exact sub_bound 2 5 5 (by omega) (by omega) (by omega) (by omega) hb5 (by omega)
          (triple_val_le (D := 210) (by omega) (by omega) (by omega) (by omega)
            ⟨5, rfl⟩ ⟨105, rfl⟩ ⟨42, rfl⟩ ⟨42, rfl⟩ (by omega))
      · by_cases hb4 : b = 4
        · by_cases hc5 : 5 ≤ c
          · exact sub_bound 2 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) hc5
              (triple_val_le (D := 420) (by omega) (by omega) (by omega) (by omega)
                ⟨10, rfl⟩ ⟨210, rfl⟩ ⟨105, rfl⟩ ⟨84, rfl⟩ (by omega))
          · have hc4 : c = 4 := by omega
            subst ha2 hb4 hc4
            have h0 := triple_val_zero (p := 2) (q := 4) (r := 4) (D := 4)
              (by omega) (by omega) (by omega) (by omega) ⟨2, rfl⟩ (dvd_refl 4) (dvd_refl 4)
              (by omega)
            rw [h0] at hpos
            exact absurd hpos (lt_irrefl (0 : ℚ))
        · by_cases hb3 : b = 3
          · by_cases hc7 : 7 ≤ c
            · exact sub_bound 2 3 7 (by omega) (by omega) (by omega) (by omega) (by omega) hc7
                (triple_val_le (D := 42) (by omega) (by omega) (by omega) (by omega)
                  (dvd_refl 42) ⟨21, rfl⟩ ⟨14, rfl⟩ ⟨6, rfl⟩ (by omega))
            · have hle : c ≤ 6 := by omega
              have hinv : ((6 : ℕ) : ℚ)⁻¹ ≤ (c : ℚ)⁻¹ := inv_le_inv_nat (by omega) hle
              subst ha2 hb3
              have hle0 : (1 : ℚ) - ((2 : ℕ) : ℚ)⁻¹ - ((3 : ℕ) : ℚ)⁻¹ - (c : ℚ)⁻¹ ≤
                  (1 : ℚ) - ((2 : ℕ) : ℚ)⁻¹ - ((3 : ℕ) : ℚ)⁻¹ - ((6 : ℕ) : ℚ)⁻¹ :=
                sub_le_sub_left hinv _
              have h0 := triple_val_zero (p := 2) (q := 3) (r := 6) (D := 6)
                (by omega) (by omega) (by omega) (by omega) ⟨3, rfl⟩ ⟨2, rfl⟩ (dvd_refl 6)
                (by omega)
              rw [h0] at hle0
              exact absurd (lt_of_lt_of_le hpos hle0) (lt_irrefl (0 : ℚ))
          · have hb2 : b = 2 := by omega
            subst ha2 hb2
            have hinv0 : (0 : ℚ) ≤ (c : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg c)
            have hle0 : (1 : ℚ) - ((2 : ℕ) : ℚ)⁻¹ - ((2 : ℕ) : ℚ)⁻¹ - (c : ℚ)⁻¹ ≤ 0 := by
              rw [pair_two_zero, zero_sub]
              exact neg_nonpos.mpr hinv0
            exact absurd (lt_of_lt_of_le hpos hle0) (lt_irrefl (0 : ℚ))

private lemma triple_swap12 (x y z : ℚ) :
    1 - x - y - z = 1 - y - x - z := by
  rw [sub_sub (1 : ℚ), add_comm x y, ← sub_sub]

private lemma triple_swap23 (x y z : ℚ) :
    1 - x - y - z = 1 - x - z - y := by
  rw [sub_sub (1 - x), add_comm y z, ← sub_sub]

private lemma triple_bound {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hpos : (0 : ℚ) < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹) :
    (1 : ℚ) / 42 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact triple_bound_ordered ha hab hbc hpos
    · by_cases hac : a ≤ c
      · rw [triple_swap23] at hpos ⊢
        exact triple_bound_ordered ha hac (by omega) hpos
      · rw [triple_swap23, triple_swap12] at hpos ⊢
        exact triple_bound_ordered hc (by omega) hab hpos
  · by_cases hac : a ≤ c
    · rw [triple_swap12] at hpos ⊢
      exact triple_bound_ordered hb (by omega) hac hpos
    · by_cases hbc : b ≤ c
      · rw [triple_swap12, triple_swap23] at hpos ⊢
        exact triple_bound_ordered hb hbc (by omega) hpos
      · rw [triple_swap23, triple_swap12, triple_swap23] at hpos ⊢
        exact triple_bound_ordered hc (by omega) (by omega) hpos

private lemma quad_val_le {p q r s D : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hD : 0 < D) (h42 : 42 ∣ D) (hpd : p ∣ D) (hqd : q ∣ D) (hrd : r ∣ D) (hsd : s ∣ D)
    (hineq : D / 42 + (D / p + D / q + D / r + D / s) ≤ 2 * D) :
    (1 : ℚ) / 42 ≤ 2 - (p : ℚ)⁻¹ - (q : ℚ)⁻¹ - (r : ℚ)⁻¹ - (s : ℚ)⁻¹ := by
  have hDq : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  refine le_of_mul_le_mul_right ?_ hDq
  have hlhs : ((1 : ℚ) / 42) * (D : ℚ) = ((D / 42 : ℕ) : ℚ) := by
    simpa using one_div_mul_nat (a := 42) (D := D) (by omega) h42
  rw [hlhs, sub_mul, sub_mul, sub_mul, sub_mul,
    inv_mul_nat hp hpd, inv_mul_nat hq hqd, inv_mul_nat hr hrd, inv_mul_nat hs hsd,
    sub_sub, sub_sub, sub_sub, ← add_assoc, ← add_assoc, le_sub_iff_add_le]
  have hcast : ((D / 42 : ℕ) : ℚ) +
      (((D / p : ℕ) : ℚ) + ((D / q : ℕ) : ℚ) + ((D / r : ℕ) : ℚ) + ((D / s : ℕ) : ℚ)) =
      ((D / 42 + (D / p + D / q + D / r + D / s) : ℕ) : ℚ) := by
    simp only [Nat.cast_add]
  have h2D : (2 : ℚ) * (D : ℚ) = ((2 * D : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast, h2D]
  exact Nat.cast_le.mpr hineq

private lemma quad_two_zero :
    (2 : ℚ) - ((2 : ℕ) : ℚ)⁻¹ - ((2 : ℕ) : ℚ)⁻¹ - ((2 : ℕ) : ℚ)⁻¹ - ((2 : ℕ) : ℚ)⁻¹ = 0 := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ h2
  rw [zero_mul, sub_mul, sub_mul, sub_mul, sub_mul,
    inv_mul_nat (a := 2) (D := 2) (by omega) (dvd_refl 2), Nat.div_self (by omega),
    sub_sub, sub_sub, sub_sub, ← add_assoc, ← add_assoc, sub_eq_zero]
  exact_mod_cast (rfl : (2 : ℤ) * 2 = 1 + 1 + 1 + 1)

private lemma quad_bound {a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hpos : (0 : ℚ) < 2 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ - (d : ℚ)⁻¹) :
    (1 : ℚ) / 42 ≤ 2 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ - (d : ℚ)⁻¹ := by
  have sub_quad : ∀ {p q r s : ℕ}, 0 < p → 0 < q → 0 < r → 0 < s →
      p ≤ a → q ≤ b → r ≤ c → s ≤ d →
      (1 : ℚ) / 42 ≤ 2 - (p : ℚ)⁻¹ - (q : ℚ)⁻¹ - (r : ℚ)⁻¹ - (s : ℚ)⁻¹ →
      (1 : ℚ) / 42 ≤ 2 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ - (d : ℚ)⁻¹ := by
    intro p q r s hp hq hr hs hpa hqb hrc hsd hval
    have h1 := inv_le_inv_nat hp hpa
    have h2 := inv_le_inv_nat hq hqb
    have h3 := inv_le_inv_nat hr hrc
    have h4 := inv_le_inv_nat hs hsd
    exact le_trans hval (sub_le_sub (sub_le_sub (sub_le_sub (sub_le_sub_left h1 2) h2) h3) h4)
  by_cases ha3 : 3 ≤ a
  · exact sub_quad (by omega) (by omega) (by omega) (by omega) ha3 hb hc hd
      (quad_val_le (D := 42) (by omega) (by omega) (by omega) (by omega) (by omega)
        (dvd_refl 42) ⟨14, rfl⟩ ⟨21, rfl⟩ ⟨21, rfl⟩ ⟨21, rfl⟩ (by omega))
  · by_cases hb3 : 3 ≤ b
    · exact sub_quad (by omega) (by omega) (by omega) (by omega) ha hb3 hc hd
        (quad_val_le (D := 42) (by omega) (by omega) (by omega) (by omega) (by omega)
          (dvd_refl 42) ⟨21, rfl⟩ ⟨14, rfl⟩ ⟨21, rfl⟩ ⟨21, rfl⟩ (by omega))
    · by_cases hc3 : 3 ≤ c
      · exact sub_quad (by omega) (by omega) (by omega) (by omega) ha hb hc3 hd
          (quad_val_le (D := 42) (by omega) (by omega) (by omega) (by omega) (by omega)
            (dvd_refl 42) ⟨21, rfl⟩ ⟨21, rfl⟩ ⟨14, rfl⟩ ⟨21, rfl⟩ (by omega))
      · by_cases hd3 : 3 ≤ d
        · exact sub_quad (by omega) (by omega) (by omega) (by omega) ha hb hc hd3
            (quad_val_le (D := 42) (by omega) (by omega) (by omega) (by omega) (by omega)
              (dvd_refl 42) ⟨21, rfl⟩ ⟨21, rfl⟩ ⟨21, rfl⟩ ⟨14, rfl⟩ (by omega))
        · have ha2 : a = 2 := by omega
          have hb2 : b = 2 := by omega
          have hc2 : c = 2 := by omega
          have hd2 : d = 2 := by omega
          subst ha2 hb2 hc2 hd2
          rw [quad_two_zero] at hpos
          exact absurd hpos (lt_irrefl (0 : ℚ))

private lemma negOrbEuler_ge_sixth {g' n' : ℕ} {ms : List ℕ}
    (hn' : 1 ≤ n') (hms : ∀ m ∈ ms, 2 ≤ m) (hpos : (0 : ℚ) < negOrbEuler g' n' ms) :
    (1 : ℚ) / 6 ≤ negOrbEuler g' n' ms := by
  by_cases h3 : 3 ≤ 2 * g' + n'
  · have hcast : (3 : ℚ) ≤ (2 * g' + n' : ℚ) := by exact_mod_cast h3
    have hcc : (0 : ℚ) ≤ coneContrib ms := coneContrib_nonneg ms hms
    have h1 : (1 : ℚ) ≤ (2 * g' + n' : ℚ) - 2 + coneContrib ms := by
      have hsub : (1 : ℚ) ≤ (2 * g' + n' : ℚ) - 2 := by
        have := sub_le_sub_right hcast 2
        have h32 : (3 : ℚ) - 2 = 1 := by exact_mod_cast (rfl : (3 : ℤ) - 2 = 1)
        rwa [h32] at this
      have := add_le_add hsub hcc
      rwa [add_zero] at this
    exact le_trans (by simpa using one_div_le_nat (a := 6) (n := 1) (by omega) (by omega)) h1
  · by_cases h2 : 2 * g' + n' = 2
    · have hcast : (2 * g' + n' : ℚ) = 2 := by exact_mod_cast h2
      have heq : negOrbEuler g' n' ms = coneContrib ms := by
        simp [negOrbEuler, hcast]
      rw [heq] at hpos ⊢
      cases ms with
      | nil =>
        simp [coneContrib] at hpos
      | cons a t =>
        have hge := coneContrib_ge_half_len (a :: t) hms
        have hlen : (1 : ℚ) ≤ ((a :: t).length : ℚ) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        have hhalf : (1 : ℚ) / 2 ≤ ((a :: t).length : ℚ) * ((1 : ℚ) / 2) := by
          have := mul_le_mul_of_nonneg_right hlen half_nonneg
          rwa [one_mul] at this
        have h62 : (1 : ℚ) / 6 ≤ (1 : ℚ) / 2 := by
          simpa using one_div_le_one_div_nat (a := 2) (b := 6) (by omega) (by omega)
        exact le_trans h62 (le_trans hhalf hge)
    · have h1 : 2 * g' + n' = 1 := by omega
      have hcast : (2 * g' + n' : ℚ) = 1 := by exact_mod_cast h1
      have heq : negOrbEuler g' n' ms = -1 + coneContrib ms := by
        simp only [negOrbEuler, hcast]
        have h12 : (1 : ℚ) - 2 = -1 := by exact_mod_cast (rfl : (1 : ℤ) - 2 = -1)
        rw [h12]
      rw [heq] at hpos ⊢
      match ms with
      | [] =>
        simp only [coneContrib, List.map_nil, List.sum_nil, add_zero] at hpos
        have hneg : (-1 : ℚ) < 0 := neg_lt_zero.mpr zero_lt_one
        exact absurd (lt_trans hpos hneg) (lt_irrefl (0 : ℚ))
      | [a] =>
        have hle : (1 : ℚ) - (a : ℚ)⁻¹ ≤ 1 := term_le_one a
        have hle0 : -1 + coneContrib [a] ≤ 0 := by
          simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have := add_le_add (le_refl (-1 : ℚ)) hle
          rwa [neg_add_cancel] at this
        exact absurd (lt_of_lt_of_le hpos hle0) (lt_irrefl (0 : ℚ))
      | [a, b] =>
        have ha : 2 ≤ a := hms a (by simp)
        have hb : 2 ≤ b := hms b (by simp)
        have hsimp : -1 + coneContrib [a, b] = 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ := by
          simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            sub_eq_add_neg]
          have hnum : (-1 : ℚ) + 1 + 1 = 1 := by exact_mod_cast (rfl : (-1 : ℤ) + 1 + 1 = 1)
          calc
            -1 + (1 + -(a : ℚ)⁻¹ + (1 + -(b : ℚ)⁻¹))
                = ((-1 + 1 + 1) + -(a : ℚ)⁻¹) + -(b : ℚ)⁻¹ := by
                    simp only [add_assoc, add_left_comm]
            _ = 1 + -(a : ℚ)⁻¹ + -(b : ℚ)⁻¹ := by rw [hnum]
        rw [hsimp] at hpos ⊢
        exact pair_bound ha hb hpos
      | a :: b :: c :: t =>
        have hge := coneContrib_ge_half_len (a :: b :: c :: t) hms
        have hlen : (3 : ℚ) ≤ ((a :: b :: c :: t).length : ℚ) := by
          have : 3 ≤ (a :: b :: c :: t).length := by simp
          exact_mod_cast this
        have h32 : (3 : ℚ) * ((1 : ℚ) / 2) ≤ ((a :: b :: c :: t).length : ℚ) * ((1 : ℚ) / 2) :=
          mul_le_mul_of_nonneg_right hlen half_nonneg
        have hcc : (3 : ℚ) * ((1 : ℚ) / 2) ≤ coneContrib (a :: b :: c :: t) := le_trans h32 hge
        have hfin : -1 + (3 : ℚ) * ((1 : ℚ) / 2) ≤ -1 + coneContrib (a :: b :: c :: t) :=
          add_le_add (le_refl (-1 : ℚ)) hcc
        have hval : (1 : ℚ) / 6 ≤ -1 + (3 : ℚ) * ((1 : ℚ) / 2) := by
          have h6 : (0 : ℚ) < ((6 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
          refine le_of_mul_le_mul_right ?_ h6
          have hlhs : ((1 : ℚ) / 6) * ((6 : ℕ) : ℚ) = 1 := by
            simp
          have h26 : ((1 : ℚ) / 2) * ((6 : ℕ) : ℚ) = 3 := by
            simpa using one_div_mul_nat (a := 2) (D := 6) (by omega) ⟨3, rfl⟩
          rw [hlhs, add_mul, mul_assoc, h26]
          exact_mod_cast (by omega : (1 : ℤ) ≤ -1 * 6 + 3 * 3)
        exact le_trans hval hfin

private lemma negOrbEuler_ge_fortysecond {g' n' : ℕ} {ms : List ℕ}
    (hms : ∀ m ∈ ms, 2 ≤ m) (hpos : (0 : ℚ) < negOrbEuler g' n' ms) :
    (1 : ℚ) / 42 ≤ negOrbEuler g' n' ms := by
  by_cases hn' : 1 ≤ n'
  · have h426 : (1 : ℚ) / 42 ≤ (1 : ℚ) / 6 := by
      simpa using one_div_le_one_div_nat (a := 6) (b := 42) (by omega) (by omega)
    exact le_trans h426 (negOrbEuler_ge_sixth hn' hms hpos)
  · have hn0 : n' = 0 := by omega
    subst hn0
    by_cases hg1 : 1 ≤ g'
    · by_cases hg2 : 2 ≤ g'
      · have hcast : (4 : ℚ) ≤ (2 * g' + 0 : ℚ) := by
          have : 4 ≤ 2 * g' + 0 := by omega
          exact_mod_cast this
        have hcc := coneContrib_nonneg ms hms
        have hsub : (2 : ℚ) ≤ (2 * g' + 0 : ℚ) - 2 := by
          have := sub_le_sub_right hcast 2
          have h42 : (4 : ℚ) - 2 = 2 := by exact_mod_cast (rfl : (4 : ℤ) - 2 = 2)
          rwa [h42] at this
        have hge : (2 : ℚ) ≤ negOrbEuler g' 0 ms := by
          have := add_le_add hsub hcc
          simpa [negOrbEuler] using this
        have h422 : (1 : ℚ) / 42 ≤ 2 := by
          simpa using one_div_le_nat (a := 42) (n := 2) (by omega) (by omega)
        exact le_trans h422 hge
      · have hg : g' = 1 := by omega
        subst hg
        have heq : negOrbEuler 1 0 ms = coneContrib ms := by
          simp [negOrbEuler]
        rw [heq] at hpos ⊢
        cases ms with
        | nil =>
          simp [coneContrib] at hpos
        | cons a t =>
          have hge := coneContrib_ge_half_len (a :: t) hms
          have hlen : (1 : ℚ) ≤ ((a :: t).length : ℚ) := by
            have : 1 ≤ (a :: t).length := by simp
            exact_mod_cast this
          have hhalf : (1 : ℚ) / 2 ≤ ((a :: t).length : ℚ) * ((1 : ℚ) / 2) := by
            have := mul_le_mul_of_nonneg_right hlen half_nonneg
            rwa [one_mul] at this
          have h422 : (1 : ℚ) / 42 ≤ (1 : ℚ) / 2 := by
            simpa using one_div_le_one_div_nat (a := 2) (b := 42) (by omega) (by omega)
          exact le_trans h422 (le_trans hhalf hge)
    · have hg0 : g' = 0 := by omega
      subst hg0
      have heq : negOrbEuler 0 0 ms = -2 + coneContrib ms := by
        simp [negOrbEuler]
      rw [heq] at hpos ⊢
      match ms with
      | [] =>
        simp only [coneContrib, List.map_nil, List.sum_nil, add_zero] at hpos
        have hneg : (-2 : ℚ) < 0 := by exact_mod_cast (by omega : (-2 : ℤ) < 0)
        exact absurd (lt_trans hpos hneg) (lt_irrefl (0 : ℚ))
      | [a] =>
        have hle1 : coneContrib [a] ≤ 1 := by
          simp [coneContrib]
        have hle0 : -2 + coneContrib [a] ≤ -1 := by
          have := add_le_add (le_refl (-2 : ℚ)) hle1
          have h21 : (-2 : ℚ) + 1 = -1 := by exact_mod_cast (rfl : (-2 : ℤ) + 1 = -1)
          rwa [h21] at this
        have hneg : (-1 : ℚ) < 0 := neg_lt_zero.mpr zero_lt_one
        exact absurd (lt_trans (lt_of_lt_of_le hpos hle0) hneg) (lt_irrefl (0 : ℚ))
      | [a, b] =>
        have hle2 : coneContrib [a, b] ≤ 2 := by
          simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have := add_le_add (term_le_one a) (term_le_one b)
          have h11 : (1 : ℚ) + 1 = 2 := by exact_mod_cast (rfl : (1 : ℤ) + 1 = 2)
          rwa [h11] at this
        have hle0 : -2 + coneContrib [a, b] ≤ 0 := by
          have := add_le_add (le_refl (-2 : ℚ)) hle2
          rwa [neg_add_cancel] at this
        exact absurd (lt_of_lt_of_le hpos hle0) (lt_irrefl (0 : ℚ))
      | [a, b, c] =>
        have ha : 2 ≤ a := hms a (by simp)
        have hb : 2 ≤ b := hms b (by simp)
        have hc : 2 ≤ c := hms c (by simp)
        have hsimp : -2 + coneContrib [a, b, c] = 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
          simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            sub_eq_add_neg]
          have hnum : (-2 : ℚ) + 1 + 1 + 1 = 1 := by
            exact_mod_cast (rfl : (-2 : ℤ) + 1 + 1 + 1 = 1)
          calc
            -2 + (1 + -(a : ℚ)⁻¹ + (1 + -(b : ℚ)⁻¹ + (1 + -(c : ℚ)⁻¹)))
                = ((-2 + 1 + 1 + 1) + -(a : ℚ)⁻¹) + -(b : ℚ)⁻¹ + -(c : ℚ)⁻¹ := by
                    simp only [add_assoc, add_left_comm]
            _ = 1 + -(a : ℚ)⁻¹ + -(b : ℚ)⁻¹ + -(c : ℚ)⁻¹ := by rw [hnum]
        rw [hsimp] at hpos ⊢
        exact triple_bound ha hb hc hpos
      | [a, b, c, d] =>
        have ha : 2 ≤ a := hms a (by simp)
        have hb : 2 ≤ b := hms b (by simp)
        have hc : 2 ≤ c := hms c (by simp)
        have hd : 2 ≤ d := hms d (by simp)
        have hsimp : -2 + coneContrib [a, b, c, d] =
            2 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ - (d : ℚ)⁻¹ := by
          simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            sub_eq_add_neg]
          have hnum : (-2 : ℚ) + 1 + 1 + 1 + 1 = 2 := by
            exact_mod_cast (rfl : (-2 : ℤ) + 1 + 1 + 1 + 1 = 2)
          calc
            -2 + (1 + -(a : ℚ)⁻¹ + (1 + -(b : ℚ)⁻¹ + (1 + -(c : ℚ)⁻¹ + (1 + -(d : ℚ)⁻¹))))
                = (((-2 + 1 + 1 + 1 + 1) + -(a : ℚ)⁻¹) + -(b : ℚ)⁻¹) + -(c : ℚ)⁻¹ + -(d : ℚ)⁻¹ := by
                    simp only [add_assoc, add_left_comm]
            _ = 2 + -(a : ℚ)⁻¹ + -(b : ℚ)⁻¹ + -(c : ℚ)⁻¹ + -(d : ℚ)⁻¹ := by rw [hnum]
        rw [hsimp] at hpos ⊢
        exact quad_bound ha hb hc hd hpos
      | a :: b :: c :: d :: e :: t =>
        have hge := coneContrib_ge_half_len (a :: b :: c :: d :: e :: t) hms
        have hlen : (5 : ℚ) ≤ ((a :: b :: c :: d :: e :: t).length : ℚ) := by
          have : 5 ≤ (a :: b :: c :: d :: e :: t).length := by simp
          exact_mod_cast this
        have h52 : (5 : ℚ) * ((1 : ℚ) / 2) ≤
            ((a :: b :: c :: d :: e :: t).length : ℚ) * ((1 : ℚ) / 2) :=
          mul_le_mul_of_nonneg_right hlen half_nonneg
        have hcc := le_trans h52 hge
        have hfin : -2 + (5 : ℚ) * ((1 : ℚ) / 2) ≤ -2 + coneContrib (a :: b :: c :: d :: e :: t) :=
          add_le_add (le_refl (-2 : ℚ)) hcc
        have hval : (1 : ℚ) / 42 ≤ -2 + (5 : ℚ) * ((1 : ℚ) / 2) := by
          have h42 : (0 : ℚ) < ((42 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
          refine le_of_mul_le_mul_right ?_ h42
          have hlhs : ((1 : ℚ) / 42) * ((42 : ℕ) : ℚ) = 1 := by
            simp
          have h242 : ((1 : ℚ) / 2) * ((42 : ℕ) : ℚ) = 21 := by
            simpa using one_div_mul_nat (a := 2) (D := 42) (by omega) ⟨21, rfl⟩
          rw [hlhs, add_mul, mul_assoc, h242]
          exact_mod_cast (by omega : (1 : ℤ) ≤ -2 * 42 + 5 * 21)
        exact le_trans hval hfin

private lemma negOrbEuler_pos_of_rh {g n N g' n' : ℕ} {ms : List ℕ}
    (hchi : 2 < 2 * g + n) (hrh : SatisfiesRH g n N g' n' ms) :
    (0 : ℚ) < negOrbEuler g' n' ms := by
  have hlhs : (0 : ℚ) < (2 * g + n : ℚ) - 2 := by
    have h2 : (2 : ℚ) < (2 * g + n : ℚ) := by exact_mod_cast hchi
    exact sub_pos.mpr h2
  rw [hrh] at hlhs
  have hN0 : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  rcases eq_or_lt_of_le hN0 with hNzero | hNpos
  · rw [← hNzero, zero_mul] at hlhs
    exact absurd hlhs (lt_irrefl (0 : ℚ))
  · exact pos_of_mul_pos_right hlhs (le_of_lt hNpos)

private lemma order_bound_of_orb_bound {g n N g' n' k : ℕ} {ms : List ℕ}
    (hk : 0 < k) (hchi : 2 < 2 * g + n) (hrh : SatisfiesRH g n N g' n' ms)
    (horb : (1 : ℚ) / (k : ℚ) ≤ negOrbEuler g' n' ms) :
    N ≤ k * negEuler g n := by
  have hmul : (N : ℚ) * ((1 : ℚ) / (k : ℚ)) ≤ (N : ℚ) * negOrbEuler g' n' ms :=
    mul_le_mul_of_nonneg_left horb (Nat.cast_nonneg N)
  rw [← hrh] at hmul
  have hcast_neg : ((negEuler g n : ℕ) : ℚ) = (2 * g + n : ℚ) - 2 := by
    simp only [negEuler]
    have hle : 2 ≤ 2 * g + n := by omega
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [← hcast_neg] at hmul
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hkq : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  have hmulk := mul_le_mul_of_nonneg_right hmul (le_of_lt hkpos)
  have hlhs : (N : ℚ) * ((1 : ℚ) / (k : ℚ)) * (k : ℚ) = (N : ℚ) := by
    rw [mul_assoc, one_div, inv_mul_cancel₀ hkq, mul_one]
  rw [hlhs] at hmulk
  have hrhs : ((negEuler g n : ℕ) : ℚ) * (k : ℚ) = ((k * negEuler g n : ℕ) : ℚ) := by
    rw [mul_comm, Nat.cast_mul]
  rw [hrhs] at hmulk
  exact Nat.cast_le.mp hmulk

private lemma puncture_term_cancel {N d : ℕ} (hd1 : 1 ≤ d) (hdvd : d ∣ N) :
    (N : ℚ) * (1 - (d : ℚ)⁻¹) + ((N / d : ℕ) : ℚ) = (N : ℚ) := by
  rcases hdvd with ⟨q, rfl⟩
  have hdpos : 0 < d := by omega
  have hdiv : d * q / d = q := Nat.mul_div_right q hdpos
  rw [hdiv]
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hdpos)
  rw [Nat.cast_mul, mul_sub, mul_one, mul_comm (d : ℚ) (q : ℚ), mul_assoc,
    mul_inv_cancel₀ hd0, mul_one, sub_add_cancel, mul_comm]

private lemma puncture_cancel (N : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) :
    (N : ℚ) * coneContrib ds + ((ds.map (fun d => N / d)).sum : ℚ) =
      (N : ℚ) * (ds.length : ℚ) := by
  induction ds with
  | nil =>
    simp [coneContrib]
  | cons d t ih =>
    have hd1 : 1 ≤ d := (hd d (List.mem_cons_self ..)).1
    have hdvd : d ∣ N := (hd d (List.mem_cons_self ..)).2
    have ht : ∀ x ∈ t, 1 ≤ x ∧ x ∣ N := fun x hx => hd x (List.mem_cons_of_mem d hx)
    have hih := ih ht
    simp only [coneContrib, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    rw [mul_add, mul_add, mul_one]
    have hterm := puncture_term_cancel hd1 hdvd
    calc
      (N : ℚ) * (1 - (d : ℚ)⁻¹) + (N : ℚ) * coneContrib t +
          (((N / d : ℕ) : ℚ) + ((t.map (fun d => N / d)).sum : ℚ))
          = ((N : ℚ) * (1 - (d : ℚ)⁻¹) + ((N / d : ℕ) : ℚ)) +
              ((N : ℚ) * coneContrib t + ((t.map (fun d => N / d)).sum : ℚ)) := by
                simp only [add_assoc, add_left_comm]
      _ = (N : ℚ) + (N : ℚ) * (t.length : ℚ) := by rw [hterm, hih]
      _ = (N : ℚ) * (t.length : ℚ) + (N : ℚ) := add_comm _ _

private lemma negOrb_237 : negOrbEuler 0 0 [2, 3, 7] = 1 / 42 := by
  have h42 : ((42 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ h42
  simp only [negOrbEuler, coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  have h2 : ((2 : ℕ) : ℚ)⁻¹ * ((42 : ℕ) : ℚ) = 21 := by
    simpa using inv_mul_nat (a := 2) (D := 42) (by omega) ⟨21, rfl⟩
  have h3 : ((3 : ℕ) : ℚ)⁻¹ * ((42 : ℕ) : ℚ) = 14 := by
    simpa using inv_mul_nat (a := 3) (D := 42) (by omega) ⟨14, rfl⟩
  have h7 : ((7 : ℕ) : ℚ)⁻¹ * ((42 : ℕ) : ℚ) = 6 := by
    simpa using inv_mul_nat (a := 7) (D := 42) (by omega) ⟨6, rfl⟩
  have hrhs : ((1 : ℚ) / 42) * ((42 : ℕ) : ℚ) = 1 := by
    simp
  rw [hrhs, add_mul, add_mul, add_mul, sub_mul, sub_mul, sub_mul, sub_mul, one_mul, h2, h3, h7]
  exact_mod_cast (rfl : ((2 : ℤ) * 0 + 0) * 42 - 2 * 42 + ((42 - 21) + ((42 - 14) + (42 - 6))) = 1)

private lemma negOrb_23 : negOrbEuler 0 1 [2, 3] = 1 / 6 := by
  have h6 : ((6 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ h6
  simp only [negOrbEuler, coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  have h2 : ((2 : ℕ) : ℚ)⁻¹ * ((6 : ℕ) : ℚ) = 3 := by
    simpa using inv_mul_nat (a := 2) (D := 6) (by omega) ⟨3, rfl⟩
  have h3 : ((3 : ℕ) : ℚ)⁻¹ * ((6 : ℕ) : ℚ) = 2 := by
    simpa using inv_mul_nat (a := 3) (D := 6) (by omega) ⟨2, rfl⟩
  have hrhs : ((1 : ℚ) / 6) * ((6 : ℕ) : ℚ) = 1 := by
    simp
  rw [hrhs, add_mul, add_mul, sub_mul, sub_mul, sub_mul, one_mul, h2, h3]
  exact_mod_cast (rfl : ((2 : ℤ) * 0 + 1) * 6 - 2 * 6 + ((6 - 3) + (6 - 2)) = 1)

private lemma part1 :
    ∀ (g n N g' n' : ℕ) (ms : List ℕ),
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 42 ≤ negOrbEuler g' n' ms ∧ N ≤ 42 * negEuler g n := by
  intro g n N g' n' ms hchi hms hrh
  have hpos := negOrbEuler_pos_of_rh hchi hrh
  have horb := negOrbEuler_ge_fortysecond hms hpos
  refine ⟨horb, order_bound_of_orb_bound (k := 42) (by omega) hchi hrh ?_⟩
  simpa using horb

private lemma part2 :
    ∀ (g n N g' n' : ℕ) (ms : List ℕ),
      1 ≤ n' →
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 6 ≤ negOrbEuler g' n' ms ∧ N ≤ 6 * negEuler g n := by
  intro g n N g' n' ms hn' hchi hms hrh
  have hpos := negOrbEuler_pos_of_rh hchi hrh
  have horb := negOrbEuler_ge_sixth hn' hms hpos
  refine ⟨horb, order_bound_of_orb_bound (k := 6) (by omega) hchi hrh ?_⟩
  simpa using horb

private lemma part3 :
    (negOrbEuler 0 0 [2, 3, 7] = 1 / 42 ∧ SatisfiesRH 3 0 168 0 0 [2, 3, 7]) ∧
    (negOrbEuler 0 1 [2, 3] = 1 / 6 ∧
      SatisfiesRH 0 3 6 0 1 [2, 3] ∧
      SatisfiesRH 1 1 6 0 1 [2, 3]) ∧
    (∀ (g n N N_ext g' n' : ℕ) (ms : List ℕ),
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      N_ext ≤ 2 * N →
      N_ext ≤ 84 * negEuler g n) ∧
    42 * negEuler 3 0 < 2 * 168 := by
  refine ⟨⟨negOrb_237, ?_⟩, ⟨negOrb_23, ?_, ?_⟩, ?_, ?_⟩
  · unfold SatisfiesRH
    rw [negOrb_237]
    have hmul : ((168 : ℕ) : ℚ) * ((1 : ℚ) / 42) = 4 := by
      rw [mul_comm]
      simpa using one_div_mul_nat (a := 42) (D := 168) (by omega) ⟨4, rfl⟩
    rw [hmul]
    exact_mod_cast (rfl : (2 : ℤ) * 3 + 0 - 2 = 4)
  · unfold SatisfiesRH
    rw [negOrb_23]
    have hmul : ((6 : ℕ) : ℚ) * ((1 : ℚ) / 6) = 1 := by
      rw [mul_comm]
      simp
    rw [hmul]
    exact_mod_cast (rfl : (2 : ℤ) * 0 + 3 - 2 = 1)
  · unfold SatisfiesRH
    rw [negOrb_23]
    have hmul : ((6 : ℕ) : ℚ) * ((1 : ℚ) / 6) = 1 := by
      rw [mul_comm]
      simp
    rw [hmul]
    exact_mod_cast (rfl : (2 : ℤ) * 1 + 1 - 2 = 1)
  · intro g n N N_ext g' n' ms hchi hms hrh hle
    have h1 := (part1 g n N g' n' ms hchi hms hrh).2
    omega
  · unfold negEuler
    omega

private lemma part4 :
    ∀ (g N g' : ℕ) (ms ds : List ℕ),
      (∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) →
      (SatisfiesRH g 0 N g' 0 (ms ++ ds) ↔
        SatisfiesRH g ((ds.map (fun d => N / d)).sum) N g' ds.length ms) := by
  intro g N g' ms ds hd
  have hcancel := puncture_cancel N ds hd
  unfold SatisfiesRH negOrbEuler
  rw [coneContrib_append]
  set S : ℚ := ((ds.map (fun d => N / d)).sum : ℚ)
  have hlhs : ((2 * g + (ds.map (fun d => N / d)).sum : ℕ) : ℚ) - 2 =
      ((2 * g + 0 : ℚ) - 2) + S := by
    simp only [S, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_zero]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  have hrhs : (N : ℚ) * ((2 * g' + ds.length : ℚ) - 2 + coneContrib ms) =
      (N : ℚ) * ((2 * g' + 0 : ℚ) - 2 + (coneContrib ms + coneContrib ds)) + S := by
    have h1 : (2 * g' + ds.length : ℚ) - 2 + coneContrib ms =
        ((2 * g' + 0 : ℚ) - 2 + coneContrib ms) + (ds.length : ℚ) := by
      simp only [add_zero, sub_eq_add_neg]
      ac_rfl
    calc
      (N : ℚ) * ((2 * g' + ds.length : ℚ) - 2 + coneContrib ms)
          = (N : ℚ) * (((2 * g' + 0 : ℚ) - 2 + coneContrib ms) + (ds.length : ℚ)) := by rw [h1]
      _ = (N : ℚ) * ((2 * g' + 0 : ℚ) - 2 + coneContrib ms) + (N : ℚ) * (ds.length : ℚ) :=
          mul_add _ _ _
      _ = (N : ℚ) * ((2 * g' + 0 : ℚ) - 2 + coneContrib ms) + ((N : ℚ) * coneContrib ds + S) := by
          rw [← hcancel]
      _ = ((N : ℚ) * ((2 * g' + 0 : ℚ) - 2 + coneContrib ms) + (N : ℚ) * coneContrib ds) + S :=
          (add_assoc _ _ _).symm
      _ = (N : ℚ) * (((2 * g' + 0 : ℚ) - 2 + coneContrib ms) + coneContrib ds) + S := by
          rw [← mul_add]
      _ = (N : ℚ) * ((2 * g' + 0 : ℚ) - 2 + (coneContrib ms + coneContrib ds)) + S := by
          rw [add_assoc]
  have hnorm : ((2 * g + (ds.map (fun d => N / d)).sum : ℚ) - 2) =
      ((2 * g + (ds.map (fun d => N / d)).sum : ℕ) : ℚ) - 2 := by
    push_cast
    rfl
  rw [hnorm, hlhs, hrhs]
  exact add_left_inj S |>.symm

end OMA.S_mo_354074

theorem OMA.solution : type_of% @OMA.S_mo_354074.main := by
  exact ⟨OMA.S_mo_354074.part1, OMA.S_mo_354074.part2,
    OMA.S_mo_354074.part3, OMA.S_mo_354074.part4⟩
