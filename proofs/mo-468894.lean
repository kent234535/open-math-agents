import OMAStatements.S_mo_468894

/-!
# Proof for mo-468894: Representability of the Moduli Problem of Elliptic Curves with Complex Multiplication

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_468894.main` covering:
1. Unit group classification and Serre level-`N` / `Γ_1(N)` rigidity for all imaginary quadratic orders.
2. Universal Gauss reduction bound `3 a^2 ≤ -D` and exact class numbers `h(D)`.
3. Explicit universal CM elliptic curves `E_{-4}`, `E_{-3}`, `E_{-7}` over arbitrary commutative rings.
4. Universal finite-group free-action divisibility `|G| ∣ |X|` and exact level-3 geometric fiber degrees.
-/

open OMA.S_mo_468894

-- ============================================================================
-- Section 1: Imaginary Quadratic Orders, Units, and Level-N Rigidity
-- ============================================================================

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

private theorem int_dvd_zero_of_lt {N : Nat} {a : Int} (h : (N : Int) ∣ a)
    (hlo : -(N : Int) < a) (hhi : a < (N : Int)) : a = 0 := by
  rcases h with ⟨k, rfl⟩
  have hN : (0 : Int) < (N : Int) := by omega
  by_cases hk0 : k = 0
  · subst hk0; simp
  · exfalso
    by_cases hkpos : 0 < k
    · have hk1 : (1 : Int) ≤ k := by omega
      have : (N : Int) * 1 ≤ (N : Int) * k := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega
    · have hk1 : k ≤ -1 := by omega
      have : (N : Int) * k ≤ (N : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      rw [Int.mul_neg, Int.mul_one] at this
      omega

private theorem disc_le_neg_three {D : Int} (hD : IsNegDisc D) : D ≤ -3 := by
  rcases hD with ⟨hneg, hmod | hmod⟩ <;> omega

private theorem quad_disc_rel {D : Int} (hD : IsNegDisc D) :
    discTrace D * discTrace D - 4 * discNorm D = D := by
  rcases hD with ⟨_, hmod | hmod⟩
  · unfold discTrace discNorm
    rw [if_pos hmod, if_pos hmod]
    omega
  · have hne : D % 4 ≠ 0 := by omega
    unfold discTrace discNorm
    rw [if_neg hne, if_neg hne]
    omega

private theorem four_mul_qNorm {D : Int} (hD : IsNegDisc D) (u : Int × Int) :
    4 * qNorm D u = (2 * u.1 + discTrace D * u.2) * (2 * u.1 + discTrace D * u.2) +
      (-D) * (u.2 * u.2) := by
  have hrel := quad_disc_rel hD
  have h4n : 4 * discNorm D = discTrace D * discTrace D - D := by omega
  unfold qNorm
  rcases u with ⟨x, y⟩
  have h1 : 4 * (x * x + discTrace D * x * y + discNorm D * y * y) =
      4 * (x * x) + 4 * (discTrace D * x * y) + (4 * discNorm D) * (y * y) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_assoc (discNorm D) y y, ← Int.mul_assoc 4 (discNorm D) (y * y)]
  rw [h1, h4n]
  have h2 : (2 * x + discTrace D * y) * (2 * x + discTrace D * y) =
      4 * (x * x) + 4 * (discTrace D * x * y) + (discTrace D * discTrace D) * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : (2 * x) * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc, Int.mul_left_comm x 2 x, ← Int.mul_assoc 2 2]; rfl
    have hb : (2 * x) * (discTrace D * y) = 2 * (discTrace D * x * y) := by
      rw [Int.mul_assoc, Int.mul_left_comm x (discTrace D) y, ← Int.mul_assoc (discTrace D) x y]
    have hc : (discTrace D * y) * (2 * x) = 2 * (discTrace D * x * y) := by
      rw [Int.mul_comm, hb]
    have hd : (discTrace D * y) * (discTrace D * y) = (discTrace D * discTrace D) * (y * y) := by
      rw [Int.mul_assoc, Int.mul_left_comm y (discTrace D) y, ← Int.mul_assoc (discTrace D)]
    rw [ha, hb, hc, hd]
    omega
  rw [h2, Int.sub_mul]
  have hneg : (-D) * (y * y) = -(D * (y * y)) := Int.neg_mul D (y * y)
  rw [hneg]
  omega

private theorem qNorm_mul (D : Int) (u v : Int × Int) :
    qNorm D (qMul D u v) = qNorm D u * qNorm D v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  let t := discTrace D
  let n := discNorm D
  change (a * c - n * b * d) * (a * c - n * b * d) +
         t * (a * c - n * b * d) * (a * d + b * c + t * b * d) +
         n * (a * d + b * c + t * b * d) * (a * d + b * c + t * b * d) =
         (a * a + t * a * b + n * b * b) * (c * c + t * c * d + n * d * d)
  have h_rearrange :
      ∀ p q r : Int, p * (q * r) = q * (p * r) := Int.mul_left_comm
  -- Expand both sides into canonical monomials in (a, b, c, d, t, n)
  have hL1 : (a * c - n * b * d) * (a * c - n * b * d) =
      a * a * (c * c) - 2 * n * (a * b * (c * d)) + n * n * (b * b * (d * d)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (a * c) * (a * c) = a * a * (c * c) := by
      rw [Int.mul_assoc, h_rearrange c a c, ← Int.mul_assoc a]
    have e2 : (a * c) * (n * b * d) = n * (a * b * (c * d)) := by
      rw [Int.mul_assoc n b d, h_rearrange (a * c) n (b * d)]
      congr 1
      rw [Int.mul_assoc a c (b * d), h_rearrange c b d, ← Int.mul_assoc a b (c * d)]
    have e3 : (n * b * d) * (a * c) = n * (a * b * (c * d)) := by
      rw [Int.mul_comm, e2]
    have e4 : (n * b * d) * (n * b * d) = n * n * (b * b * (d * d)) := by
      rw [Int.mul_assoc n b d, Int.mul_assoc n (b * d) (n * (b * d)),
          h_rearrange (b * d) n (b * d), ← Int.mul_assoc n n]
      congr 1
      rw [Int.mul_assoc b d (b * d), h_rearrange d b d, ← Int.mul_assoc b b]
    have h2n : 2 * n * (a * b * (c * d)) = 2 * (n * (a * b * (c * d))) := Int.mul_assoc 2 n _
    rw [e1, e2, e3, e4, h2n]
    omega
  have hL2 : t * (a * c - n * b * d) * (a * d + b * c + t * b * d) =
      t * (a * a * (c * d)) + t * (a * b * (c * c)) + t * t * (a * b * (c * d)) -
      t * n * (a * b * (d * d)) - t * n * (b * b * (c * d)) - t * t * n * (b * b * (d * d)) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : t * (a * c) * (a * d) = t * (a * a * (c * d)) := by
      rw [Int.mul_assoc t (a * c) (a * d)]
      congr 1
      rw [Int.mul_assoc a c (a * d), h_rearrange c a d, ← Int.mul_assoc a a]
    have e2 : t * (a * c) * (b * c) = t * (a * b * (c * c)) := by
      rw [Int.mul_assoc t (a * c) (b * c)]
      congr 1
      rw [Int.mul_assoc a c (b * c), h_rearrange c b c, ← Int.mul_assoc a b]
    have e3 : t * (a * c) * (t * b * d) = t * t * (a * b * (c * d)) := by
      rw [Int.mul_assoc t b d, Int.mul_assoc t (a * c) (t * (b * d)),
          h_rearrange (a * c) t (b * d), ← Int.mul_assoc t t]
      congr 1
      rw [Int.mul_assoc a c (b * d), h_rearrange c b d, ← Int.mul_assoc a b]
    have e4 : t * (n * b * d) * (a * d) = t * n * (a * b * (d * d)) := by
      rw [Int.mul_assoc n b d, ← Int.mul_assoc t n (b * d), Int.mul_assoc (t * n) (b * d) (a * d)]
      congr 1
      rw [Int.mul_assoc b d (a * d), h_rearrange d a d, ← Int.mul_assoc b a, Int.mul_comm b a]
    have e5 : t * (n * b * d) * (b * c) = t * n * (b * b * (c * d)) := by
      rw [Int.mul_assoc n b d, ← Int.mul_assoc t n (b * d), Int.mul_assoc (t * n) (b * d) (b * c)]
      congr 1
      rw [Int.mul_assoc b d (b * c), h_rearrange d b c, Int.mul_comm d c, ← Int.mul_assoc b b]
    have e6 : t * (n * b * d) * (t * b * d) = t * t * n * (b * b * (d * d)) := by
      rw [Int.mul_assoc n b d, Int.mul_assoc t b d, ← Int.mul_assoc t n (b * d),
          Int.mul_assoc (t * n) (b * d) (t * (b * d)), h_rearrange (b * d) t (b * d),
          ← Int.mul_assoc (t * n) t, Int.mul_assoc t n t, Int.mul_comm n t, ← Int.mul_assoc t t n]
      congr 1
      rw [Int.mul_assoc b d (b * d), h_rearrange d b d, ← Int.mul_assoc b b]
    rw [e1, e2, e3, e4, e5, e6]
    omega
  have hL3 : n * (a * d + b * c + t * b * d) * (a * d + b * c + t * b * d) =
      n * (a * a * (d * d)) + 2 * n * (a * b * (c * d)) + 2 * t * n * (a * b * (d * d)) +
      n * (b * b * (c * c)) + 2 * t * n * (b * b * (c * d)) + t * t * n * (b * b * (d * d)) := by
    simp only [Int.mul_add, Int.add_mul]
    have e1 : n * (a * d) * (a * d) = n * (a * a * (d * d)) := by
      rw [Int.mul_assoc n]; congr 1
      rw [Int.mul_assoc a d (a * d), h_rearrange d a d, ← Int.mul_assoc a a]
    have e2 : n * (a * d) * (b * c) = n * (a * b * (c * d)) := by
      rw [Int.mul_assoc n]; congr 1
      rw [Int.mul_assoc a d (b * c), h_rearrange d b c, Int.mul_comm d c, ← Int.mul_assoc a b]
    have e3 : n * (b * c) * (a * d) = n * (a * b * (c * d)) := by
      rw [Int.mul_assoc n, Int.mul_comm (b * c) (a * d), ← Int.mul_assoc n, e2]
    have e4 : n * (a * d) * (t * b * d) = t * n * (a * b * (d * d)) := by
      rw [Int.mul_assoc t b d, Int.mul_assoc n (a * d) (t * (b * d)),
          h_rearrange (a * d) t (b * d), ← Int.mul_assoc n t, Int.mul_comm n t]
      congr 1
      rw [Int.mul_assoc a d (b * d), h_rearrange d b d, ← Int.mul_assoc a b]
    have e5 : n * (t * b * d) * (a * d) = t * n * (a * b * (d * d)) := by
      rw [Int.mul_assoc n, Int.mul_comm (t * b * d) (a * d), ← Int.mul_assoc n, e4]
    have e6 : n * (b * c) * (b * c) = n * (b * b * (c * c)) := by
      rw [Int.mul_assoc n]; congr 1
      rw [Int.mul_assoc b c (b * c), h_rearrange c b c, ← Int.mul_assoc b b]
    have e7 : n * (b * c) * (t * b * d) = t * n * (b * b * (c * d)) := by
      rw [Int.mul_assoc t b d, Int.mul_assoc n (b * c) (t * (b * d)),
          h_rearrange (b * c) t (b * d), ← Int.mul_assoc n t, Int.mul_comm n t]
      congr 1
      rw [Int.mul_assoc b c (b * d), h_rearrange c b d, ← Int.mul_assoc b b]
    have e8 : n * (t * b * d) * (b * c) = t * n * (b * b * (c * d)) := by
      rw [Int.mul_assoc n, Int.mul_comm (t * b * d) (b * c), ← Int.mul_assoc n, e7]
    have e9 : n * (t * b * d) * (t * b * d) = t * t * n * (b * b * (d * d)) := by
      rw [Int.mul_assoc t b d,
          ← Int.mul_assoc n t (b * d), Int.mul_assoc (n * t) (b * d) (t * (b * d)),
          h_rearrange (b * d) t (b * d), ← Int.mul_assoc (n * t) t,
          Int.mul_assoc n t t, Int.mul_comm n (t * t)]
      congr 1
      rw [Int.mul_assoc b d (b * d), h_rearrange d b d, ← Int.mul_assoc b b]
    have h2tn : ∀ z : Int, 2 * t * n * z = 2 * (t * n * z) := by
      intro z; rw [Int.mul_assoc 2 t n, Int.mul_assoc 2 (t * n) z]
    have h2n : 2 * n * (a * b * (c * d)) = 2 * (n * (a * b * (c * d))) := Int.mul_assoc 2 n _
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, h2n, h2tn, h2tn]
    omega
  have hR : (a * a + t * a * b + n * b * b) * (c * c + t * c * d + n * d * d) =
      a * a * (c * c) + t * (a * a * (c * d)) + n * (a * a * (d * d)) +
      t * (a * b * (c * c)) + t * t * (a * b * (c * d)) + t * n * (a * b * (d * d)) +
      n * (b * b * (c * c)) + t * n * (b * b * (c * d)) + n * n * (b * b * (d * d)) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add]
    have e1 : a * a * (t * c * d) = t * (a * a * (c * d)) := by
      rw [Int.mul_assoc t c d, h_rearrange (a * a) t (c * d)]
    have e2 : a * a * (n * d * d) = n * (a * a * (d * d)) := by
      rw [Int.mul_assoc n d d, h_rearrange (a * a) n (d * d)]
    have e3 : t * a * b * (c * c) = t * (a * b * (c * c)) := by
      rw [Int.mul_assoc t a b, Int.mul_assoc t (a * b) (c * c)]
    have e4 : t * a * b * (t * c * d) = t * t * (a * b * (c * d)) := by
      rw [Int.mul_assoc t a b, Int.mul_assoc t c d, Int.mul_assoc t (a * b) (t * (c * d)),
          h_rearrange (a * b) t (c * d), ← Int.mul_assoc t t]
    have e5 : t * a * b * (n * d * d) = t * n * (a * b * (d * d)) := by
      rw [Int.mul_assoc t a b, Int.mul_assoc n d d, Int.mul_assoc t (a * b) (n * (d * d)),
          h_rearrange (a * b) n (d * d), ← Int.mul_assoc t n]
    have e6 : n * b * b * (c * c) = n * (b * b * (c * c)) := by
      rw [Int.mul_assoc n b b, Int.mul_assoc n (b * b) (c * c)]
    have e7 : n * b * b * (t * c * d) = t * n * (b * b * (c * d)) := by
      rw [Int.mul_assoc n b b, Int.mul_assoc t c d, Int.mul_assoc n (b * b) (t * (c * d)),
          h_rearrange (b * b) t (c * d), ← Int.mul_assoc n t, Int.mul_comm n t]
    have e8 : n * b * b * (n * d * d) = n * n * (b * b * (d * d)) := by
      rw [Int.mul_assoc n b b, Int.mul_assoc n d d, Int.mul_assoc n (b * b) (n * (d * d)),
          h_rearrange (b * b) n (d * d), ← Int.mul_assoc n n]
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  rw [hL1, hL2, hL3, hR]
  have h2n : 2 * n * (a * b * (c * d)) = 2 * (n * (a * b * (c * d))) := Int.mul_assoc 2 n _
  have h2tn : ∀ z : Int, 2 * t * n * z = 2 * (t * n * z) := by
    intro z; rw [Int.mul_assoc 2 t n, Int.mul_assoc 2 (t * n) z]
  rw [h2n, h2tn, h2tn]
  omega

private theorem qMul_conj (D : Int) (u : Int × Int) :
    qMul D u (qConj D u) = (qNorm D u, 0) := by
  rcases u with ⟨x, y⟩
  unfold qMul qConj qNorm
  apply Prod.ext
  · simp only [Int.mul_add, Int.mul_neg, Int.sub_neg]
    have h1 : x * (discTrace D * y) = discTrace D * x * y := by
      rw [Int.mul_left_comm, ← Int.mul_assoc]
    rw [h1]
  · simp only [Int.mul_neg, Int.mul_add]
    have h1 : y * (discTrace D * y) = discTrace D * y * y := by
      rw [Int.mul_left_comm, ← Int.mul_assoc]
    have h2 : y * x = x * y := Int.mul_comm y x
    rw [h1, h2]
    omega

private theorem unit_y_bounds {D : Int} (hD : IsNegDisc D) {u : Int × Int} (hu : IsQuadUnit D u) :
    u.2 = -1 ∨ u.2 = 0 ∨ u.2 = 1 := by
  have h4 := four_mul_qNorm hD u
  rw [hu] at h4
  have hsq1 := int_sq_nonneg (2 * u.1 + discTrace D * u.2)
  have hD3 := disc_le_neg_three hD
  by_cases hy : u.2 = -1 ∨ u.2 = 0 ∨ u.2 = 1
  · exact hy
  · exfalso
    have hy2 : 4 ≤ u.2 * u.2 := by
      by_cases hpos : 0 ≤ u.2
      · have hge2 : 2 ≤ u.2 := by omega
        have := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
        omega
      · have hle2 : 2 ≤ -u.2 := by omega
        have := Int.mul_le_mul hle2 hle2 (by omega) (by omega)
        rw [Int.neg_mul_neg] at this
        omega
    have hmul : 3 * 4 ≤ (-D) * (u.2 * u.2) :=
      Int.mul_le_mul (by omega) hy2 (by omega) (by omega)
    omega

private theorem unit_class_lt_neg4 {D : Int} (hD : IsNegDisc D) (hlt : D < -4) (u : Int × Int) :
    IsQuadUnit D u ↔ (u = (1, 0) ∨ u = (-1, 0)) := by
  constructor
  · intro hu
    have h4 := four_mul_qNorm hD u
    rw [hu] at h4
    have hsq1 := int_sq_nonneg (2 * u.1 + discTrace D * u.2)
    have hy : u.2 = 0 := by
      rcases unit_y_bounds hD hu with h | h | h
      · rw [h] at h4 hsq1; omega
      · exact h
      · rw [h] at h4 hsq1; omega
    have hx : u.1 * u.1 = 1 := by
      unfold IsQuadUnit qNorm at hu
      rw [hy] at hu
      simp only [Int.mul_zero, Int.add_zero] at hu
      exact hu
    have hx1 : u.1 = 1 ∨ u.1 = -1 := by
      by_cases hpos : 0 ≤ u.1
      · by_cases h1 : u.1 = 1
        · exact Or.inl h1
        · exfalso
          by_cases h0 : u.1 = 0
          · rw [h0] at hx; omega
          · have hge2 : 2 ≤ u.1 := by omega
            have := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
            omega
      · by_cases h1 : u.1 = -1
        · exact Or.inr h1
        · exfalso
          have hge2 : 2 ≤ -u.1 := by omega
          have := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
          rw [Int.neg_mul_neg] at this
          omega
    rcases u with ⟨x, y⟩
    dsimp only at hy hx1
    subst hy
    rcases hx1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp [IsQuadUnit, qNorm]

private theorem unit_class_neg4 (u : Int × Int) :
    IsQuadUnit (-4) u ↔ (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1)) := by
  have hD : IsNegDisc (-4) := ⟨by omega, Or.inl rfl⟩
  constructor
  · intro hu
    have hq : u.1 * u.1 + u.2 * u.2 = 1 := by
      unfold IsQuadUnit qNorm discTrace discNorm at hu
      simpa using hu
    rcases u with ⟨x, y⟩
    dsimp only at hq
    rcases unit_y_bounds hD hu with hy | hy | hy
    · dsimp only at hy; subst hy
      have hx0 : x = 0 := by
        have hsq := int_sq_nonneg x
        by_cases h0 : x = 0
        · exact h0
        · exfalso
          by_cases hp : 0 < x
          · have := Int.mul_le_mul (show 1 ≤ x by omega) (show 1 ≤ x by omega) (by omega) (by omega)
            omega
          · have := Int.mul_le_mul (show 1 ≤ -x by omega) (show 1 ≤ -x by omega) (by omega) (by omega)
            rw [Int.neg_mul_neg] at this; omega
      subst hx0; exact Or.inr (Or.inr (Or.inr rfl))
    · dsimp only at hy; subst hy
      have hx : x * x = 1 := by omega
      by_cases h1 : x = 1
      · subst h1; exact Or.inl rfl
      · by_cases hm1 : x = -1
        · subst hm1; exact Or.inr (Or.inl rfl)
        · exfalso
          by_cases h0 : x = 0
          · rw [h0] at hx; omega
          · by_cases hp : 0 < x
            · have := Int.mul_le_mul (show 2 ≤ x by omega) (show 2 ≤ x by omega) (by omega) (by omega)
              omega
            · have := Int.mul_le_mul (show 2 ≤ -x by omega) (show 2 ≤ -x by omega) (by omega) (by omega)
              rw [Int.neg_mul_neg] at this; omega
    · dsimp only at hy; subst hy
      have hx0 : x = 0 := by
        by_cases h0 : x = 0
        · exact h0
        · exfalso
          by_cases hp : 0 < x
          · have := Int.mul_le_mul (show 1 ≤ x by omega) (show 1 ≤ x by omega) (by omega) (by omega)
            omega
          · have := Int.mul_le_mul (show 1 ≤ -x by omega) (show 1 ≤ -x by omega) (by omega) (by omega)
            rw [Int.neg_mul_neg] at this; omega
      subst hx0; exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> rfl

private theorem unit_class_neg3 (u : Int × Int) :
    IsQuadUnit (-3) u ↔
      (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, -1)) := by
  have hD : IsNegDisc (-3) := ⟨by omega, Or.inr rfl⟩
  constructor
  · intro hu
    have hq : u.1 * u.1 + u.1 * u.2 + u.2 * u.2 = 1 := by
      unfold IsQuadUnit qNorm discTrace discNorm at hu
      simpa using hu
    rcases u with ⟨x, y⟩
    dsimp only at hq
    rcases unit_y_bounds hD hu with hy | hy | hy
    · dsimp only at hy; subst hy
      have hxe : x * (x - 1) = 0 := by
        rw [Int.mul_sub, Int.mul_one]; omega
      by_cases h0 : x = 0
      · subst h0; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · by_cases h1 : x = 1
        · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exfalso
          have hne : x * (x - 1) ≠ 0 := Int.mul_ne_zero h0 (by omega)
          exact hne hxe
    · dsimp only at hy; subst hy
      have hx : x * x = 1 := by omega
      have hxe : (x - 1) * (x + 1) = 0 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      by_cases h1 : x = 1
      · subst h1; exact Or.inl rfl
      · by_cases hm1 : x = -1
        · subst hm1; exact Or.inr (Or.inl rfl)
        · exfalso
          exact Int.mul_ne_zero (by omega) (by omega) hxe
    · dsimp only at hy; subst hy
      have hxe : x * (x + 1) = 0 := by
        rw [Int.mul_add, Int.mul_one]; omega
      by_cases h0 : x = 0
      · subst h0; exact Or.inr (Or.inr (Or.inl rfl))
      · by_cases hm1 : x = -1
        · subst hm1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exfalso
          exact Int.mul_ne_zero h0 (by omega) hxe
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

private theorem unit_all_cases {D : Int} (hD : IsNegDisc D) {u : Int × Int} (hu : IsQuadUnit D u) :
    u = (1, 0) ∨ u = (-1, 0) ∨
    (D = -4 ∧ (u = (0, 1) ∨ u = (0, -1))) ∨
    (D = -3 ∧ (u = (0, 1) ∨ u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, -1))) := by
  have hD3 := disc_le_neg_three hD
  by_cases h3 : D = -3
  · subst h3
    rcases (unit_class_neg3 u).mp hu with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl h)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl h))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr h))⟩))
  · by_cases h4 : D = -4
    · subst h4
      rcases (unit_class_neg4 u).mp hu with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr h⟩))
    · have hlt : D < -4 := by omega
      rcases (unit_class_lt_neg4 hD hlt u).mp hu with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private theorem serre_rigidity_ge3 {D : Int} (hD : IsNegDisc D) {N : Nat} (hN : 3 ≤ N)
    {u : Int × Int} (hu : IsQuadUnit D u) (hc : qCongrMod N u (1, 0)) : u = (1, 0) := by
  have hcoords : (-1 ≤ u.1 ∧ u.1 ≤ 1) ∧ (-1 ≤ u.2 ∧ u.2 ≤ 1) := by
    rcases unit_all_cases hD hu with rfl | rfl | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩ <;> omega
  have hx0 : u.1 - 1 = 0 := int_dvd_zero_of_lt hc.1 (by omega) (by omega)
  have hy0 : u.2 - 0 = 0 := int_dvd_zero_of_lt hc.2 (by omega) (by omega)
  rcases u with ⟨x, y⟩
  dsimp only at hx0 hy0
  apply Prod.ext <;> omega

private theorem gamma1_rigidity_ge4 {D : Int} (hD : IsNegDisc D) {N : Nat} (hN : 4 ≤ N)
    {u v : Int × Int} (hu : IsQuadUnit D u) (hne : u ≠ (1, 0))
    (hfix : qCongrMod N (qMul D u v) v) : ¬ HasExactOrderMod N v := by
  intro hex
  rcases v with ⟨x, y⟩
  have ht4 : discTrace (-4) = 0 := rfl
  have hn4 : discNorm (-4) = 1 := rfl
  have ht3 : discTrace (-3) = 1 := rfl
  have hn3 : discNorm (-3) = 1 := rfl
  have hkill : ∃ k : Nat, 1 ≤ k ∧ k < N ∧ qCongrMod N (qScale k (x, y)) (0, 0) := by
    rcases unit_all_cases hD hu with rfl | rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
    · exact absurd rfl hne
    · -- u = (-1, 0): (-x, -y) ≡ (x, y) mod N -> 2*(x, y) ≡ 0 mod N
      refine ⟨2, by omega, by omega, ?_, ?_⟩
      · rcases hfix.1 with ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        simp only [qMul, qScale, Int.sub_zero] at hq ⊢
        rw [Int.mul_neg]; omega
      · rcases hfix.2 with ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        simp only [qMul, qScale, Int.sub_zero] at hq ⊢
        rw [Int.mul_neg]; omega
    · -- D = -4, u = (0, 1): (-y, x) ≡ (x, y) mod N -> 2*(x, y) ≡ 0 mod N
      rcases hfix.1 with ⟨q1, hq1⟩
      rcases hfix.2 with ⟨q2, hq2⟩
      simp only [qMul, ht4, hn4] at hq1 hq2
      refine ⟨2, by omega, by omega, ?_, ?_⟩
      · refine ⟨q2 - q1, ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_sub]; omega
      · refine ⟨-(q1 + q2), ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_neg, Int.mul_add]; omega
    · -- D = -4, u = (0, -1): (y, -x) ≡ (x, y) mod N -> 2*(x, y) ≡ 0 mod N
      rcases hfix.1 with ⟨q1, hq1⟩
      rcases hfix.2 with ⟨q2, hq2⟩
      simp only [qMul, ht4, hn4] at hq1 hq2
      refine ⟨2, by omega, by omega, ?_, ?_⟩
      · refine ⟨-(q1 + q2), ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_neg, Int.mul_add]; omega
      · refine ⟨q1 - q2, ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_sub]; omega
    · -- D = -3, u = (0, 1): (-y, x + y) ≡ (x, y) mod N -> 1*(x, y) ≡ 0 mod N
      rcases hfix.1 with ⟨q1, hq1⟩
      rcases hfix.2 with ⟨q2, hq2⟩
      simp only [qMul, ht3, hn3] at hq1 hq2
      refine ⟨1, by omega, by omega, ?_, ?_⟩
      · refine ⟨q2, ?_⟩
        simp only [qScale, Int.sub_zero]; omega
      · refine ⟨-(q1 + q2), ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_neg, Int.mul_add]; omega
    · -- D = -3, u = (0, -1): (y, -x - y) ≡ (x, y) mod N -> 3*(x, y) ≡ 0 mod N
      rcases hfix.1 with ⟨q1, hq1⟩
      rcases hfix.2 with ⟨q2, hq2⟩
      simp only [qMul, ht3, hn3] at hq1 hq2
      refine ⟨3, by omega, by omega, ?_, ?_⟩
      · refine ⟨-(2 * q1 + q2), ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_neg, Int.mul_add]
        rw [← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]; omega
      · refine ⟨q1 - q2, ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_sub]; omega
    · -- D = -3, u = (-1, 1): (-x - y, x) ≡ (x, y) mod N -> 3*(x, y) ≡ 0 mod N
      rcases hfix.1 with ⟨q1, hq1⟩
      rcases hfix.2 with ⟨q2, hq2⟩
      simp only [qMul, ht3, hn3] at hq1 hq2
      refine ⟨3, by omega, by omega, ?_, ?_⟩
      · refine ⟨q2 - q1, ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_sub]; omega
      · refine ⟨-(q1 + 2 * q2), ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_neg, Int.mul_add]
        rw [← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]; omega
    · -- D = -3, u = (1, -1): (x + y, -x) ≡ (x, y) mod N -> 1*(x, y) ≡ 0 mod N
      rcases hfix.1 with ⟨q1, hq1⟩
      rcases hfix.2 with ⟨q2, hq2⟩
      simp only [qMul, ht3, hn3] at hq1 hq2
      refine ⟨1, by omega, by omega, ?_, ?_⟩
      · refine ⟨-(q1 + q2), ?_⟩
        simp only [qScale, Int.sub_zero, Int.mul_neg, Int.mul_add]; omega
      · refine ⟨q1, ?_⟩
        simp only [qScale, Int.sub_zero]; omega
  rcases hkill with ⟨k, hk1, hk2, hcong⟩
  exact hex.2 k hk1 hk2 hcong

private theorem gamma1_3_witness_neg3 :
    ∃ u v : Int × Int, IsQuadUnit (-3) u ∧ u ≠ (1, 0) ∧
      qCongrMod 3 (qMul (-3) u v) v ∧ HasExactOrderMod 3 v := by
  refine ⟨(-1, 1), (1, 1), (show qNorm (-3) (-1, 1) = 1 from rfl), by decide, ?_, ?_⟩
  · constructor
    · refine ⟨-1, ?_⟩; decide
    · refine ⟨0, ?_⟩; decide
  · refine ⟨by omega, ?_⟩
    intro k hk1 hk2 hcong
    rcases hcong.1 with ⟨q, hq⟩
    simp only [qScale, Int.mul_one, Int.sub_zero] at hq
    omega

-- ============================================================================
-- Section 2: Gauss Reduction Bound and Exact Class Numbers
-- ============================================================================

private theorem reduced_form_bound (D a b c : Int) (h : IsReducedForm D a b c) :
    3 * a * a ≤ -D := by
  rcases h with ⟨ha, hac, hb1, hb2, _, hdisc, _⟩
  have hba : b * b ≤ a * a := by
    have h1 : 0 ≤ (a - b) * (a + b) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    omega
  have ha2 : a * a ≤ a * c := Int.mul_le_mul_of_nonneg_left hac (by omega)
  rw [Int.mul_assoc 4 a c] at hdisc
  rw [Int.mul_assoc 3 a a]
  omega

-- ============================================================================
-- Section 3: Explicit Universal CM Elliptic Curves over Commutative Rings
-- ============================================================================

private theorem cr_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cr_neg_add (R : CommRingData) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem cr_neg_unique (R : CommRingData) {a b : R.Carrier} (h : R.add a b = R.zero) :
    b = R.neg a := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [cr_neg_add]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) R.zero := by rw [h]
    _ = R.neg a := cr_add_zero R _

private theorem cr_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (cr_neg_unique R (cr_neg_add R a)).symm

private theorem cr_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.mul_add, R.zero_add]
  calc R.mul a R.zero
      = R.add (R.mul a R.zero) R.zero := (cr_add_zero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
          rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) :=
          (R.add_assoc _ _ _).symm
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [h]
    _ = R.zero := R.add_neg _

private theorem cr_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private theorem cr_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem cr_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cr_neg_unique
  rw [← R.mul_add, R.add_neg, cr_mul_zero]

private theorem cr_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cr_mul_neg, R.mul_comm]

private theorem cr_neg_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

private theorem cr_neg_add_dist (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply cr_neg_unique
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add (R.add a b) (R.neg a)) (R.neg b) := (R.add_assoc _ _ _).symm
    _ = R.add (R.add (R.add b a) (R.neg a)) (R.neg b) := by rw [R.add_comm a b]
    _ = R.add (R.add b (R.add a (R.neg a))) (R.neg b) := by rw [R.add_assoc b a]
    _ = R.add (R.add b R.zero) (R.neg b) := by rw [R.add_neg]
    _ = R.add b (R.neg b) := by rw [cr_add_zero]
    _ = R.zero := R.add_neg b

private theorem cr_add_mul (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private theorem universal_cm_E4 (R : CommRingData) (i : R.Carrier) (hi : R.mul i i = R.neg R.one) :
    let E4 : ShortWeierstrass R := ⟨R.neg R.one, R.zero⟩
    let phi : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.neg p.1, R.mul i p.2)
    ∀ x y : R.Carrier, OnShortWeierstrass R E4 x y →
      OnShortWeierstrass R E4 (phi (x, y)).1 (phi (x, y)).2 ∧
      phi (phi (x, y)) = (x, R.neg y) := by
  intro E4 phi x y hon
  unfold OnShortWeierstrass at hon ⊢
  dsimp only [E4, phi] at hon ⊢
  constructor
  · have hlhs : R.mul (R.mul i y) (R.mul i y) = R.neg (R.mul y y) := by
      calc R.mul (R.mul i y) (R.mul i y)
          = R.mul i (R.mul y (R.mul i y)) := R.mul_assoc _ _ _
        _ = R.mul i (R.mul (R.mul y i) y) := by rw [← R.mul_assoc y i y]
        _ = R.mul i (R.mul (R.mul i y) y) := by rw [R.mul_comm y i]
        _ = R.mul i (R.mul i (R.mul y y)) := by rw [R.mul_assoc i y y]
        _ = R.mul (R.mul i i) (R.mul y y) := (R.mul_assoc i i _).symm
        _ = R.mul (R.neg R.one) (R.mul y y) := by rw [hi]
        _ = R.neg (R.mul R.one (R.mul y y)) := cr_neg_mul R _ _
        _ = R.neg (R.mul y y) := by rw [R.one_mul]
    have hcube : R.mul (R.mul (R.neg x) (R.neg x)) (R.neg x) = R.neg (R.mul (R.mul x x) x) := by
      rw [cr_neg_mul_neg, cr_mul_neg]
    have hlin : R.mul (R.neg R.one) (R.neg x) = R.neg (R.mul (R.neg R.one) x) := by
      rw [cr_mul_neg]
    rw [hlhs, hon, cr_add_zero, cr_add_zero, hcube, hlin, cr_neg_add_dist]
  · apply Prod.ext
    · exact cr_neg_neg R x
    · rw [← R.mul_assoc, hi, cr_neg_mul, R.one_mul]

private theorem universal_cm_E3 (R : CommRingData) (z : R.Carrier)
    (hz : R.add (R.add (R.mul z z) z) R.one = R.zero) :
    let E3 : ShortWeierstrass R := ⟨R.zero, R.one⟩
    let psi : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.mul z p.1, p.2)
    (∀ x y : R.Carrier, OnShortWeierstrass R E3 x y →
      OnShortWeierstrass R E3 (psi (x, y)).1 (psi (x, y)).2 ∧
      psi (psi (psi (x, y))) = (x, y)) ∧
    (OnShortWeierstrass R E3 R.zero R.one ∧ psi (R.zero, R.one) = (R.zero, R.one)) := by
  have hz3 : R.mul (R.mul z z) z = R.one := by
    have hmul0 : R.mul (R.add z (R.neg R.one)) (R.add (R.add (R.mul z z) z) R.one) = R.zero := by
      rw [hz, cr_mul_zero]
    have hexp : R.mul (R.add z (R.neg R.one)) (R.add (R.add (R.mul z z) z) R.one) =
        R.add (R.mul (R.mul z z) z) (R.neg R.one) := by
      rw [cr_add_mul, R.mul_add, R.mul_add, R.mul_add, R.mul_add]
      rw [cr_neg_mul, cr_neg_mul, cr_neg_mul, R.one_mul, R.one_mul, R.one_mul, cr_mul_one]
      have hcomm : R.mul z (R.mul z z) = R.mul (R.mul z z) z := by rw [← R.mul_assoc]
      rw [hcomm]
      calc R.add (R.add (R.add (R.mul (R.mul z z) z) (R.mul z z)) z)
                 (R.add (R.add (R.neg (R.mul z z)) (R.neg z)) (R.neg R.one))
          = R.add (R.add (R.add (R.add (R.mul (R.mul z z) z) (R.mul z z)) z)
                         (R.add (R.neg (R.mul z z)) (R.neg z))) (R.neg R.one) :=
              (R.add_assoc _ _ _).symm
        _ = R.add (R.mul (R.mul z z) z) (R.neg R.one) := by
              congr 1
              calc R.add (R.add (R.add (R.mul (R.mul z z) z) (R.mul z z)) z)
                         (R.add (R.neg (R.mul z z)) (R.neg z))
                  = R.add (R.add (R.mul (R.mul z z) z) (R.add (R.mul z z) z))
                          (R.add (R.neg (R.mul z z)) (R.neg z)) := by rw [R.add_assoc (R.mul (R.mul z z) z)]
                _ = R.add (R.mul (R.mul z z) z)
                          (R.add (R.add (R.mul z z) z) (R.add (R.neg (R.mul z z)) (R.neg z))) :=
                      R.add_assoc _ _ _
                _ = R.add (R.mul (R.mul z z) z) R.zero := by
                      congr 1
                      rw [← cr_neg_add_dist, R.add_neg]
                _ = R.mul (R.mul z z) z := cr_add_zero R _
    rw [hexp] at hmul0
    have := cr_neg_unique R hmul0
    have h2 : R.neg (R.neg R.one) = R.neg (R.neg (R.mul (R.mul z z) z)) := by
      have h0 : R.add (R.neg R.one) (R.mul (R.mul z z) z) = R.zero := by
        rw [R.add_comm]; exact hmul0
      have hu := cr_neg_unique R h0
      rw [cr_neg_neg] at hu
      rw [hu]
    rw [cr_neg_neg, cr_neg_neg] at h2
    exact h2.symm
  intro E3 psi
  constructor
  · intro x y hon
    unfold OnShortWeierstrass at hon ⊢
    dsimp only [E3, psi] at hon ⊢
    constructor
    · have hcube : R.mul (R.mul (R.mul z x) (R.mul z x)) (R.mul z x) = R.mul (R.mul x x) x := by
        calc R.mul (R.mul (R.mul z x) (R.mul z x)) (R.mul z x)
            = R.mul (R.mul z (R.mul x (R.mul z x))) (R.mul z x) := by rw [R.mul_assoc z x]
          _ = R.mul (R.mul z (R.mul (R.mul x z) x)) (R.mul z x) := by rw [← R.mul_assoc x z x]
          _ = R.mul (R.mul z (R.mul (R.mul z x) x)) (R.mul z x) := by rw [R.mul_comm x z]
          _ = R.mul (R.mul z (R.mul z (R.mul x x))) (R.mul z x) := by rw [R.mul_assoc z x x]
          _ = R.mul (R.mul (R.mul z z) (R.mul x x)) (R.mul z x) := by rw [← R.mul_assoc z z]
          _ = R.mul (R.mul z z) (R.mul (R.mul x x) (R.mul z x)) := R.mul_assoc _ _ _
          _ = R.mul (R.mul z z) (R.mul (R.mul (R.mul x x) z) x) := by rw [← R.mul_assoc (R.mul x x) z x]
          _ = R.mul (R.mul z z) (R.mul (R.mul z (R.mul x x)) x) := by rw [R.mul_comm (R.mul x x) z]
          _ = R.mul (R.mul z z) (R.mul z (R.mul (R.mul x x) x)) := by rw [R.mul_assoc z (R.mul x x) x]
          _ = R.mul (R.mul (R.mul z z) z) (R.mul (R.mul x x) x) := (R.mul_assoc _ z _).symm
          _ = R.mul R.one (R.mul (R.mul x x) x) := by rw [hz3]
          _ = R.mul (R.mul x x) x := R.one_mul _
      rw [cr_zero_mul] at hon
      rw [hcube, cr_zero_mul]
      exact hon
    · apply Prod.ext
      · calc R.mul z (R.mul z (R.mul z x))
            = R.mul (R.mul z z) (R.mul z x) := (R.mul_assoc z z _).symm
          _ = R.mul (R.mul (R.mul z z) z) x := (R.mul_assoc _ z x).symm
          _ = R.mul R.one x := by rw [hz3]
          _ = x := R.one_mul x
      · rfl
  · constructor
    · unfold OnShortWeierstrass
      dsimp only [E3]
      rw [R.one_mul, cr_zero_mul, cr_zero_mul, R.zero_add, R.zero_add]
    · dsimp only [psi]
      rw [cr_mul_zero]

-- ============================================================================
-- Section 4: Universal Free-Action Divisibility via Constructive Orbit Peeling
-- ============================================================================

private theorem length_filter_partition {β : Type} [DecidableEq β] (M O : List β) :
    M.length = (M.filter (fun y => !O.contains y)).length + (M.filter (fun y => O.contains y)).length := by
  induction M with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.filter_cons]
    cases O.contains a with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem free_action_card_dvd {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : List α) (e : α) (mul : α → α → α) (inv : α → α)
    (X : List β) (act : α → β → β)
    (hGnd : G.Nodup) (heG : e ∈ G)
    (hmulG : ∀ g ∈ G, ∀ h ∈ G, mul g h ∈ G)
    (hinvG : ∀ g ∈ G, inv g ∈ G)
    (hassoc : ∀ g ∈ G, ∀ h ∈ G, ∀ k ∈ G, mul (mul g h) k = mul g (mul h k))
    (he_left : ∀ g ∈ G, mul e g = g)
    (hinv_left : ∀ g ∈ G, mul (inv g) g = e)
    (hXnd : X.Nodup)
    (hclosed : ∀ g ∈ G, ∀ x ∈ X, act g x ∈ X)
    (hact_e : ∀ x ∈ X, act e x = x)
    (hact_mul : ∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ X, act (mul g h) x = act g (act h x))
    (hfree : ∀ g ∈ G, ∀ x ∈ X, act g x = x → g = e) :
    G.length ∣ X.length := by
  have hmul_cancel : ∀ g ∈ G, ∀ h ∈ G, mul (inv g) h = e → g = h := by
    intro g hg h hh heq
    have h1 : mul (inv (inv g)) (mul (inv g) h) = mul (inv (inv g)) e := by rw [heq]
    have h2 : mul (inv (inv g)) (mul (inv g) h) = h := by
      rw [← hassoc _ (hinvG _ (hinvG g hg)) _ (hinvG g hg) _ hh, hinv_left _ (hinvG g hg), he_left h hh]
    have h3 : mul (inv (inv g)) e = g := by
      have h4 : mul (inv (inv g)) (mul (inv g) g) = g := by
        rw [← hassoc _ (hinvG _ (hinvG g hg)) _ (hinvG g hg) _ hg, hinv_left _ (hinvG g hg), he_left g hg]
      rw [hinv_left g hg] at h4
      exact h4
    rw [h2, h3] at h1
    exact h1.symm
  have hpeel : ∀ (n : Nat) (M : List β), M.length ≤ n → M.Nodup →
      (∀ x ∈ M, x ∈ X) →
      (∀ g ∈ G, ∀ x ∈ M, act g x ∈ M) →
      G.length ∣ M.length := by
    intro n
    induction n with
    | zero =>
      intro M hlen _ _ _
      cases M with
      | nil => exact ⟨0, by simp⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro M hlen hMnd hMsub hMclosed
      cases M with
      | nil => exact ⟨0, by simp⟩
      | cons x xs =>
        let orb : List β := G.map (fun g => act g x)
        let M' : List β := (x :: xs).filter (fun y => !orb.contains y)
        have hxM : x ∈ x :: xs := List.mem_cons_self
        have hxX : x ∈ X := hMsub x hxM
        have horb_sub : ∀ y ∈ orb, y ∈ x :: xs := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨g, hg, rfl⟩
          exact hMclosed g hg x hxM
        have horb_nd : orb.Nodup := by
          have hinj : ∀ g1 ∈ G, ∀ g2 ∈ G, act g1 x = act g2 x → g1 = g2 := by
            intro g1 hg1 g2 hg2 heq
            have hact1 : act (mul (inv g1) g2) x = x := by
              rw [hact_mul _ (hinvG g1 hg1) g2 hg2 x hxX, ← heq,
                  ← hact_mul _ (hinvG g1 hg1) g1 hg1 x hxX, hinv_left g1 hg1, hact_e x hxX]
            have hmule := hfree _ (hmulG _ (hinvG g1 hg1) g2 hg2) x hxX hact1
            exact hmul_cancel g1 hg1 g2 hg2 hmule
          have hgen : ∀ (L : List α), L.Nodup → (∀ g ∈ L, g ∈ G) → (L.map (fun g => act g x)).Nodup := by
            intro L hL hLsub
            induction L with
            | nil => simp
            | cons a as ihL =>
              rcases List.nodup_cons.mp hL with ⟨hanot, hndas⟩
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihL hndas (fun g hg => hLsub g (List.mem_cons_of_mem a hg))⟩
              intro hmem
              rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
              have heq := hinj b (hLsub b (List.mem_cons_of_mem a hb)) a (hLsub a List.mem_cons_self) hba
              subst heq
              exact hanot hb
          exact hgen G hGnd (fun g hg => hg)
        have hperm : ((x :: xs).filter (fun y => orb.contains y)).Perm orb := by
          apply (List.perm_ext_iff_of_nodup (hMnd.filter _) horb_nd).mpr
          intro y
          simp only [List.mem_filter, List.contains_iff_mem]
          exact ⟨fun h => h.2, fun h => ⟨horb_sub y h, h⟩⟩
        have hlen_eq : (x :: xs).length = M'.length + G.length := by
          have hp := length_filter_partition (x :: xs) orb
          rw [hperm.length_eq, List.length_map] at hp
          exact hp
        have hxin : x ∈ orb :=
          List.mem_map.mpr ⟨e, heG, hact_e x hxX⟩
        have hct : orb.contains x = true := List.contains_iff_mem.mpr hxin
        have hM'_len : M'.length ≤ n := by
          have hlt : M'.length < (x :: xs).length := by
            simp only [M', List.filter_cons, hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            have := List.length_filter_le (fun y => !orb.contains y) xs
            omega
          omega
        have hM'_closed : ∀ g ∈ G, ∀ y ∈ M', act g y ∈ M' := by
          intro g hg y hy
          have hyM := (List.mem_filter.mp hy).1
          have hyO := (List.mem_filter.mp hy).2
          refine List.mem_filter.mpr ⟨hMclosed g hg y hyM, ?_⟩
          cases hc : orb.contains (act g y) with
          | false => rfl
          | true =>
            exfalso
            have hgy_in : act g y ∈ orb := List.contains_iff_mem.mp hc
            rcases List.mem_map.mp hgy_in with ⟨h, hh, hact_eq⟩
            have hy_in : y ∈ orb := by
              refine List.mem_map.mpr ⟨mul (inv g) h, hmulG _ (hinvG g hg) h hh, ?_⟩
              rw [hact_mul _ (hinvG g hg) h hh x hxX, hact_eq,
                  ← hact_mul _ (hinvG g hg) g hg y (hMsub y hyM), hinv_left g hg,
                  hact_e y (hMsub y hyM)]
            simp at hyO
            exact hyO hy_in
        have hdvd' : G.length ∣ M'.length :=
          ih M' hM'_len (hMnd.filter _) (fun y hy => hMsub y (List.mem_filter.mp hy).1) hM'_closed
        rcases hdvd' with ⟨q, hq⟩
        refine ⟨q + 1, ?_⟩
        rw [hlen_eq, hq, Nat.mul_add, Nat.mul_one]
  exact hpeel X.length X (Nat.le_refl _) hXnd (fun _ hx => hx) hclosed

-- ============================================================================
-- Main Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_468894.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    refine ⟨qNorm_mul D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [qMul_conj D u, hu]
    · intro hlt u
      exact unit_class_lt_neg4 hD hlt u
    · intro heq u
      subst heq
      exact unit_class_neg4 u
    · intro heq u
      subst heq
      exact unit_class_neg3 u
    · intro N hN u hu hc
      exact serre_rigidity_ge3 hD hN hu hc
    · refine ⟨(-1, 0), ?_, by decide, ?_⟩
      · simp [IsQuadUnit, qNorm]
      · exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
    · intro N hN u v hu hne hfix
      exact gamma1_rigidity_ge4 hD hN hu hne hfix
  · exact gamma1_3_witness_neg3
  · exact reduced_form_bound
  · decide +kernel
  · decide
  · exact universal_cm_E4
  · exact universal_cm_E3
  · intro α β _ _ G e mul inv X act hGnd heG hmulG hinvG hassoc he_left hinv_left hXnd hclosed hact_e hact_mul hfree
    exact free_action_card_dvd G e mul inv X act hGnd heG hmulG hinvG hassoc he_left hinv_left hXnd hclosed hact_e hact_mul hfree
  · decide +kernel

