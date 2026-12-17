import OMAStatements.S_mo_310657

open OMA.S_mo_310657

private lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by
      have := Int.add_le_add_right hx (-x)
      have hl : x + -x = 0 := by ring
      have hr : 0 + -x = -x := by ring
      rw [hl, hr] at this; exact this
    have heq : x * x = (-x) * (-x) := by ring
    rw [heq]
    exact Int.mul_nonneg hnx hnx

private lemma int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hx <;> exact hx

private lemma le_zero_of_add_eq_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha_le : a ≤ 0 := by
    have h1 := Int.add_le_add_left hb a
    have hl : a + 0 = a := by ring
    rw [hl, h] at h1; exact h1
  have hb_le : b ≤ 0 := by
    have h1 := Int.add_le_add_right ha b
    have hl : 0 + b = b := by ring
    rw [hl, h] at h1; exact h1
  exact ⟨Int.le_antisymm ha_le ha, Int.le_antisymm hb_le hb⟩

private lemma m71_symm (i j : Idx6) : M71 i j = M71 j i := by
  cases i <;> cases j <;> rfl

private lemma quad71_posdef (x : Vec6) :
    quad71 x =
      x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 +
      x.2.2.2.1 * x.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1 +
      2 * (x.2.2.2.2.2 * x.2.2.2.2.2) +
      3 * ((x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) *
           (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2)) ∧
    0 ≤ quad71 x ∧
    (quad71 x = 0 ↔ x = (0, 0, 0, 0, 0, 0)) := by
  rcases x with ⟨x1, x2, x3, x4, x5, x6⟩
  have hform :
      quad71 (x1, x2, x3, x4, x5, x6) =
      x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + 2 * (x6 * x6) +
      3 * ((x1 + x2 + x3 + x4 + x5 + x6) * (x1 + x2 + x3 + x4 + x5 + x6)) := by
    dsimp [quad71, matVec6, M71, weight71]
    ring
  have h1 := int_sq_nonneg x1
  have h2 := int_sq_nonneg x2
  have h3 := int_sq_nonneg x3
  have h4 := int_sq_nonneg x4
  have h5 := int_sq_nonneg x5
  have h6 : 0 ≤ 2 * (x6 * x6) := Int.mul_nonneg (by decide) (int_sq_nonneg x6)
  have hs : 0 ≤ 3 * ((x1 + x2 + x3 + x4 + x5 + x6) * (x1 + x2 + x3 + x4 + x5 + x6)) :=
    Int.mul_nonneg (by decide) (int_sq_nonneg (x1 + x2 + x3 + x4 + x5 + x6))
  have hnn : 0 ≤ quad71 (x1, x2, x3, x4, x5, x6) := by
    rw [hform]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4) h5) h6) hs
  refine ⟨hform, hnn, ?_⟩
  constructor
  · intro hz
    rw [hform] at hz
    have ⟨hA, _⟩ := le_zero_of_add_eq_zero
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4) h5) h6) hs hz
    have ⟨hB, h6z⟩ := le_zero_of_add_eq_zero
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4) h5) h6 hA
    have ⟨hC, h5z⟩ := le_zero_of_add_eq_zero
      (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4) h5 hB
    have ⟨hD, h4z⟩ := le_zero_of_add_eq_zero
      (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4 hC
    have ⟨hE, h3z⟩ := le_zero_of_add_eq_zero (Int.add_nonneg h1 h2) h3 hD
    have ⟨h1z, h2z⟩ := le_zero_of_add_eq_zero h1 h2 hE
    have hx1 : x1 = 0 := int_sq_eq_zero h1z
    have hx2 : x2 = 0 := int_sq_eq_zero h2z
    have hx3 : x3 = 0 := int_sq_eq_zero h3z
    have hx4 : x4 = 0 := int_sq_eq_zero h4z
    have hx5 : x5 = 0 := int_sq_eq_zero h5z
    have hx6sq : x6 * x6 = 0 := by
      rcases Int.mul_eq_zero.mp h6z with h20 | hsq
      · exact absurd h20 (by decide)
      · exact hsq
    have hx6 : x6 = 0 := int_sq_eq_zero hx6sq
    rw [hx1, hx2, hx3, hx4, hx5, hx6]
  · intro h0
    cases h0
    rfl

private lemma inv_identities :
    (∀ i j : Idx6, mul6 M71 B71 i j = if i == j then 35 else 0) ∧
    (∀ i j : Idx6, mul6 B71 M71 i j = if i == j then 35 else 0) := by
  refine ⟨?_, ?_⟩
  · intro i j; cases i <;> cases j <;> rfl
  · intro i j; cases i <;> cases j <;> rfl

private lemma even_of_two_mul_add_eq_35 (s y6 k : Int) (h : 2 * s + y6 = 35 * k) :
    ∃ t : Int, y6 - 3 * k = 2 * t := by
  refine ⟨16 * k - s, ?_⟩
  have hy6 : y6 = 35 * k - 2 * s := by
    have : y6 = (2 * s + y6) - 2 * s := by ring
    rw [this, h]
  rw [hy6]
  ring

private lemma component_group_iso (y : Vec6) :
    (∃ x : Vec6, matVec6 M71 x = y) ↔ (∃ k : Int, phi71 y = 35 * k) := by
  rcases y with ⟨y1, y2, y3, y4, y5, y6⟩
  constructor
  · rintro ⟨⟨x1, x2, x3, x4, x5, x6⟩, hx⟩
    refine ⟨x1 + x2 + x3 + x4 + x5 + x6, ?_⟩
    rw [← hx]
    dsimp [phi71, matVec6, M71, weight71]
    ring
  · rintro ⟨k, hk⟩
    dsimp [phi71] at hk
    rcases even_of_two_mul_add_eq_35 (y1 + y2 + y3 + y4 + y5) y6 k hk with ⟨t, ht⟩
    refine ⟨(y1 - 3 * k, y2 - 3 * k, y3 - 3 * k, y4 - 3 * k, y5 - 3 * k, t), ?_⟩
    have hy6_eq : y6 = 2 * t + 3 * k := by
      have : y6 = (y6 - 3 * k) + 3 * k := by ring
      rw [this, ht]
    have hsum : y1 + y2 + y3 + y4 + y5 = 16 * k - t := by
      have h2 : 2 * (y1 + y2 + y3 + y4 + y5) = 2 * (16 * k - t) := by
        have : 2 * (y1 + y2 + y3 + y4 + y5) = (2 * (y1 + y2 + y3 + y4 + y5) + y6) - y6 := by ring
        rw [this, hk, hy6_eq]; ring
      have hdiff : 2 * ((y1 + y2 + y3 + y4 + y5) - (16 * k - t)) = 0 := by
        have : 2 * ((y1 + y2 + y3 + y4 + y5) - (16 * k - t)) =
            2 * (y1 + y2 + y3 + y4 + y5) - 2 * (16 * k - t) := by ring
        rw [this, h2]; ring
      rcases Int.mul_eq_zero.mp hdiff with h20 | h0
      · exact absurd h20 (by decide)
      · have : y1 + y2 + y3 + y4 + y5 = ((y1 + y2 + y3 + y4 + y5) - (16 * k - t)) + (16 * k - t) := by ring
        rw [this, h0]; ring
    dsimp [matVec6, M71, weight71]
    have hrow : ∀ z : Int,
        4 * (z - 3 * k) + 3 * (y1 + y2 + y3 + y4 + y5 - z - 4 * (3 * k)) + 3 * t = z := by
      intro z
      rw [hsum]
      ring
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact Eq.trans (by ring) (hrow y1)
    · exact Eq.trans (by ring) (hrow y2)
    · exact Eq.trans (by ring) (hrow y3)
    · exact Eq.trans (by ring) (hrow y4)
    · exact Eq.trans (by ring) (hrow y5)
    · rw [hy6_eq]
      have : 3 * (y1 - 3 * k) + 3 * (y2 - 3 * k) + 3 * (y3 - 3 * k) +
          3 * (y4 - 3 * k) + 3 * (y5 - 3 * k) + 5 * t =
          3 * (y1 + y2 + y3 + y4 + y5) - 45 * k + 5 * t := by ring
      rw [this, hsum]; ring

private lemma get6_matVec6 (i : Idx6) (v : Vec6) :
    get6 (matVec6 M71 v) i =
      M71 i .i1 * get6 v .i1 + M71 i .i2 * get6 v .i2 + M71 i .i3 * get6 v .i3 +
      M71 i .i4 * get6 v .i4 + M71 i .i5 * get6 v .i5 + M71 i .i6 * get6 v .i6 := by
  cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_310657.main :=
  ⟨⟨rfl, rfl, rfl⟩, m71_symm, quad71_posdef, inv_identities,
   ⟨rfl, component_group_iso⟩, get6_matVec6⟩
