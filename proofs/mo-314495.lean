import OMAStatements.S_mo_314495

namespace OMA.S_mo_314495

/-- A function of a coordinate rank, normalized to the interval `[0, 1]`. -/
noncomputable def rankProfile (r : ℝ) : ℝ :=
  r ^ 2 / 2 - 1 / 9 - 3 / 2 * (max (r - 2 / 3) 0) ^ 2

private noncomputable def penalty (s z : ℝ) : ℝ := (max (z - 2 * s / 3) 0) ^ 2

private lemma penalty_nonneg (s z : ℝ) : 0 ≤ penalty s z :=
  sq_nonneg _

-- The distance term pays for the excess when one of the three coordinates is negative.
private lemma sum_bound_sorted (s z1 z2 z3 b1 b2 b3 : ℝ)
    (hz : z1 + z2 + z3 = s) (hb : b1 + b2 + b3 = s) (hb3 : 0 ≤ b3)
    (h21 : z2 ≤ z1) (h32 : z3 ≤ z2) :
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2 - 3 * (penalty s z1 + penalty s z2 + penalty s z3)
      ≤ 2 * s ^ 2 / 3 + 2 * ((z1 - b1) ^ 2 + (z2 - b2) ^ 2 + (z3 - b3) ^ 2) := by
  have hp1 := penalty_nonneg s z1
  have hp2 := penalty_nonneg s z2
  have hp3 := penalty_nonneg s z3
  have hdist : 0 ≤ (z1 - b1) ^ 2 + (z2 - b2) ^ 2 + (z3 - b3) ^ 2 := by positivity
  have hsum23 : z2 + z3 = s - z1 := by linarith
  have hsum2 : z2 = s - z3 - z1 := by linarith
  have hpHigh (hh : 2 * s / 3 ≤ z1) : penalty s z1 = (z1 - 2 * s / 3) ^ 2 := by
    unfold penalty
    rw [max_eq_left (sub_nonneg.mpr hh)]
  by_cases hn : 0 ≤ z3
  · have hz2 : 0 ≤ z2 := hn.trans h32
    have hz1 : 0 ≤ z1 := hz2.trans h21
    by_cases hh : z1 ≤ 2 * s / 3
    · have hfirst := mul_nonneg hz1 (sub_nonneg.mpr hh)
      have hsecond := mul_nonneg hz2 (sub_nonneg.mpr (h21.trans hh))
      have hthird := mul_nonneg hn (sub_nonneg.mpr (h32.trans (h21.trans hh)))
      have hlinear : z1 * (2 * s / 3) + z2 * (2 * s / 3) + z3 * (2 * s / 3)
          = 2 * s ^ 2 / 3 := by
        calc
          _ = (z1 + z2 + z3) * (2 * s / 3) := by ring
          _ = _ := by rw [hz]; ring
      nlinarith only [hfirst, hsecond, hthird, hlinear, hp1, hp2, hp3, hdist]
    · have hpair : z2 ^ 2 + z3 ^ 2 ≤ (s - z1) ^ 2 := by
        rw [← hsum23]
        nlinarith only [mul_nonneg hz2 hn]
      nlinarith only [hpair, hpHigh (le_of_not_ge hh), hp2, hp3, hdist,
        sq_nonneg (s - z1)]
  · have hdiff : (z1 - b1) + (z2 - b2) = b3 - z3 := by linarith
    have hpair_dist : (b3 - z3) ^ 2 ≤ 2 * ((z1 - b1) ^ 2 + (z2 - b2) ^ 2) := by
      rw [← hdiff]
      nlinarith only [sq_nonneg ((z1 - b1) - (z2 - b2))]
    have hlast_dist : z3 ^ 2 ≤ (b3 - z3) ^ 2 := by
      nlinarith only [sq_nonneg b3, mul_nonneg hb3 (neg_nonneg.mpr (le_of_not_ge hn))]
    have hfull_dist : 3 * z3 ^ 2 ≤
        2 * ((z1 - b1) ^ 2 + (z2 - b2) ^ 2 + (z3 - b3) ^ 2) := by
      nlinarith only [hpair_dist, hlast_dist]
    by_cases hh : z1 ≤ 2 * s / 3
    · have hpair : z1 ^ 2 + z2 ^ 2 ≤ (2 * s / 3) ^ 2 + (s / 3 - z3) ^ 2 := by
        have hprod := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (h21.trans hh))
        rw [hsum2] at hprod ⊢
        nlinarith only [hprod]
      nlinarith only [hpair, hp1, hp2, hp3, hfull_dist, sq_nonneg (z3 + s / 3)]
    · have hmain : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 - 3 * penalty s z1
          ≤ 2 * s ^ 2 / 3 + 3 * z3 ^ 2 := by
        rw [hpHigh (le_of_not_ge hh), hsum2]
        nlinarith only [sq_nonneg (z1 - (s + z3))]
      nlinarith only [hmain, hp2, hp3, hfull_dist]

private lemma sum_bound (s z1 z2 z3 b1 b2 b3 : ℝ)
    (hz : z1 + z2 + z3 = s) (hb : b1 + b2 + b3 = s)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) :
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2 - 3 * (penalty s z1 + penalty s z2 + penalty s z3)
      ≤ 2 * s ^ 2 / 3 + 2 * ((z1 - b1) ^ 2 + (z2 - b2) ^ 2 + (z3 - b3) ^ 2) := by
  rcases le_total z2 z1 with h21 | h12
  · rcases le_total z3 z2 with h32 | h23
    · exact sum_bound_sorted s z1 z2 z3 b1 b2 b3 hz hb hb3 h21 h32
    · rcases le_total z3 z1 with h31 | h13
      · convert sum_bound_sorted s z1 z3 z2 b1 b3 b2 (by linarith) (by linarith) hb2 h31 h23 using 1 <;> ring
      · convert sum_bound_sorted s z3 z1 z2 b3 b1 b2 (by linarith) (by linarith) hb2 h13 h21 using 1 <;> ring
  · rcases le_total z3 z1 with h31 | h13
    · convert sum_bound_sorted s z2 z1 z3 b2 b1 b3 (by linarith) (by linarith) hb3 h12 h31 using 1 <;> ring
    · rcases le_total z3 z2 with h32 | h23
      · convert sum_bound_sorted s z2 z3 z1 b2 b3 b1 (by linarith) (by linarith) hb1 h32 h13 using 1 <;> ring
      · convert sum_bound_sorted s z3 z2 z1 b3 b2 b1 (by linarith) (by linarith) hb1 h23 h12 using 1 <;> ring

/-- The pointwise loss bound for three orders with no comparable pair. -/
theorem antichain_pointwise (a1 a2 a3 b1 b2 b3 : ℝ)
    (_ha1 : 0 ≤ a1) (_ha2 : 0 ≤ a2) (_ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hsum : a1 + a2 + a3 + (b1 + b2 + b3) = 1) :
    rankProfile (a2 + a3 + b1) + rankProfile (a1 + a3 + b2) + rankProfile (a1 + a2 + b3)
      ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  let t := (a1 + a2 + a3) / 3
  let s := 1 - (a1 + a2 + a3)
  let z1 := b1 - (a1 - t)
  let z2 := b2 - (a2 - t)
  let z3 := b3 - (a3 - t)
  have hb : b1 + b2 + b3 = s := by dsimp [s]; linarith
  have hz : z1 + z2 + z3 = s := by dsimp [z1, z2, z3, t, s]; linarith
  have hr1 : a2 + a3 + b1 = 2 * t + z1 := by dsimp [t, z1]; ring
  have hr2 : a1 + a3 + b2 = 2 * t + z2 := by dsimp [t, z2]; ring
  have hr3 : a1 + a2 + b3 = 2 * t + z3 := by dsimp [t, z3]; ring
  have hshift (z : ℝ) : 2 * t + z - 2 / 3 = z - 2 * s / 3 := by
    dsimp [t, s]
    ring
  have hnorm : (2 * t + z1) ^ 2 + (2 * t + z2) ^ 2 + (2 * t + z3) ^ 2 =
      12 * t ^ 2 + 4 * t * s + (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by
    calc
      _ = 12 * t ^ 2 + 4 * t * (z1 + z2 + z3) + (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by ring
      _ = _ := by rw [hz]
  have hdist : (z1 - b1) ^ 2 + (z2 - b2) ^ 2 + (z3 - b3) ^ 2 =
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 - 3 * t ^ 2 := by
    dsimp [z1, z2, z3, t]
    ring
  have hbase : 6 * t ^ 2 + 2 * t * s - 1 / 3 = 3 * t ^ 2 - s ^ 2 / 3 := by
    dsimp [t, s]
    ring
  have hbound := sum_bound s z1 z2 z3 b1 b2 b3 hz hb hb1 hb2 hb3
  unfold rankProfile
  rw [hr1, hr2, hr3, hshift z1, hshift z2, hshift z3]
  unfold penalty at hbound
  linarith only [hbound, hnorm, hdist, hbase]

private lemma profile_low {r : ℝ} (h : r ≤ 2 / 3) :
    rankProfile r = r ^ 2 / 2 - 1 / 9 := by
  unfold rankProfile
  rw [max_eq_right (sub_nonpos.mpr h)]
  ring

private lemma profile_high {r : ℝ} (h : 2 / 3 ≤ r) :
    rankProfile r = 2 / 9 - (1 - r) ^ 2 := by
  unfold rankProfile
  rw [max_eq_left (sub_nonneg.mpr h)]
  ring

private lemma profile_increase_upper (r y : ℝ) (hy : 0 ≤ y) :
    rankProfile r - rankProfile (r - y) ≤ r * y - y ^ 2 / 2 := by
  have h : max (r - y - 2 / 3) 0 ≤ max (r - 2 / 3) 0 :=
    max_le_max_right 0 (by linarith)
  have hs := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (le_max_right (r - 2 / 3) 0) (le_max_right (r - y - 2 / 3) 0))
  unfold rankProfile
  nlinarith only [hs]

private lemma profile_increase_max (m e : ℝ) (hm : 0 ≤ m) (he : 0 ≤ e)
    (haverage : (1 - e) / 3 ≤ m) (hunit : m + e ≤ 1) :
    e * min (1 - m) (1 / 3) ≤ rankProfile (m + e) - rankProfile m := by
  by_cases hh : 2 / 3 ≤ m
  · rw [min_eq_left (by linarith : 1 - m ≤ 1 / 3), profile_high hh,
      profile_high (by linarith : 2 / 3 ≤ m + e)]
    nlinarith only [mul_nonneg he (sub_nonneg.mpr hunit)]
  · have hmLow : m ≤ 2 / 3 := le_of_not_ge hh
    rw [min_eq_right (by linarith : 1 / 3 ≤ 1 - m), profile_low hmLow]
    by_cases hy : m + e ≤ 2 / 3
    · rw [profile_low hy]
      nlinarith only [mul_nonneg he (show 0 ≤ m + e / 2 - 1 / 3 by linarith)]
    · rw [profile_high (le_of_not_ge hy)]
      nlinarith only [mul_nonneg (show 0 ≤ m + e - 2 / 3 by linarith)
        (sub_nonneg.mpr hunit), mul_nonneg hm (sub_nonneg.mpr hmLow)]

-- Once wins-all and loses-all mass have been made disjoint, move the remaining
-- mass to pair types and use the antichain bound.
private lemma pointwise_sorted_disjoint (a1 a2 a3 b1 b2 b3 t e r1 r2 r3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (h : a1 + a2 + a3 + (b1 + b2 + b3) + t + e = 1)
    (hr1 : r1 = a2 + a3 + b1 + t) (hr2 : r2 = a1 + a3 + b2 + t)
    (hr3 : r3 = a1 + a2 + b3 + t) (h21 : r2 ≤ r1) (h31 : r3 ≤ r1)
    (hzero : t = 0 ∨ e = 0) :
    rankProfile r1 + rankProfile r2 + rankProfile r3 ≤
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + 2 * t * (a1 + a2 + a3) + t ^ 2 +
        (t - e) * min (1 - r1) (1 / 3) := by
  rcases hzero with rfl | rfl
  · have hincr := profile_increase_max r1 e (by linarith) he (by linarith) (by linarith)
    have hbound := antichain_pointwise a1 a2 a3 (b1 + e) b2 b3 ha1 ha2 ha3
      (add_nonneg hb1 he) hb2 hb3 (by linarith)
    rw [show a2 + a3 + (b1 + e) = r1 + e by linarith,
      show a1 + a3 + b2 = r2 by linarith, show a1 + a2 + b3 = r3 by linarith] at hbound
    nlinarith only [hincr, hbound]
  · have hsumrank : r1 + r2 + r3 = 1 + (a1 + a2 + a3) + 2 * t := by linarith
    have hts := mul_nonneg ht (add_nonneg (add_nonneg ha1 ha2) ha3)
    by_cases hh : 2 / 3 ≤ r1
    · rw [min_eq_left (by linarith : 1 - r1 ≤ 1 / 3)]
      have hbound := antichain_pointwise a1 a2 a3 (b1 + t) b2 b3 ha1 ha2 ha3
        (add_nonneg hb1 ht) hb2 hb3 (by linarith)
      rw [show a2 + a3 + (b1 + t) = r1 by linarith,
        show a1 + a3 + b2 = r2 - t by linarith,
        show a1 + a2 + b3 = r3 - t by linarith] at hbound
      have hscaled : t * (r2 + r3) = t * (1 + (a1 + a2 + a3) + 2 * t - r1) := by
        rw [show r2 + r3 = 1 + (a1 + a2 + a3) + 2 * t - r1 by linarith]
      nlinarith only [hbound, profile_increase_upper r2 t ht, profile_increase_upper r3 t ht,
        hscaled, hts]
    · rw [min_eq_right (by linarith : 1 / 3 ≤ 1 - r1)]
      have ht3 : 0 ≤ t / 3 := by positivity
      have hbound := antichain_pointwise (a1 + t / 3) (a2 + t / 3) (a3 + t / 3) b1 b2 b3
        (add_nonneg ha1 ht3) (add_nonneg ha2 ht3) (add_nonneg ha3 ht3) hb1 hb2 hb3 (by linarith)
      rw [show a2 + t / 3 + (a3 + t / 3) + b1 = r1 - t / 3 by linarith,
        show a1 + t / 3 + (a3 + t / 3) + b2 = r2 - t / 3 by linarith,
        show a1 + t / 3 + (a2 + t / 3) + b3 = r3 - t / 3 by linarith] at hbound
      have hscaled : (t / 3) * (r1 + r2 + r3) =
          (t / 3) * (1 + (a1 + a2 + a3) + 2 * t) := by rw [hsumrank]
      nlinarith only [hbound, profile_increase_upper r1 (t / 3) ht3,
        profile_increase_upper r2 (t / 3) ht3, profile_increase_upper r3 (t / 3) ht3,
        hscaled, hts, sq_nonneg t]

private lemma pointwise_sorted (a1 a2 a3 b1 b2 b3 t e r1 r2 r3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (h : a1 + a2 + a3 + (b1 + b2 + b3) + t + e = 1)
    (hr1 : r1 = a2 + a3 + b1 + t) (hr2 : r2 = a1 + a3 + b2 + t)
    (hr3 : r3 = a1 + a2 + b3 + t) (h21 : r2 ≤ r1) (h31 : r3 ≤ r1) :
    rankProfile r1 + rankProfile r2 + rankProfile r3 ≤
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + 2 * t * (a1 + a2 + a3) + t ^ 2 +
        (t - e) * min (1 - r1) (1 / 3) := by
  let x := min t e
  have hx : 0 ≤ x := le_min ht he
  have hxt : x ≤ t := min_le_left _ _
  have hxe : x ≤ e := min_le_right _ _
  have hx3 : 0 ≤ x / 3 := by positivity
  have hzero : t - x = 0 ∨ e - x = 0 := by
    rcases le_total t e with hte | het
    · left
      simp [x, min_eq_left hte]
    · right
      simp [x, min_eq_right het]
  have hbound := pointwise_sorted_disjoint
    (a1 + x / 3) (a2 + x / 3) (a3 + x / 3) (b1 + x / 3) (b2 + x / 3) (b3 + x / 3)
    (t - x) (e - x) r1 r2 r3 (add_nonneg ha1 hx3) (add_nonneg ha2 hx3)
    (add_nonneg ha3 hx3) (add_nonneg hb1 hx3) (add_nonneg hb2 hx3) (add_nonneg hb3 hx3)
    (sub_nonneg.mpr hxt) (sub_nonneg.mpr hxe) (by linarith) (by linarith)
    (by linarith) (by linarith) h21 h31 hzero
  nlinarith only [hbound, mul_nonneg hx (add_nonneg (add_nonneg ha1 ha2) ha3), sq_nonneg x]

/-- The pointwise loss bound, including the two types from comparable pairs. -/
theorem pointwise_bound (a1 a2 a3 b1 b2 b3 t e r1 r2 r3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (h : a1 + a2 + a3 + (b1 + b2 + b3) + t + e = 1)
    (hr1 : r1 = a2 + a3 + b1 + t) (hr2 : r2 = a1 + a3 + b2 + t)
    (hr3 : r3 = a1 + a2 + b3 + t) :
    rankProfile r1 + rankProfile r2 + rankProfile r3 ≤
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + 2 * t * (a1 + a2 + a3) + t ^ 2 +
        (t - e) * min (1 - max r1 (max r2 r3)) (1 / 3) := by
  rcases le_total r2 r1 with h21 | h12
  · rcases le_total r3 r1 with h31 | h13
    · rw [max_eq_left (max_le h21 h31)]
      exact pointwise_sorted a1 a2 a3 b1 b2 b3 t e r1 r2 r3
        ha1 ha2 ha3 hb1 hb2 hb3 ht he h hr1 hr2 hr3 h21 h31
    · have h23 := h21.trans h13
      rw [max_eq_right h23, max_eq_right h13]
      convert pointwise_sorted a3 a1 a2 b3 b1 b2 t e r3 r1 r2
        ha3 ha1 ha2 hb3 hb1 hb2 ht he (by linarith) hr3 (by linarith) (by linarith) h13 h23 using 1 <;> ring
  · rcases le_total r3 r2 with h32 | h23
    · rw [max_eq_left h32, max_eq_right h12]
      convert pointwise_sorted a2 a1 a3 b2 b1 b3 t e r2 r1 r3
        ha2 ha1 ha3 hb2 hb1 hb3 ht he (by linarith) hr2 hr1 (by linarith) h12 h32 using 1 <;> ring
    · have h13 := h12.trans h23
      rw [max_eq_right h23, max_eq_right h13]
      convert pointwise_sorted a3 a1 a2 b3 b1 b2 t e r3 r1 r2
        ha3 ha1 ha2 hb3 hb1 hb2 ht he (by linarith) hr3 (by linarith) (by linarith) h13 h23 using 1 <;> ring

end OMA.S_mo_314495

namespace OMA.S_mo_314495

open scoped BigOperators Classical

private noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

private lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

private lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

private lemma sum_ind {α : Type*} [Fintype α] (p : α → Prop) :
    (∑ x, ind (p x)) = ((Finset.univ.filter p).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp [ind]

private noncomputable def phi (r : ℝ) : ℝ :=
  r ^ 2 / 2 - 1 / 9 - 3 / 2 * (max (r - 2 / 3) 0) ^ 2

private lemma prefix_cubes (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, (f (k+1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_rank_squares (n : ℕ) :
    6 * (∑ k ∈ Finset.range n, (k : ℝ)^2) =
      (n : ℝ) * ((n : ℝ)-1) * (2*(n : ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma sum_phi (n : ℕ) (hn : 0 < n) :
    (n : ℝ)/27 - 1/4 ≤ ∑ i : Fin n, phi ((i.val : ℝ)/(n : ℝ)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  let u : ℕ → ℝ := fun k => max ((k : ℝ)/(n : ℝ) - 2/3) 0
  have hu (k : ℕ) : 0 ≤ u k := le_max_right _ _
  have hstep (k : ℕ) :
      u k ^ 2 ≤ (n : ℝ)/3 * (u (k+1)^3-u k^3) := by
    by_cases hk : 0 ≤ (k : ℝ)/(n : ℝ)-2/3
    · have he : u (k+1) = u k + 1/(n : ℝ) := by
        unfold u
        rw [Nat.cast_add, Nat.cast_one, add_div, max_eq_left hk, max_eq_left (by linarith [one_div_pos.mpr hN] : 0 ≤ (k : ℝ)/(n : ℝ) + 1/(n : ℝ) - 2/3)]
        ring
      rw [he]
      have hh : (n : ℝ) * (1/(n : ℝ)) = 1 := by field_simp
      nlinarith [sq_nonneg (u k), mul_nonneg (hu k) (sq_nonneg (1/(n : ℝ))),
        pow_nonneg (le_of_lt (one_div_pos.mpr hN)) 3,
        mul_nonneg (le_of_lt hN) (mul_nonneg (hu k) (sq_nonneg (1/(n : ℝ)))),
        mul_nonneg (le_of_lt hN) (pow_nonneg (le_of_lt (one_div_pos.mpr hN)) 3),
        congrArg (fun z : ℝ => z * u k ^ 2) hh]
    · have hz : u k = 0 := max_eq_right (le_of_lt (lt_of_not_ge hk))
      rw [hz]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero]
      positivity
  have htail : (∑ k ∈ Finset.range n, u k ^ 2) ≤ (n : ℝ)/81 := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, (n : ℝ)/3*(u (k+1)^3-u k^3) :=
        Finset.sum_le_sum (fun k _ => hstep k)
      _ = (n : ℝ)/81 := by
        rw [← Finset.mul_sum, prefix_cubes n (fun k => u k ^ 3)]
        have hzero : u 0 = 0 := by norm_num [u]
        have hend : u n = 1/3 := by
          dsimp [u]
          rw [div_self (ne_of_gt hN)]
          norm_num
        rw [hzero, hend]
        ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => phi ((k : ℝ)/(n : ℝ)))]
  change (n : ℝ)/27-1/4 ≤
    ∑ k ∈ Finset.range n, (((k : ℝ)/(n : ℝ))^2/2 - 1/9 - 3/2*u k^2)
  simp_rw [div_pow, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsq := sum_rank_squares n
  have hfull : (n : ℝ)/3-1/2 ≤ (∑ k ∈ Finset.range n, (k : ℝ)^2)/(n : ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hN)).2
    nlinarith
  linarith

private def beats {k n : ℕ} (s : Orders k n) (i : Fin k) (x y : Fin n) : Prop :=
  s i y < s i x

private noncomputable def mass {n : ℕ} (p : Fin n → Prop) : ℝ :=
  (∑ y, ind (p y)) / n

private lemma mass_nonneg {n : ℕ} (p : Fin n → Prop) : 0 ≤ mass p :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

private def winProfile {n : ℕ} (s : Orders 3 n) (x y : Fin n)
    (p q r : Prop) : Prop :=
  (beats s 0 x y ↔ p) ∧ (beats s 1 x y ↔ q) ∧ (beats s 2 x y ↔ r)

private noncomputable def rankN {k n : ℕ} (s : Orders k n) (i : Fin k) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y => beats s i x y).card

private lemma rank_lt {k n : ℕ} (s : Orders k n) (i : Fin k) {x y : Fin n}
    (h : s i x < s i y) : rankN s i x < rankN s i y := by
  classical
  unfold rankN
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans h⟩
  · intro he
    have hx : x ∈ Finset.univ.filter (fun z => beats s i y z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hn : x ∉ Finset.univ.filter (fun z => beats s i x z) :=
      fun hh => (lt_irrefl _) (Finset.mem_filter.mp hh).2
    exact hn (he ▸ hx)

private lemma rank_bound {k n : ℕ} (s : Orders k n) (i : Fin k) (x : Fin n) :
    rankN s i x < n := by
  classical
  have h : (Finset.univ.filter (fun z => beats s i x z)) ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro he
    have hx : x ∈ Finset.univ.filter (fun z => beats s i x z) := by rw [he]; exact Finset.mem_univ x
    exact (lt_irrefl _) (Finset.mem_filter.mp hx).2
  simpa only [rankN, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card h

private noncomputable def rank {n : ℕ} (s : Orders 3 n) (i : Fin 3) (x : Fin n) : ℝ :=
  mass (beats s i x)

private lemma rank_eq {n : ℕ} (s : Orders 3 n) (i : Fin 3) (x : Fin n) :
    rank s i x = (rankN s i x : ℝ) / n := by
  simp [rank, mass, rankN, sum_ind]

private noncomputable def rankPerm {k n : ℕ} (s : Orders k n) (hs : valid s)
    (i : Fin k) : Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun x => ⟨rankN s i x, rank_bound s i x⟩
  have hf : Function.Injective f := by
    intro x y h
    have hv : rankN s i x = rankN s i y := congrArg Fin.val h
    rcases lt_trichotomy (s i x) (s i y) with hlt | he | hgt
    · exact ((rank_lt s i hlt).ne hv).elim
    · exact hs i he
    · exact ((rank_lt s i hgt).ne hv.symm).elim
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

private noncomputable def correction {n : ℕ} (s : Orders 3 n) (x : Fin n) : ℝ :=
  min (1 - max (rank s 0 x) (max (rank s 1 x) (rank s 2 x))) (1/3)

private def dominated {n : ℕ} (s : Orders 3 n) (x y : Fin n) : Prop :=
  beats s 0 x y ∧ beats s 1 x y ∧ beats s 2 x y

private def noneBeaten {n : ℕ} (s : Orders 3 n) (x y : Fin n) : Prop :=
  ¬beats s 0 x y ∧ ¬beats s 1 x y ∧ ¬beats s 2 x y

private noncomputable def pairMass {n : ℕ} (s : Orders 3 n) (x : Fin n)
    (i j : Fin 3) : ℝ :=
  mass (fun y => beats s i x y ∧ beats s j x y)

private noncomputable def loss {n : ℕ} (s : Orders 3 n) (x : Fin n) : ℝ :=
  pairMass s x 0 1 ^ 2 + pairMass s x 0 2 ^ 2 + pairMass s x 1 2 ^ 2 -
  2 * mass (dominated s x) ^ 2

private lemma correction_nonneg {n : ℕ} (s : Orders 3 n) (x : Fin n) :
    0 ≤ correction s x := by
  have h (i : Fin 3) : rank s i x ≤ 1 := by
    rw [rank_eq, div_le_iff₀ (by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt x.isLt))]
    simpa using (show (rankN s i x : ℝ) ≤ n by exact_mod_cast (rank_bound s i x).le)
  dsimp [correction]
  exact le_min (sub_nonneg.mpr (max_le (h 0) (max_le (h 1) (h 2)))) (by norm_num)

private lemma correction_le_of_dom {n : ℕ} (s : Orders 3 n) (x y : Fin n)
    (h : dominated s x y) : correction s x ≤ correction s y := by
  have hi (i : Fin 3) : rank s i y ≤ rank s i x := by
    have hb : beats s i x y := by
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rw [rank_eq, rank_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (rank_lt s i hb).le) (Nat.cast_nonneg _)
  unfold correction
  exact min_le_min (sub_le_sub_left (max_le_max (hi 0) (max_le_max (hi 1) (hi 2))) _) le_rfl

private lemma sum_correction {n : ℕ} (s : Orders 3 n) :
    (∑ x, (mass (dominated s x) - mass (noneBeaten s x)) * correction s x) ≤ 0 := by
  unfold mass
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hfactor (p : Fin n → Fin n → Prop) :
      (∑ x, (∑ y, ind (p x y))/(n : ℝ)*correction s x) =
        (∑ x, ∑ y, ind (p x y)*correction s x)/(n : ℝ) := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  simp_rw [hfactor]
  conv_lhs =>
    congr
    · skip
    · rw [Finset.sum_comm]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonpos
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonpos
  intro y _
  by_cases h : dominated s x y
  · have hn : noneBeaten s y x :=
      ⟨not_lt_of_gt h.1, not_lt_of_gt h.2.1, not_lt_of_gt h.2.2⟩
    simpa [ind, h, hn] using correction_le_of_dom s x y h
  · simp [ind, h]
    split <;> simp [correction_nonneg]

private lemma classify_beats (p q r : Prop) :
    ind (¬p ∧ q ∧ r) + ind (p ∧ ¬q ∧ r) + ind (p ∧ q ∧ ¬r) +
      ind (p ∧ ¬q ∧ ¬r) + ind (¬p ∧ q ∧ ¬r) + ind (¬p ∧ ¬q ∧ r) +
      ind (p ∧ q ∧ r) + ind (¬p ∧ ¬q ∧ ¬r) = 1 ∧
    ind p = ind (p ∧ ¬q ∧ r) + ind (p ∧ q ∧ ¬r) + ind (p ∧ ¬q ∧ ¬r) + ind (p ∧ q ∧ r) ∧
    ind q = ind (¬p ∧ q ∧ r) + ind (p ∧ q ∧ ¬r) + ind (¬p ∧ q ∧ ¬r) + ind (p ∧ q ∧ r) ∧
    ind r = ind (¬p ∧ q ∧ r) + ind (p ∧ ¬q ∧ r) + ind (¬p ∧ ¬q ∧ r) + ind (p ∧ q ∧ r) ∧
    ind (q ∧ r) = ind (¬p ∧ q ∧ r) + ind (p ∧ q ∧ r) ∧
    ind (p ∧ r) = ind (p ∧ ¬q ∧ r) + ind (p ∧ q ∧ r) ∧
    ind (p ∧ q) = ind (p ∧ q ∧ ¬r) + ind (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> norm_num [ind, hp, hq, hr]

private lemma point_loss {n : ℕ} (s : Orders 3 n) (x : Fin n) :
    phi (rank s 0 x) + phi (rank s 1 x) + phi (rank s 2 x) ≤
      loss s x + (mass (dominated s x) - mass (noneBeaten s x)) * correction s x := by
  let p := beats s 0 x
  let q := beats s 1 x
  let r := beats s 2 x
  let a1 := mass (fun y => ¬p y ∧ q y ∧ r y)
  let a2 := mass (fun y => p y ∧ ¬q y ∧ r y)
  let a3 := mass (fun y => p y ∧ q y ∧ ¬r y)
  let b1 := mass (fun y => p y ∧ ¬q y ∧ ¬r y)
  let b2 := mass (fun y => ¬p y ∧ q y ∧ ¬r y)
  let b3 := mass (fun y => ¬p y ∧ ¬q y ∧ r y)
  let t := mass (dominated s x)
  let e := mass (noneBeaten s x)
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  have hpartial :
      a1 + a2 + a3 + b1 + b2 + b3 + t + e = 1 := by
    dsimp [a1, a2, a3, b1, b2, b3, t, e, dominated, noneBeaten, p, q, r, mass]
    simp_rw [← add_div, ← Finset.sum_add_distrib]
    simp_rw [(classify_beats (beats s 0 x _) (beats s 1 x _) (beats s 2 x _)).1]
    simp [ne_of_gt hN]
  have h0 : rank s 0 x = a2 + a3 + b1 + t := by
    simp only [rank, a2, a3, b1, t, dominated, mass, p, q, r, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact (classify_beats _ _ _).2.1
  have h1 : rank s 1 x = a1 + a3 + b2 + t := by
    simp only [rank, a1, a3, b2, t, dominated, mass, p, q, r, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact (classify_beats _ _ _).2.2.1
  have h2 : rank s 2 x = a1 + a2 + b3 + t := by
    simp only [rank, a1, a2, b3, t, dominated, mass, p, q, r, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact (classify_beats _ _ _).2.2.2.1
  have ha1 : pairMass s x 1 2 = a1 + t := by
    simp only [pairMass, a1, t, dominated, p, q, r, mass, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact (classify_beats _ _ _).2.2.2.2.1
  have ha2 : pairMass s x 0 2 = a2 + t := by
    simp only [pairMass, a2, t, dominated, p, q, r, mass, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact (classify_beats _ _ _).2.2.2.2.2.1
  have ha3 : pairMass s x 0 1 = a3 + t := by
    simp only [pairMass, a3, t, dominated, p, q, r, mass, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    exact (classify_beats _ _ _).2.2.2.2.2.2
  have hpoint := pointwise_bound a1 a2 a3 b1 b2 b3 t e (rank s 0 x) (rank s 1 x) (rank s 2 x)
    (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) (mass_nonneg _)
    (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) (by linarith only [hpartial]) h0 h1 h2
  unfold phi loss correction
  rw [ha1, ha2, ha3]
  unfold rankProfile at hpoint
  change _ ≤ (a3 + t)^2 + (a2 + t)^2 + (a1 + t)^2 - 2*t^2 + _
  nlinarith only [hpoint]

private lemma sum_loss {n : ℕ} (s : Orders 3 n) (hs : valid s) (hn : 0 < n) :
    (n : ℝ)/9 - 3/4 ≤ ∑ x, loss s x := by
  have hl := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => point_loss s x)
  rw [Finset.sum_add_distrib] at hl
  have hr (i : Fin 3) :
      (n : ℝ)/27 - 1/4 ≤ ∑ x, phi (rank s i x) := by
    have he := Equiv.sum_comp (rankPerm s hs i) (fun y : Fin n => phi ((y.val : ℝ)/(n : ℝ)))
    simp_rw [rank_eq]
    change _ ≤ ∑ x, phi ((((rankPerm s hs i) x).val : ℝ)/(n : ℝ))
    rw [he]
    exact sum_phi n hn
  simp only [Finset.sum_add_distrib] at hl
  linarith only [hl, hr 0, hr 1, hr 2, sum_correction s]

end OMA.S_mo_314495

namespace OMA.S_mo_314495

private lemma construction_valid (n : ℕ) : valid (construction n) := by
  intro i x y h
  have hxlt := x.isLt
  have hylt := y.isLt
  apply Fin.ext
  by_cases hx : x.val % 3 = i.val <;>
    by_cases hy : y.val % 3 = i.val <;>
    simp only [construction, hx, hy, if_true, if_false] at h <;> omega

-- Each entry gives the groups of the three increasing levels and, for each
-- order, the index of the point with the maximum score.
private def pattern : Fin 18 → (Fin 3 → Fin 3) × (Fin 3 → Fin 3) := ![
  (![0, 0, 1], ![1, 2, 0]),
  (![0, 0, 2], ![1, 0, 2]),
  (![0, 1, 0], ![2, 1, 0]),
  (![0, 1, 2], ![0, 1, 2]),
  (![0, 2, 0], ![2, 0, 1]),
  (![0, 2, 1], ![0, 2, 1]),
  (![1, 0, 1], ![1, 2, 0]),
  (![1, 0, 2], ![1, 0, 2]),
  (![1, 1, 0], ![2, 1, 0]),
  (![1, 1, 2], ![0, 1, 2]),
  (![1, 2, 0], ![2, 0, 1]),
  (![1, 2, 1], ![0, 2, 1]),
  (![2, 0, 1], ![1, 2, 0]),
  (![2, 0, 2], ![1, 0, 2]),
  (![2, 1, 0], ![2, 1, 0]),
  (![2, 1, 2], ![0, 1, 2]),
  (![2, 2, 0], ![2, 0, 1]),
  (![2, 2, 1], ![0, 2, 1])]

private def group (k : Fin 18) : Fin 3 → Fin 3 := (pattern k).1

private def topRow (k : Fin 18) : Fin 3 → Fin 3 := (pattern k).2

private def templateScore (k : Fin 18) (i r : Fin 3) : ℤ :=
  if group k r = i then 3 + (r.val : ℤ) else -(r.val : ℤ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma templateScore_le :
    ∀ (k : Fin 18) (i r : Fin 3),
      templateScore k i r ≤ templateScore k i (topRow k i) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma topRow_surj :
    ∀ (k : Fin 18) (r : Fin 3), ∃ i : Fin 3, topRow k i = r := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma group_inj :
    ∀ (k q : Fin 18), (∀ r : Fin 3, group k r = group q r) → k = q := by
  decide

private abbrev LowerLevels (n : ℕ) :=
  ↥((Finset.univ : Finset (Fin (n / 3))).powersetCard 3)

private def level {n : ℕ} (L : LowerLevels n) : Fin 3 ↪o Fin (n / 3) :=
  L.val.orderEmbOfFin (Finset.mem_powersetCard.mp L.property).2

private lemma range_level {n : ℕ} (L : LowerLevels n) :
    Set.range (level L) = (L.val : Set (Fin (n / 3))) :=
  Finset.range_orderEmbOfFin _ _

private def point {n : ℕ} (L : LowerLevels n) (k : Fin 18) (r : Fin 3) : Fin n :=
  ⟨3 * (level L r).val + (group k r).val, by
    have hL := (level L r).isLt
    have hg := (group k r).isLt
    omega⟩

private lemma point_div {n : ℕ} (L : LowerLevels n) (k : Fin 18) (r : Fin 3) :
    (point L k r).val / 3 = (level L r).val := by
  have hg := (group k r).isLt
  change (3 * (level L r).val + (group k r).val) / 3 = (level L r).val
  omega

private lemma point_mod {n : ℕ} (L : LowerLevels n) (k : Fin 18) (r : Fin 3) :
    (point L k r).val % 3 = (group k r).val := by
  have hg := (group k r).isLt
  change (3 * (level L r).val + (group k r).val) % 3 = (group k r).val
  omega

private lemma point_mono {n : ℕ} (L : LowerLevels n) (k : Fin 18) :
    Monotone fun r => (point L k r).val := by
  intro r t h
  rcases lt_or_eq_of_le h with hlt | rfl
  · have hL : (level L r).val < (level L t).val := (level L).strictMono hlt
    have hg := (group k r).isLt
    change 3 * (level L r).val + (group k r).val ≤
      3 * (level L t).val + (group k t).val
    omega
  · exact le_rfl

private lemma construction_point_le {n : ℕ} (L : LowerLevels n) (k : Fin 18)
    (i r : Fin 3) :
    construction n i (point L k r) ≤ construction n i (point L k (topRow k i)) := by
  have h := templateScore_le k i r
  simp only [templateScore] at h
  simp only [construction, point_mod, Fin.val_inj]
  by_cases hr : group k r = i <;>
    by_cases ht : group k (topRow k i) = i <;>
    simp only [hr, ht, if_true, if_false] at h ⊢
  · have hrow : r ≤ topRow k i := by
      change r.val ≤ (topRow k i).val
      omega
    exact add_le_add_right (by exact_mod_cast point_mono L k hrow) _
  · omega
  · omega
  · have hrow : topRow k i ≤ r := by
      change (topRow k i).val ≤ r.val
      omega
    exact neg_le_neg (by exact_mod_cast point_mono L k hrow)

private def anchors {n : ℕ} (L : LowerLevels n) (k : Fin 18) : Fin 3 → Fin n :=
  fun i => point L k (topRow k i)

private lemma anchors_mem_cut {n : ℕ} (L : LowerLevels n) (k : Fin 18) (i : Fin 3) :
    anchors L k i ∈ cut (construction n) (anchors L k) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, fun j => construction_point_le L k j (topRow k i)⟩

-- Equality of cuts first recovers the maximum of each order. The quotients
-- recover the three levels, and the residues recover their group assignment.
private lemma cut_construction_inj {n : ℕ} :
    Function.Injective fun p : LowerLevels n × Fin 18 =>
      cut (construction n) (anchors p.1 p.2) := by
  rintro ⟨L, k⟩ ⟨M, q⟩ hcut
  change cut (construction n) (anchors L k) = cut (construction n) (anchors M q) at hcut
  have hanchors (i : Fin 3) : anchors L k i = anchors M q i := by
    have hleft := anchors_mem_cut L k i
    have hright := anchors_mem_cut M q i
    rw [hcut] at hleft
    rw [← hcut] at hright
    exact construction_valid n i (le_antisymm
      ((Finset.mem_filter.mp hleft).2 i) ((Finset.mem_filter.mp hright).2 i))
  have hlevels (i : Fin 3) : level L (topRow k i) = level M (topRow q i) := by
    apply Fin.ext
    simpa only [anchors, point_div] using
      congrArg (fun x : Fin n => x.val / 3) (hanchors i)
  have hLM : L = M := by
    apply Subtype.ext
    ext x
    change x ∈ (L.val : Set (Fin (n / 3))) ↔ x ∈ (M.val : Set (Fin (n / 3)))
    rw [← range_level L, ← range_level M]
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨i, hi⟩ := topRow_surj k r
      exact ⟨topRow q i, by rw [← hlevels i, hi]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨i, hi⟩ := topRow_surj q r
      exact ⟨topRow k i, by rw [hlevels i, hi]⟩
  subst M
  have hrows (i : Fin 3) : topRow k i = topRow q i :=
    (level L).injective (hlevels i)
  have hkq : k = q := by
    apply group_inj
    intro r
    obtain ⟨i, hi⟩ := topRow_surj k r
    have hqi : topRow q i = r := (hrows i).symm.trans hi
    apply Fin.ext
    simpa only [anchors, point_mod, hi, hqi] using
      congrArg (fun x : Fin n => x.val % 3) (hanchors i)
  exact Prod.ext rfl hkq

/-- The block orders realize at least eighteen different cuts for each triple of levels. -/
theorem lower_count (n : ℕ) :
    valid (construction n) ∧ 18 * (n / 3).choose 3 ≤ count (construction n) := by
  classical
  refine ⟨construction_valid n, ?_⟩
  let cuts : Finset (Finset (Fin n)) := Finset.univ.image (cut (construction n))
  let f : LowerLevels n × Fin 18 → ↥cuts := fun p =>
    ⟨cut (construction n) (anchors p.1 p.2),
      Finset.mem_image.mpr ⟨anchors p.1 p.2, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    cut_construction_inj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, cuts, count, Nat.mul_comm] using hcard

end OMA.S_mo_314495
namespace OMA.S_mo_314495

open scoped BigOperators Classical

private def pivot {k n : ℕ} (s : Orders k n) (p : Fin k → Fin n) : Prop :=
  ∀ i j, s i (p j) ≤ s i (p i)

private def pivotDistinct {n : ℕ} (s : Orders 3 n) (p : Fin 3 → Fin n) : Prop :=
  pivot s p ∧ Function.Injective p

private def tripleProduct (n : ℕ) : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p 0, p 1, p 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a,b,c⟩; rfl

private def relabel {n : ℕ} (e : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3 → Fin n) where
  toFun p := p ∘ e
  invFun p := p ∘ e.symm
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

private def badAt {n : ℕ} (s : Orders 3 n) (p : Fin 3 → Fin n) (i : Fin 3) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧
    (∀ u ≠ i, beats s j (p i) (p u)) ∧ (∀ u ≠ i, beats s k (p i) (p u))

private lemma bad_relabel {n : ℕ} (s : Orders 3 n) (p : Fin 3 → Fin n)
    (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    badAt s (relabel e p) i ↔ badAt s p (e i) := by
  constructor
  · rintro ⟨j,k,hjk,hj,hk⟩
    refine ⟨j,k,hjk,?_,?_⟩
    all_goals
      intro u hu
      have hne : e.symm u ≠ i := by
        intro h
        exact hu (by simpa using congrArg e h)
      first | simpa [relabel] using hj (e.symm u) hne | simpa [relabel] using hk (e.symm u) hne
  · rintro ⟨j,k,hjk,hj,hk⟩
    exact ⟨j,k,hjk,fun u hu => hj (e u) (fun h => hu (e.injective h)),
      fun u hu => hk (e u) (fun h => hu (e.injective h))⟩

private lemma pairs_intersect :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by decide

private lemma bad_unique {n : ℕ} (s : Orders 3 n) (p : Fin 3 → Fin n)
    {i j : Fin 3} (hi : badAt s p i) (hj : badAt s p j) : i = j := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := hi
  obtain ⟨c,d,hcd,hc,hd⟩ := hj
  have hA := ha j (Ne.symm hn)
  have hB := hb j (Ne.symm hn)
  have hC := hc i hn
  have hD := hd i hn
  rcases pairs_intersect a b c d hab hcd with h | h | h | h
  · subst c
    exact lt_asymm hA hC
  · subst d
    exact lt_asymm hA hD
  · subst c
    exact lt_asymm hB hC
  · subst d
    exact lt_asymm hB hD

private lemma pivot_excludes_bad {n : ℕ} (s : Orders 3 n) (p : Fin 3 → Fin n)
    (hp : pivot s p) (i : Fin 3) : ¬badAt s p i := by
  rintro ⟨j,k,hjk,hj,hk⟩
  have same (a : Fin 3) (ha : ∀ u ≠ i, beats s a (p i) (p u)) : a = i := by
    by_contra hne
    exact (not_lt_of_ge (hp a i)) (ha a hne)
  exact hjk ((same j hj).trans (same k hk).symm)

private lemma relabel_unique {n : ℕ} (s : Orders 3 n) (hs : valid s)
    (p : Fin 3 → Fin n) (e f : Equiv.Perm (Fin 3))
    (he : pivotDistinct s (relabel e p)) (hf : pivotDistinct s (relabel f p)) : e = f := by
  have hinj : Function.Injective p := by
    intro i j h
    have h' : relabel e p (e.symm i) = relabel e p (e.symm j) := by simpa [relabel] using h
    exact e.symm.injective (he.2 h')
  apply Equiv.ext
  intro i
  apply hinj
  apply hs i
  have he' := he.1 i (e.symm (f i))
  have hf' := hf.1 i (f.symm (e i))
  simp only [relabel, Equiv.coe_fn_mk, Function.comp_apply, Equiv.apply_symm_apply] at he' hf'
  exact le_antisymm hf' he'

private lemma sum_unique {α : Type*} [Fintype α] (p : α → Prop)
    (h : ∀ x y, p x → p y → x = y) : (∑ x, ind (p x)) ≤ 1 := by
  classical
  rw [sum_ind]
  exact_mod_cast Finset.card_le_one.mpr (fun x hx y hy =>
    h x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)

private lemma triple_budget {n : ℕ} (s : Orders 3 n) (hs : valid s) (p : Fin 3 → Fin n) :
    (∑ e : Equiv.Perm (Fin 3), ind (pivotDistinct s (relabel e p))) +
      (∑ i, ind (badAt s p i)) ≤ 1 := by
  by_cases hb : ∃ i, badAt s p i
  · obtain ⟨i, hi⟩ := hb
    have hz (e : Equiv.Perm (Fin 3)) : ¬pivotDistinct s (relabel e p) := by
      intro he
      exact pivot_excludes_bad s _ he.1 (e.symm i)
        ((bad_relabel s p e (e.symm i)).mpr (by simpa using hi))
    simp only [ind, hz, if_false, Finset.sum_const_zero, zero_add]
    change (∑ i, ind (badAt s p i)) ≤ 1
    exact sum_unique _ (fun _ _ => bad_unique s p)
  · have hz (i : Fin 3) : ¬badAt s p i := fun h => hb ⟨i,h⟩
    simp only [ind, hz, if_false, Finset.sum_const_zero, add_zero]
    change (∑ e, ind (pivotDistinct s (relabel e p))) ≤ 1
    exact sum_unique _ (relabel_unique s hs p)

private lemma dim_pairs (w : Fin 3 → Prop) :
    (∃ j k, j ≠ k ∧ w j ∧ w k) ↔
      (w 0 ∧ w 1) ∨ (w 0 ∧ w 2) ∨ (w 1 ∧ w 2) := by
  constructor
  · rintro ⟨j,k,h,jh,kh⟩
    fin_cases j <;> fin_cases k <;> first | contradiction | tauto
  · rintro (h | h | h)
    · exact ⟨0,1,by decide,h.1,h.2⟩
    · exact ⟨0,2,by decide,h.1,h.2⟩
    · exact ⟨1,2,by decide,h.1,h.2⟩

private lemma indicator_pairs (p q r : Prop) :
    ind ((p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r)) =
      ind (p ∧ q) + ind (p ∧ r) + ind (q ∧ r) - 2 * ind (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> norm_num [ind, hp, hq, hr]

private lemma bad_zero_expr {n : ℕ} (s : Orders 3 n) (x y z : Fin n) :
    ind (badAt s ![x,y,z] 0) =
      ind ((beats s 0 x y ∧ beats s 1 x y) ∧ (beats s 0 x z ∧ beats s 1 x z)) +
      ind ((beats s 0 x y ∧ beats s 2 x y) ∧ (beats s 0 x z ∧ beats s 2 x z)) +
      ind ((beats s 1 x y ∧ beats s 2 x y) ∧ (beats s 1 x z ∧ beats s 2 x z)) -
      2 * ind (dominated s x y ∧ dominated s x z) := by
  let w : Fin 3 → Prop := fun i => beats s i x y ∧ beats s i x z
  have hw (i : Fin 3) : (∀ u : Fin 3, u ≠ 0 → beats s i (![x,y,z] 0) (![x,y,z] u)) ↔ w i := by
    constructor
    · intro h
      exact ⟨h 1 (by decide), h 2 (by decide)⟩
    · intro h u hu
      fin_cases u
      · exact (hu rfl).elim
      · exact h.1
      · exact h.2
  have hb : badAt s ![x,y,z] 0 ↔ (w 0 ∧ w 1) ∨ (w 0 ∧ w 2) ∨ (w 1 ∧ w 2) := by
    unfold badAt
    simp_rw [hw]
    exact dim_pairs w
  rw [show badAt s ![x,y,z] 0 = _ from propext hb, indicator_pairs]
  simp only [w, dominated, and_assoc, and_left_comm]

private lemma sum_square_indicator {n : ℕ} (p : Fin n → Prop) :
    (∑ y, ∑ z, ind (p y ∧ p z)) = (∑ y, ind (p y)) ^ 2 := by
  simp_rw [ind_and, ← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]

private lemma sum_bad_zero {n : ℕ} (s : Orders 3 n) (hn : 0 < n) :
    (∑ p : Fin 3 → Fin n, ind (badAt s p 0)) = (n : ℝ)^2 * ∑ x, loss s x := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [← Equiv.sum_comp (tripleProduct n).symm (fun p => ind (badAt s p 0))]
  simp_rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, ∑ z, ind (badAt s ![x,y,z] 0)) = _
  simp_rw [bad_zero_expr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_square_indicator]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold loss pairMass mass
  field_simp

private lemma sum_bad {n : ℕ} (s : Orders 3 n) (hn : 0 < n) :
    (∑ p : Fin 3 → Fin n, ∑ i, ind (badAt s p i)) =
      3 * (n : ℝ)^2 * ∑ x, loss s x := by
  rw [Finset.sum_comm]
  have hk (i : Fin 3) : (∑ p : Fin 3 → Fin n, ind (badAt s p i)) = (n : ℝ)^2 * ∑ x, loss s x := by
    rw [← Equiv.sum_comp (relabel (Equiv.swap i 0)) (fun p => ind (badAt s p i))]
    simp_rw [bad_relabel, Equiv.swap_apply_left]
    exact sum_bad_zero s hn
  simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_pivots_relabelled {n : ℕ} (s : Orders 3 n) :
    (∑ p : Fin 3 → Fin n, ∑ e : Equiv.Perm (Fin 3),
      ind (pivotDistinct s (relabel e p))) = 6 * ∑ p, ind (pivotDistinct s p) := by
  rw [Finset.sum_comm]
  have h (e : Equiv.Perm (Fin 3)) :
      (∑ p, ind (pivotDistinct s (relabel e p))) = ∑ p, ind (pivotDistinct s p) :=
    Equiv.sum_comp (relabel e) (fun p => ind (pivotDistinct s p))
  simp_rw [h]
  norm_num [Fintype.card_perm]

private lemma pivot_distinct_bound {n : ℕ} (s : Orders 3 n) (hs : valid s) (hn : 0 < n) :
    6 * (∑ p, ind (pivotDistinct s p)) ≤ (n : ℝ)^3 - 3*(n : ℝ)^2 * ∑ x, loss s x := by
  have h := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => triple_budget s hs p)
  rw [Finset.sum_add_distrib, sum_bad s hn, sum_pivots_relabelled] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_one] at h
  linarith

private lemma repeat_indicator {n : ℕ} (s : Orders 3 n) (p : Fin 3 → Fin n) :
    ind (pivot s p) ≤ ind (pivotDistinct s p) +
      (ind (p 0 = p 1) + ind (p 0 = p 2) + ind (p 1 = p 2)) := by
  by_cases hi : Function.Injective p
  · have hn : 0 ≤ ind (p 0 = p 1) + ind (p 0 = p 2) + ind (p 1 = p 2) :=
      add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
    simp only [pivotDistinct, hi, and_true]
    linarith
  · have h : p 0 = p 1 ∨ p 0 = p 2 ∨ p 1 = p 2 := by
      by_contra hh
      push Not at hh
      apply hi
      intro i j hij
      obtain ⟨h01,h02,h12⟩ := hh
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (h01 hij).elim
      | exact (h02 hij).elim
      | exact (h12 hij).elim
      | exact (h01 hij.symm).elim
      | exact (h02 hij.symm).elim
      | exact (h12 hij.symm).elim
    have hp : ind (pivot s p) ≤ 1 := by unfold ind; split <;> norm_num
    have h01 := ind_nonneg (p 0 = p 1)
    have h02 := ind_nonneg (p 0 = p 2)
    have h12 := ind_nonneg (p 1 = p 2)
    have hg := ind_nonneg (pivotDistinct s p)
    rcases h with h | h | h
    · rw [show ind (p 0 = p 1) = 1 by simp [ind, h]]; linarith
    · rw [show ind (p 0 = p 2) = 1 by simp [ind, h]]; linarith
    · rw [show ind (p 1 = p 2) = 1 by simp [ind, h]]; linarith

private lemma sum_delta {α : Type*} [Fintype α] (a : α) : (∑ b, ind (a = b)) = 1 := by
  classical
  simp [ind]

private lemma sum_repeat {n : ℕ} :
    (∑ p : Fin 3 → Fin n, (ind (p 0 = p 1) + ind (p 0 = p 2) + ind (p 1 = p 2))) =
      3 * (n : ℝ)^2 := by
  rw [← Equiv.sum_comp (tripleProduct n).symm (fun p =>
    ind (p 0 = p 1) + ind (p 0 = p 2) + ind (p 1 = p 2))]
  simp_rw [Fintype.sum_prod_type]
  change (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (ind (x = y) + ind (x = z) + ind (y = z))) = _
  simp_rw [Finset.sum_add_distrib, sum_delta, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_one]
  have hd : (∑ x : Fin n, ∑ y : Fin n, ind (x = y)) = (n : ℝ) := by
    simp_rw [sum_delta]
    simp
  rw [hd]
  ring

private lemma feasible_le_pivots {k n : ℕ} (s : Orders k n) :
    count s ≤ (Finset.univ.filter (pivot s)).card + 1 := by
  classical
  let P := Finset.univ.filter (pivot s)
  have hsub : Finset.univ.image (cut s) ⊆ insert ∅ (P.image (cut s)) := by
    intro t ht
    by_cases ht0 : t = ∅
    · simp [ht0]
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp ht
    have htn : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht0
    have hmax (i : Fin k) : ∃ x ∈ t, ∀ y ∈ t, s i y ≤ s i x :=
      Finset.exists_max_image t (s i) htn
    choose p hp hm using hmax
    have hmem (i j : Fin k) : s i (p j) ≤ s i (a i) := by
      have hpc : p j ∈ cut s a := ha ▸ hp j
      exact (Finset.mem_filter.mp hpc).2 i
    have he : cut s p = t := by
      ext y
      constructor
      · intro hy
        have hy' : y ∈ cut s a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          ((Finset.mem_filter.mp hy).2 i).trans (hmem i i)⟩
        exact ha ▸ hy'
      · intro hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hm i y hy⟩
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j =>
      hm i (p j) (hp j)⟩, he⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1))

private theorem upper_count {n : ℕ} (s : Orders 3 n) (hs : valid s) :
    (count s : ℝ) ≤ (n : ℝ)^3 / 9 + 5 * (n : ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    have : IsEmpty (Fin 3 → Fin 0) := ⟨fun f => (f 0).elim0⟩
    simp [count]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hpivot := pivot_distinct_bound s hs hn'
  have hloss := mul_le_mul_of_nonneg_left (sum_loss s hs hn') (show 0 ≤ 3*(n : ℝ)^2 by positivity)
  have hnd : (∑ p, ind (pivot s p)) ≤ (∑ p, ind (pivotDistinct s p)) + 3*(n : ℝ)^2 := by
    calc
      _ ≤ ∑ p, (ind (pivotDistinct s p) +
        (ind (p 0 = p 1) + ind (p 0 = p 2) + ind (p 1 = p 2))) :=
        Finset.sum_le_sum (fun p _ => repeat_indicator s p)
      _ = _ := by rw [Finset.sum_add_distrib, sum_repeat]
  have hcnt : (count s : ℝ) ≤ (∑ p, ind (pivot s p)) + 1 := by
    rw [sum_ind]
    exact_mod_cast feasible_le_pivots s
  nlinarith only [hpivot, hloss, hnd, hcnt, sq_nonneg ((n : ℝ)-1), hN]

end OMA.S_mo_314495

namespace OMA.S_mo_314495.General

open Finset Filter
open scoped BigOperators
noncomputable section
open scoped Classical

private theorem bestTemplate_spec (k m : ℕ) :
    (rainbows (scores (bestTemplate k m))).card = templateCount k m :=
  (maximizingTemplate k m).property

private theorem mem_rainbows {k n : ℕ} {s : Orders k n} {p : Fin k → Fin n} :
    p ∈ rainbows s ↔ Function.Injective p ∧ pivot s p := by
  simp [rainbows]

private theorem rank_scores_le {k n : ℕ} (s : Orders k n) (hs : valid s)
    (i : Fin k) (x y : Fin n) :
    scores (rankPerm s hs) i x ≤ scores (rankPerm s hs) i y ↔ s i x ≤ s i y := by
  change (rankN s i x : ℤ) ≤ (rankN s i y : ℤ) ↔ s i x ≤ s i y
  constructor
  · intro h
    by_contra! hn
    have hx := rank_lt s i hn
    exact (not_lt_of_ge h) (by exact_mod_cast hx)
  · intro h
    rcases h.lt_or_eq with hlt | he
    · exact le_of_lt (by exact_mod_cast rank_lt s i hlt)
    · simp [hs i he]

private theorem rainbow_le_template {k n : ℕ} (s : Orders k n) (hs : valid s) :
    (rainbows s).card ≤ templateCount k n := by
  have he : rainbows s = rainbows (scores (rankPerm s hs)) := by
    ext p
    simp only [mem_rainbows, pivot, rank_scores_le]
  rw [he]
  unfold templateCount
  exact le_sup (f := fun t : Templates k n => (rainbows (scores t)).card) (mem_univ _)

private theorem rainbow_le_pow {k n : ℕ} (s : Orders k n) :
    (rainbows s).card ≤ n^k := by
  simpa [rainbows, Fintype.card_fun] using card_filter_le (univ : Finset (Fin k → Fin n))
    (fun p => Function.Injective p ∧ pivot s p)

private def collisions (k n : ℕ) : Finset (Fin k → Fin n) :=
  univ.filter fun p => ¬ Function.Injective p

private theorem collisions_le (k n : ℕ) :
    (collisions k n).card ≤ k^2 * n^(k - 1) := by
  let bad (ij : Fin k × Fin k) : Finset (Fin k → Fin n) :=
    univ.filter fun p => ij.1 ≠ ij.2 ∧ p ij.1 = p ij.2
  have hsub : collisions k n ⊆ univ.biUnion bad := by
    intro p hp
    have hi : ¬ Function.Injective p := (mem_filter.mp hp).2
    rcases Function.not_injective_iff.mp hi with ⟨i, j, he, hij⟩
    exact mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨mem_univ _, hij, he⟩⟩
  have hbad (ij : Fin k × Fin k) : (bad ij).card ≤ n^(k - 1) := by
    by_cases hij : ij.1 = ij.2
    · simp [bad, hij]
    let outside := {j : Fin k // j ≠ ij.2}
    have hcard : Fintype.card outside = k - 1 := by
      simp [outside, Fintype.card_subtype_compl]
    let f : (bad ij) → (outside → Fin n) := fun p j => p.val j.val
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      funext j
      by_cases hj : j = ij.2
      · have hpi := ((mem_filter.mp p.property).2).2
        have hqi := ((mem_filter.mp q.property).2).2
        exact hj ▸ (hpi.symm.trans ((congrFun he ⟨ij.1, hij⟩).trans hqi))
      · exact congrFun he ⟨j, hj⟩
    simpa [Fintype.card_coe, Fintype.card_fun, hcard] using
      Fintype.card_le_of_injective f hf
  calc
    _ ≤ (univ.biUnion bad).card := card_le_card hsub
    _ ≤ ∑ ij, (bad ij).card := card_biUnion_le
    _ ≤ ∑ _ij : Fin k × Fin k, n^(k - 1) := sum_le_sum fun ij _ => hbad ij
    _ = _ := by simp [pow_two]

private theorem rainbow_le_count {k n : ℕ} (s : Orders k n) (hs : valid s) :
    (rainbows s).card ≤ count s := by
  unfold count
  apply card_le_card_of_injOn (cut s)
  · intro p _
    exact mem_image.mpr ⟨p, mem_univ _, rfl⟩
  · intro p hp q hq he
    have hpv := (mem_rainbows.mp hp).2
    have hqv := (mem_rainbows.mp hq).2
    funext i
    apply hs i (le_antisymm ?_ ?_)
    · have h : p i ∈ cut s p := mem_filter.mpr ⟨mem_univ _, fun j => hpv j i⟩
      have h' : p i ∈ cut s q := he ▸ h
      exact (mem_filter.mp h').2 i
    · have h : q i ∈ cut s q := mem_filter.mpr ⟨mem_univ _, fun j => hqv j i⟩
      have h' : q i ∈ cut s p := he.symm ▸ h
      exact (mem_filter.mp h').2 i

private theorem count_le_rainbow {k n : ℕ} (s : Orders k n) :
    count s ≤ (rainbows s).card + (collisions k n).card + 1 := by
  refine (feasible_le_pivots s).trans (Nat.add_le_add_right ?_ 1)
  calc
    _ ≤ (rainbows s ∪ collisions k n).card := by
      apply card_le_card
      intro p hp
      by_cases hi : Function.Injective p
      · exact mem_union_left _ (mem_rainbows.mpr ⟨hi, (mem_filter.mp hp).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    _ ≤ _ := card_union_le _ _

/-- Lexicographic comparison encoded by an integer score. -/
private theorem lex_le {n : ℕ} {x y : Fin n} {a b : ℤ} (h : a < b) :
    (n : ℤ) * a + x.val < (n : ℤ) * b + y.val := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hx : (x.val : ℤ) < n := by exact_mod_cast x.isLt
  have hy : (0 : ℤ) ≤ y.val := by positivity
  have hab := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) hn
  linarith

private theorem lex_valid {k n : ℕ} (g : Fin k → Fin n → ℤ) :
    valid (fun i x => (n : ℤ) * g i x + x.val) := by
  intro i x y h
  rcases lt_trichotomy (g i x) (g i y) with hlt | he | hgt
  · exact ((lex_le (x := x) (y := y) hlt).ne h).elim
  · apply Fin.ext
    change (n : ℤ) * g i x + x.val = (n : ℤ) * g i y + y.val at h
    rw [he] at h
    omega
  · exact ((lex_le (x := y) (y := x) hgt).ne h.symm).elim

private theorem block_lower {k m n : ℕ} (t : Templates k m) (hm : 0 < m) :
    (rainbows (scores t)).card * (n / m)^k ≤ count (blocks t hm n) := by
  let q := n / m
  let lift (x : Fin m) (y : Fin q) : Fin n :=
    ⟨x.val + m * y.val, by
      have h₁ := Nat.mul_le_mul_left m (Nat.succ_le_of_lt y.isLt)
      have h₂ : m * q ≤ n := Nat.mul_div_le n m
      rw [Nat.mul_succ] at h₁
      omega⟩
  have hlift (x : Fin m) (y : Fin q) : (lift x y).val % m = x.val := by
    simp [lift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  have hlift' (x : Fin m) (y : Fin q) : (lift x y).val / m = y.val := by
    simp [lift, Nat.add_mul_div_left, hm, Nat.div_eq_of_lt x.isLt]
  let f : (rainbows (scores t)) × (Fin k → Fin q) → (Fin k → Fin n) :=
    fun (p, y) i => lift (p.val i) (y i)
  have hf : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      simpa only [f, hlift] using congrArg (fun p : Fin k → Fin n => (p i).val % m) h
    · funext i
      apply Fin.ext
      simpa only [f, hlift'] using congrArg (fun p : Fin k → Fin n => (p i).val / m) h
  have hmem (a : (rainbows (scores t)) × (Fin k → Fin q)) :
      f a ∈ rainbows (blocks t hm n) := by
    obtain ⟨hinj, hp⟩ := mem_rainbows.mp a.1.property
    apply mem_rainbows.mpr
    refine ⟨?_, ?_⟩
    · intro i j h
      apply hinj
      apply Fin.ext
      simpa only [f, hlift] using congrArg (fun z : Fin n => z.val % m) h
    · intro i j
      have hres (l : Fin k) : (⟨(f a l).val % m, Nat.mod_lt _ hm⟩ : Fin m) = a.1.val l :=
        Fin.ext (hlift _ _)
      simp only [blocks, hres]
      by_cases he : j = i
      · simp [he]
      have hne : scores t i (a.1.val j) ≠ scores t i (a.1.val i) := by
        intro h
        apply he
        apply hinj
        apply (t i).injective
        apply Fin.ext
        change (((t i (a.1.val j)).val : ℤ) = ((t i (a.1.val i)).val : ℤ)) at h
        exact_mod_cast h
      exact (lex_le ((hp i j).lt_of_ne hne)).le
  have h := Fintype.card_le_of_injective
    (fun a => (⟨f a, hmem a⟩ : rainbows (blocks t hm n)))
    (fun _ _ he => hf (congrArg Subtype.val he))
  exact (by simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, q] using h :
    _ ≤ (rainbows (blocks t hm n)).card).trans (rainbow_le_count _ (lex_valid _))

/-- Split the sampling positions into the specified positions and their complement. -/
private def split {k m : ℕ} (p : Fin k ↪ Fin m) :
    Fin k ⊕ {j : Fin m // j ∉ Set.range p} ≃ Fin m :=
  (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range p))

private def restriction {k m n : ℕ} (p : Fin k ↪ Fin m) :
    (Fin m → Fin n) ≃ (Fin k → Fin n) × ({j : Fin m // j ∉ Set.range p} → Fin n) :=
  ((Equiv.piCongrLeft (fun _ : Fin m => Fin n) (split p)).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem restriction_fst {k m n : ℕ} (p : Fin k ↪ Fin m) (f : Fin m → Fin n) :
    (restriction p f).1 = f ∘ p := by
  rfl

private theorem card_sample {k m n : ℕ} (s : Orders k n) (p : Fin k ↪ Fin m) :
    ({f : Fin m → Fin n | f ∘ p ∈ rainbows s} : Finset (Fin m → Fin n)).card =
      (rainbows s).card * n^(m - k) := by
  let A := (univ : Finset (Fin m → Fin n)).filter (fun f => f ∘ p ∈ rainbows s)
  let outside := {j : Fin m // j ∉ Set.range p}
  let e : (Fin m → Fin n) ≃ (Fin k → Fin n) × (outside → Fin n) := restriction p
  have hcard : Fintype.card outside = m - k := by
    have he := Fintype.card_congr (Equiv.ofInjective p p.injective)
    rw [Fintype.card_fin] at he
    change Fintype.card {j : Fin m // j ∉ Set.range p} = m - k
    rw [Fintype.card_subtype_compl, Fintype.card_fin, ← he]
  let E : A ≃ (rainbows s) × (outside → Fin n) :=
    { toFun := fun f =>
        (⟨(e f.val).1, by
          rw [show (e f.val).1 = f.val ∘ p from restriction_fst p f.val]
          exact (mem_filter.mp f.property).2⟩, (e f.val).2)
      invFun := fun a => ⟨e.symm (a.1.val, a.2), by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [← restriction_fst p]
        change (e (e.symm (a.1.val, a.2))).1 ∈ rainbows s
        rw [Equiv.apply_symm_apply]
        exact a.1.property⟩
      left_inv := by
        intro f
        apply Subtype.ext
        simp
      right_inv := by
        intro a
        apply Prod.ext
        · apply Subtype.ext
          change (e (e.symm (a.1.val, a.2))).1 = a.1.val
          simp
        · change (e (e.symm (a.1.val, a.2))).2 = a.2
          simp }
  change A.card = _
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hcard] using
    Fintype.card_congr E

private def sample {k m n : ℕ} (s : Orders k n) (f : Fin m → Fin n) : Orders k m :=
  fun i x => (m : ℤ) * s i (f x) + x.val

private theorem sample_pivot {k m n : ℕ} {s : Orders k n} (hs : valid s)
    (f : Fin m → Fin n) (p : Fin k → Fin m) (hp : f ∘ p ∈ rainbows s) :
    p ∈ rainbows (sample s f) := by
  obtain ⟨hi, hv⟩ := mem_rainbows.mp hp
  refine mem_rainbows.mpr ⟨fun i j h => hi (congrArg f h), ?_⟩
  intro i j
  by_cases he : j = i
  · simp [he]
  have hne : s i (f (p j)) ≠ s i (f (p i)) := fun h => he (hi (hs i h))
  exact (lex_le ((hv i j).lt_of_ne hne)).le

private theorem averaging {k m n : ℕ} {s : Orders k n} (hs : valid s) :
    (m^k - (collisions k m).card) * (rainbows s).card * n^(m - k)
      ≤ n^m * templateCount k m := by
  let J : Finset (Fin k → Fin m) := univ.filter fun p => Function.Injective p
  have hJ : J.card + (collisions k m).card = m^k := by
    simpa [J, collisions, Fintype.card_fun] using
      (card_filter_add_card_filter_not
        (s := (univ : Finset (Fin k → Fin m))) Function.Injective)
  have hJ' : m^k - (collisions k m).card = J.card := by omega
  rw [hJ']
  let W (p : Fin k → Fin m) (f : Fin m → Fin n) : ℕ :=
    if f ∘ p ∈ rainbows s then 1 else 0
  have hrow (p : Fin k → Fin m) (hp : p ∈ J) :
      ∑ f : Fin m → Fin n, W p f = (rainbows s).card * n^(m - k) := by
    simp only [W, sum_boole, Nat.cast_id]
    exact card_sample s ⟨p, (mem_filter.mp hp).2⟩
  have hcol (f : Fin m → Fin n) : ∑ p ∈ J, W p f ≤ templateCount k m := by
    simp only [W, sum_boole, Nat.cast_id]
    refine (card_le_card ?_).trans (rainbow_le_template (sample s f) (lex_valid (fun i x => s i (f x))))
    intro p hp
    exact sample_pivot hs f p (mem_filter.mp hp).2
  calc
    _ = ∑ p ∈ J, (rainbows s).card * n^(m - k) := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_assoc]
    _ = ∑ p ∈ J, ∑ f : Fin m → Fin n, W p f := sum_congr rfl fun p h => (hrow p h).symm
    _ = ∑ f : Fin m → Fin n, ∑ p ∈ J, W p f := sum_comm
    _ ≤ ∑ _f : Fin m → Fin n, templateCount k m := sum_le_sum fun f _ => hcol f
    _ = _ := by simp

private theorem sampling_bound {k m n : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    {s : Orders k n} (hs : valid s) :
    ((rainbows s).card : ℝ) / (n : ℝ)^k ≤ templateDensity k m + (k : ℝ)^2 / m := by
  let R := (rainbows s).card
  let C := (collisions k m).card
  let B := templateCount k m
  have hC : C ≤ m^k := by
    simpa [C, collisions, Fintype.card_fun] using
      card_filter_le (univ : Finset (Fin k → Fin m)) (fun p => ¬Function.Injective p)
  by_cases hkm : k ≤ m
  · have hA := averaging (m := m) hs
    change (m^k - C) * R * n^(m - k) ≤ n^m * B at hA
    have hpow : n^m = n^k * n^(m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow, mul_right_comm (n^k)] at hA
    have hD := Nat.le_of_mul_le_mul_right hA (pow_pos hn _)
    have hE : m^k * R ≤ n^k * B + C * n^k := by
      calc
        _ = (m^k - C) * R + C * R := by rw [← Nat.add_mul, Nat.sub_add_cancel hC]
        _ ≤ _ := Nat.add_le_add hD (Nat.mul_le_mul_left C (rainbow_le_pow s))
    have he : (m : ℝ)^k * R ≤ (n : ℝ)^k * B + (C : ℝ) * (n : ℝ)^k := by exact_mod_cast hE
    have hc' : (C : ℝ) ≤ (k : ℝ)^2 * (m : ℝ)^(k - 1) := by
      exact_mod_cast collisions_le k m
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hmul : (m : ℝ)^(k - 1) * m = (m : ℝ)^k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hc'' : (C : ℝ) / (m : ℝ)^k ≤ (k : ℝ)^2 / m := by
      rw [← hmul, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hm' _)).2 hc') hm'.le
    have to_ratio : (R : ℝ) / (n : ℝ)^k ≤ (B : ℝ) / (m : ℝ)^k + (C : ℝ) / (m : ℝ)^k := by
      rw [← add_div, div_le_div_iff₀ (pow_pos hn' _) (pow_pos hm' _)]
      linarith only [he]
    exact to_ratio.trans (add_le_add_right hc'' _)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkm' : (m : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hkm))
    have hr : ((rainbows s).card : ℝ) / (n : ℝ)^k ≤ 1 :=
      (div_le_one (pow_pos hn' _)).2 (by exact_mod_cast rainbow_le_pow s)
    have hq : (1 : ℝ) ≤ (k : ℝ)^2 / m :=
      (le_div_iff₀ hm').2 (by nlinarith)
    exact hr.trans (hq.trans (le_add_of_nonneg_left (by unfold templateDensity; positivity)))

private theorem template_le_one (k m : ℕ) : templateDensity k m ≤ 1 := by
  have h := rainbow_le_pow (scores (bestTemplate k m))
  rw [bestTemplate_spec] at h
  unfold templateDensity
  by_cases hm : m = 0
  · subst m
    cases k <;> simp_all
  · apply (div_le_one (by positivity)).2
    exact_mod_cast h

private theorem density_le_coefficient (k m : ℕ) : templateDensity k m ≤ coefficient k :=
  le_csSup ⟨1, by rintro _ ⟨j, rfl⟩; exact template_le_one k j⟩ ⟨m, rfl⟩

private theorem coefficient_le_density {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    coefficient k ≤ templateDensity k m + (k : ℝ)^2 / m := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = 0
  · subst j
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simp only [templateDensity, Nat.cast_zero, zero_pow hk0, div_zero]
    positivity
  · have h := sampling_bound hk hm (Nat.pos_of_ne_zero hj)
      (s := scores (bestTemplate k j)) (fun i x y he => by
        apply (bestTemplate k j i).injective
        apply Fin.ext
        exact_mod_cast (show (((bestTemplate k j i x).val : ℤ)) = (bestTemplate k j i y).val from he))
    simpa only [bestTemplate_spec, templateDensity] using h

private theorem count_upper {k n : ℕ} (hn : 0 < n) {s : Orders k n}
    (hs : valid s) :
    (count s : ℝ) ≤ coefficient k * (n : ℝ)^k + ((k : ℝ)^2 + 1) * (n : ℝ)^(k - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < (n : ℝ)^k := by positivity
  have hR : ((rainbows s).card : ℝ) ≤ coefficient k * (n : ℝ)^k := by
    apply (div_le_iff₀ hnp).1
    refine le_trans ?_ (density_le_coefficient k n)
    unfold templateDensity
    exact div_le_div_of_nonneg_right (by exact_mod_cast rainbow_le_template s hs) hnp.le
  have hC : ((collisions k n).card : ℝ) ≤ (k : ℝ)^2 * (n : ℝ)^(k - 1) := by
    exact_mod_cast collisions_le k n
  have hN : (count s : ℝ) ≤ (rainbows s).card + (collisions k n).card + 1 := by
    exact_mod_cast count_le_rainbow s
  have hp : (1 : ℝ) ≤ (n : ℝ)^(k - 1) := one_le_pow₀ hn'
  rw [add_mul]
  linarith

private theorem best_blocks (k m n : ℕ) (hm : 0 < m) :
    valid (blocks (bestTemplate k m) hm n) ∧
      templateCount k m * (n / m)^k ≤ count (blocks (bestTemplate k m) hm n) := by
  refine ⟨lex_valid _, ?_⟩
  simpa only [bestTemplate_spec] using block_lower (n := n) (bestTemplate k m) hm

/-- The number of blocks grows without bound, while unused positions have density zero. -/
private theorem asymptotic (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (count (asymptoticOrders k n) : ℝ) / (n : ℝ)^k)
      atTop (nhds (coefficient k)) := by
  let m (n : ℕ) := n.sqrt + 1
  let q (n : ℕ) := n / m n
  have hmn (n : ℕ) : 0 < m n := Nat.succ_pos _
  have hms : Tendsto (fun n : ℕ => n.sqrt) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (j*j)] with n hn
    exact Nat.le_sqrt.mpr hn
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [(tendsto_atTop.mp hms) j] with n hn
    exact hn.trans (Nat.le_succ _)
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hsR : Tendsto (fun n : ℕ => (n.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hms
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hEm : Tendsto (fun n => (k : ℝ)^2 / (m n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hmR
  have hEs : Tendsto (fun n : ℕ => (2 : ℝ) / (n.sqrt : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsR
  have hEn : Tendsto (fun n : ℕ => ((k : ℝ)^2 + 1) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hnR
  have hD : Tendsto (fun n => templateDensity k (m n)) atTop (nhds (coefficient k)) := by
    have hlow : Tendsto (fun n => coefficient k - (k : ℝ)^2 / (m n : ℝ))
        atTop (nhds (coefficient k)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hEm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun n => sub_le_iff_le_add.mpr (coefficient_le_density hk (hmn n))
    · exact Eventually.of_forall fun n => density_le_coefficient k (m n)
  let filled (n : ℕ) : ℝ := (m n : ℝ) * (q n : ℝ) / n
  have hFilled : Tendsto filled atTop (nhds 1) := by
    have hlow : Tendsto (fun n : ℕ => (1 : ℝ) - 2 / (n.sqrt : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hEs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hp : (0 : ℝ) < n := by exact_mod_cast hn
      have hsn : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa using hn)
      have hs : (0 : ℝ) < n.sqrt := by exact_mod_cast hsn
      have hm' : (m n : ℝ) ≤ 2 * (n.sqrt : ℝ) := by
        have hh : m n ≤ 2 * n.sqrt := by dsimp [m]; omega
        exact_mod_cast hh
      have hsq : (n.sqrt : ℝ) * (n.sqrt : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
      have hd : (m n : ℝ) / n ≤ 2 / (n.sqrt : ℝ) := by
        rw [div_le_div_iff₀ hp hs]
        nlinarith [mul_le_mul_of_nonneg_right hm' hs.le]
      have hmod : (↑(n % m n) : ℝ) < m n := by exact_mod_cast Nat.mod_lt n (hmn n)
      have hdiv : (m n : ℝ) * (q n : ℝ) + (↑(n % m n) : ℝ) = n := by
        exact_mod_cast Nat.div_add_mod n (m n)
      have hfill : 1 - (m n : ℝ) / n ≤ filled n := by
        dsimp [filled]
        rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
        linarith
      exact (sub_le_sub_left hd 1).trans hfill
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hp : (0 : ℝ) < n := by exact_mod_cast hn
      apply (div_le_one hp).mpr
      exact_mod_cast Nat.mul_div_le n (m n)
  have hlow : Tendsto (fun n => templateDensity k (m n) * filled n ^ k) atTop
      (nhds (coefficient k)) := by
    simpa only [one_pow, mul_one] using hD.mul (hFilled.pow k)
  have hupp : Tendsto (fun n : ℕ => coefficient k + ((k : ℝ)^2 + 1) / (n : ℝ))
      atTop (nhds (coefficient k)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hEn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm' : (0 : ℝ) < m n := by exact_mod_cast hmn n
    have hl : ((templateCount k (m n) : ℕ) : ℝ) * (q n : ℝ)^k ≤
        count (asymptoticOrders k n) := by
      exact_mod_cast (best_blocks k (m n) n (hmn n)).2
    calc
      templateDensity k (m n) * filled n ^ k =
          (templateCount k (m n) : ℝ) * (q n : ℝ)^k / (n : ℝ)^k := by
        simp only [templateDensity, filled, div_pow, mul_pow]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hl (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ)^k := by positivity
    have hu := count_upper hn (best_blocks k (m n) n (hmn n)).1
    apply (div_le_iff₀ hp).2
    change (count (asymptoticOrders k n) : ℝ) ≤
      (coefficient k + ((k : ℝ)^2 + 1) / n) * (n : ℝ)^k
    rw [add_mul]
    have he : (((k : ℝ)^2 + 1) / n) * (n : ℝ)^k =
        ((k : ℝ)^2 + 1) * (n : ℝ)^(k - 1) := by
      have hpw : (n : ℝ)^k = (n : ℝ) * (n : ℝ)^(k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [hpw]
      field_simp
    rwa [he]

private theorem coefficient_lower {k : ℕ} (hk : 0 < k) :
    1 / (k : ℝ)^k ≤ coefficient k := by
  let last : Fin k := ⟨k - 1, by omega⟩
  let t : Templates k k := fun i => Equiv.swap i last
  have hlast (i : Fin k) : t i i = last := Equiv.swap_apply_left i last
  have hmem : (id : Fin k → Fin k) ∈ rainbows (scores t) := by
    refine mem_rainbows.mpr ⟨fun _ _ h => h, fun i j => ?_⟩
    change ((t i j).val : ℤ) ≤ (t i i).val
    rw [hlast]
    have h : (t i j).val ≤ last.val := by
      have hlt := (t i j).isLt
      change (t i j).val ≤ k - 1
      omega
    exact_mod_cast h
  have hpos : 1 ≤ (rainbows (scores t)).card :=
    card_pos.mpr ⟨_, hmem⟩
  have hB : 1 ≤ templateCount k k :=
    hpos.trans (le_sup (f := fun t : Templates k k => (rainbows (scores t)).card) (mem_univ t))
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity :
    (0 : ℝ) ≤ (k : ℝ)^k)).trans (density_le_coefficient k k)

private theorem coefficient_three : coefficient 3 = 1 / 9 := by
  apply le_antisymm
  · have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have he : Tendsto (fun n : ℕ => (5 : ℝ) / n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hN
    have hU : Tendsto (fun n : ℕ => (1 : ℝ) / 9 + 5 / n) atTop (nhds (1 / 9)) := by
      simpa only [add_zero] using tendsto_const_nhds.add he
    refine le_of_tendsto_of_tendsto (asymptotic 3 (by decide)) hU ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hu := upper_count (asymptoticOrders 3 n) ((best_blocks 3 (n.sqrt + 1) n (Nat.succ_pos _)).1)
    apply (div_le_iff₀ (pow_pos hp _)).2
    calc
      _ ≤ (n : ℝ)^3 / 9 + 5 * (n : ℝ)^2 := hu
      _ = _ := by field_simp <;> ring
  · let a (j : ℕ) : ℝ := (j : ℝ) + 2
    have hA : Tendsto a atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop :
        Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop) b] with j hj
      dsimp [a]
      linarith
    have h2 : Tendsto (fun j => (2 : ℝ) / a j) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hA
    have h10 : Tendsto (fun j => (10 / 3 : ℝ) / a j) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hA
    have hratio : Tendsto (fun j => (1 : ℝ) - 2 / a j) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h2
    have hL : Tendsto (fun j => ((1 : ℝ) - 2 / a j)^3 / 9) atTop (nhds (1 / 9)) := by
      simpa only [one_pow] using (hratio.pow 3).div_const (9 : ℝ)
    have hU : Tendsto (fun j => coefficient 3 + (10 / 3 : ℝ) / a j)
        atTop (nhds (coefficient 3)) := by
      simpa only [add_zero] using tendsto_const_nhds.add h10
    refine le_of_tendsto_of_tendsto hL hU ?_
    filter_upwards with j
    let n := 3 * (j + 2)
    have hn : 0 < n := by dsimp [n]; omega
    have hchoose : j^3 ≤ 6 * (j + 2).choose 3 := by
      calc
        j^3 = j * j * j := by ring
        _ ≤ (j + 2) * (j + 1) * j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ = _ := by
          rw [show 6 * (j + 2).choose 3 = (j + 2).descFactorial 3 by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl]
          simp [Nat.descFactorial_succ, mul_assoc]
          ring
    have hdiv : n / 3 = j + 2 := by simp [n]
    have hl := (lower_count n).2
    rw [hdiv] at hl
    have hu := count_upper hn (lower_count n).1
    have hcr : (j : ℝ)^3 ≤ 6 * ((j + 2).choose 3 : ℝ) := by exact_mod_cast hchoose
    have hlr : 18 * ((j + 2).choose 3 : ℝ) ≤ count (construction n) := by exact_mod_cast hl
    have hnr : (n : ℝ) = 3 * a j := by simp [n, a]
    have ha : 0 < a j := by dsimp [a]; positivity
    have H : 3 * (j : ℝ)^3 ≤ coefficient 3 * (3 * a j)^3 + 10 * (3 * a j)^2 := by
      rw [hnr] at hu
      norm_num at hu
      linarith only [hu, hlr, hcr]
    have hid : ((1 : ℝ) - 2 / a j) = (j : ℝ) / a j := by
      dsimp [a] at *
      field_simp
      ring
    rw [hid, div_pow]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).2
    apply (div_le_iff₀ (pow_pos ha 3)).2
    calc
      (j : ℝ)^3 ≤ (coefficient 3 * (3 * a j)^3 + 10 * (3 * a j)^2) / 3 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by linarith only [H])
      _ = _ := by field_simp <;> ring

end
end OMA.S_mo_314495.General

theorem OMA.solution : type_of% @OMA.S_mo_314495.main := by
  constructor
  · exact ⟨OMA.S_mo_314495.lower_count, fun _ s hs => OMA.S_mo_314495.upper_count s hs⟩
  · refine ⟨OMA.S_mo_314495.General.coefficient_three, ?_⟩
    intro k hk
    open OMA.S_mo_314495.General in
    exact ⟨coefficient_lower hk, fun m hm => ⟨density_le_coefficient k m, coefficient_le_density hk hm⟩,
      fun _ _ hn hs => count_upper hn hs, best_blocks k,
      fun n => (best_blocks k (n.sqrt + 1) n (Nat.succ_pos _)).1, asymptotic k hk⟩
