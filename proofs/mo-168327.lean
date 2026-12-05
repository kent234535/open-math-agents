import OMAStatements.S_mo_168327

/-!
# Disproof for MathOverflow 168327

Disproves `OMA.S_mo_168327.main`: the mean total Euclidean length of non-crossing graphs on `n`
points in `[0, 1]²` is not uniformly bounded in `n`.

For `m = 8 * k` (`k ≥ 1`), we place `m` points `ptL i = (parab y_i, y_i)` along the left concave
arc `x = (1/8) y (1 - y)` and `m` points `ptR j = (1 - parab y_j, y_j)` along the mirrored right
arc, with `y_i = i / m`. Every edge between `ptL` and `ptR` has length at least `15 / 16`.
Using strict concavity separating left/right internal edges from crossing edges, non-crossing
graphs decompose as a product `NC_side × NC_cross`, where `NC_cross` is in bijection with chains
in `Fin m × Fin m`. Since at least half of all chains in `Fin (8*k) × Fin (8*k)` have size `> k`,
the mean total length exceeds `(15 / 32) * k`, contradicting any uniform upper bound `C`.
-/

namespace OMA.P_mo_168327

open scoped BigOperators
open OMA.S_mo_168327

private noncomputable def yCoord (m : ℕ) (i : Fin m) : ℝ :=
  (i : ℝ) / (m : ℝ)

private noncomputable def parab (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * t * (1 - t)

private noncomputable def ptL (m : ℕ) (i : Fin m) : Point :=
  !₂[parab (yCoord m i), yCoord m i]

private noncomputable def ptR (m : ℕ) (j : Fin m) : Point :=
  !₂[1 - parab (yCoord m j), yCoord m j]

noncomputable def pts (m : ℕ) : Fin (m + m) → Point :=
  fun idx => if h : idx.1 < m then ptL m ⟨idx.1, h⟩ else ptR m ⟨idx.1 - m, by omega⟩

private lemma ptL_zero (m : ℕ) (i : Fin m) : (ptL m i) 0 = parab (yCoord m i) := rfl
private lemma ptL_one (m : ℕ) (i : Fin m) : (ptL m i) 1 = yCoord m i := rfl
private lemma ptR_zero (m : ℕ) (j : Fin m) : (ptR m j) 0 = 1 - parab (yCoord m j) := rfl
private lemma ptR_one (m : ℕ) (j : Fin m) : (ptR m j) 1 = yCoord m j := rfl

private lemma yCoord_mem_Ico {m : ℕ} (hm : 0 < m) (i : Fin m) :
    yCoord m i ∈ Set.Ico (0 : ℝ) 1 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨div_nonneg (Nat.cast_nonneg _) hm0.le, ?_⟩
  dsimp [yCoord]
  rw [div_lt_one hm0]
  exact Nat.cast_lt.mpr i.isLt

private lemma yCoord_inj {m : ℕ} (hm : 0 < m) : Function.Injective (yCoord m) := by
  intro i j hij
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcast : (i : ℝ) = (j : ℝ) := by
    dsimp [yCoord] at hij
    exact (div_left_inj' hm0).mp hij
  exact Fin.ext (Nat.cast_injective hcast)

private lemma yCoord_lt_iff {m : ℕ} (hm : 0 < m) {i j : Fin m} :
    yCoord m i < yCoord m j ↔ i < j := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp [yCoord]
  rw [div_lt_div_iff_of_pos_right hm0]
  exact Nat.cast_lt

private lemma parab_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ parab t := by
  dsimp [parab]
  nlinarith

private lemma parab_le {t : ℝ} : parab t ≤ 1 / 32 := by
  dsimp [parab]
  nlinarith [sq_nonneg (2 * t - 1)]

private lemma parab_diff_abs {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |parab t - parab u| ≤ (1 / 8 : ℝ) * |t - u| := by
  have hfac : parab t - parab u = (1 / 8 : ℝ) * (1 - t - u) * (t - u) := by
    dsimp [parab]
    ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have h1 : |1 - t - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (t - u)]

private lemma parab_tangent_diff (t u : ℝ) :
    parab u - (parab t + (1 / 8 : ℝ) * (1 - 2 * t) * (u - t)) =
      -(1 / 8 : ℝ) * (u - t) ^ 2 := by
  dsimp [parab]
  ring

lemma pts_in_box {m : ℕ} (hm : 0 < m) (i : Fin (m + m)) (j : Fin 2) :
    pts m i j ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [pts]
  split_ifs with h
  · have hy := yCoord_mem_Ico hm ⟨i.1, h⟩
    fin_cases j <;> simp [ptL]
    · exact ⟨parab_nonneg hy.1 hy.2.le, le_trans parab_le (by norm_num)⟩
    · exact ⟨hy.1, hy.2.le⟩
  · have hy := yCoord_mem_Ico hm ⟨i.1 - m, by omega⟩
    fin_cases j <;> simp [ptR]
    · exact ⟨by linarith [parab_le (t := yCoord m ⟨i.1 - m, by omega⟩)],
        by linarith [parab_nonneg hy.1 hy.2.le]⟩
    · exact ⟨hy.1, hy.2.le⟩

private noncomputable def sideL (m : ℕ) (i : Fin m) (z : Point) : ℝ :=
  z 0 - parab (yCoord m i) - (1 / 8 : ℝ) * (1 - 2 * yCoord m i) * (z 1 - yCoord m i)

private noncomputable def sideR (m : ℕ) (j : Fin m) (z : Point) : ℝ :=
  (1 - parab (yCoord m j)) - (1 / 8 : ℝ) * (1 - 2 * yCoord m j) * (z 1 - yCoord m j) - z 0

private lemma coord_add_smul (c₁ c₂ : ℝ) (a b : Point) (k : Fin 2) :
    (c₁ • a + c₂ • b) k = c₁ * a k + c₂ * b k := rfl

private lemma sideL_affine (m : ℕ) (i : Fin m) (θ : ℝ) (a b : Point) :
    sideL m i ((1 - θ) • a + θ • b) = (1 - θ) * sideL m i a + θ * sideL m i b := by
  dsimp [sideL]
  ring

private lemma sideR_affine (m : ℕ) (j : Fin m) (θ : ℝ) (a b : Point) :
    sideR m j ((1 - θ) • a + θ • b) = (1 - θ) * sideR m j a + θ * sideR m j b := by
  dsimp [sideR]
  ring

private lemma sideL_ptL (m : ℕ) (i k : Fin m) :
    sideL m i (ptL m k) = -(1 / 8 : ℝ) * (yCoord m k - yCoord m i) ^ 2 := by
  dsimp [sideL]
  rw [ptL_zero, ptL_one]
  linarith [parab_tangent_diff (yCoord m i) (yCoord m k)]

private lemma sideL_ptL_self {m : ℕ} (i : Fin m) : sideL m i (ptL m i) = 0 := by
  dsimp [sideL, ptL]
  simp

private lemma sideL_ptL_neg {m : ℕ} (hm : 0 < m) {i k : Fin m} (hik : k ≠ i) :
    sideL m i (ptL m k) < 0 := by
  rw [sideL_ptL]
  have hne : yCoord m k - yCoord m i ≠ 0 :=
    sub_ne_zero.mpr (fun h => hik (yCoord_inj hm h))
  nlinarith [sq_pos_of_ne_zero hne]

private lemma sideL_ptR_pos {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    13 / 16 ≤ sideL m i (ptR m j) := by
  have hyi := yCoord_mem_Ico hm i
  have hyj := yCoord_mem_Ico hm j
  dsimp [sideL]
  rw [ptR_zero, ptR_one]
  have hp1 : parab (yCoord m i) ≤ 1 / 32 := parab_le
  have hp2 : parab (yCoord m j) ≤ 1 / 32 := parab_le
  have hb1 : |1 - 2 * yCoord m i| ≤ 1 := abs_le.mpr ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
  have hb2 : |yCoord m j - yCoord m i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hyi.2, hyj.1], by linarith [hyi.1, hyj.2]⟩
  have hmul : |(1 - 2 * yCoord m i) * (yCoord m j - yCoord m i)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - 2 * yCoord m i), abs_nonneg (yCoord m j - yCoord m i)]
  linarith [(abs_le.mp hmul).2]

private lemma sideR_ptR (m : ℕ) (j k : Fin m) :
    sideR m j (ptR m k) = -(1 / 8 : ℝ) * (yCoord m k - yCoord m j) ^ 2 := by
  dsimp [sideR]
  rw [ptR_zero, ptR_one]
  linarith [parab_tangent_diff (yCoord m j) (yCoord m k)]

private lemma sideR_ptR_self {m : ℕ} (j : Fin m) : sideR m j (ptR m j) = 0 := by
  dsimp [sideR]
  rw [ptR_zero, ptR_one]
  ring

private lemma sideR_ptR_neg {m : ℕ} (hm : 0 < m) {j k : Fin m} (hjk : k ≠ j) :
    sideR m j (ptR m k) < 0 := by
  rw [sideR_ptR]
  have hne : yCoord m k - yCoord m j ≠ 0 :=
    sub_ne_zero.mpr (fun h => hjk (yCoord_inj hm h))
  nlinarith [sq_pos_of_ne_zero hne]

private lemma sideR_ptL_pos {m : ℕ} (hm : 0 < m) (j i : Fin m) :
    13 / 16 ≤ sideR m j (ptL m i) := by
  have hyj := yCoord_mem_Ico hm j
  have hyi := yCoord_mem_Ico hm i
  dsimp [sideR]
  rw [ptL_zero, ptL_one]
  have hp1 : parab (yCoord m j) ≤ 1 / 32 := parab_le
  have hp2 : parab (yCoord m i) ≤ 1 / 32 := parab_le
  have hb1 : |1 - 2 * yCoord m j| ≤ 1 := abs_le.mpr ⟨by linarith [hyj.2], by linarith [hyj.1]⟩
  have hb2 : |yCoord m i - yCoord m j| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hyj.2, hyi.1], by linarith [hyj.1, hyi.2]⟩
  have hmul : |(1 - 2 * yCoord m j) * (yCoord m i - yCoord m j)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - 2 * yCoord m j), abs_nonneg (yCoord m i - yCoord m j)]
  linarith [(abs_le.mp hmul).2]

private noncomputable def cross (u v z : Point) : ℝ :=
  (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)

private lemma cross_affine (u v : Point) (θ : ℝ) (a b : Point) :
    cross u v ((1 - θ) • a + θ • b) = (1 - θ) * cross u v a + θ * cross u v b := by
  dsimp [cross]
  ring

private lemma cross_left (u v : Point) : cross u v u = 0 := by
  dsimp [cross]
  ring

private lemma cross_right (u v : Point) : cross u v v = 0 := by
  dsimp [cross]
  ring

private lemma cross_ptL {m : ℕ} (hm : 0 < m) (i j i' : Fin m) :
    (i < i' → 0 < cross (ptL m i) (ptR m j) (ptL m i')) ∧
    (i' < i → cross (ptL m i) (ptR m j) (ptL m i') < 0) := by
  have hyi := yCoord_mem_Ico hm i
  have hyj := yCoord_mem_Ico hm j
  have hyi' := yCoord_mem_Ico hm i'
  have hdx : (15 / 16 : ℝ) ≤ (ptR m j) 0 - (ptL m i) 0 := by
    rw [ptR_zero, ptL_zero]
    linarith [parab_le (t := yCoord m j), parab_le (t := yCoord m i)]
  have hdy : |(ptR m j) 1 - (ptL m i) 1| ≤ 1 := by
    rw [ptR_one, ptL_one]
    exact abs_le.mpr ⟨by linarith [hyi.2, hyj.1], by linarith [hyi.1, hyj.2]⟩
  have hpar : |parab (yCoord m i') - parab (yCoord m i)| ≤
      (1 / 8 : ℝ) * |yCoord m i' - yCoord m i| :=
    parab_diff_abs hyi'.1 hyi'.2.le hyi.1 hyi.2.le
  have hcross : cross (ptL m i) (ptR m j) (ptL m i') =
      ((ptR m j) 0 - (ptL m i) 0) * (yCoord m i' - yCoord m i) -
      ((ptR m j) 1 - (ptL m i) 1) * (parab (yCoord m i') - parab (yCoord m i)) := by
    dsimp [cross]
    rw [ptL_zero, ptL_one, ptL_zero, ptL_one]
  have hprod : |((ptR m j) 1 - (ptL m i) 1) * (parab (yCoord m i') - parab (yCoord m i))| ≤
      (1 / 8 : ℝ) * |yCoord m i' - yCoord m i| := by
    rw [abs_mul]
    nlinarith [abs_nonneg ((ptR m j) 1 - (ptL m i) 1),
      abs_nonneg (parab (yCoord m i') - parab (yCoord m i))]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have hpos : 0 < yCoord m i' - yCoord m i := sub_pos.mpr ((yCoord_lt_iff hm).mpr hlt)
    rw [abs_of_pos hpos] at hprod
    rw [hcross]
    nlinarith [(abs_le.mp hprod).2]
  · have hneg : yCoord m i' - yCoord m i < 0 := sub_neg.mpr ((yCoord_lt_iff hm).mpr hlt)
    rw [abs_of_neg hneg] at hprod
    rw [hcross]
    nlinarith [(abs_le.mp hprod).1]

private lemma cross_ptR {m : ℕ} (hm : 0 < m) (i j j' : Fin m) :
    (j < j' → 0 < cross (ptL m i) (ptR m j) (ptR m j')) ∧
    (j' < j → cross (ptL m i) (ptR m j) (ptR m j') < 0) := by
  have hyi := yCoord_mem_Ico hm i
  have hyj := yCoord_mem_Ico hm j
  have hyj' := yCoord_mem_Ico hm j'
  have hdx : (15 / 16 : ℝ) ≤ (ptR m j) 0 - (ptL m i) 0 := by
    rw [ptR_zero, ptL_zero]
    linarith [parab_le (t := yCoord m j), parab_le (t := yCoord m i)]
  have hdy : |(ptR m j) 1 - (ptL m i) 1| ≤ 1 := by
    rw [ptR_one, ptL_one]
    exact abs_le.mpr ⟨by linarith [hyi.2, hyj.1], by linarith [hyi.1, hyj.2]⟩
  have hpar : |parab (yCoord m j') - parab (yCoord m j)| ≤
      (1 / 8 : ℝ) * |yCoord m j' - yCoord m j| :=
    parab_diff_abs hyj'.1 hyj'.2.le hyj.1 hyj.2.le
  have hcross : cross (ptL m i) (ptR m j) (ptR m j') =
      ((ptR m j) 0 - (ptL m i) 0) * (yCoord m j' - yCoord m j) +
      ((ptR m j) 1 - (ptL m i) 1) * (parab (yCoord m j') - parab (yCoord m j)) := by
    have h0 : cross (ptL m i) (ptR m j) (ptR m j') =
        cross (ptL m i) (ptR m j) (ptR m j') - cross (ptL m i) (ptR m j) (ptR m j) := by
      rw [cross_right, sub_zero]
    rw [h0]
    dsimp [cross]
    rw [ptR_zero, ptR_one, ptR_zero, ptR_one]
    ring
  have hprod : |((ptR m j) 1 - (ptL m i) 1) * (parab (yCoord m j') - parab (yCoord m j))| ≤
      (1 / 8 : ℝ) * |yCoord m j' - yCoord m j| := by
    rw [abs_mul]
    nlinarith [abs_nonneg ((ptR m j) 1 - (ptL m i) 1),
      abs_nonneg (parab (yCoord m j') - parab (yCoord m j))]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have hpos : 0 < yCoord m j' - yCoord m j := sub_pos.mpr ((yCoord_lt_iff hm).mpr hlt)
    rw [abs_of_pos hpos] at hprod
    rw [hcross]
    nlinarith [(abs_le.mp hprod).1]
  · have hneg : yCoord m j' - yCoord m j < 0 := sub_neg.mpr ((yCoord_lt_iff hm).mpr hlt)
    rw [abs_of_neg hneg] at hprod
    rw [hcross]
    nlinarith [(abs_le.mp hprod).2]

private lemma ptL_ne_ptR {m : ℕ} (_hm : 0 < m) (i j : Fin m) : ptL m i ≠ ptR m j := by
  intro h
  have h0 : (ptL m i) 0 = (ptR m j) 0 := congrArg (fun p => p 0) h
  rw [ptL_zero, ptR_zero] at h0
  linarith [parab_le (t := yCoord m i), parab_le (t := yCoord m j)]

private lemma ptL_mem_segment_cross {m : ℕ} (hm : 0 < m) {i i' j' : Fin m}
    (hmem : ptL m i ∈ segment ℝ (ptL m i') (ptR m j')) : i = i' := by
  by_contra hne
  rw [segment_eq_image] at hmem
  rcases hmem with ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩
  have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hsl := congrArg (sideL m i') hθ
  rw [sideL_affine] at hsl
  have h1 : sideL m i' (ptL m i) < 0 := sideL_ptL_neg hm hne
  have h2 : sideL m i' (ptL m i') = 0 := sideL_ptL_self i'
  have h3 : 0 < sideL m i' (ptR m j') := by linarith [sideL_ptR_pos hm i' j']
  nlinarith

private lemma ptR_mem_segment_cross {m : ℕ} (hm : 0 < m) {j i' j' : Fin m}
    (hmem : ptR m j ∈ segment ℝ (ptL m i') (ptR m j')) : j = j' := by
  by_contra hne
  rw [segment_eq_image] at hmem
  rcases hmem with ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩
  have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hsr := congrArg (sideR m j') hθ
  rw [sideR_affine] at hsr
  have h1 : sideR m j' (ptR m j) < 0 := sideR_ptR_neg hm hne
  have h2 : sideR m j' (ptR m j') = 0 := sideR_ptR_self j'
  have h3 : 0 < sideR m j' (ptL m i') := by linarith [sideR_ptL_pos hm j' i']
  nlinarith

private lemma pts_mem_segment_cross {m : ℕ} (hm : 0 < m) {p : Fin (m + m)} {a b : Fin m}
    (hmem : pts m p ∈ segment ℝ (ptL m a) (ptR m b)) :
    pts m p = ptL m a ∨ pts m p = ptR m b := by
  dsimp [pts] at hmem ⊢
  split_ifs at hmem ⊢ with hp
  · left
    rw [ptL_mem_segment_cross hm hmem]
  · right
    rw [ptR_mem_segment_cross hm hmem]

private lemma crossSeg_inj {m : ℕ} (hm : 0 < m) {i j i' j' : Fin m}
    (h : segment ℝ (ptL m i) (ptR m j) = segment ℝ (ptL m i') (ptR m j')) :
    i = i' ∧ j = j' := by
  have hi := ptL_mem_segment_cross hm (h ▸ left_mem_segment ℝ (ptL m i) (ptR m j))
  have hj := ptR_mem_segment_cross hm (h ▸ right_mem_segment ℝ (ptL m i) (ptR m j))
  exact ⟨hi, hj⟩

private lemma crossSeg_diam_ge {m : ℕ} (_hm : 0 < m) (i j : Fin m) :
    (15 / 16 : ℝ) ≤ Metric.diam (segment ℝ (ptL m i) (ptR m j)) := by
  have hb : Bornology.IsBounded (segment ℝ (ptL m i) (ptR m j)) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by continuity : Continuous fun θ : ℝ =>
      (1 - θ) • ptL m i + θ • ptR m j)).isBounded
  have hdist := Metric.dist_le_diam_of_mem hb
    (left_mem_segment ℝ (ptL m i) (ptR m j))
    (right_mem_segment ℝ (ptL m i) (ptR m j))
  have hdx : (15 / 16 : ℝ) ≤ dist (ptL m i) (ptR m j) := by
    have h0 : (15 / 16 : ℝ) ≤ (ptR m j) 0 - (ptL m i) 0 := by
      rw [ptR_zero, ptL_zero]
      linarith [parab_le (t := yCoord m j), parab_le (t := yCoord m i)]
    have hsq : dist (ptL m i) (ptR m j) ^ 2 =
        ∑ k : Fin 2, dist ((ptL m i) k) ((ptR m j) k) ^ 2 :=
      EuclideanSpace.dist_sq_eq _ _
    have h0sq : ((ptR m j) 0 - (ptL m i) 0) ^ 2 ≤ dist (ptL m i) (ptR m j) ^ 2 := by
      rw [hsq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      nlinarith [sq_nonneg (dist ((ptL m i) 1) ((ptR m j) 1))]
    nlinarith [dist_nonneg (x := ptL m i) (y := ptR m j)]
  exact le_trans hdx hdist

private noncomputable def edgeOf (m : ℕ) (p : Fin m × Fin m) : Set Point :=
  segment ℝ (ptL m p.1) (ptR m p.2)

private noncomputable def E_side (m : ℕ) : Finset (Set Point) := by
  classical
  exact (availableEdges (pts m)).filter
    (fun u => ∀ z ∈ u, z 0 ≤ 1 / 32 ∨ 31 / 32 ≤ z 0)

private noncomputable def E_cross (m : ℕ) : Finset (Set Point) := by
  classical
  exact (availableEdges (pts m)).filter
    (fun u => ∃ p : Fin m × Fin m, u = edgeOf m p)

private lemma edgeOf_mem_E_cross {m : ℕ} (hm : 0 < m) (p : Fin m × Fin m) :
    edgeOf m p ∈ E_cross m := by
  classical
  rw [E_cross, Finset.mem_filter]
  refine ⟨?_, p, rfl⟩
  rw [availableEdges, Finset.mem_image]
  refine ⟨(⟨p.1.1, by omega⟩, ⟨m + p.2.1, by omega⟩), ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [pts, p.1.isLt, show ¬ m + p.2.1 < m by omega, ptL_ne_ptR hm]
  · simp [pts, p.1.isLt, show ¬ m + p.2.1 < m by omega, edgeOf]

private lemma availableEdges_split {m : ℕ} (_hm : 0 < m) {s : Set Point}
    (hs : s ∈ availableEdges (pts m)) : s ∈ E_side m ∨ s ∈ E_cross m := by
  classical
  rw [availableEdges, Finset.mem_image] at hs
  rcases hs with ⟨⟨a, b⟩, hab, hseg⟩
  rw [Finset.mem_filter] at hab
  have hs_avail : s ∈ availableEdges (pts m) := by
    rw [availableEdges, Finset.mem_image]
    exact ⟨⟨a, b⟩, by rw [Finset.mem_filter]; exact hab, hseg⟩
  rcases lt_or_ge a.1 m with haL | haR <;> rcases lt_or_ge b.1 m with hbL | hbR
  · left
    rw [E_side, Finset.mem_filter]
    refine ⟨hs_avail, fun z hz => Or.inl ?_⟩
    rw [← hseg, segment_eq_image] at hz
    rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have ha0 : (pts m a) 0 ≤ 1 / 32 := by
      simp only [pts, haL, ↓reduceDIte]; rw [ptL_zero]; exact parab_le
    have hb0 : (pts m b) 0 ≤ 1 / 32 := by
      simp only [pts, hbL, ↓reduceDIte]; rw [ptL_zero]; exact parab_le
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · right
    rw [E_cross, Finset.mem_filter]
    refine ⟨hs_avail, (⟨a.1, haL⟩, ⟨b.1 - m, by omega⟩), ?_⟩
    rw [← hseg]
    simp [pts, haL, show ¬ b.1 < m by omega, edgeOf]
  · right
    rw [E_cross, Finset.mem_filter]
    refine ⟨hs_avail, (⟨b.1, hbL⟩, ⟨a.1 - m, by omega⟩), ?_⟩
    rw [← hseg, segment_symm]
    simp [pts, hbL, show ¬ a.1 < m by omega, edgeOf]
  · left
    rw [E_side, Finset.mem_filter]
    refine ⟨hs_avail, fun z hz => Or.inr ?_⟩
    rw [← hseg, segment_eq_image] at hz
    rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have ha0 : 31 / 32 ≤ (pts m a) 0 := by
      simp only [pts, show ¬ a.1 < m by omega, ↓reduceDIte]; rw [ptR_zero]
      linarith [parab_le (t := yCoord m ⟨a.1 - m, by omega⟩)]
    have hb0 : 31 / 32 ≤ (pts m b) 0 := by
      simp only [pts, show ¬ b.1 < m by omega, ↓reduceDIte]; rw [ptR_zero]
      linarith [parab_le (t := yCoord m ⟨b.1 - m, by omega⟩)]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

private lemma disjoint_E_side_E_cross {m : ℕ} : Disjoint (E_side m) (E_cross m) := by
  classical
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  rw [E_side, Finset.mem_filter] at hs1
  rw [E_cross, Finset.mem_filter] at hs2
  rcases hs2.2 with ⟨⟨i, j⟩, rfl⟩
  have hmid : ((1 / 2 : ℝ) • ptL m i + (1 / 2 : ℝ) • ptR m j) ∈ edgeOf m (i, j) := by
    rw [edgeOf, segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  have hp1 : parab (yCoord m i) ≤ 1 / 32 := parab_le
  have hp2 : parab (yCoord m j) ≤ 1 / 32 := parab_le
  have hmid_x : (((1 / 2 : ℝ) • ptL m i + (1 / 2 : ℝ) • ptR m j) 0) =
      (1 / 2 : ℝ) * parab (yCoord m i) + (1 / 2 : ℝ) * (1 - parab (yCoord m j)) := by
    rw [coord_add_smul, ptL_zero, ptR_zero]
  have hpi0 : 0 ≤ parab (yCoord m i) := by
    have hy := yCoord_mem_Ico (Fin.pos i) i
    exact parab_nonneg hy.1 hy.2.le
  have hpj0 : 0 ≤ parab (yCoord m j) := by
    have hy := yCoord_mem_Ico (Fin.pos j) j
    exact parab_nonneg hy.1 hy.2.le
  rcases hs1.2 _ hmid with hlow | hhigh
  · rw [hmid_x] at hlow; linarith
  · rw [hmid_x] at hhigh; linarith

private lemma side_cross_compat {m : ℕ} (hm : 0 < m)
    {s t : Set Point} (hs : s ∈ E_side m) (i j : Fin m) (ht : t = edgeOf m (i, j)) :
    s ∩ t ⊆ endpoints (pts m) s ∩ endpoints (pts m) t := by
  classical
  rw [E_side, Finset.mem_filter] at hs
  rcases hs with ⟨hs_avail, hs_side⟩
  rw [availableEdges, Finset.mem_image] at hs_avail
  rcases hs_avail with ⟨⟨a, b⟩, hab, hseg⟩
  rw [Finset.mem_filter] at hab
  have hab_ne : pts m a ≠ pts m b := hab.2
  have hent_t_L : ptL m i ∈ endpoints (pts m) t := by
    refine ⟨⟨i.1, by omega⟩, ⟨m + j.1, by omega⟩, ?_, ?_, Or.inl ?_⟩ <;>
      simp [pts, i.isLt, show ¬ m + j.1 < m by omega, ptL_ne_ptR hm, ht, edgeOf]
  have hent_t_R : ptR m j ∈ endpoints (pts m) t := by
    refine ⟨⟨i.1, by omega⟩, ⟨m + j.1, by omega⟩, ?_, ?_, Or.inr ?_⟩ <;>
      simp [pts, i.isLt, show ¬ m + j.1 < m by omega, ptL_ne_ptR hm, ht, edgeOf]
  have hpts_x : ∀ k : Fin (m + m),
      ((pts m k) 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      (k.1 < m → (pts m k) 0 ≤ 1 / 32) ∧ (m ≤ k.1 → 31 / 32 ≤ (pts m k) 0) := by
    intro k
    refine ⟨pts_in_box hm k 0, fun hk => ?_, fun hk => ?_⟩
    · simp only [pts, hk, ↓reduceDIte]; rw [ptL_zero]; exact parab_le
    · simp only [pts, show ¬ k.1 < m by omega, ↓reduceDIte]; rw [ptR_zero]
      linarith [parab_le (t := yCoord m ⟨k.1 - m, by omega⟩)]
  intro z ⟨hzs, hzt⟩
  rcases lt_or_ge a.1 m with haL | haR <;> rcases lt_or_ge b.1 m with hbL | hbR
  · have hza : ∀ w ∈ s, sideL m i w ≤ 0 := by
      intro w hw
      rw [← hseg, segment_eq_image] at hw
      rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rw [sideL_affine]
      have ha_le : sideL m i (pts m a) ≤ 0 := by
        simp only [pts, haL, ↓reduceDIte]
        rw [sideL_ptL]
        nlinarith [sq_nonneg (yCoord m ⟨a.1, haL⟩ - yCoord m i)]
      have hb_le : sideL m i (pts m b) ≤ 0 := by
        simp only [pts, hbL, ↓reduceDIte]
        rw [sideL_ptL]
        nlinarith [sq_nonneg (yCoord m ⟨b.1, hbL⟩ - yCoord m i)]
      nlinarith
    have hzt_ge : 0 ≤ sideL m i z := by
      rw [ht, edgeOf, segment_eq_image] at hzt
      rcases hzt with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rw [sideL_affine, sideL_ptL_self]
      nlinarith [sideL_ptR_pos hm i j]
    have hz_eq0 : sideL m i z = 0 := le_antisymm (hza z hzs) hzt_ge
    rw [ht, edgeOf, segment_eq_image] at hzt
    rcases hzt with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [sideL_affine, sideL_ptL_self] at hz_eq0
    have hθ0_eq : θ = 0 := by nlinarith [sideL_ptR_pos hm i j]
    subst hθ0_eq
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hzs ⊢
    refine ⟨?_, hent_t_L⟩
    rw [← hseg, segment_eq_image] at hzs
    rcases hzs with ⟨ϕ, ⟨hϕ0, hϕ1⟩, hϕ⟩
    have hϕ_side := congrArg (sideL m i) hϕ
    rw [sideL_ptL_self, sideL_affine] at hϕ_side
    have ha_le : sideL m i (pts m a) ≤ 0 := by
      simp only [pts, haL, ↓reduceDIte]
      rw [sideL_ptL]
      nlinarith [sq_nonneg (yCoord m ⟨a.1, haL⟩ - yCoord m i)]
    have hb_le : sideL m i (pts m b) ≤ 0 := by
      simp only [pts, hbL, ↓reduceDIte]
      rw [sideL_ptL]
      nlinarith [sq_nonneg (yCoord m ⟨b.1, hbL⟩ - yCoord m i)]
    by_cases hai : (⟨a.1, haL⟩ : Fin m) = i
    · refine ⟨a, b, hab_ne, hseg, Or.inl ?_⟩
      simp [pts, haL, hai]
    · have ha_neg : sideL m i (pts m a) < 0 := by
        simpa [pts, haL] using sideL_ptL_neg hm hai
      have hϕ1' : 0 ≤ 1 - ϕ := sub_nonneg.mpr hϕ1
      have hϕ1_eq : ϕ = 1 := by nlinarith
      subst hϕ1_eq
      simp only [sub_self, zero_smul, one_smul, zero_add] at hϕ
      refine ⟨a, b, hab_ne, hseg, Or.inr hϕ.symm⟩
  · exfalso
    have hmid : ((1 / 2 : ℝ) • pts m a + (1 / 2 : ℝ) • pts m b) ∈ s := by
      rw [← hseg, segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    rcases hs_side _ hmid with hm1 | hm2
    · have ha0 := (hpts_x a).1.1
      have ha1 := (hpts_x a).2.1 haL
      have hb0 := (hpts_x b).1.2
      have hb1 := (hpts_x b).2.2 hbR
      rw [coord_add_smul] at hm1
      linarith
    · have ha1 := (hpts_x a).2.1 haL
      have hb0 := (hpts_x b).1.2
      rw [coord_add_smul] at hm2
      linarith
  · exfalso
    have hmid : ((1 / 2 : ℝ) • pts m a + (1 / 2 : ℝ) • pts m b) ∈ s := by
      rw [← hseg, segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    rcases hs_side _ hmid with hm1 | hm2
    · have ha1 := (hpts_x a).2.2 haR
      have hb0 := (hpts_x b).1.1
      rw [coord_add_smul] at hm1
      linarith
    · have ha0 := (hpts_x a).1.2
      have hb1 := (hpts_x b).2.1 hbL
      rw [coord_add_smul] at hm2
      linarith
  · have hza : ∀ w ∈ s, sideR m j w ≤ 0 := by
      intro w hw
      rw [← hseg, segment_eq_image] at hw
      rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      rw [sideR_affine]
      have ha_le : sideR m j (pts m a) ≤ 0 := by
        simp only [pts, show ¬ a.1 < m by omega, ↓reduceDIte]
        rw [sideR_ptR]
        nlinarith [sq_nonneg (yCoord m ⟨a.1 - m, by omega⟩ - yCoord m j)]
      have hb_le : sideR m j (pts m b) ≤ 0 := by
        simp only [pts, show ¬ b.1 < m by omega, ↓reduceDIte]
        rw [sideR_ptR]
        nlinarith [sq_nonneg (yCoord m ⟨b.1 - m, by omega⟩ - yCoord m j)]
      nlinarith
    have hzt_ge : 0 ≤ sideR m j z := by
      rw [ht, edgeOf, segment_eq_image] at hzt
      rcases hzt with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      rw [sideR_affine, sideR_ptR_self]
      nlinarith [sideR_ptL_pos hm j i]
    have hz_eq0 : sideR m j z = 0 := le_antisymm (hza z hzs) hzt_ge
    rw [ht, edgeOf, segment_eq_image] at hzt
    rcases hzt with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    rw [sideR_affine, sideR_ptR_self] at hz_eq0
    have hθ1_eq : θ = 1 := by nlinarith [sideR_ptL_pos hm j i]
    subst hθ1_eq
    simp only [sub_self, zero_smul, one_smul, zero_add] at hzs ⊢
    refine ⟨?_, hent_t_R⟩
    rw [← hseg, segment_eq_image] at hzs
    rcases hzs with ⟨ϕ, ⟨hϕ0, hϕ1⟩, hϕ⟩
    have hϕ1' : 0 ≤ 1 - ϕ := sub_nonneg.mpr hϕ1
    have hϕ_side := congrArg (sideR m j) hϕ
    rw [sideR_ptR_self, sideR_affine] at hϕ_side
    have ha_le : sideR m j (pts m a) ≤ 0 := by
      simp only [pts, show ¬ a.1 < m by omega, ↓reduceDIte]
      rw [sideR_ptR]
      nlinarith [sq_nonneg (yCoord m ⟨a.1 - m, by omega⟩ - yCoord m j)]
    have hb_le : sideR m j (pts m b) ≤ 0 := by
      simp only [pts, show ¬ b.1 < m by omega, ↓reduceDIte]
      rw [sideR_ptR]
      nlinarith [sq_nonneg (yCoord m ⟨b.1 - m, by omega⟩ - yCoord m j)]
    by_cases haj : (⟨a.1 - m, by omega⟩ : Fin m) = j
    · refine ⟨a, b, hab_ne, hseg, Or.inl ?_⟩
      simp [pts, show ¬ a.1 < m by omega, haj]
    · have ha_neg : sideR m j (pts m a) < 0 := by
        simpa [pts, show ¬ a.1 < m by omega] using sideR_ptR_neg hm haj
      have hϕ1_eq : ϕ = 1 := by nlinarith
      subst hϕ1_eq
      simp only [sub_self, zero_smul, one_smul, zero_add] at hϕ
      refine ⟨a, b, hab_ne, hseg, Or.inr hϕ.symm⟩

private lemma cross_compat_of_le {m : ℕ} (hm : 0 < m) {i j i' j' : Fin m}
    (hi : i ≤ i') (hj : j ≤ j') (hne : (i, j) ≠ (i', j')) :
    edgeOf m (i, j) ∩ edgeOf m (i', j') ⊆
      endpoints (pts m) (edgeOf m (i, j)) ∩ endpoints (pts m) (edgeOf m (i', j')) := by
  have hent1 : ∀ a b : Fin m, ptL m a ∈ endpoints (pts m) (edgeOf m (a, b)) := by
    intro a b
    refine ⟨⟨a.1, by omega⟩, ⟨m + b.1, by omega⟩, ?_, ?_, Or.inl ?_⟩ <;>
      simp [pts, a.isLt, show ¬ m + b.1 < m by omega, ptL_ne_ptR hm, edgeOf]
  have hent2 : ∀ a b : Fin m, ptR m b ∈ endpoints (pts m) (edgeOf m (a, b)) := by
    intro a b
    refine ⟨⟨a.1, by omega⟩, ⟨m + b.1, by omega⟩, ?_, ?_, Or.inr ?_⟩ <;>
      simp [pts, a.isLt, show ¬ m + b.1 < m by omega, ptL_ne_ptR hm, edgeOf]
  intro z ⟨hz1, hz2⟩
  rcases eq_or_lt_of_le hi with rfl | hlt_i <;> rcases eq_or_lt_of_le hj with rfl | hlt_j
  · exact False.elim (hne rfl)
  · rw [edgeOf, segment_eq_image] at hz2
    rcases hz2 with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hz1_eq0 : cross (ptL m i) (ptR m j) ((1 - θ) • ptL m i + θ • ptR m j') = 0 := by
      rw [edgeOf, segment_eq_image] at hz1
      rcases hz1 with ⟨ϕ, _, hϕ⟩
      dsimp only at hϕ
      rw [← hϕ, cross_affine, cross_left, cross_right]
      ring
    rw [cross_affine, cross_left] at hz1_eq0
    have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hpos : 0 < cross (ptL m i) (ptR m j) (ptR m j') := (cross_ptR hm i j j').1 hlt_j
    have hθ : θ = 0 := by nlinarith
    subst hθ
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨hent1 i j, hent1 i j'⟩
  · rw [edgeOf, segment_eq_image] at hz2
    rcases hz2 with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hz1_eq0 : cross (ptL m i) (ptR m j) ((1 - θ) • ptL m i' + θ • ptR m j) = 0 := by
      rw [edgeOf, segment_eq_image] at hz1
      rcases hz1 with ⟨ϕ, _, hϕ⟩
      dsimp only at hϕ
      rw [← hϕ, cross_affine, cross_left, cross_right]
      ring
    rw [cross_affine, cross_right] at hz1_eq0
    have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hpos : 0 < cross (ptL m i) (ptR m j) (ptL m i') := (cross_ptL hm i j i').1 hlt_i
    have hθ : θ = 1 := by nlinarith
    subst hθ
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact ⟨hent2 i j, hent2 i' j⟩
  · exfalso
    have hz1_eq0 : cross (ptL m i) (ptR m j) z = 0 := by
      rw [edgeOf, segment_eq_image] at hz1
      rcases hz1 with ⟨ϕ, _, rfl⟩
      rw [cross_affine, cross_left, cross_right]
      ring
    rw [edgeOf, segment_eq_image] at hz2
    rcases hz2 with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    dsimp only at hz1_eq0
    rw [cross_affine] at hz1_eq0
    have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have h1 : 0 < cross (ptL m i) (ptR m j) (ptL m i') := (cross_ptL hm i j i').1 hlt_i
    have h2 : 0 < cross (ptL m i) (ptR m j) (ptR m j') := (cross_ptR hm i j j').1 hlt_j
    have hp1 : 0 ≤ (1 - θ) * cross (ptL m i) (ptR m j) (ptL m i') := mul_nonneg hθ1' h1.le
    rcases lt_or_eq_of_le hθ0 with hlt | rfl
    · have hp2 : 0 < θ * cross (ptL m i) (ptR m j) (ptR m j') := mul_pos hlt h2
      linarith
    · linarith

private lemma not_cross_compat_of_flip {m : ℕ} (hm : 0 < m) {a b a' b' : Fin m}
    (ha : a < a') (hb : b' < b) :
    ¬ (edgeOf m (a, b) ∩ edgeOf m (a', b') ⊆
      endpoints (pts m) (edgeOf m (a, b)) ∩ endpoints (pts m) (edgeOf m (a', b'))) := by
  intro hsub
  let A := cross (ptL m a) (ptR m b) (ptL m a')
  let B := -cross (ptL m a) (ptR m b) (ptR m b')
  let C := -cross (ptL m a') (ptR m b') (ptL m a)
  let D := cross (ptL m a') (ptR m b') (ptR m b)
  have hA : 0 < A := (cross_ptL hm a b a').1 ha
  have hB : 0 < B := neg_pos.mpr ((cross_ptR hm a b b').2 hb)
  have hC : 0 < C := neg_pos.mpr ((cross_ptL hm a' b' a).2 ha)
  have hD : 0 < D := (cross_ptR hm a' b' b).1 hb
  let lam : ℝ := C / (C + D)
  let mu : ℝ := A / (A + B)
  have hlam0 : 0 < lam := div_pos hC (add_pos hC hD)
  have hlam1 : lam < 1 := (div_lt_one (add_pos hC hD)).mpr (lt_add_of_pos_right C hD)
  have hmu0 : 0 < mu := div_pos hA (add_pos hA hB)
  have hmu1 : mu < 1 := (div_lt_one (add_pos hA hB)).mpr (lt_add_of_pos_right A hB)
  let z1 : Point := (1 - lam) • ptL m a + lam • ptR m b
  let z2 : Point := (1 - mu) • ptL m a' + mu • ptR m b'
  have hc1_1 : cross (ptL m a) (ptR m b) z1 = 0 := by
    rw [cross_affine, cross_left, cross_right]; ring
  have hc1_2 : cross (ptL m a') (ptR m b') z1 = 0 := by
    rw [cross_affine]
    have hCeq : cross (ptL m a') (ptR m b') (ptL m a) = -C := by dsimp [C]; ring
    have hDeq : cross (ptL m a') (ptR m b') (ptR m b) = D := rfl
    rw [hCeq, hDeq]
    dsimp [lam]
    have hCD : C + D ≠ 0 := (add_pos hC hD).ne'
    rw [one_sub_div hCD, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
    left; ring
  have hc2_1 : cross (ptL m a) (ptR m b) z2 = 0 := by
    rw [cross_affine]
    have hAeq : cross (ptL m a) (ptR m b) (ptL m a') = A := rfl
    have hBeq : cross (ptL m a) (ptR m b) (ptR m b') = -B := by dsimp [B]; ring
    rw [hAeq, hBeq]
    dsimp [mu]
    have hAB : A + B ≠ 0 := (add_pos hA hB).ne'
    rw [one_sub_div hAB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
    left; ring
  have hc2_2 : cross (ptL m a') (ptR m b') z2 = 0 := by
    rw [cross_affine, cross_left, cross_right]; ring
  let w : Point := z1 - z2
  have hw1 : ((ptR m b) 0 - (ptL m a) 0) * w 1 - ((ptR m b) 1 - (ptL m a) 1) * w 0 = 0 := by
    have hsub0 : cross (ptL m a) (ptR m b) z1 - cross (ptL m a) (ptR m b) z2 = 0 := by
      rw [hc1_1, hc2_1, sub_zero]
    dsimp [w, cross] at hsub0 ⊢
    linarith
  have hw2 : ((ptR m b') 0 - (ptL m a') 0) * w 1 -
      ((ptR m b') 1 - (ptL m a') 1) * w 0 = 0 := by
    have hsub0 : cross (ptL m a') (ptR m b') z1 - cross (ptL m a') (ptR m b') z2 = 0 := by
      rw [hc1_2, hc2_2, sub_zero]
    dsimp [w, cross] at hsub0 ⊢
    linarith
  have hdet : ((ptR m b) 0 - (ptL m a) 0) * ((ptR m b') 1 - (ptL m a') 1) -
      ((ptR m b) 1 - (ptL m a) 1) * ((ptR m b') 0 - (ptL m a') 0) = -B - A := by
    dsimp [A, B, cross]
    ring
  have hdet_ne : (-B - A) ≠ 0 := by linarith
  have hw0 : w 0 = 0 := by
    have : (((ptR m b) 0 - (ptL m a) 0) * ((ptR m b') 1 - (ptL m a') 1) -
        ((ptR m b) 1 - (ptL m a) 1) * ((ptR m b') 0 - (ptL m a') 0)) * w 0 = 0 := by
      linear_combination ((ptR m b') 0 - (ptL m a') 0) * hw1 - ((ptR m b) 0 - (ptL m a) 0) * hw2
    rw [hdet] at this
    exact (mul_eq_zero.mp this).resolve_left hdet_ne
  have hw1_0 : w 1 = 0 := by
    have hdx : (15 / 16 : ℝ) ≤ (ptR m b) 0 - (ptL m a) 0 := by
      rw [ptR_zero, ptL_zero]
      linarith [parab_le (t := yCoord m b), parab_le (t := yCoord m a)]
    rw [hw0, mul_zero, sub_zero] at hw1
    exact (mul_eq_zero.mp hw1).resolve_left (by linarith)
  have hz_eq : z1 = z2 := by
    apply sub_eq_zero.mp
    ext idx
    fin_cases idx <;> simp [w, hw0, hw1_0]
  have hz1_mem1 : z1 ∈ edgeOf m (a, b) := by
    rw [edgeOf, segment_eq_image]
    exact ⟨lam, ⟨hlam0.le, hlam1.le⟩, rfl⟩
  have hz1_mem2 : z1 ∈ edgeOf m (a', b') := by
    rw [hz_eq, edgeOf, segment_eq_image]
    exact ⟨mu, ⟨hmu0.le, hmu1.le⟩, rfl⟩
  have hz_end := (hsub ⟨hz1_mem1, hz1_mem2⟩).1
  have h0L : (ptL m a) 0 ≤ 1 / 32 := by rw [ptL_zero]; exact parab_le
  have h0R : 31 / 32 ≤ (ptR m b) 0 := by
    rw [ptR_zero]; linarith [parab_le (t := yCoord m b)]
  have hz1_0 : z1 0 = (1 - lam) * (ptL m a) 0 + lam * (ptR m b) 0 := by
    dsimp [z1]
  rcases hz_end with ⟨p, q, hpq, hseg, hpeq | hpeq⟩
  · have hmem_end : pts m p ∈ segment ℝ (ptL m a) (ptR m b) := by
      simpa [edgeOf, hseg] using left_mem_segment ℝ (pts m p) (pts m q)
    rcases pts_mem_segment_cross hm hmem_end with hL | hR
    · have := congrArg (fun v : Point => v 0) (hpeq.trans hL)
      rw [hz1_0] at this
      nlinarith
    · have := congrArg (fun v : Point => v 0) (hpeq.trans hR)
      rw [hz1_0] at this
      nlinarith
  · have hmem_end : pts m q ∈ segment ℝ (ptL m a) (ptR m b) := by
      simpa [edgeOf, hseg] using right_mem_segment ℝ (pts m p) (pts m q)
    rcases pts_mem_segment_cross hm hmem_end with hL | hR
    · have := congrArg (fun v : Point => v 0) (hpeq.trans hL)
      rw [hz1_0] at this
      nlinarith
    · have := congrArg (fun v : Point => v 0) (hpeq.trans hR)
      rw [hz1_0] at this
      nlinarith

private lemma cross_compat_iff {m : ℕ} (hm : 0 < m) (i j i' j' : Fin m)
    (hne : (i, j) ≠ (i', j')) :
    (edgeOf m (i, j) ∩ edgeOf m (i', j') ⊆
      endpoints (pts m) (edgeOf m (i, j)) ∩ endpoints (pts m) (edgeOf m (i', j'))) ↔
    ((i ≤ i' ∧ j ≤ j') ∨ (i' ≤ i ∧ j' ≤ j)) := by
  constructor
  · intro hsub
    by_contra hnot
    rcases lt_trichotomy i i' with ha | rfl | ha <;>
      rcases lt_trichotomy j j' with hb | rfl | hb
    · exact hnot (Or.inl ⟨ha.le, hb.le⟩)
    · exact hnot (Or.inl ⟨ha.le, le_rfl⟩)
    · exact not_cross_compat_of_flip hm ha hb hsub
    · exact hnot (Or.inl ⟨le_rfl, hb.le⟩)
    · exact hne rfl
    · exact hnot (Or.inr ⟨le_rfl, hb.le⟩)
    · have hsub' : edgeOf m (i', j') ∩ edgeOf m (i, j) ⊆
          endpoints (pts m) (edgeOf m (i', j')) ∩ endpoints (pts m) (edgeOf m (i, j)) := by
        simpa only [Set.inter_comm] using hsub
      exact not_cross_compat_of_flip hm ha hb hsub'
    · exact hnot (Or.inr ⟨ha.le, le_rfl⟩)
    · exact hnot (Or.inr ⟨ha.le, hb.le⟩)
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact cross_compat_of_le hm hi hj hne
    · have h := cross_compat_of_le hm hi hj hne.symm
      simpa only [Set.inter_comm] using h

def Chains (m : ℕ) : Finset (Finset (Fin m × Fin m)) :=
  Finset.univ.filter (fun S =>
    ∀ p ∈ S, ∀ q ∈ S, (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2))

private noncomputable def edgesOf (m : ℕ) (S : Finset (Fin m × Fin m)) : Finset (Set Point) := by
  classical
  exact S.image (edgeOf m)

private noncomputable def NC_side (m : ℕ) : Finset (Finset (Set Point)) := by
  classical
  exact (E_side m).powerset.filter (fun G₁ =>
    ∀ s ∈ G₁, ∀ t ∈ G₁, s ≠ t → s ∩ t ⊆ endpoints (pts m) s ∩ endpoints (pts m) t)

private lemma edgesOf_inj {m : ℕ} (hm : 0 < m) : Function.Injective (edgesOf m) := by
  classical
  intro S₁ S₂ h
  ext p
  have hinj : Function.Injective (edgeOf m) := by
    intro a b hab
    have := crossSeg_inj hm hab
    exact Prod.ext this.1 this.2
  rw [← hinj.mem_finset_image (s := S₁), ← hinj.mem_finset_image (s := S₂)]
  change edgeOf m p ∈ edgesOf m S₁ ↔ edgeOf m p ∈ edgesOf m S₂
  rw [h]

private lemma edgesOf_subset_E_cross {m : ℕ} (hm : 0 < m) (S : Finset (Fin m × Fin m)) :
    edgesOf m S ⊆ E_cross m := by
  classical
  intro s hs
  rw [edgesOf, Finset.mem_image] at hs
  rcases hs with ⟨p, _, rfl⟩
  exact edgeOf_mem_E_cross hm p

private lemma G1_union_edgesOf_mem_nc {m : ℕ} (hm : 0 < m)
    {G₁ : Finset (Set Point)} {S : Finset (Fin m × Fin m)}
    (hG₁ : G₁ ∈ NC_side m) (hS : S ∈ Chains m) :
    G₁ ∪ edgesOf m S ∈ noncrossingGraphs (pts m) := by
  classical
  rw [NC_side, Finset.mem_filter, Finset.mem_powerset] at hG₁
  rw [Chains, Finset.mem_filter] at hS
  rw [noncrossingGraphs, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.union_subset ?_ ?_, fun s hs t ht hst => ?_⟩
  · exact Finset.Subset.trans hG₁.1 (Finset.filter_subset _ _)
  · exact Finset.Subset.trans (edgesOf_subset_E_cross hm S) (Finset.filter_subset _ _)
  · rw [Finset.mem_union] at hs ht
    rcases hs with hs1 | hs2 <;> rcases ht with ht1 | ht2
    · exact hG₁.2 s hs1 t ht1 hst
    · rw [edgesOf, Finset.mem_image] at ht2
      rcases ht2 with ⟨⟨i, j⟩, _, rfl⟩
      exact side_cross_compat hm (hG₁.1 hs1) i j rfl
    · rw [edgesOf, Finset.mem_image] at hs2
      rcases hs2 with ⟨⟨i, j⟩, _, rfl⟩
      have h := side_cross_compat hm (hG₁.1 ht1) i j rfl
      simpa only [Set.inter_comm] using h
    · rw [edgesOf, Finset.mem_image] at hs2 ht2
      rcases hs2 with ⟨⟨i, j⟩, hp1, rfl⟩
      rcases ht2 with ⟨⟨i', j'⟩, hp2, rfl⟩
      have hne : (i, j) ≠ (i', j') := fun h => hst (congrArg (edgeOf m) h)
      exact (cross_compat_iff hm i j i' j' hne).2 (hS.2 (i, j) hp1 (i', j') hp2)

lemma meanTotalLength_ge_chain {m : ℕ} (hm : 0 < m) :
    (15 / 16 : ℝ) * (∑ S ∈ Chains m, (S.card : ℝ)) / ((Chains m).card : ℝ) ≤
      meanTotalLength (pts m) := by
  classical
  let φ : Finset (Set Point) × Finset (Fin m × Fin m) → Finset (Set Point) :=
    fun p => p.1 ∪ edgesOf m p.2
  have hbij : Set.BijOn φ ((NC_side m ×ˢ Chains m : Finset _) : Set _)
      ((noncrossingGraphs (pts m) : Finset _) : Set _) := by
    refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ heq => ?_, fun G hG => ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (G1_union_edgesOf_mem_nc hm hp.1 hp.2)
    · simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have hp1_1 := hp₁.1
      have hp2_1 := hp₂.1
      rw [NC_side, Finset.mem_filter, Finset.mem_powerset] at hp1_1 hp2_1
      have hdisj1 : Disjoint p₁.1 (edgesOf m p₁.2) :=
        disjoint_E_side_E_cross.mono hp1_1.1 (edgesOf_subset_E_cross hm p₁.2)
      have hdisj2 : Disjoint p₂.1 (edgesOf m p₂.2) :=
        disjoint_E_side_E_cross.mono hp2_1.1 (edgesOf_subset_E_cross hm p₂.2)
      have h1 : (φ p₁) ∩ E_side m = p₁.1 := by
        ext s
        simp only [φ, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hs1 | hs2, hsE⟩
          · exact hs1
          · exact False.elim (Finset.disjoint_left.mp disjoint_E_side_E_cross hsE
              (edgesOf_subset_E_cross hm p₁.2 hs2))
        · intro hs
          exact ⟨Or.inl hs, hp1_1.1 hs⟩
      have h2 : (φ p₂) ∩ E_side m = p₂.1 := by
        ext s
        simp only [φ, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hs1 | hs2, hsE⟩
          · exact hs1
          · exact False.elim (Finset.disjoint_left.mp disjoint_E_side_E_cross hsE
              (edgesOf_subset_E_cross hm p₂.2 hs2))
        · intro hs
          exact ⟨Or.inl hs, hp2_1.1 hs⟩
      have hp1_fst : p₁.1 = p₂.1 := by rw [← h1, ← h2, heq]
      have h3 : (φ p₁) ∩ E_cross m = edgesOf m p₁.2 := by
        ext s
        simp only [φ, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hs1 | hs2, hsC⟩
          · exact False.elim (Finset.disjoint_left.mp disjoint_E_side_E_cross (hp1_1.1 hs1) hsC)
          · exact hs2
        · intro hs
          exact ⟨Or.inr hs, edgesOf_subset_E_cross hm p₁.2 hs⟩
      have h4 : (φ p₂) ∩ E_cross m = edgesOf m p₂.2 := by
        ext s
        simp only [φ, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hs1 | hs2, hsC⟩
          · exact False.elim (Finset.disjoint_left.mp disjoint_E_side_E_cross (hp2_1.1 hs1) hsC)
          · exact hs2
        · intro hs
          exact ⟨Or.inr hs, edgesOf_subset_E_cross hm p₂.2 hs⟩
      have hp1_snd : p₁.2 = p₂.2 := edgesOf_inj hm (by rw [← h3, ← h4, heq])
      exact Prod.ext hp1_fst hp1_snd
    · simp only [Finset.mem_coe, noncrossingGraphs, Finset.mem_filter, Finset.mem_powerset] at hG
      let G₁ := G ∩ E_side m
      let S := Finset.univ.filter (fun p : Fin m × Fin m => edgeOf m p ∈ G)
      have hG₁_mem : G₁ ∈ NC_side m := by
        rw [NC_side, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.inter_subset_right, fun s hs t ht hst => ?_⟩
        exact hG.2 s (Finset.mem_inter.mp hs).1 t (Finset.mem_inter.mp ht).1 hst
      have hS_mem : S ∈ Chains m := by
        rw [Chains, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun p hp q hq => ?_⟩
        by_cases hpq : p = q
        · subst hpq; exact Or.inl ⟨le_rfl, le_rfl⟩
        · have hpG : edgeOf m p ∈ G := (Finset.mem_filter.mp hp).2
          have hqG : edgeOf m q ∈ G := (Finset.mem_filter.mp hq).2
          have hne : edgeOf m p ≠ edgeOf m q := fun h =>
            hpq (Prod.ext (crossSeg_inj hm h).1 (crossSeg_inj hm h).2)
          exact (cross_compat_iff hm p.1 p.2 q.1 q.2 hpq).1 (hG.2 _ hpG _ hqG hne)
      have hG_eq : φ (G₁, S) = G := by
        ext s
        dsimp [φ, G₁, S, edgesOf]
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro (⟨hsG, _⟩ | ⟨p, hp, rfl⟩)
          · exact hsG
          · exact (Finset.mem_filter.mp hp).2
        · intro hsG
          rcases availableEdges_split hm (hG.1 hsG) with hs1 | hs2
          · exact Or.inl ⟨hsG, hs1⟩
          · right
            rw [E_cross, Finset.mem_filter] at hs2
            rcases hs2.2 with ⟨p, rfl⟩
            exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsG⟩, rfl⟩
      exact ⟨(G₁, S), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hG₁_mem, hS_mem⟩), hG_eq⟩
  have hcard : (noncrossingGraphs (pts m)).card = (NC_side m).card * (Chains m).card := by
    rw [← Finset.card_product (NC_side m) (Chains m)]
    exact (Finset.card_bij (fun p _ => φ p)
      (fun p hp => (hbij.mapsTo (Finset.mem_coe.mpr hp)))
      (fun p₁ hp₁ p₂ hp₂ h => hbij.injOn (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) h)
      (fun G hG => by
        rcases hbij.surjOn (Finset.mem_coe.mpr hG) with ⟨p, hp, rfl⟩
        exact ⟨p, Finset.mem_coe.mpr hp, rfl⟩)).symm
  have hsum_ge :
      ((NC_side m).card : ℝ) * ((15 / 16 : ℝ) * ∑ S ∈ Chains m, (S.card : ℝ)) ≤
        ∑ G ∈ noncrossingGraphs (pts m), ∑ s ∈ G, Metric.diam s := by
    have hbij_sum :
        ∑ G ∈ noncrossingGraphs (pts m), ∑ s ∈ G, Metric.diam s =
          ∑ p ∈ NC_side m ×ˢ Chains m, ∑ s ∈ φ p, Metric.diam s := by
      rw [← Finset.sum_bij (fun p _ => φ p)
        (fun p hp => (hbij.mapsTo (Finset.mem_coe.mpr hp)))
        (fun p₁ hp₁ p₂ hp₂ h => hbij.injOn (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) h)
        (fun G hG => by
          rcases hbij.surjOn (Finset.mem_coe.mpr hG) with ⟨p, hp, rfl⟩
          exact ⟨p, Finset.mem_coe.mpr hp, rfl⟩)
        (fun _ _ => rfl)]
    rw [hbij_sum]
    have hterm : ∀ p ∈ NC_side m ×ˢ Chains m,
        (15 / 16 : ℝ) * (p.2.card : ℝ) ≤ ∑ s ∈ φ p, Metric.diam s := by
      intro p hp
      rw [Finset.mem_product] at hp
      have hp1 := hp.1
      rw [NC_side, Finset.mem_filter, Finset.mem_powerset] at hp1
      have hdisj : Disjoint p.1 (edgesOf m p.2) :=
        disjoint_E_side_E_cross.mono hp1.1 (edgesOf_subset_E_cross hm p.2)
      dsimp [φ]
      rw [Finset.sum_union hdisj]
      have hnonneg : 0 ≤ ∑ s ∈ p.1, Metric.diam s :=
        Finset.sum_nonneg (fun _ _ => Metric.diam_nonneg)
      have hcross_sum : (15 / 16 : ℝ) * (p.2.card : ℝ) ≤ ∑ s ∈ edgesOf m p.2, Metric.diam s := by
        have h1 : ∑ s ∈ edgesOf m p.2, (15 / 16 : ℝ) ≤ ∑ s ∈ edgesOf m p.2, Metric.diam s := by
          apply Finset.sum_le_sum
          intro s hs
          rw [edgesOf, Finset.mem_image] at hs
          rcases hs with ⟨q, _, rfl⟩
          exact crossSeg_diam_ge hm q.1 q.2
        have hcard_edges : (edgesOf m p.2).card = p.2.card := by
          rw [edgesOf, Finset.card_image_of_injective]
          intro a b hab
          exact Prod.ext (crossSeg_inj hm hab).1 (crossSeg_inj hm hab).2
        rw [Finset.sum_const, hcard_edges, nsmul_eq_mul] at h1
        linarith
      linarith
    calc
      ((NC_side m).card : ℝ) * ((15 / 16 : ℝ) * ∑ S ∈ Chains m, (S.card : ℝ))
          = ∑ p ∈ NC_side m ×ˢ Chains m, (15 / 16 : ℝ) * (p.2.card : ℝ) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      _ ≤ ∑ p ∈ NC_side m ×ˢ Chains m, ∑ s ∈ φ p, Metric.diam s := Finset.sum_le_sum hterm
  have hNC_pos : (0 : ℝ) < (NC_side m).card := by
    have h0 : ∅ ∈ NC_side m := by
      rw [NC_side, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset _, fun s hs => absurd hs (Finset.notMem_empty s)⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, h0⟩)
  have hCh_pos : (0 : ℝ) < (Chains m).card := by
    have h0 : ∅ ∈ Chains m := by
      rw [Chains, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, h0⟩)
  dsimp [meanTotalLength]
  rw [hcard, Nat.cast_mul, le_div_iff₀ (mul_pos hNC_pos hCh_pos)]
  calc
    (15 / 16 : ℝ) * (∑ S ∈ Chains m, (S.card : ℝ)) / ((Chains m).card : ℝ) *
        (((NC_side m).card : ℝ) * ((Chains m).card : ℝ))
        = ((NC_side m).card : ℝ) * ((15 / 16 : ℝ) * ∑ S ∈ Chains m, (S.card : ℝ)) *
            (((Chains m).card : ℝ) / ((Chains m).card : ℝ)) := by ring
    _ = ((NC_side m).card : ℝ) * ((15 / 16 : ℝ) * ∑ S ∈ Chains m, (S.card : ℝ)) := by
      rw [div_self hCh_pos.ne', mul_one]
    _ ≤ ∑ G ∈ noncrossingGraphs (pts m), ∑ s ∈ G, Metric.diam s := hsum_ge

private lemma chains_card_ge {m : ℕ} (hm : 0 < m) :
    2 ^ (2 * m - 1) ≤ (Chains m).card := by
  classical
  let M : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 = 0 ∨ p.2.1 = m - 1)
  have hM_sub : M.powerset ⊆ Chains m := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Chains, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p hp q hq => ?_⟩
    have hpM := Finset.mem_filter.mp (hS hp)
    have hqM := Finset.mem_filter.mp (hS hq)
    rcases hpM.2 with hp0 | hpm <;> rcases hqM.2 with hq0 | hqm
    · rcases le_total p.2 q.2 with h | h
      · exact Or.inl ⟨Fin.le_def.mpr (by omega), h⟩
      · exact Or.inr ⟨Fin.le_def.mpr (by omega), h⟩
    · exact Or.inl ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by have := p.2.isLt; omega)⟩
    · exact Or.inr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by have := q.2.isLt; omega)⟩
    · rcases le_total p.1 q.1 with h | h
      · exact Or.inl ⟨h, Fin.le_def.mpr (by omega)⟩
      · exact Or.inr ⟨h, Fin.le_def.mpr (by omega)⟩
  have hM_eq : M = (Finset.univ.image (fun j : Fin m => (⟨0, hm⟩, j))) ∪
      (Finset.univ.image (fun i : Fin m => (i, ⟨m - 1, by omega⟩))) := by
    ext p
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨p.2, Prod.ext (Fin.ext (by simp [h])) rfl⟩
      · exact Or.inr ⟨p.1, Prod.ext rfl (Fin.ext (by simp [h]))⟩
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hinter : ((Finset.univ.image (fun j : Fin m => (⟨0, hm⟩, j))) ∩
      (Finset.univ.image (fun i : Fin m => (i, ⟨m - 1, by omega⟩)))).card = 1 := by
    have heq : (Finset.univ.image (fun j : Fin m => ((⟨0, hm⟩ : Fin m), j))) ∩
        (Finset.univ.image (fun i : Fin m => (i, (⟨m - 1, by omega⟩ : Fin m)))) =
        ({((⟨0, hm⟩ : Fin m), (⟨m - 1, by omega⟩ : Fin m))} : Finset (Fin m × Fin m)) := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, ⟨i, hi⟩⟩
        have h1 : i = ⟨0, hm⟩ := congrArg Prod.fst hi
        have h2 : j = ⟨m - 1, by omega⟩ := (congrArg Prod.snd hi).symm
        subst h1 h2; rfl
      · rintro rfl
        exact ⟨⟨⟨m - 1, by omega⟩, rfl⟩, ⟨⟨0, hm⟩, rfl⟩⟩
    rw [heq, Finset.card_singleton]
  have hM_card : M.card = 2 * m - 1 := by
    rw [hM_eq]
    have huc := Finset.card_union_add_card_inter
      (Finset.univ.image (fun j : Fin m => ((⟨0, hm⟩ : Fin m), j)))
      (Finset.univ.image (fun i : Fin m => (i, (⟨m - 1, by omega⟩ : Fin m))))
    have hc1 : (Finset.univ.image (fun j : Fin m => ((⟨0, hm⟩ : Fin m), j))).card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
        Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.image (fun i : Fin m => (i, (⟨m - 1, by omega⟩ : Fin m)))).card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    rw [hc1, hc2, hinter] at huc
    omega
  calc
    2 ^ (2 * m - 1) = M.powerset.card := by rw [Finset.card_powerset, hM_card]
    _ ≤ (Chains m).card := Finset.card_le_card hM_sub

private noncomputable def rk {m : ℕ} (S : Finset (Fin m × Fin m)) (p : Fin m × Fin m) : ℕ := by
  classical
  exact (S.filter (fun q => q.1.1 + q.2.1 < p.1.1 + p.2.1)).card

private noncomputable def encA {m : ℕ} (S : Finset (Fin m × Fin m)) : Finset ℕ := by
  classical
  exact S.image (fun p => p.1.1 + rk S p)

private noncomputable def encB {m : ℕ} (S : Finset (Fin m × Fin m)) : Finset ℕ := by
  classical
  exact S.image (fun p => p.2.1 + rk S p)

private lemma chain_sum_lt_of_ne {m : ℕ} {S : Finset (Fin m × Fin m)} (hS : S ∈ Chains m)
    {p q : Fin m × Fin m} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    p.1.1 + p.2.1 ≠ q.1.1 + q.2.1 := by
  rw [Chains, Finset.mem_filter] at hS
  rcases hS.2 p hp q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : p.1.1 < q.1.1 ∨ p.2.1 < q.2.1 := by
      by_contra hnot
      apply hpq
      ext <;> omega
    omega
  · have : q.1.1 < p.1.1 ∨ q.2.1 < p.2.1 := by
      by_contra hnot
      apply hpq
      ext <;> omega
    omega

private lemma chain_mono_of_sum_lt {m : ℕ} {S : Finset (Fin m × Fin m)} (hS : S ∈ Chains m)
    {p q : Fin m × Fin m} (hp : p ∈ S) (hq : q ∈ S) (hlt : p.1.1 + p.2.1 < q.1.1 + q.2.1) :
    p.1.1 ≤ q.1.1 ∧ p.2.1 ≤ q.2.1 ∧ rk S p < rk S q := by
  classical
  rw [Chains, Finset.mem_filter] at hS
  have hpq : p.1.1 ≤ q.1.1 ∧ p.2.1 ≤ q.2.1 := by
    rcases hS.2 p hp q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · have : q.1.1 ≤ p.1.1 ∧ q.2.1 ≤ p.2.1 := ⟨h1, h2⟩
      omega
  refine ⟨hpq.1, hpq.2, ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨hp, hlt⟩
    · rw [Finset.mem_filter]; simp
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, lt_trans hu.2 hlt⟩

private lemma encA_filter_card {m : ℕ} {S : Finset (Fin m × Fin m)} (hS : S ∈ Chains m)
    {p : Fin m × Fin m} (hp : p ∈ S) :
    ((encA S).filter (fun x => x < p.1.1 + rk S p)).card = rk S p := by
  classical
  have hsub : (encA S).filter (fun x => x < p.1.1 + rk S p) =
      (S.filter (fun q => q.1.1 + q.2.1 < p.1.1 + p.2.1)).image (fun q => q.1.1 + rk S q) := by
    ext x
    simp only [encA, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hlt⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · by_cases hpq : p = q
        · subst hpq; exact lt_irrefl _ hlt
        · exact chain_sum_lt_of_ne hS hp hq hpq heq
      · have hm := chain_mono_of_sum_lt hS hp hq hgt
        omega
    · rintro ⟨q, ⟨hq, hsum⟩, rfl⟩
      have hm := chain_mono_of_sum_lt hS hq hp hsum
      exact ⟨⟨q, hq, rfl⟩, by omega⟩
  rw [hsub, Finset.card_image_of_injOn]
  · rfl
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne (chain_sum_lt_of_ne hS hq₁.1 hq₂.1 hne) with hlt | hgt
    · have hm := chain_mono_of_sum_lt hS hq₁.1 hq₂.1 hlt; omega
    · have hm := chain_mono_of_sum_lt hS hq₂.1 hq₁.1 hgt; omega

private lemma encB_filter_card {m : ℕ} {S : Finset (Fin m × Fin m)} (hS : S ∈ Chains m)
    {p : Fin m × Fin m} (hp : p ∈ S) :
    ((encB S).filter (fun x => x < p.2.1 + rk S p)).card = rk S p := by
  classical
  have hsub : (encB S).filter (fun x => x < p.2.1 + rk S p) =
      (S.filter (fun q => q.1.1 + q.2.1 < p.1.1 + p.2.1)).image (fun q => q.2.1 + rk S q) := by
    ext x
    simp only [encB, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hlt⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · by_cases hpq : p = q
        · subst hpq; exact lt_irrefl _ hlt
        · exact chain_sum_lt_of_ne hS hp hq hpq heq
      · have hm := chain_mono_of_sum_lt hS hp hq hgt
        omega
    · rintro ⟨q, ⟨hq, hsum⟩, rfl⟩
      have hm := chain_mono_of_sum_lt hS hq hp hsum
      exact ⟨⟨q, hq, rfl⟩, by omega⟩
  rw [hsub, Finset.card_image_of_injOn]
  · rfl
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne (chain_sum_lt_of_ne hS hq₁.1 hq₂.1 hne) with hlt | hgt
    · have hm := chain_mono_of_sum_lt hS hq₁.1 hq₂.1 hlt; omega
    · have hm := chain_mono_of_sum_lt hS hq₂.1 hq₁.1 hgt; omega

private lemma rk_inj {m : ℕ} {S : Finset (Fin m × Fin m)} (hS : S ∈ Chains m) :
    Set.InjOn (rk S) (S : Set _) := by
  intro p hp q hq heq
  by_contra hne
  rcases lt_or_gt_of_ne (chain_sum_lt_of_ne hS hp hq hne) with hlt | hgt
  · have hm := chain_mono_of_sum_lt hS hp hq hlt; omega
  · have hm := chain_mono_of_sum_lt hS hq hp hgt; omega

private lemma enc_injOn {m : ℕ} :
    Set.InjOn (fun S : Finset (Fin m × Fin m) => (encA S, encB S)) ((Chains m : Finset _) : Set _) := by
  classical
  intro S₁ hS₁ S₂ hS₂ heq
  have hA : encA S₁ = encA S₂ := congrArg Prod.fst heq
  have hB : encB S₁ = encB S₂ := congrArg Prod.snd heq
  have hsub : ∀ {T₁ T₂ : Finset (Fin m × Fin m)}, T₁ ∈ Chains m → T₂ ∈ Chains m →
      encA T₁ = encA T₂ → encB T₁ = encB T₂ → T₁ ⊆ T₂ := by
    intro T₁ T₂ hT₁ hT₂ hTA hTB p₁ hp₁
    have hx : p₁.1.1 + rk T₁ p₁ ∈ encA T₂ := by
      rw [← hTA, encA, Finset.mem_image]
      exact ⟨p₁, hp₁, rfl⟩
    have hy : p₁.2.1 + rk T₁ p₁ ∈ encB T₂ := by
      rw [← hTB, encB, Finset.mem_image]
      exact ⟨p₁, hp₁, rfl⟩
    rw [encA, Finset.mem_image] at hx
    rw [encB, Finset.mem_image] at hy
    rcases hx with ⟨p₂, hp₂, hp₂_eq⟩
    rcases hy with ⟨p₂', hp₂', hp₂'_eq⟩
    have hrk2 : rk T₂ p₂ = rk T₁ p₁ := by
      rw [← encA_filter_card hT₂ hp₂, hp₂_eq, ← hTA, encA_filter_card hT₁ hp₁]
    have hrk2' : rk T₂ p₂' = rk T₁ p₁ := by
      rw [← encB_filter_card hT₂ hp₂', hp₂'_eq, ← hTB, encB_filter_card hT₁ hp₁]
    have hp2_eq : p₂ = p₂' := rk_inj hT₂ hp₂ hp₂' (hrk2.trans hrk2'.symm)
    subst hp2_eq
    have hfst : p₂.1 = p₁.1 := Fin.ext (by omega)
    have hsnd : p₂.2 = p₁.2 := Fin.ext (by omega)
    have hp_eq : p₁ = p₂ := Prod.ext hfst.symm hsnd.symm
    rwa [hp_eq]
  exact Finset.Subset.antisymm (hsub hS₁ hS₂ hA hB) (hsub hS₂ hS₁ hA.symm hB.symm)

private lemma chains_card_eq_le {m r : ℕ} (hr : r ≤ m) :
    ((Chains m).filter (fun S => S.card = r)).card ≤ (Nat.choose (2 * m) r) ^ 2 := by
  classical
  let T := (Finset.range (m + r)).powersetCard r ×ˢ (Finset.range (m + r)).powersetCard r
  have hmaps : ∀ S ∈ (Chains m).filter (fun S => S.card = r), (encA S, encB S) ∈ T := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hS_ch := hS.1
    have hS_card := hS.2
    have hca : (encA S).card = r := by
      rw [encA, Finset.card_image_of_injOn]
      · exact hS_card
      · intro q₁ hq₁ q₂ hq₂ heq
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne (chain_sum_lt_of_ne hS_ch hq₁ hq₂ hne) with hlt | hgt
        · have hm := chain_mono_of_sum_lt hS_ch hq₁ hq₂ hlt; omega
        · have hm := chain_mono_of_sum_lt hS_ch hq₂ hq₁ hgt; omega
    have hcb : (encB S).card = r := by
      rw [encB, Finset.card_image_of_injOn]
      · exact hS_card
      · intro q₁ hq₁ q₂ hq₂ heq
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne (chain_sum_lt_of_ne hS_ch hq₁ hq₂ hne) with hlt | hgt
        · have hm := chain_mono_of_sum_lt hS_ch hq₁ hq₂ hlt; omega
        · have hm := chain_mono_of_sum_lt hS_ch hq₂ hq₁ hgt; omega
    have hsubA : encA S ⊆ Finset.range (m + r) := by
      intro x hx
      rw [encA, Finset.mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_range]
      have hrk : rk S p < r := by
        rw [← hS_card]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, hp, by simp⟩
        · exact Finset.filter_subset _ _
      have hp1 : p.1.1 < m := p.1.isLt
      omega
    have hsubB : encB S ⊆ Finset.range (m + r) := by
      intro x hx
      rw [encB, Finset.mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_range]
      have hrk : rk S p < r := by
        rw [← hS_card]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, hp, by simp⟩
        · exact Finset.filter_subset _ _
      have hp2 : p.2.1 < m := p.2.isLt
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubA, hca⟩,
      Finset.mem_powersetCard.mpr ⟨hsubB, hcb⟩⟩
  have hle1 : ((Chains m).filter (fun S => S.card = r)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun S => (encA S, encB S)) hmaps
    intro S₁ h₁ S₂ h₂ heq
    exact enc_injOn (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) heq
  have hTcard : T.card = (Nat.choose (m + r) r) ^ 2 := by
    dsimp [T]
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_range, sq]
  have hchoose : Nat.choose (m + r) r ≤ Nat.choose (2 * m) r :=
    Nat.choose_le_choose r (by omega)
  exact le_trans hle1 (hTcard ▸ Nat.pow_le_pow_left hchoose 2)

private lemma choose_16k_r_bound (k r : ℕ) (hr : r ≤ k) :
    (Nat.choose (16 * k) r : ℝ) ≤ (9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k := by
  have hbin : (Nat.choose (16 * k) r : ℝ) * (1 / 8 : ℝ) ^ r ≤ (1 + (1 / 8 : ℝ)) ^ (16 * k) := by
    have hmem : r ∈ Finset.range (16 * k + 1) := Finset.mem_range.mpr (by omega)
    have hpow2 : (1 + (1 / 8 : ℝ)) ^ (16 * k) =
        ∑ j ∈ Finset.range (16 * k + 1),
          (1 / 8 : ℝ) ^ j * (1 : ℝ) ^ (16 * k - j) * (Nat.choose (16 * k) j : ℝ) := by
      simpa [add_comm] using add_pow (1 / 8 : ℝ) (1 : ℝ) (16 * k)
    have hsingle2 := Finset.single_le_sum (f := fun j => (1 / 8 : ℝ) ^ j * (1 : ℝ) ^ (16 * k - j) *
        (Nat.choose (16 * k) j : ℝ)) (fun j _ => by positivity) hmem
    rw [← hpow2] at hsingle2
    simpa [one_pow, mul_one, mul_comm] using hsingle2
  have hnum : (1 + (1 / 8 : ℝ)) ^ (16 * k) = (9 / 8 : ℝ) ^ (16 * k) := by norm_num
  rw [hnum] at hbin
  have h8 : (8 : ℝ) ^ r * ((Nat.choose (16 * k) r : ℝ) * (1 / 8 : ℝ) ^ r) ≤
      (8 : ℝ) ^ r * (9 / 8 : ℝ) ^ (16 * k) := by
    gcongr
  have hcancel : (8 : ℝ) ^ r * ((Nat.choose (16 * k) r : ℝ) * (1 / 8 : ℝ) ^ r) =
      (Nat.choose (16 * k) r : ℝ) := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  have hpow8 : (8 : ℝ) ^ r ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hr
  have h98_nn : 0 ≤ (9 / 8 : ℝ) ^ (16 * k) := by positivity
  calc
    (Nat.choose (16 * k) r : ℝ) ≤ (8 : ℝ) ^ r * (9 / 8 : ℝ) ^ (16 * k) := by linarith
    _ ≤ (8 : ℝ) ^ k * (9 / 8 : ℝ) ^ (16 * k) := mul_le_mul_of_nonneg_right hpow8 h98_nn
    _ = (9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k := mul_comm _ _

lemma chain_sum_ge (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * ((Chains (8 * k)).card : ℝ) / 2 ≤
      ∑ S ∈ Chains (8 * k), (S.card : ℝ) := by
  classical
  let m := 8 * k
  let small := (Chains m).filter (fun S => S.card ≤ k)
  let large := (Chains m).filter (fun S => k < S.card)
  have hsmall_sub : small = (Finset.range (k + 1)).biUnion (fun r => (Chains m).filter (fun S => S.card = r)) := by
    ext S
    simp only [small, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hS, hle⟩
      exact ⟨S.card, Nat.lt_succ_of_le hle, hS, rfl⟩
    · rintro ⟨r, hr, hS, rfl⟩
      exact ⟨hS, Nat.lt_succ_iff.mp hr⟩
  have hsmall_card : (small.card : ℝ) ≤ (k + 1 : ℝ) * ((9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k) ^ 2 := by
    have hbi := Finset.card_biUnion_le (s := Finset.range (k + 1))
      (t := fun r => (Chains m).filter (fun S => S.card = r))
    have hle_sum : ∑ r ∈ Finset.range (k + 1),
          (((Chains m).filter (fun S => S.card = r)).card : ℝ) ≤
        ∑ r ∈ Finset.range (k + 1), ((9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k) ^ 2 := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_range] at hr
      have h1 := chains_card_eq_le (m := m) (r := r) (by omega)
      have hm16 : 2 * m = 16 * k := by dsimp [m]; omega
      rw [hm16] at h1
      have h1r : (((Chains m).filter (fun S => S.card = r)).card : ℝ) ≤
          (Nat.choose (16 * k) r : ℝ) ^ 2 := by exact_mod_cast h1
      exact le_trans h1r (pow_le_pow_left₀ (by positivity) (choose_16k_r_bound k r (by omega)) 2)
    have hle_real : (small.card : ℝ) ≤
        ∑ r ∈ Finset.range (k + 1),
          (((Chains m).filter (fun S => S.card = r)).card : ℝ) := by
      rw [hsmall_sub, ← Nat.cast_sum]
      exact_mod_cast hbi
    calc
      (small.card : ℝ) ≤ ∑ r ∈ Finset.range (k + 1), ((9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k) ^ 2 :=
        le_trans hle_real hle_sum
      _ = (k + 1 : ℝ) * ((9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
  have hk_pow : (2 * ((k : ℝ) + 1)) ≤ (4 : ℝ) ^ k := by
    clear hsmall_card hsmall_sub small large
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      push_cast
      have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
      rw [h4]
      have h1 : (2 : ℝ) ≤ (4 : ℝ) ^ n := by
        have hn1 : 1 ≤ n := hn
        calc (2 : ℝ) ≤ (4 : ℝ) ^ 1 := by norm_num
        _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
      linarith
  have h2small : 2 * (small.card : ℝ) ≤ ((Chains m).card : ℝ) := by
    have hc2 : ((9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k) ^ 2 = ((9 / 8 : ℝ) ^ 32 * 64) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul,
        show 16 * k * 2 = 32 * k by ring, show k * 2 = 2 * k by ring,
        pow_mul (9 / 8 : ℝ) 32 k, pow_mul (8 : ℝ) 2 k, ← mul_pow]
      norm_num
    have hconst : (4 : ℝ) * ((9 / 8 : ℝ) ^ 32 * 64) ≤ 32768 := by norm_num
    have hpow_le : (4 * ((9 / 8 : ℝ) ^ 32 * 64)) ^ k ≤ (32768 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hconst k
    have h32768 : (32768 : ℝ) ^ k = (2 : ℝ) ^ (15 * k) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ 15 by norm_num, ← pow_mul]
    have h2pow : (2 : ℝ) ^ (15 * k) ≤ (2 : ℝ) ^ (2 * m - 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      dsimp [m]; omega
    have hch : (2 : ℝ) ^ (2 * m - 1) ≤ ((Chains m).card : ℝ) := by
      exact_mod_cast chains_card_ge (m := m) (by dsimp [m]; omega)
    calc
      2 * (small.card : ℝ) ≤ 2 * ((k + 1 : ℝ) * ((9 / 8 : ℝ) ^ (16 * k) * (8 : ℝ) ^ k) ^ 2) := by
        linarith
      _ = (2 * ((k : ℝ) + 1)) * ((9 / 8 : ℝ) ^ 32 * 64) ^ k := by rw [hc2]; ring
      _ ≤ (4 : ℝ) ^ k * ((9 / 8 : ℝ) ^ 32 * 64) ^ k := by
        gcongr
      _ = (4 * ((9 / 8 : ℝ) ^ 32 * 64)) ^ k := by rw [← mul_pow]
      _ ≤ (32768 : ℝ) ^ k := hpow_le
      _ = (2 : ℝ) ^ (15 * k) := h32768
      _ ≤ (2 : ℝ) ^ (2 * m - 1) := h2pow
      _ ≤ ((Chains m).card : ℝ) := hch
  have hpart : (Chains m).card = small.card + large.card := by
    have hdisj : Disjoint small large := by
      rw [Finset.disjoint_left]
      intro S hs hl
      rw [Finset.mem_filter] at hs hl
      omega
    have hu : small ∪ large = Chains m := by
      ext S
      simp only [small, large, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : S.card ≤ k
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, Nat.lt_of_not_le hle⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hlarge_ge : ((Chains m).card : ℝ) / 2 ≤ (large.card : ℝ) := by
    have : ((Chains m).card : ℝ) = (small.card : ℝ) + (large.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hsum_large : ∑ S ∈ large, (S.card : ℝ) ≤ ∑ S ∈ Chains m, (S.card : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro _ _ _; positivity
  have hlarge_lb : ((k + 1 : ℕ) : ℝ) * (large.card : ℝ) ≤ ∑ S ∈ large, (S.card : ℝ) := by
    have hterm : ∑ S ∈ large, ((k + 1 : ℕ) : ℝ) ≤ ∑ S ∈ large, (S.card : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.mem_filter] at hS
      exact_mod_cast hS.2
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hterm
    exact hterm
  calc
    ((k + 1 : ℕ) : ℝ) * ((Chains m).card : ℝ) / 2
        ≤ ((k + 1 : ℕ) : ℝ) * (large.card : ℝ) := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    _ ≤ ∑ S ∈ large, (S.card : ℝ) := hlarge_lb
    _ ≤ ∑ S ∈ Chains m, (S.card : ℝ) := hsum_large

end OMA.P_mo_168327

/-- Disproves `OMA.S_mo_168327.main`: the mean total length of non-crossing graphs on `n` points
in `[0, 1]²` grows at least linearly in `n`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168327.main) := by
  intro ⟨C, hC⟩
  obtain ⟨k, hk_lt⟩ := exists_nat_gt (max C 0 * 3 + 1)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := lt_of_le_of_lt (by linarith [le_max_right C 0]) hk_lt
    exact_mod_cast this.le
  let m := 8 * k
  have hm : 0 < m := by dsimp [m]; omega
  have hmean_le : OMA.S_mo_168327.meanTotalLength (OMA.P_mo_168327.pts m) ≤ C :=
    hC (m + m) (OMA.P_mo_168327.pts m) (OMA.P_mo_168327.pts_in_box hm)
  have hmean_ge1 := OMA.P_mo_168327.meanTotalLength_ge_chain hm
  have hmean_ge2 := OMA.P_mo_168327.chain_sum_ge k hk1
  have hCh_pos : (0 : ℝ) < (OMA.P_mo_168327.Chains m).card := by
    have h0 : ∅ ∈ OMA.P_mo_168327.Chains m := by
      rw [OMA.P_mo_168327.Chains, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun p hp => by simp at hp⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, h0⟩)
  have hlb : (15 / 32 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ OMA.S_mo_168327.meanTotalLength (OMA.P_mo_168327.pts m) := by
    have h1 : (15 / 32 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        (15 / 16 : ℝ) * (∑ S ∈ OMA.P_mo_168327.Chains m, (S.card : ℝ)) /
          ((OMA.P_mo_168327.Chains m).card : ℝ) := by
      rw [le_div_iff₀ hCh_pos]
      have h2 : (15 / 16 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((OMA.P_mo_168327.Chains m).card : ℝ) / 2) ≤
          (15 / 16 : ℝ) * ∑ S ∈ OMA.P_mo_168327.Chains m, (S.card : ℝ) := by
        gcongr
      linarith
    exact le_trans h1 hmean_ge1
  have hC_le : C ≤ max C 0 := le_max_left C 0
  push_cast at hlb
  linarith
