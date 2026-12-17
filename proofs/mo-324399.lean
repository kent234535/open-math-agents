import OMAStatements.S_mo_324399

/-!
# Proof of `OMA.S_mo_324399.main`

For every `n ≥ 1`, we take the reflection map `μ(x, y) = 2 ⟨x, y⟩ x - y` on
`S^{2n-1} × S^{2n-1} → S^{2n-1}` together with its Hopf construction
`f : S^{4n-1} → S^{2n}`. We verify:
1. `μ` maps `S^{2n-1} × S^{2n-1}` into `S^{2n-1}`, and `f` maps `S^{4n-1}` into `S^{2n}`
   with the exact polar values and continuity moduli;
2. the left slice `y ↦ μ(e₀, y)` has unique preimage `{e₀}` of `e₀` with tangent scaling
   `c₂ = -1`;
3. the right slice `x ↦ μ(x, e₀)` has exact two-point preimage `{e₀, -e₀}` of `e₀` with
   tangent scalings `c₁_pos = 2` and `c₁_neg = -2`;
4. since `2n - 1` is odd, the orientation-weighted bidegree product has absolute value `2`.
-/

namespace OMA.S_mo_324399.Proof

open OMA.S_mo_324399

/-- Reflection map `μ(x, y) = 2 ⟨x, y⟩ x - y` on `ℝ^m × ℝ^m`. -/
private def reflMap {m : ℕ} (x y : Fin m → ℝ) : Fin m → ℝ :=
  fun i => 2 * dot x y * x i - y i

/-- Hopf construction `H(μ) : S^{4n-1} → S^{2n}` for the reflection map `μ`. -/
private noncomputable def hopfRefl {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × ℝ :=
  if normSq p.1 = 0 then (fun _ => 0, -1)
  else
    (fun i =>
      2 * (2 * dot p.1 p.2 / Real.sqrt (normSq p.1) * p.1 i -
        Real.sqrt (normSq p.1) * p.2 i),
      normSq p.1 - normSq p.2)

private lemma normSq_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma normSq_eq_zero_iff {m : ℕ} (x : Fin m → ℝ) :
    normSq x = 0 ↔ x = fun _ => 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).mp h
    funext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · intro h
    subst h
    simp [normSq, dot]

private lemma normSq_pos_of_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ fun _ => 0) :
    0 < normSq x := by
  have hne : normSq x ≠ 0 := by
    intro h0
    exact hx ((normSq_eq_zero_iff x).mp h0)
  exact lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hne)

private lemma normSq_sub_linear {m : ℕ} (a b : ℝ) (x y : Fin m → ℝ) :
    normSq (fun i => a * x i - b * y i) =
      a ^ 2 * normSq x - 2 * a * b * dot x y + b ^ 2 * normSq y := by
  unfold normSq dot
  have hterm :
      ∀ i : Fin m,
        (a * x i - b * y i) * (a * x i - b * y i) =
          a ^ 2 * (x i * x i) - 2 * a * b * (x i * y i) + b ^ 2 * (y i * y i) := by
    intro i
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma normSq_neg {m : ℕ} (x : Fin m → ℝ) :
    normSq (fun i => -x i) = normSq x := by
  unfold normSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dot_scale {m : ℕ} (r s : ℝ) (x y : Fin m → ℝ) :
    dot (fun i => x i / r) (fun i => y i / s) = dot x y / (r * s) := by
  unfold dot
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma normSq_reflMap {m : ℕ} (x y : Fin m → ℝ)
    (hx : normSq x = 1) (hy : normSq y = 1) :
    normSq (reflMap x y) = 1 := by
  have h : reflMap x y = fun i => (2 * dot x y) * x i - 1 * y i := by
    funext i
    simp [reflMap]
  rw [h, normSq_sub_linear, hx, hy]
  ring

private lemma hopfRefl_snd {m : ℕ} (x y : Fin m → ℝ) (hxy : normSq x + normSq y = 1) :
    (hopfRefl (x, y)).2 = normSq x - normSq y := by
  unfold hopfRefl
  split_ifs with hx
  · linarith
  · rfl

private lemma normSq_hopfRefl {m : ℕ} (x y : Fin m → ℝ) (hxy : normSq x + normSq y = 1) :
    normSq (hopfRefl (x, y)).1 + ((hopfRefl (x, y)).2) ^ 2 = 1 := by
  unfold hopfRefl
  split_ifs with hx
  · simp [normSq, dot]
  · have hxnn : 0 ≤ normSq x := normSq_nonneg x
    have hxpos : 0 < normSq x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hrpos : 0 < Real.sqrt (normSq x) := Real.sqrt_pos.mpr hxpos
    have hrne : Real.sqrt (normSq x) ≠ 0 := ne_of_gt hrpos
    have hr2 : Real.sqrt (normSq x) ^ 2 = normSq x := Real.sq_sqrt hxnn
    have hfst :
        (fun i =>
          2 * (2 * dot x y / Real.sqrt (normSq x) * x i -
            Real.sqrt (normSq x) * y i)) =
        fun i => (4 * dot x y / Real.sqrt (normSq x)) * x i -
          (2 * Real.sqrt (normSq x)) * y i := by
      funext i
      ring
    dsimp only
    rw [hfst, normSq_sub_linear]
    have h1 :
        (4 * dot x y / Real.sqrt (normSq x)) ^ 2 * normSq x -
            2 * (4 * dot x y / Real.sqrt (normSq x)) * (2 * Real.sqrt (normSq x)) * dot x y +
            (2 * Real.sqrt (normSq x)) ^ 2 * normSq y =
          4 * normSq x * normSq y := by
      field_simp [hrne]
      have hr4 : Real.sqrt (normSq x) ^ 4 = normSq x ^ 2 := by
        calc
          Real.sqrt (normSq x) ^ 4 = (Real.sqrt (normSq x) ^ 2) ^ 2 := by ring
          _ = normSq x ^ 2 := by rw [hr2]
      rw [hr4, hr2]
      ring
    rw [h1]
    nlinarith

private lemma hopfRefl_zero_left {m : ℕ} (y : Fin m → ℝ) :
    hopfRefl (fun _ => 0, y) = (fun _ => 0, -1) := by
  unfold hopfRefl
  have h0 : normSq (fun _ : Fin m => (0 : ℝ)) = 0 := by simp [normSq, dot]
  simp [h0]

private lemma hopfRefl_zero_right {m : ℕ} (x : Fin m → ℝ) (hx : normSq x = 1) :
    hopfRefl (x, fun _ => 0) = (fun _ => 0, 1) := by
  unfold hopfRefl
  have hdot : dot x (fun _ => 0) = 0 := by simp [dot]
  have hy0 : normSq (fun _ : Fin m => (0 : ℝ)) = 0 := by simp [normSq, dot]
  simp [hdot, hx, hy0]

private lemma hopfRefl_eq_scaled_reflMap {m : ℕ} (x y : Fin m → ℝ)
    (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    hopfRefl (x, y) =
      (fun i => 2 * Real.sqrt (normSq x) * Real.sqrt (normSq y) *
          reflMap (fun j => x j / Real.sqrt (normSq x))
            (fun j => y j / Real.sqrt (normSq y)) i,
        normSq x - normSq y) := by
  have hxpos : 0 < normSq x := normSq_pos_of_ne_zero hx
  have hypos : 0 < normSq y := normSq_pos_of_ne_zero hy
  have hxne : normSq x ≠ 0 := ne_of_gt hxpos
  have hrne : Real.sqrt (normSq x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
  have hsne : Real.sqrt (normSq y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hypos)
  unfold hopfRefl
  rw [if_neg hxne]
  refine Prod.ext ?_ rfl
  funext i
  simp only [reflMap, dot_scale]
  field_simp [hrne, hsne]

private lemma hopfRefl_cont_moduli {m : ℕ} (x y : Fin m → ℝ)
    (hxy : normSq x + normSq y = 1) :
    normSq (hopfRefl (x, y)).1 + ((hopfRefl (x, y)).2 + 1) ^ 2 = 4 * normSq x ∧
    normSq (hopfRefl (x, y)).1 + ((hopfRefl (x, y)).2 - 1) ^ 2 = 4 * normSq y := by
  have hsphere := normSq_hopfRefl x y hxy
  have hsnd := hopfRefl_snd x y hxy
  constructor <;> nlinarith

private lemma dot_basisZero_left {n : ℕ} (hn : 1 ≤ n) (y : Fin (2 * n) → ℝ) :
    dot (basisZero n) y = y ⟨0, by omega⟩ := by
  unfold dot basisZero
  have h0 : (⟨0, by omega⟩ : Fin (2 * n)) ∈ (Finset.univ : Finset (Fin (2 * n))) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hi
    have hval : i.val ≠ 0 := by
      intro hv
      apply hi
      exact Fin.ext hv
    simp [hval]
  · intro habs
    exact absurd h0 habs

private lemma dot_basisZero_right {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ) :
    dot x (basisZero n) = x ⟨0, by omega⟩ := by
  have hcomm : dot x (basisZero n) = dot (basisZero n) x := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm]
  exact dot_basisZero_left hn x

private lemma normSq_basisZero {n : ℕ} (hn : 1 ≤ n) :
    normSq (basisZero n) = 1 := by
  unfold normSq
  rw [dot_basisZero_left hn]
  simp [basisZero]

private lemma left_slice_preimage {n : ℕ} (hn : 1 ≤ n) (y : Fin (2 * n) → ℝ) :
    reflMap (basisZero n) y = basisZero n ↔ y = basisZero n := by
  constructor
  · intro h
    have h0 : (reflMap (basisZero n) y) ⟨0, by omega⟩ = basisZero n ⟨0, by omega⟩ :=
      congrFun h ⟨0, by omega⟩
    simp only [reflMap, dot_basisZero_left hn, basisZero, ↓reduceIte] at h0
    have hy0 : y ⟨0, by omega⟩ = 1 := by linarith
    funext i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]
      simpa [basisZero] using hy0
    · have hi_eq : (reflMap (basisZero n) y) i = basisZero n i := congrFun h i
      simp only [reflMap, dot_basisZero_left hn, basisZero, if_neg hi] at hi_eq
      simp only [basisZero, if_neg hi]
      linarith
  · intro h
    subst h
    funext i
    by_cases hi : i.val = 0
    · simp only [reflMap, dot_basisZero_left hn, basisZero, hi, ↓reduceIte]
      norm_num
    · simp [reflMap, dot_basisZero_left hn, basisZero, hi]

private lemma diff_zero_coord {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ)
    (hx : normSq x = 1) :
    x ⟨0, by omega⟩ - 1 = -(normSq (fun j => x j - basisZero n j)) / 2 := by
  have hlin :
      normSq (fun j => x j - basisZero n j) =
        normSq (fun j => 1 * x j - 1 * basisZero n j) := by
    congr 1
    funext j
    ring
  rw [hlin, normSq_sub_linear, hx, normSq_basisZero hn, dot_basisZero_right hn]
  linarith

private lemma left_slice_taylor {n : ℕ} (hn : 1 ≤ n) (y : Fin (2 * n) → ℝ)
    (hy : normSq y = 1) :
    normSq (fun i => reflMap (basisZero n) y i -
      (basisZero n i + (-1) * tangentProj (fun j => y j - basisZero n j) i)) ≤
      1 * (normSq (fun j => y j - basisZero n j)) ^ 2 := by
  have hsum :
      normSq (fun i => reflMap (basisZero n) y i -
        (basisZero n i + (-1) * tangentProj (fun j => y j - basisZero n j) i)) =
        (y ⟨0, by omega⟩ - 1) ^ 2 := by
    unfold normSq dot
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [reflMap, dot_basisZero_left hn, basisZero, tangentProj, ↓reduceIte]
      ring
    · intro i _ hi
      have hval : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
      simp only [reflMap, dot_basisZero_left hn, basisZero, tangentProj, if_neg hval]
      ring
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hsum, diff_zero_coord hn y hy]
  have hsq : 0 ≤ (normSq (fun j => y j - basisZero n j)) ^ 2 := sq_nonneg _
  nlinarith

private lemma right_slice_preimage {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ) :
    reflMap x (basisZero n) = basisZero n ↔
      x = basisZero n ∨ x = fun i => -basisZero n i := by
  constructor
  · intro h
    have h0 : (reflMap x (basisZero n)) ⟨0, by omega⟩ = basisZero n ⟨0, by omega⟩ :=
      congrFun h ⟨0, by omega⟩
    simp only [reflMap, dot_basisZero_right hn, basisZero, ↓reduceIte] at h0
    have hfac : (x ⟨0, by omega⟩ - 1) * (x ⟨0, by omega⟩ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx1 | hxm1
    · left
      have hx0 : x ⟨0, by omega⟩ = 1 := by linarith
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        simpa [basisZero] using hx0
      · have hi_eq : (reflMap x (basisZero n)) i = basisZero n i := congrFun h i
        simp only [reflMap, dot_basisZero_right hn, basisZero, if_neg hi] at hi_eq
        simp only [basisZero, if_neg hi]
        nlinarith
    · right
      have hx0 : x ⟨0, by omega⟩ = -1 := by linarith
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        simpa [basisZero] using hx0
      · have hi_eq : (reflMap x (basisZero n)) i = basisZero n i := congrFun h i
        simp only [reflMap, dot_basisZero_right hn, basisZero, if_neg hi] at hi_eq
        simp only [basisZero, if_neg hi]
        nlinarith
  · intro h
    rcases h with rfl | rfl
    · funext i
      by_cases hi : i.val = 0
      · simp only [reflMap, dot_basisZero_right hn, basisZero, hi, ↓reduceIte]
        norm_num
      · simp [reflMap, dot_basisZero_right hn, basisZero, hi]
    · funext i
      by_cases hi : i.val = 0
      · simp only [reflMap, dot_basisZero_right hn, basisZero, hi, ↓reduceIte]
        norm_num
      · simp [reflMap, dot_basisZero_right hn, basisZero, hi]

private lemma right_slice_taylor_pos {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ)
    (hx : normSq x = 1) :
    normSq (fun i => reflMap x (basisZero n) i -
      (basisZero n i + 2 * tangentProj (fun j => x j - basisZero n j) i)) ≤
      4 * (normSq (fun j => x j - basisZero n j)) ^ 2 := by
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let v : Fin (2 * n) → ℝ := fun j => x j - basisZero n j
  have hv0 : v i0 = -(normSq v) / 2 := diff_zero_coord hn x hx
  have hx0 : x i0 = 1 + v i0 := by
    simp only [v, i0, basisZero, ↓reduceIte]
    ring
  have hsplit :
      normSq (fun i => reflMap x (basisZero n) i -
        (basisZero n i + 2 * tangentProj v i)) =
      (2 * v i0 * (2 + v i0)) ^ 2 +
        ∑ i ∈ Finset.univ.erase i0, (2 * v i0 * v i) ^ 2 := by
    unfold normSq dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    congr 1
    · simp only [reflMap, dot_basisZero_right hn, basisZero, tangentProj, i0, ↓reduceIte]
      have hx0' : x ⟨0, by omega⟩ = 1 + v i0 := hx0
      rw [hx0']
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hval : i.val ≠ 0 := fun hv => hne (Fin.ext hv)
      have hvi : v i = x i := by simp [v, basisZero, if_neg hval]
      simp only [reflMap, dot_basisZero_right hn, basisZero, tangentProj, if_neg hval]
      have hx0' : x ⟨0, by omega⟩ = 1 + v i0 := hx0
      rw [hx0', hvi]
      ring
  have herase :
      ∑ i ∈ Finset.univ.erase i0, (2 * v i0 * v i) ^ 2 =
        4 * (v i0) ^ 2 * (normSq v - (v i0) ^ 2) := by
    have h1 :
        ∑ i ∈ Finset.univ.erase i0, (2 * v i0 * v i) ^ 2 =
          4 * (v i0) ^ 2 * ∑ i ∈ Finset.univ.erase i0, v i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : (v i0) ^ 2 + ∑ i ∈ Finset.univ.erase i0, v i * v i = normSq v := by
      unfold normSq dot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      ring
    have h3 : ∑ i ∈ Finset.univ.erase i0, v i * v i = normSq v - (v i0) ^ 2 := by linarith
    rw [h1, h3]
  rw [hsplit, herase]
  have hnv : 0 ≤ normSq v := normSq_nonneg v
  have hval_eq :
      (2 * v i0 * (2 + v i0)) ^ 2 + 4 * (v i0) ^ 2 * (normSq v - (v i0) ^ 2) =
        (normSq v) ^ 2 * (4 - normSq v) := by
    rw [hv0]
    ring
  rw [hval_eq]
  have hcub : 0 ≤ (normSq v) ^ 2 * normSq v := mul_nonneg (sq_nonneg _) hnv
  nlinarith

private lemma reflMap_neg_left {m : ℕ} (x y : Fin m → ℝ) :
    reflMap (fun i => -x i) y = reflMap x y := by
  funext i
  have hdot : dot (fun j => -x j) y = -dot x y := by
    unfold dot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [reflMap, hdot]
  ring

private lemma right_slice_taylor_neg {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ)
    (hx : normSq x = 1) :
    normSq (fun i => reflMap x (basisZero n) i -
      (basisZero n i + (-2) * tangentProj (fun j => x j + basisZero n j) i)) ≤
      4 * (normSq (fun j => x j + basisZero n j)) ^ 2 := by
  have hneg : normSq (fun i => -x i) = 1 := by
    rw [normSq_neg, hx]
  have hpos := right_slice_taylor_pos hn (fun i => -x i) hneg
  have hlhs :
      (fun i => reflMap (fun j => -x j) (basisZero n) i -
        (basisZero n i + 2 * tangentProj (fun j => -x j - basisZero n j) i)) =
      fun i => reflMap x (basisZero n) i -
        (basisZero n i + (-2) * tangentProj (fun j => x j + basisZero n j) i) := by
    funext i
    rw [reflMap_neg_left]
    by_cases hi : i.val = 0
    · simp [tangentProj, hi]
    · simp only [tangentProj, if_neg hi]
      ring
  have hrhs :
      normSq (fun j => -x j - basisZero n j) =
        normSq (fun j => x j + basisZero n j) := by
    have heq : (fun j => -x j - basisZero n j) = fun j => -(x j + basisZero n j) := by
      funext j
      ring
    rw [heq, normSq_neg]
  rw [hlhs, hrhs] at hpos
  exact hpos

private lemma orientSign_pos_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    orientSign (c ^ k) = 1 := by
  have hp : 0 < c ^ k := pow_pos hc k
  simp [orientSign, hp]

private lemma orientSign_neg_odd_pow {c : ℝ} (hc : c < 0) (n : ℕ) (hn : 1 ≤ n) :
    orientSign (c ^ (2 * n - 1)) = -1 := by
  have hk : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  rw [hk, pow_succ, pow_mul]
  have hsq : 0 < (c ^ 2) ^ (n - 1) := pow_pos (sq_pos_of_neg hc) (n - 1)
  have hneg : (c ^ 2) ^ (n - 1) * c < 0 := mul_neg_of_pos_of_neg hsq hc
  have hnotpos : ¬ (0 < (c ^ 2) ^ (n - 1) * c) := not_lt.mpr (le_of_lt hneg)
  simp [orientSign, hnotpos, hneg]

end OMA.S_mo_324399.Proof

theorem OMA.solution : type_of% @OMA.S_mo_324399.main := by
  intro n hn
  refine ⟨OMA.S_mo_324399.Proof.reflMap, OMA.S_mo_324399.Proof.hopfRefl, 2, -2, -1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact OMA.S_mo_324399.Proof.normSq_reflMap x y hx hy
  · intro x y hxy
    exact OMA.S_mo_324399.Proof.normSq_hopfRefl x y hxy
  · intro y _
    exact OMA.S_mo_324399.Proof.hopfRefl_zero_left y
  · intro x hx
    exact OMA.S_mo_324399.Proof.hopfRefl_zero_right x hx
  · intro x y _ hx hy
    exact OMA.S_mo_324399.Proof.hopfRefl_eq_scaled_reflMap x y hx hy
  · intro x y hxy
    exact OMA.S_mo_324399.Proof.hopfRefl_cont_moduli x y hxy
  · intro y _
    exact OMA.S_mo_324399.Proof.left_slice_preimage hn y
  · norm_num
  · refine ⟨1, fun y hy => OMA.S_mo_324399.Proof.left_slice_taylor hn y hy⟩
  · intro x _
    exact OMA.S_mo_324399.Proof.right_slice_preimage hn x
  · norm_num
  · norm_num
  · refine ⟨4,
      fun x hx => OMA.S_mo_324399.Proof.right_slice_taylor_pos hn x hx,
      fun x hx => OMA.S_mo_324399.Proof.right_slice_taylor_neg hn x hx⟩
  · rw [OMA.S_mo_324399.Proof.orientSign_pos_pow (by norm_num : (0 : ℝ) < 2),
      OMA.S_mo_324399.Proof.orientSign_neg_odd_pow (by norm_num : (-2 : ℝ) < 0) n hn,
      OMA.S_mo_324399.Proof.orientSign_neg_odd_pow (by norm_num : (-1 : ℝ) < 0) n hn]
    norm_num
