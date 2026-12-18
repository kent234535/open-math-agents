import OMAStatements.S_mo_270151

namespace OMA.S_mo_270151

universe u v

/-! ### Section 1: Molecule Evaluation & Metric Utilities -/

private theorem evalMol_add {X : Type u} (f : X → ℝ) (μ ν : Molecule X) :
    evalMol f (addMol μ ν) = evalMol f μ + evalMol f ν := by
  induction μ with
  | nil => simp [addMol, evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [addMol] at ih ⊢
    simp only [List.cons_append, evalMol, ih, add_assoc]

private theorem evalMol_neg {X : Type u} (f : X → ℝ) (μ : Molecule X) :
    evalMol f (negMol μ) = - evalMol f μ := by
  induction μ with
  | nil => simp [negMol, evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [negMol] at ih ⊢
    simp only [List.map_cons, evalMol, ih, neg_mul, neg_add]

private theorem evalMol_push {X : Type u} {Y : Type v} (T : X → Y) (f : Y → ℝ) (μ : Molecule X) :
    evalMol f (pushMol T μ) = evalMol (fun x => f (T x)) μ := by
  induction μ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [pushMol] at ih ⊢
    simp only [List.map_cons, evalMol, ih]

private theorem evalMol_scale {X : Type u} (c : ℝ) (f : X → ℝ) (μ : Molecule X) :
    evalMol (fun x => c * f x) μ = c * evalMol f μ := by
  induction μ with
  | nil => simp [evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨a, x⟩
    simp only [evalMol]
    rw [ih, mul_add, mul_left_comm]

private theorem evalMol_zero {X : Type u} {f : X → ℝ} (hf : ∀ x : X, f x = 0) (μ : Molecule X) :
    evalMol f μ = 0 := by
  induction μ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, x⟩
    simp only [evalMol, hf x, mul_zero, zero_add]
    exact ih

private theorem abs_dist_sub_le {X : Type u} (M : PointedMetric X) (x y z : X) :
    |M.dist x z - M.dist y z| ≤ M.dist x y := by
  rw [abs_le]
  constructor
  · have h := M.dist_triangle y x z
    rw [M.dist_symm y x] at h
    exact neg_le_sub_iff_le_add.mpr (by rw [add_comm]; exact h)
  · exact sub_le_iff_le_add.mpr (M.dist_triangle x y z)

private theorem abs_min_sub_min_le {a₁ a₂ b₁ b₂ d : ℝ}
    (h1 : |a₁ - b₁| ≤ d) (h2 : |a₂ - b₂| ≤ d) :
    |min a₁ a₂ - min b₁ b₂| ≤ d := by
  rw [abs_le] at h1 h2 ⊢
  constructor
  · have hle : min b₁ b₂ ≤ min a₁ a₂ + d := by
      rw [min_add]
      refine le_min ?_ ?_
      · exact le_trans (min_le_left b₁ b₂) (neg_le_sub_iff_le_add.mp h1.1)
      · exact le_trans (min_le_right b₁ b₂) (neg_le_sub_iff_le_add.mp h2.1)
    exact neg_le_sub_iff_le_add.mpr hle
  · have hle : min a₁ a₂ ≤ d + min b₁ b₂ := by
      rw [add_min]
      refine le_min ?_ ?_
      · exact le_trans (min_le_left a₁ a₂) (sub_le_iff_le_add.mp h1.2)
      · exact le_trans (min_le_right a₁ a₂) (sub_le_iff_le_add.mp h2.2)
    exact sub_le_iff_le_add.mpr hle

/-! ### Section 2: Part 1 — Exact KR Isometry & Functorial Pushforward -/

private theorem part1_kr_isometry :
    ∀ (X : Type u) (M : PointedMetric X) (x y : X),
      IsExactKRNorm M [(1, x), (-1, y)] (M.dist x y) := by
  intro X M x y
  constructor
  · intro f hf
    have hev : evalMol f [(1, x), (-1, y)] = f x - f y := by
      simp [evalMol, sub_eq_add_neg]
    rw [hev]
    exact hf.2 x y
  · intro K' hK'
    let f : X → ℝ := fun z => M.dist z y - M.dist M.base y
    have hf : IsLip0Unit M f := by
      refine ⟨by simp [f], fun u v => ?_⟩
      have hsub : f u - f v = M.dist u y - M.dist v y := by simp [f]
      rw [hsub]
      exact abs_dist_sub_le M u v y
    have hbd := hK' f hf
    have hev : evalMol f [(1, x), (-1, y)] = M.dist x y := by
      simp [evalMol, f, M.dist_self]
    rw [hev, abs_of_nonneg (M.dist_nonneg x y)] at hbd
    exact hbd

private theorem part1_pushforward :
    ∀ (X : Type u) (Y : Type v) (MX : PointedMetric X) (MY : PointedMetric Y)
      (T : X → Y) (C : ℝ),
      0 ≤ C → T MX.base = MY.base →
      (∀ x₁ x₂ : X, MY.dist (T x₁) (T x₂) ≤ C * MX.dist x₁ x₂) →
      ∀ (μ : Molecule X) (K : ℝ), KRBound MX μ K → KRBound MY (pushMol T μ) (C * K) := by
  intro X Y MX MY T C hC hbase hLip μ K hK f hf
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hzero : ∀ x : X, f (T x) = 0 := by
      intro x
      have h1 : MY.dist (T x) MY.base ≤ 0 := by
        rw [← hbase]
        simpa using hLip x MX.base
      have hTx : T x = MY.base := MY.eq_of_dist_zero _ _ (le_antisymm h1 (MY.dist_nonneg _ _))
      rw [hTx, hf.1]
    rw [evalMol_push, evalMol_zero hzero, abs_zero, zero_mul]
  · let g : X → ℝ := fun x => C⁻¹ * f (T x)
    have hg : IsLip0Unit MX g := by
      refine ⟨by simp [g, hbase, hf.1], fun x₁ x₂ => ?_⟩
      have hsub : g x₁ - g x₂ = C⁻¹ * (f (T x₁) - f (T x₂)) := (mul_sub C⁻¹ (f (T x₁)) (f (T x₂))).symm
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hCpos)]
      have h1 : |f (T x₁) - f (T x₂)| ≤ C * MX.dist x₁ x₂ :=
        le_trans (hf.2 (T x₁) (T x₂)) (hLip x₁ x₂)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hCpos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCpos), one_mul] at h2
    have hbd := hK g hg
    have hev : evalMol g μ = C⁻¹ * evalMol f (pushMol T μ) := by
      rw [evalMol_push]
      exact evalMol_scale C⁻¹ (fun x => f (T x)) μ
    rw [hev, abs_mul, abs_of_pos (inv_pos.mpr hCpos)] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt hCpos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hCpos), one_mul] at hmul

/-! ### Section 3: Part 2 — 1-Complemented Isometric Embeddings -/

private theorem part2_complemented :
    ∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂),
      let M := prodMaxMetric M₁ M₂
      (∀ (μ₁ : Molecule X₁) (K : ℝ),
        KRBound M₁ μ₁ K ↔ KRBound M (pushMol (incl₁ M₂) μ₁) K) ∧
      (∀ (μ₂ : Molecule X₂) (K : ℝ),
        KRBound M₂ μ₂ K ↔ KRBound M (pushMol (incl₂ M₁) μ₂) K) ∧
      (∀ μ : Molecule (X₁ × X₂),
        pushMol (incl₁ M₂) (pushMol Prod.fst (pushMol (incl₁ M₂) (pushMol Prod.fst μ))) =
          pushMol (incl₁ M₂) (pushMol Prod.fst μ)) ∧
      (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
        KRBound M μ K → KRBound M (pushMol (incl₁ M₂) (pushMol Prod.fst μ)) K) ∧
      (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
        KRBound M μ K → KRBound M (pushMol (incl₂ M₁) (pushMol Prod.snd μ)) K) := by
  intro X₁ X₂ M₁ M₂ M
  have hi1_lip : ∀ x y : X₁, M.dist (incl₁ M₂ x) (incl₁ M₂ y) ≤ 1 * M₁.dist x y := by
    intro x y
    simp only [M, prodMaxMetric, incl₁, M₂.dist_self, one_mul]
    exact max_le (le_refl _) (M₁.dist_nonneg x y)
  have hi2_lip : ∀ x y : X₂, M.dist (incl₂ M₁ x) (incl₂ M₁ y) ≤ 1 * M₂.dist x y := by
    intro x y
    simp only [M, prodMaxMetric, incl₂, M₁.dist_self, one_mul]
    exact max_le (M₂.dist_nonneg x y) (le_refl _)
  have hp1_lip : ∀ p q : X₁ × X₂, M₁.dist p.1 q.1 ≤ 1 * M.dist p q := by
    intro p q
    simp only [M, prodMaxMetric, one_mul]
    exact le_max_left _ _
  have hp2_lip : ∀ p q : X₁ × X₂, M₂.dist p.2 q.2 ≤ 1 * M.dist p q := by
    intro p q
    simp only [M, prodMaxMetric, one_mul]
    exact le_max_right _ _
  have hret1 : ∀ μ₁ : Molecule X₁, pushMol Prod.fst (pushMol (incl₁ M₂) μ₁) = μ₁ := by
    intro μ₁
    induction μ₁ with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, x⟩
      simp only [pushMol, List.map_cons, incl₁]
      exact congrArg (List.cons (c, x)) ih
  have hret2 : ∀ μ₂ : Molecule X₂, pushMol Prod.snd (pushMol (incl₂ M₁) μ₂) = μ₂ := by
    intro μ₂
    induction μ₂ with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, x⟩
      simp only [pushMol, List.map_cons, incl₂]
      exact congrArg (List.cons (c, x)) ih
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ₁ K
    constructor
    · intro hK
      simpa only [one_mul] using part1_pushforward X₁ (X₁ × X₂) M₁ M (incl₁ M₂) 1 zero_le_one rfl hi1_lip μ₁ K hK
    · intro hK
      have h1 := part1_pushforward (X₁ × X₂) X₁ M M₁ Prod.fst 1 zero_le_one rfl hp1_lip _ K hK
      simpa only [one_mul, hret1 μ₁] using h1
  · intro μ₂ K
    constructor
    · intro hK
      simpa only [one_mul] using part1_pushforward X₂ (X₁ × X₂) M₂ M (incl₂ M₁) 1 zero_le_one rfl hi2_lip μ₂ K hK
    · intro hK
      have h1 := part1_pushforward (X₁ × X₂) X₂ M M₂ Prod.snd 1 zero_le_one rfl hp2_lip _ K hK
      simpa only [one_mul, hret2 μ₂] using h1
  · intro μ
    rw [hret1]
  · intro μ K hK
    have h1 := part1_pushforward (X₁ × X₂) X₁ M M₁ Prod.fst 1 zero_le_one rfl hp1_lip μ K hK
    have h2 := part1_pushforward X₁ (X₁ × X₂) M₁ M (incl₁ M₂) 1 zero_le_one rfl hi1_lip _ (1 * K) h1
    simpa only [one_mul] using h2
  · intro μ K hK
    have h1 := part1_pushforward (X₁ × X₂) X₂ M M₂ Prod.snd 1 zero_le_one rfl hp2_lip μ K hK
    have h2 := part1_pushforward X₂ (X₁ × X₂) M₂ M (incl₂ M₁) 1 zero_le_one rfl hi2_lip _ (1 * K) h1
    simpa only [one_mul] using h2

/-! ### Section 4: Part 3 — Direct-Sum Embedding & Two-Point Sharpness -/

private theorem part3_direct_sum :
    ∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
      (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K₁ K₂ : ℝ),
      let M := prodMaxMetric M₁ M₂
      let J := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
      (KRBound M₁ μ₁ K₁ → KRBound M₂ μ₂ K₂ → KRBound M J (K₁ + K₂)) ∧
      (∀ K : ℝ, KRBound M J K →
        ∀ (f₁ : X₁ → ℝ) (f₂ : X₂ → ℝ),
          IsLip0Unit M₁ f₁ → IsLip0Unit M₂ f₂ →
          (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 ≤ K) := by
  intro X₁ X₂ M₁ M₂ μ₁ μ₂ K₁ K₂ M J
  obtain ⟨hiso1, hiso2, _, _, _⟩ := part2_complemented X₁ X₂ M₁ M₂
  constructor
  · intro hK₁ hK₂ f hf
    have h1 : |evalMol f (pushMol (incl₁ M₂) μ₁)| ≤ K₁ := (hiso1 μ₁ K₁).mp hK₁ f hf
    have h2 : |evalMol f (pushMol (incl₂ M₁) μ₂)| ≤ K₂ := (hiso2 μ₂ K₂).mp hK₂ f hf
    rw [show evalMol f J = evalMol f (pushMol (incl₁ M₂) μ₁) + evalMol f (pushMol (incl₂ M₁) μ₂) from
      evalMol_add f _ _]
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  · intro K hK f₁ f₂ hf₁ hf₂
    let s₁ : ℝ := if 0 ≤ evalMol f₁ μ₁ then 1 else -1
    let s₂ : ℝ := if 0 ≤ evalMol f₂ μ₂ then 1 else -1
    have hs₁_abs : |s₁| = 1 := by
      unfold s₁; split_ifs <;> norm_num
    have hs₂_abs : |s₂| = 1 := by
      unfold s₂; split_ifs <;> norm_num
    have hs₁_mul : s₁ * evalMol f₁ μ₁ = |evalMol f₁ μ₁| := by
      unfold s₁
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hs₂_mul : s₂ * evalMol f₂ μ₂ = |evalMol f₂ μ₂| := by
      unfold s₂
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    let F : X₁ × X₂ → ℝ := fun p => (s₁ * f₁ p.1 + s₂ * f₂ p.2) / 2
    have hF : IsLip0Unit M F := by
      refine ⟨by simp [F, M, prodMaxMetric, hf₁.1, hf₂.1], fun p q => ?_⟩
      have hsub : F p - F q = (s₁ * (f₁ p.1 - f₁ q.1) + s₂ * (f₂ p.2 - f₂ q.2)) / 2 := by
        simp only [F, ← sub_div, mul_sub]
        rw [add_sub_add_comm]
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |s₁ * (f₁ p.1 - f₁ q.1)| ≤ M.dist p q := by
        rw [abs_mul, hs₁_abs, one_mul]
        exact le_trans (hf₁.2 p.1 q.1) (le_max_left _ _)
      have h2 : |s₂ * (f₂ p.2 - f₂ q.2)| ≤ M.dist p q := by
        rw [abs_mul, hs₂_abs, one_mul]
        exact le_trans (hf₂.2 p.2 q.2) (le_max_right _ _)
      have hsum : |s₁ * (f₁ p.1 - f₁ q.1) + s₂ * (f₂ p.2 - f₂ q.2)| ≤ 2 * M.dist p q := by
        have htri := abs_add_le (s₁ * (f₁ p.1 - f₁ q.1)) (s₂ * (f₂ p.2 - f₂ q.2))
        have hadd := add_le_add h1 h2
        rw [← two_mul] at hadd
        exact le_trans htri hadd
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (M.dist p q) 2]
      exact hsum
    have hbd := hK F hF
    have hev1 : evalMol F (pushMol (incl₁ M₂) μ₁) = (s₁ / 2) * evalMol f₁ μ₁ := by
      rw [evalMol_push]
      have hfn : (fun x₁ => F (incl₁ M₂ x₁)) = fun x₁ => (s₁ / 2) * f₁ x₁ := by
        funext x₁
        simp only [F, incl₁, hf₂.1, mul_zero, add_zero, div_mul_eq_mul_div]
      rw [hfn, evalMol_scale]
    have hev2 : evalMol F (pushMol (incl₂ M₁) μ₂) = (s₂ / 2) * evalMol f₂ μ₂ := by
      rw [evalMol_push]
      have hfn : (fun x₂ => F (incl₂ M₁ x₂)) = fun x₂ => (s₂ / 2) * f₂ x₂ := by
        funext x₂
        simp only [F, incl₂, hf₁.1, mul_zero, zero_add, div_mul_eq_mul_div]
      rw [hfn, evalMol_scale]
    have hevJ : evalMol F J = (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 := by
      rw [show evalMol F J = evalMol F (pushMol (incl₁ M₂) μ₁) + evalMol F (pushMol (incl₂ M₁) μ₂) from
        evalMol_add F _ _, hev1, hev2]
      calc
        s₁ / 2 * evalMol f₁ μ₁ + s₂ / 2 * evalMol f₂ μ₂
            = (s₁ * evalMol f₁ μ₁ + s₂ * evalMol f₂ μ₂) / 2 := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        _ = (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 := by rw [hs₁_mul, hs₂_mul]
    rw [hevJ, abs_of_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2))] at hbd
    exact hbd

private theorem part3_sharpness :
    let M := prodMaxMetric twoPointMetric twoPointMetric
    IsExactKRNorm M
      (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
              (pushMol (incl₂ twoPointMetric) [(-1, true)])) 1 ∧
    IsExactKRNorm M
      (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
              (pushMol (incl₂ twoPointMetric) [(1, true)])) 2 := by
  intro M
  constructor
  · have hdist : M.dist (true, false) (false, true) = 1 := by
      simp [M, prodMaxMetric, twoPointMetric]
    simpa only [addMol, pushMol, incl₁, incl₂, twoPointMetric, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, hdist] using
      part1_kr_isometry (Bool × Bool) M (true, false) (false, true)
  · constructor
    · intro f hf
      have hev : evalMol f (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
          (pushMol (incl₂ twoPointMetric) [(1, true)])) = f (true, false) + f (false, true) := by
        simp [addMol, pushMol, incl₁, incl₂, twoPointMetric, evalMol]
      rw [hev]
      have h1 : |f (true, false)| ≤ 1 := by
        have h := hf.2 (true, false) (false, false)
        have hbase : f (false, false) = 0 := hf.1
        rw [hbase, sub_zero] at h
        have hd : M.dist (true, false) (false, false) = 1 := by
          simp [M, prodMaxMetric, twoPointMetric]
        rwa [hd] at h
      have h2 : |f (false, true)| ≤ 1 := by
        have h := hf.2 (false, true) (false, false)
        have hbase : f (false, false) = 0 := hf.1
        rw [hbase, sub_zero] at h
        have hd : M.dist (false, true) (false, false) = 1 := by
          simp [M, prodMaxMetric, twoPointMetric]
        rwa [hd] at h
      have htri := abs_add_le (f (true, false)) (f (false, true))
      have hadd : |f (true, false)| + |f (false, true)| ≤ 1 + 1 := add_le_add h1 h2
      have h2eq : (1 : ℝ) + 1 = 2 := one_add_one_eq_two
      rw [h2eq] at hadd
      exact le_trans htri hadd
    · intro K' hK'
      let f : Bool × Bool → ℝ := fun p => if p.1 = false ∧ p.2 = false then 0 else 1
      have hf : IsLip0Unit M f := by
        refine ⟨by simp [f, M, prodMaxMetric, twoPointMetric], fun p q => ?_⟩
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [f, M, prodMaxMetric, twoPointMetric]
      have hbd := hK' f hf
      have hev : evalMol f (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
          (pushMol (incl₂ twoPointMetric) [(1, true)])) = 2 := by
        simp [addMol, pushMol, incl₁, incl₂, twoPointMetric, evalMol, f, one_add_one_eq_two]
      rw [hev, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
      exact hbd

/-! ### Section 5: Part 4 — Off-Axis Separation -/

private theorem part4_off_axis :
    ∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
      (x₁ : X₁) (x₂ : X₂) (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K : ℝ),
      let M := prodMaxMetric M₁ M₂
      let sumAxis := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
      KRBound M (addMol [(1, (x₁, x₂))] (negMol sumAxis)) K →
      min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) ≤ K := by
  intro X₁ X₂ M₁ M₂ x₁ x₂ μ₁ μ₂ K M sumAxis hK
  let g : X₁ × X₂ → ℝ := fun p => min (M₁.dist p.1 M₁.base) (M₂.dist p.2 M₂.base)
  have hg : IsLip0Unit M g := by
    refine ⟨by simp [g, M, prodMaxMetric, M₁.dist_self, M₂.dist_self], fun p q => ?_⟩
    have h1 : |M₁.dist p.1 M₁.base - M₁.dist q.1 M₁.base| ≤ M.dist p q :=
      le_trans (abs_dist_sub_le M₁ p.1 q.1 M₁.base) (le_max_left _ _)
    have h2 : |M₂.dist p.2 M₂.base - M₂.dist q.2 M₂.base| ≤ M.dist p q :=
      le_trans (abs_dist_sub_le M₂ p.2 q.2 M₂.base) (le_max_right _ _)
    exact abs_min_sub_min_le h1 h2
  have hg1 : ∀ u₁ : X₁, g (incl₁ M₂ u₁) = 0 := by
    intro u₁
    simp only [g, incl₁, M₂.dist_self]
    exact min_eq_right (M₁.dist_nonneg u₁ M₁.base)
  have hg2 : ∀ u₂ : X₂, g (incl₂ M₁ u₂) = 0 := by
    intro u₂
    simp only [g, incl₂, M₁.dist_self]
    exact min_eq_left (M₂.dist_nonneg u₂ M₂.base)
  have hev_sum : evalMol g sumAxis = 0 := by
    change evalMol g (addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)) = 0
    rw [evalMol_add, evalMol_push, evalMol_push, evalMol_zero hg1, evalMol_zero hg2, add_zero]
  have hev_all : evalMol g (addMol [(1, (x₁, x₂))] (negMol sumAxis)) =
      min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) := by
    rw [evalMol_add, evalMol_neg, hev_sum]
    simp [evalMol, g]
  have hbd := hK g hg
  have hnonneg : 0 ≤ min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) :=
    le_min (M₁.dist_nonneg x₁ M₁.base) (M₂.dist_nonneg x₂ M₂.base)
  rw [hev_all, abs_of_nonneg hnonneg] at hbd
  exact hbd

/-! ### Main Theorem -/

private theorem main_proof :
    (∀ (X : Type u) (M : PointedMetric X) (x y : X),
      IsExactKRNorm M [(1, x), (-1, y)] (M.dist x y)) ∧
    (∀ (X : Type u) (Y : Type v) (MX : PointedMetric X) (MY : PointedMetric Y)
      (T : X → Y) (C : ℝ),
      0 ≤ C → T MX.base = MY.base →
      (∀ x₁ x₂ : X, MY.dist (T x₁) (T x₂) ≤ C * MX.dist x₁ x₂) →
      ∀ (μ : Molecule X) (K : ℝ), KRBound MX μ K → KRBound MY (pushMol T μ) (C * K)) ∧
    (∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂),
      let M := prodMaxMetric M₁ M₂
      (∀ (μ₁ : Molecule X₁) (K : ℝ),
        KRBound M₁ μ₁ K ↔ KRBound M (pushMol (incl₁ M₂) μ₁) K) ∧
      (∀ (μ₂ : Molecule X₂) (K : ℝ),
        KRBound M₂ μ₂ K ↔ KRBound M (pushMol (incl₂ M₁) μ₂) K) ∧
      (∀ μ : Molecule (X₁ × X₂),
        pushMol (incl₁ M₂) (pushMol Prod.fst (pushMol (incl₁ M₂) (pushMol Prod.fst μ))) =
          pushMol (incl₁ M₂) (pushMol Prod.fst μ)) ∧
      (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
        KRBound M μ K → KRBound M (pushMol (incl₁ M₂) (pushMol Prod.fst μ)) K) ∧
      (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
        KRBound M μ K → KRBound M (pushMol (incl₂ M₁) (pushMol Prod.snd μ)) K)) ∧
    (∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
      (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K₁ K₂ : ℝ),
      let M := prodMaxMetric M₁ M₂
      let J := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
      (KRBound M₁ μ₁ K₁ → KRBound M₂ μ₂ K₂ → KRBound M J (K₁ + K₂)) ∧
      (∀ K : ℝ, KRBound M J K →
        ∀ (f₁ : X₁ → ℝ) (f₂ : X₂ → ℝ),
          IsLip0Unit M₁ f₁ → IsLip0Unit M₂ f₂ →
          (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 ≤ K)) ∧
    (let M := prodMaxMetric twoPointMetric twoPointMetric
     IsExactKRNorm M
       (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
               (pushMol (incl₂ twoPointMetric) [(-1, true)])) 1 ∧
     IsExactKRNorm M
       (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
               (pushMol (incl₂ twoPointMetric) [(1, true)])) 2) ∧
    (∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
      (x₁ : X₁) (x₂ : X₂) (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K : ℝ),
      let M := prodMaxMetric M₁ M₂
      let sumAxis := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
      KRBound M (addMol [(1, (x₁, x₂))] (negMol sumAxis)) K →
      min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) ≤ K) :=
  ⟨part1_kr_isometry, part1_pushforward, part2_complemented, part3_direct_sum,
   part3_sharpness, part4_off_axis⟩

end OMA.S_mo_270151

theorem OMA.solution : type_of% @OMA.S_mo_270151.main :=
  OMA.S_mo_270151.main_proof
