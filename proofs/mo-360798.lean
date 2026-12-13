import OMAStatements.S_mo_360798

/-!
# Proof of mo-360798: Nef and Effective Cones of a Minimal Conic Bundle
-/

namespace OMA.P_mo_360798

open OMA.S_mo_360798

/-! ### Elementary `Rat` order and algebra helpers -/

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [← Rat.not_le] at h1 h2 ⊢
  intro hca
  exact h1 (Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp h2)) hca)

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [← Rat.not_le] at h2 ⊢
  intro hca
  exact h2 (Rat.le_trans hca h1)

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [← Rat.not_le] at h1 ⊢
  intro hca
  exact h1 (Rat.le_trans h2 hca)

private theorem r_lt_or_eq_of_le {a b : Rat} (h : a ≤ b) : a < b ∨ a = b :=
  if hba : b ≤ a then Or.inr (Rat.le_antisymm h hba) else Or.inl (Rat.not_le.mp hba)

private theorem r_ne_zero_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := by
  intro h0
  rw [h0] at h
  exact (Rat.not_le.mpr h) Rat.le_refl

private theorem r_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right).mpr h1) ((Rat.add_le_add_left).mpr h2)

private theorem r_add_lt_add_right {a b c : Rat} (h : a < b) : a + c < b + c := by
  rw [← Rat.not_le] at h ⊢
  intro hle
  exact h ((Rat.add_le_add_right).mp hle)

private theorem r_add_lt_add_left {a b c : Rat} (h : a < b) : c + a < c + b := by
  rw [← Rat.not_le] at h ⊢
  intro hle
  exact h ((Rat.add_le_add_left).mp hle)

private theorem r_add_lt_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d :=
  r_lt_of_le_of_lt ((Rat.add_le_add_right).mpr h1) (r_add_lt_add_left h2)

private theorem r_add_lt_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  r_lt_of_lt_of_le (r_add_lt_add_right h1) ((Rat.add_le_add_left).mpr h2)

private theorem r_add_lt_add {a b c d : Rat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  r_add_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem r_sub_nonneg {a b : Rat} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 : 0 + a ≤ (b - a) + a := (Rat.add_le_add_right).mpr h
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
    exact h1
  · intro h
    have h1 : a + (-a) ≤ b + (-a) := (Rat.add_le_add_right).mpr h
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1

private theorem r_sub_pos {a b : Rat} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 : 0 + a < (b - a) + a := r_add_lt_add_right h
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
    exact h1
  · intro h
    have h1 : a + (-a) < b + (-a) := r_add_lt_add_right h
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1

private theorem r_nonneg_of_mul_nonneg {c a : Rat} (hc : 0 < c) (h : 0 ≤ c * a) : 0 ≤ a := by
  cases Rat.le_total (a := 0) (b := a) with
  | inl ha => exact ha
  | inr ha =>
    cases r_lt_or_eq_of_le ha with
    | inr heq => rw [heq]; exact Rat.le_refl
    | inl hlt =>
      have hneg : c * a < c * 0 := Rat.mul_lt_mul_of_pos_left hlt hc
      rw [Rat.mul_zero] at hneg
      exact False.elim ((Rat.not_le.mpr hneg) h)

private theorem r_pos_of_mul_pos {c a : Rat} (hc : 0 < c) (h : 0 < c * a) : 0 < a := by
  cases Rat.le_total (a := a) (b := 0) with
  | inr ha =>
    cases r_lt_or_eq_of_le ha with
    | inl hlt => exact hlt
    | inr heq =>
      rw [← heq, Rat.mul_zero] at h
      exact False.elim ((Rat.not_le.mpr h) Rat.le_refl)
  | inl ha =>
    have hle : c * a ≤ c * 0 := Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt hc)
    rw [Rat.mul_zero] at hle
    exact False.elim ((Rat.not_le.mpr h) hle)

private theorem r_neg_of_mul_neg {c a : Rat} (hc : 0 < c) (h : c * a < 0) : a < 0 := by
  rw [← Rat.not_le]
  intro ha
  have hle : 0 ≤ c * a := Rat.mul_nonneg (Rat.le_of_lt hc) ha
  exact (Rat.not_le.mpr h) hle

private theorem r_eq_zero_of_mul_eq_zero {c a : Rat} (hc : c ≠ 0) (h : c * a = 0) : a = 0 := by
  have h1 : c⁻¹ * (c * a) = c⁻¹ * 0 := congrArg (c⁻¹ * ·) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel c hc, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

private theorem r_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact Rat.mul_le_mul_of_nonneg_left h hc

private theorem r_add_pos_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := r_add_lt_of_lt_of_le ha hb
  rw [Rat.add_zero] at h
  exact h

private theorem r_add_nonneg_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := r_add_lt_of_le_of_lt ha hb
  rw [Rat.add_zero] at h
  exact h

private theorem r_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le_add ha hb
  rw [Rat.add_zero] at h
  exact h

private theorem r_inv_pos {c : Rat} (hc : 0 < c) : 0 < c⁻¹ := by
  apply r_pos_of_mul_pos hc
  rw [Rat.mul_inv_cancel c (r_ne_zero_of_pos hc)]
  decide +kernel

private theorem r_nat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have h1 : (0 : Rat) + 0 ≤ (k : Rat) + 1 := r_add_le_add ih (by decide +kernel)
    rw [Rat.add_zero] at h1
    rw [Rat.natCast_add k 1]
    exact h1

private theorem r_mul_two_div_two (x : Rat) : 2 * (x / 2) = x := by
  rw [Rat.mul_comm, Rat.div_mul_cancel (by decide +kernel)]

private theorem r_mul_four_div_four (x : Rat) : 4 * (x / 4) = x := by
  rw [Rat.mul_comm, Rat.div_mul_cancel (by decide +kernel)]

private theorem r_two_mul_div_four (x : Rat) : 2 * (x / 4) = x / 2 := by
  have h : 2 * (2 * (x / 4)) = 2 * (x / 2) := by
    have h22 : (2 : Rat) * 2 = 4 := by decide +kernel
    rw [← Rat.mul_assoc, h22, r_mul_four_div_four, r_mul_two_div_two]
  have h1 : (2 : Rat)⁻¹ * (2 * (2 * (x / 4))) = (2 : Rat)⁻¹ * (2 * (x / 2)) :=
    congrArg ((2 : Rat)⁻¹ * ·) h
  conv at h1 => lhs; rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide +kernel), Rat.one_mul]
  conv at h1 => rhs; rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide +kernel), Rat.one_mul]
  exact h1

private theorem r_div_two_eq_add_div_four (x : Rat) : x / 2 = x / 4 + x / 4 := by
  have h : (2 : Rat) * (x / 4) = x / 4 + x / 4 := by
    have h2 : (1 : Rat) + 1 = 2 := by decide +kernel
    rw [← h2, Rat.add_mul, Rat.one_mul]
  rw [← h, r_two_mul_div_four]

private theorem r_half_add_half (x : Rat) : x / 2 + x / 2 = x := by
  have h2 : (1 : Rat) + 1 = 2 := by decide +kernel
  have h : (2 : Rat) * (x / 2) = x / 2 + x / 2 := by
    rw [← h2, Rat.add_mul, Rat.one_mul]
  rw [← h, r_mul_two_div_two]

private theorem r_add_swap6 (a b c d e f : Rat) :
    (a + b) + (c + d) + (e + f) = (a + c + e) + (b + d + f) := by
  rw [Rat.add_assoc a b (c + d), Rat.add_comm b (c + d), Rat.add_assoc c d b,
    ← Rat.add_assoc a c (d + b), Rat.add_assoc (a + c) (d + b) (e + f),
    Rat.add_comm (d + b) (e + f), Rat.add_assoc e f (d + b),
    ← Rat.add_assoc (a + c) e (f + (d + b))]
  apply congrArg ((a + c + e) + ·)
  rw [Rat.add_comm f (d + b), Rat.add_comm d b]

/-! ### Basic intersection & cone characterizations -/

private theorem inter_classF (d : Rat) (D : DivClass) :
    inter d D classF = 2 * D.1 := by
  dsimp only [inter, classF]
  rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one, Rat.mul_zero, Rat.add_zero]

private theorem inter_ray (d μ : Rat) (D : DivClass) :
    inter d D (ray μ) = 2 * (D.2 - dualSlope d μ * D.1) := by
  dsimp only [inter, ray, dualSlope]
  rw [Rat.mul_one, Rat.mul_one]
  have h1 : -(d / 2) - μ = -((d / 2) + μ) := by
    rw [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [h1, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_add, Rat.add_mul,
    Rat.mul_add, ← Rat.mul_assoc, r_mul_two_div_two, ← Rat.mul_assoc]
  have h2 : 2 * D.1 * μ = 2 * μ * D.1 := by
    rw [Rat.mul_assoc, Rat.mul_comm D.1 μ, ← Rat.mul_assoc]
  rw [h2, Rat.add_comm (2 * D.2)]

private theorem inter_add_right (d : Rat) (D E₁ E₂ : DivClass) :
    inter d D (classAdd E₁ E₂) = inter d D E₁ + inter d D E₂ := by
  dsimp only [inter, classAdd]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_add]
  exact r_add_swap6 _ _ _ _ _ _

private theorem inter_scale_right (d c : Rat) (D E : DivClass) :
    inter d D (classScale c E) = c * inter d D E := by
  dsimp only [inter, classScale]
  rw [Rat.mul_add, Rat.mul_add]
  have h1 : d * D.1 * (c * E.1) = c * (d * D.1 * E.1) := by
    rw [← Rat.mul_assoc (d * D.1), Rat.mul_comm (d * D.1) c, Rat.mul_assoc]
  have h2 : 2 * D.1 * (c * E.2) = c * (2 * D.1 * E.2) := by
    rw [← Rat.mul_assoc (2 * D.1), Rat.mul_comm (2 * D.1) c, Rat.mul_assoc]
  have h3 : 2 * D.2 * (c * E.1) = c * (2 * D.2 * E.1) := by
    rw [← Rat.mul_assoc (2 * D.2), Rat.mul_comm (2 * D.2) c, Rat.mul_assoc]
  rw [h1, h2, h3]

private theorem selfInter_eq (d : Rat) (E : DivClass) :
    selfInter d E = 4 * E.1 * (E.2 - (-(d / 4)) * E.1) := by
  dsimp only [selfInter, inter]
  rw [Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_add]
  have h1 : 4 * E.1 * (d / 4 * E.1) = d * E.1 * E.1 := by
    rw [← Rat.mul_assoc (4 * E.1), Rat.mul_comm (4 * E.1) (d / 4),
      ← Rat.mul_assoc (d / 4) 4, Rat.mul_comm (d / 4) 4, r_mul_four_div_four]
  have h2 : 4 * E.1 * E.2 = 2 * E.1 * E.2 + 2 * E.2 * E.1 := by
    have h4 : (2 : Rat) + 2 = 4 := by decide +kernel
    rw [← h4, Rat.add_mul, Rat.add_mul]
    have hswap : 2 * E.2 * E.1 = 2 * E.1 * E.2 := by
      rw [Rat.mul_assoc, Rat.mul_comm E.2 E.1, ← Rat.mul_assoc]
    rw [hswap]
  rw [h1, h2, Rat.add_comm (2 * E.1 * E.2 + 2 * E.2 * E.1), ← Rat.add_assoc]

private theorem inter_H0 (d : Rat) (D : DivClass) :
    inter d D (ray (1 - d / 4)) = 2 * D.1 + 2 * (D.2 - (-(d / 4)) * D.1) := by
  rw [inter_ray]
  have hds : dualSlope d (1 - d / 4) = -(d / 4) - 1 := by
    dsimp only [dualSlope]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      r_div_two_eq_add_div_four, Rat.neg_add, Rat.add_assoc, Rat.sub_eq_add_neg (-(d / 4)) 1]
    apply congrArg (-(d / 4) + ·)
    rw [Rat.add_comm (-1) (d / 4), ← Rat.add_assoc (-(d / 4)) (d / 4) (-1),
      Rat.neg_add_cancel, Rat.zero_add]
  have hm1 : (-1 : Rat) * D.1 = -D.1 := by rw [Rat.neg_mul, Rat.one_mul]
  rw [hds, Rat.sub_eq_add_neg (-(d / 4)) 1, Rat.add_mul, hm1,
    Rat.sub_eq_add_neg D.2, Rat.neg_add, Rat.neg_neg, Rat.add_comm (-((-(d / 4)) * D.1)) D.1,
    ← Rat.add_assoc, Rat.add_comm D.2 D.1, Rat.add_assoc, ← Rat.sub_eq_add_neg, Rat.mul_add]

private theorem inCone_ray_iff (μ : Rat) (D : DivClass) :
    InCone classF (ray μ) D ↔ 0 ≤ D.1 ∧ μ * D.1 ≤ D.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, hD⟩
    dsimp only [classAdd, classScale, classF, ray] at hD
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one, Rat.mul_one] at hD
    have h1 : D.1 = b := congrArg Prod.fst hD
    have h2 : D.2 = a + b * μ := congrArg Prod.snd hD
    refine ⟨by rw [h1]; exact hb, ?_⟩
    rw [h1, h2, Rat.mul_comm μ b]
    have hle : 0 + b * μ ≤ a + b * μ := (Rat.add_le_add_right).mpr ha
    rw [Rat.zero_add] at hle
    exact hle
  · rintro ⟨h1, h2⟩
    refine ⟨D.2 - μ * D.1, D.1, r_sub_nonneg.mpr h2, h1, ?_⟩
    dsimp only [classAdd, classScale, classF, ray]
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one, Rat.mul_one, Rat.mul_comm D.1 μ,
      Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem inStrictCone_ray_iff (μ : Rat) (D : DivClass) :
    InStrictCone classF (ray μ) D ↔ 0 < D.1 ∧ μ * D.1 < D.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, hD⟩
    dsimp only [classAdd, classScale, classF, ray] at hD
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one, Rat.mul_one] at hD
    have h1 : D.1 = b := congrArg Prod.fst hD
    have h2 : D.2 = a + b * μ := congrArg Prod.snd hD
    refine ⟨by rw [h1]; exact hb, ?_⟩
    rw [h1, h2, Rat.mul_comm μ b]
    have hlt : 0 + b * μ < a + b * μ := r_add_lt_add_right ha
    rw [Rat.zero_add] at hlt
    exact hlt
  · rintro ⟨h1, h2⟩
    refine ⟨D.2 - μ * D.1, D.1, r_sub_pos.mpr h2, h1, ?_⟩
    dsimp only [classAdd, classScale, classF, ray]
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_one, Rat.mul_one, Rat.mul_comm D.1 μ,
      Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem classF_inCone (E : DivClass) : InCone classF E classF := by
  refine ⟨1, 0, by decide +kernel, Rat.le_refl, ?_⟩
  dsimp only [classAdd, classScale, classF]
  rw [Rat.mul_zero, Rat.mul_one, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]

private theorem second_inCone (E : DivClass) : InCone classF E E := by
  refine ⟨0, 1, Rat.le_refl, by decide +kernel, ?_⟩
  dsimp only [classAdd, classScale, classF]
  rw [Rat.zero_mul, Rat.zero_mul, Rat.one_mul, Rat.one_mul, Rat.zero_add, Rat.zero_add]

private theorem inCone_scale_right {c : Rat} (hc : 0 < c) (E D : DivClass) :
    InCone classF (classScale c E) D ↔ InCone classF E D := by
  constructor
  · rintro ⟨a, b, ha, hb, hD⟩
    refine ⟨a, b * c, ha, Rat.mul_nonneg hb (Rat.le_of_lt hc), ?_⟩
    rw [hD]
    dsimp only [classAdd, classScale]
    rw [Rat.mul_assoc, Rat.mul_assoc]
  · rintro ⟨a, b, ha, hb, hD⟩
    refine ⟨a, b * c⁻¹, ha, Rat.mul_nonneg hb (Rat.le_of_lt (r_inv_pos hc)), ?_⟩
    rw [hD]
    dsimp only [classAdd, classScale]
    rw [← Rat.mul_assoc (b * c⁻¹) c, Rat.mul_assoc b c⁻¹ c,
      Rat.inv_mul_cancel c (r_ne_zero_of_pos hc), Rat.mul_one,
      ← Rat.mul_assoc (b * c⁻¹) c, Rat.mul_assoc b c⁻¹ c,
      Rat.inv_mul_cancel c (r_ne_zero_of_pos hc), Rat.mul_one]

private theorem dualCone_congr {d : Rat} {K₁ K₂ : DivClass → Prop}
    (h : ∀ E, K₁ E ↔ K₂ E) (D : DivClass) :
    DualCone d K₁ D ↔ DualCone d K₂ D := by
  constructor
  · intro h1 E hE; exact h1 E ((h E).mpr hE)
  · intro h2 E hE; exact h2 E ((h E).mp hE)

private theorem strictDualCone_congr {d : Rat} {K₁ K₂ : DivClass → Prop}
    (h : ∀ E, K₁ E ↔ K₂ E) (D : DivClass) :
    StrictDualCone d K₁ D ↔ StrictDualCone d K₂ D := by
  constructor
  · intro h1 E hE hne; exact h1 E ((h E).mpr hE) hne
  · intro h2 E hE hne; exact h2 E ((h E).mp hE) hne

/-! ### Part 1: Exact duality and Kleiman ample interior -/

private theorem part1 (d μ : Rat) :
    inter d (ray (dualSlope d μ)) (ray μ) = 0 ∧
    (∀ D : DivClass,
      DualCone d (InCone classF (ray μ)) D ↔
        InCone classF (ray (dualSlope d μ)) D) ∧
    (∀ D : DivClass,
      StrictDualCone d (InCone classF (ray μ)) D ↔
        InStrictCone classF (ray (dualSlope d μ)) D) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inter_ray]
    dsimp only [ray]
    rw [Rat.mul_one, Rat.sub_eq_add_neg, Rat.add_neg_cancel, Rat.mul_zero]
  · intro D
    rw [inCone_ray_iff]
    constructor
    · intro hD
      have hF : 0 ≤ inter d D classF := hD classF (classF_inCone (ray μ))
      rw [inter_classF] at hF
      have h1 : 0 ≤ D.1 := r_nonneg_of_mul_nonneg (by decide +kernel) hF
      have hR : 0 ≤ inter d D (ray μ) := hD (ray μ) (second_inCone (ray μ))
      rw [inter_ray] at hR
      have h2 : dualSlope d μ * D.1 ≤ D.2 :=
        r_sub_nonneg.mp (r_nonneg_of_mul_nonneg (by decide +kernel) hR)
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ E ⟨a, b, ha, hb, hE⟩
      rw [hE, inter_add_right, inter_scale_right, inter_scale_right, inter_classF, inter_ray]
      have hF : 0 ≤ 2 * D.1 := Rat.mul_nonneg (by decide +kernel) h1
      have hR : 0 ≤ 2 * (D.2 - dualSlope d μ * D.1) :=
        Rat.mul_nonneg (by decide +kernel) (r_sub_nonneg.mpr h2)
      exact r_add_nonneg (Rat.mul_nonneg ha hF) (Rat.mul_nonneg hb hR)
  · intro D
    rw [inStrictCone_ray_iff]
    constructor
    · intro hD
      have hFne : classF ≠ (0, 0) := by
        intro heq
        have h01 : (1 : Rat) = 0 := congrArg Prod.snd heq
        exact absurd h01 (by decide +kernel)
      have hRne : ray μ ≠ (0, 0) := by
        intro heq
        have h10 : (1 : Rat) = 0 := congrArg Prod.fst heq
        exact absurd h10 (by decide +kernel)
      have hF : 0 < inter d D classF := hD classF (classF_inCone (ray μ)) hFne
      rw [inter_classF] at hF
      have h1 : 0 < D.1 := r_pos_of_mul_pos (by decide +kernel) hF
      have hR : 0 < inter d D (ray μ) := hD (ray μ) (second_inCone (ray μ)) hRne
      rw [inter_ray] at hR
      have h2 : dualSlope d μ * D.1 < D.2 :=
        r_sub_pos.mp (r_pos_of_mul_pos (by decide +kernel) hR)
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ E ⟨a, b, ha, hb, hE⟩ hEne
      rw [hE, inter_add_right, inter_scale_right, inter_scale_right, inter_classF, inter_ray]
      have hF : 0 < 2 * D.1 := Rat.mul_pos (by decide +kernel) h1
      have hR : 0 < 2 * (D.2 - dualSlope d μ * D.1) :=
        Rat.mul_pos (by decide +kernel) (r_sub_pos.mpr h2)
      cases r_lt_or_eq_of_le ha with
      | inl ha_pos =>
        exact r_add_pos_nonneg (Rat.mul_pos ha_pos hF)
          (Rat.mul_nonneg hb (Rat.le_of_lt hR))
      | inr ha_zero =>
        cases r_lt_or_eq_of_le hb with
        | inl hb_pos =>
          exact r_add_nonneg_pos (Rat.mul_nonneg ha (Rat.le_of_lt hF))
            (Rat.mul_pos hb_pos hR)
        | inr hb_zero =>
          exfalso
          apply hEne
          rw [hE, ← ha_zero, ← hb_zero]
          dsimp only [classAdd, classScale, classF, ray]
          rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]

/-! ### Part 2: Uniqueness and extremality of a negative curve -/

private theorem part2 (d : Rat) :
    (∀ E₁ E₂ : DivClass,
      0 < inter d E₁ classF → 0 < inter d E₂ classF →
      selfInter d E₁ < 0 → selfInter d E₂ < 0 →
      inter d E₁ E₂ < 0) ∧
    (∀ E₀ : DivClass,
      0 < inter d E₀ classF → selfInter d E₀ < 0 →
      let μ₀ := E₀.2 / E₀.1
      μ₀ < -(d / 4) ∧
      -(d / 4) < dualSlope d μ₀ ∧
      0 < selfInter d (ray (dualSlope d μ₀)) ∧
      (∀ E : DivClass,
        0 < inter d E classF → 0 ≤ inter d E E₀ →
        InCone classF (ray (dualSlope d μ₀)) E ∧
        InCone classF (ray μ₀) E)) := by
  constructor
  · intro E₁ E₂ hF1 hF2 hS1 hS2
    rw [inter_classF] at hF1 hF2
    have hx1 : 0 < E₁.1 := r_pos_of_mul_pos (by decide +kernel) hF1
    have hx2 : 0 < E₂.1 := r_pos_of_mul_pos (by decide +kernel) hF2
    rw [selfInter_eq] at hS1 hS2
    have hlt1 : E₁.2 - (-(d / 4)) * E₁.1 < 0 :=
      r_neg_of_mul_neg (Rat.mul_pos (by decide +kernel) hx1) hS1
    have hlt2 : E₂.2 - (-(d / 4)) * E₂.1 < 0 :=
      r_neg_of_mul_neg (Rat.mul_pos (by decide +kernel) hx2) hS2
    have h2pos : (0 : Rat) < 2 := by decide +kernel
    have hterm1 : 2 * E₂.1 * (E₁.2 - (-(d / 4)) * E₁.1) < 0 := by
      have h := Rat.mul_lt_mul_of_pos_left hlt1 (Rat.mul_pos h2pos hx2)
      rw [Rat.mul_zero] at h; exact h
    have hterm2 : 2 * E₁.1 * (E₂.2 - (-(d / 4)) * E₂.1) < 0 := by
      have h := Rat.mul_lt_mul_of_pos_left hlt2 (Rat.mul_pos h2pos hx1)
      rw [Rat.mul_zero] at h; exact h
    have hsum : 2 * E₂.1 * (E₁.2 - (-(d / 4)) * E₁.1) +
        2 * E₁.1 * (E₂.2 - (-(d / 4)) * E₂.1) < 0 := by
      have h := r_add_lt_add hterm1 hterm2
      rw [Rat.add_zero] at h; exact h
    have heq : 2 * E₂.1 * (E₁.2 - (-(d / 4)) * E₁.1) +
        2 * E₁.1 * (E₂.2 - (-(d / 4)) * E₂.1) = inter d E₁ E₂ := by
      dsimp only [inter]
      rw [Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg,
        Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_add, Rat.mul_add]
      have ha : 2 * E₂.1 * (d / 4 * E₁.1) = (d / 2) * E₁.1 * E₂.1 := by
        rw [← Rat.mul_assoc (2 * E₂.1), Rat.mul_comm (2 * E₂.1) (d / 4),
          ← Rat.mul_assoc (d / 4) 2, Rat.mul_comm (d / 4) 2, r_two_mul_div_four,
          Rat.mul_assoc (d / 2), Rat.mul_comm E₂.1 E₁.1, ← Rat.mul_assoc]
      have hb : 2 * E₁.1 * (d / 4 * E₂.1) = (d / 2) * E₁.1 * E₂.1 := by
        rw [← Rat.mul_assoc (2 * E₁.1), Rat.mul_comm (2 * E₁.1) (d / 4),
          ← Rat.mul_assoc (d / 4) 2, Rat.mul_comm (d / 4) 2, r_two_mul_div_four]
      have hc : (d / 2) * E₁.1 * E₂.1 + (d / 2) * E₁.1 * E₂.1 = d * E₁.1 * E₂.1 := by
        rw [← Rat.add_mul, ← Rat.add_mul, r_half_add_half]
      have hd : 2 * E₂.1 * E₁.2 = 2 * E₁.2 * E₂.1 := by
        rw [Rat.mul_assoc, Rat.mul_comm E₂.1 E₁.2, ← Rat.mul_assoc]
      rw [ha, hb, hd]
      -- Goal: (2*E1.2*E2.1 + (d/2)*E1.1*E2.1) + (2*E1.1*E2.2 + (d/2)*E1.1*E2.1)
      --     = d*E1.1*E2.1 + 2*E1.1*E2.2 + 2*E1.2*E2.1
      rw [Rat.add_comm (2 * E₁.2 * E₂.1), Rat.add_assoc ((d / 2) * E₁.1 * E₂.1),
        Rat.add_comm (2 * E₁.2 * E₂.1) (2 * E₁.1 * E₂.2 + (d / 2) * E₁.1 * E₂.1),
        Rat.add_comm (2 * E₁.1 * E₂.2) ((d / 2) * E₁.1 * E₂.1),
        Rat.add_assoc ((d / 2) * E₁.1 * E₂.1) (2 * E₁.1 * E₂.2),
        ← Rat.add_assoc ((d / 2) * E₁.1 * E₂.1) ((d / 2) * E₁.1 * E₂.1),
        hc, ← Rat.add_assoc]
    rw [← heq]
    exact hsum
  · intro E₀ hF0 hS0
    dsimp only
    rw [inter_classF] at hF0
    have hx0 : 0 < E₀.1 := r_pos_of_mul_pos (by decide +kernel) hF0
    have hx0ne : E₀.1 ≠ 0 := r_ne_zero_of_pos hx0
    have hE0_eq : E₀ = classScale E₀.1 (ray (E₀.2 / E₀.1)) := by
      dsimp only [classScale, ray]
      rw [Rat.mul_one, Rat.mul_comm, Rat.div_mul_cancel hx0ne]
    rw [selfInter_eq] at hS0
    have hdiff : E₀.2 - (-(d / 4)) * E₀.1 < 0 :=
      r_neg_of_mul_neg (Rat.mul_pos (by decide +kernel) hx0) hS0
    have hμ0 : E₀.2 / E₀.1 < -(d / 4) := by
      have hmul : E₀.1 * (E₀.2 / E₀.1 - (-(d / 4))) = E₀.2 - (-(d / 4)) * E₀.1 := by
        rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg,
          Rat.mul_comm E₀.1 (E₀.2 / E₀.1), Rat.div_mul_cancel hx0ne,
          Rat.mul_comm E₀.1 (-(d / 4)), ← Rat.sub_eq_add_neg]
      have hneg : E₀.2 / E₀.1 - (-(d / 4)) < 0 :=
        r_neg_of_mul_neg hx0 (by rw [hmul]; exact hdiff)
      have hpos : 0 < -(d / 4) - E₀.2 / E₀.1 := by
        have hneg2 : 0 < -(E₀.2 / E₀.1 - (-(d / 4))) := by
          have h := r_add_lt_add_right (c := -(E₀.2 / E₀.1 - (-(d / 4)))) hneg
          rw [Rat.add_neg_cancel, Rat.zero_add] at h
          exact h
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm,
          ← Rat.sub_eq_add_neg] at hneg2
        exact hneg2
      exact r_sub_pos.mp hpos
    have hds_gt : -(d / 4) < dualSlope d (E₀.2 / E₀.1) := by
      apply r_sub_pos.mp
      have h : dualSlope d (E₀.2 / E₀.1) - (-(d / 4)) = -(d / 4) - E₀.2 / E₀.1 := by
        dsimp only [dualSlope]
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_neg,
          r_div_two_eq_add_div_four, Rat.neg_add,
          Rat.add_assoc (-(d / 4)), Rat.add_assoc (-(d / 4)),
          Rat.add_assoc (-(d / 4)) (-(E₀.2 / E₀.1)) (d / 4),
          Rat.add_comm (-(E₀.2 / E₀.1)) (d / 4),
          ← Rat.add_assoc (-(d / 4)) (d / 4), Rat.neg_add_cancel, Rat.zero_add,
          ← Rat.sub_eq_add_neg]
      rw [h]
      exact r_sub_pos.mpr hμ0
    have hds_self : 0 < selfInter d (ray (dualSlope d (E₀.2 / E₀.1))) := by
      rw [selfInter_eq]
      dsimp only [ray]
      rw [Rat.mul_one, Rat.mul_one]
      exact Rat.mul_pos (by decide +kernel) (r_sub_pos.mpr hds_gt)
    refine ⟨hμ0, hds_gt, hds_self, ?_⟩
    intro E hFE hEE0
    rw [inter_classF] at hFE
    have hxE : 0 < E.1 := r_pos_of_mul_pos (by decide +kernel) hFE
    rw [hE0_eq, inter_scale_right, inter_ray] at hEE0
    have hge1 : 0 ≤ E.2 - dualSlope d (E₀.2 / E₀.1) * E.1 :=
      r_nonneg_of_mul_nonneg (by decide +kernel) (r_nonneg_of_mul_nonneg hx0 hEE0)
    have hge2 : dualSlope d (E₀.2 / E₀.1) * E.1 ≤ E.2 := r_sub_nonneg.mp hge1
    have hμ_lt_ds : E₀.2 / E₀.1 < dualSlope d (E₀.2 / E₀.1) := r_lt_trans hμ0 hds_gt
    have hge3 : (E₀.2 / E₀.1) * E.1 ≤ E.2 :=
      Rat.le_trans (r_mul_le_mul_of_nonneg_right (Rat.le_of_lt hμ_lt_ds) (Rat.le_of_lt hxE)) hge2
    exact ⟨(inCone_ray_iff _ _).mpr ⟨Rat.le_of_lt hxE, hge2⟩,
           (inCone_ray_iff _ _).mpr ⟨Rat.le_of_lt hxE, hge3⟩⟩

/-! ### Part 3: Self-duality of the positive light cone and double conic bundles -/

private theorem posCone_iff (d : Rat) (D : DivClass) :
    PosCone d D ↔ InCone classF (ray (-(d / 4))) D := by
  rw [inCone_ray_iff]
  dsimp only [PosCone]
  rw [inter_classF, inter_H0, selfInter_eq]
  constructor
  · rintro ⟨hF, hH, hS⟩
    have hx : 0 ≤ D.1 := r_nonneg_of_mul_nonneg (by decide +kernel) hF
    refine ⟨hx, ?_⟩
    cases r_lt_or_eq_of_le hx with
    | inl hx_pos =>
      exact r_sub_nonneg.mp (r_nonneg_of_mul_nonneg (Rat.mul_pos (by decide +kernel) hx_pos) hS)
    | inr hx_zero =>
      rw [← hx_zero, Rat.mul_zero, Rat.zero_add, Rat.mul_zero,
        Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at hH
      rw [← hx_zero, Rat.mul_zero]
      exact r_nonneg_of_mul_nonneg (by decide +kernel) hH
  · rintro ⟨hx, hy⟩
    have hdiff : 0 ≤ D.2 - (-(d / 4)) * D.1 := r_sub_nonneg.mpr hy
    refine ⟨Rat.mul_nonneg (by decide +kernel) hx,
      r_add_nonneg (Rat.mul_nonneg (by decide +kernel) hx)
        (Rat.mul_nonneg (by decide +kernel) hdiff),
      Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) hx) hdiff⟩

private theorem dualSlope_quarter (d : Rat) :
    dualSlope d (-(d / 4)) = -(d / 4) := by
  dsimp only [dualSlope]
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, r_div_two_eq_add_div_four, Rat.neg_add,
    Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem part3 (d : Rat) :
    (∀ D : DivClass, PosCone d D ↔ InCone classF (ray (-(d / 4))) D) ∧
    (∀ D : DivClass, DualCone d (PosCone d) D ↔ PosCone d D) ∧
    (∀ F' : DivClass,
      0 < inter d F' classF → selfInter d F' = 0 →
      F' = classScale F'.1 (ray (-(d / 4))) ∧
      (∀ D : DivClass, InCone classF F' D ↔ PosCone d D) ∧
      (∀ D : DivClass, DualCone d (InCone classF F') D ↔ PosCone d D)) := by
  refine ⟨posCone_iff d, ?_, ?_⟩
  · intro D
    rw [dualCone_congr (posCone_iff d) D, (part1 d (-(d / 4))).2.1 D,
      dualSlope_quarter, ← posCone_iff]
  · intro F' hF' hS'
    rw [inter_classF] at hF'
    have hx : 0 < F'.1 := r_pos_of_mul_pos (by decide +kernel) hF'
    rw [selfInter_eq] at hS'
    have hdiff0 : F'.2 - (-(d / 4)) * F'.1 = 0 :=
      r_eq_zero_of_mul_eq_zero (r_ne_zero_of_pos (Rat.mul_pos (by decide +kernel) hx)) hS'
    have hy : F'.2 = (-(d / 4)) * F'.1 := by
      have h := congrArg (· + (-(d / 4)) * F'.1) hdiff0
      rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h
      exact h
    have hFeq : F' = classScale F'.1 (ray (-(d / 4))) := by
      dsimp only [classScale, ray]
      rw [Rat.mul_one, Rat.mul_comm, ← hy]
    have hCone : ∀ D, InCone classF F' D ↔ PosCone d D := by
      intro D
      rw [hFeq, inCone_scale_right hx, ← posCone_iff]
    refine ⟨hFeq, hCone, ?_⟩
    intro D
    rw [dualCone_congr hCone D, dualCone_congr (posCone_iff d) D,
      (part1 d (-(d / 4))).2.1 D, dualSlope_quarter, ← posCone_iff]

/-! ### Part 4: No-negative-curve sandwich -/

private theorem part4 (d μ : Rat) :
    ((∀ E : DivClass, InCone classF (ray μ) E → 0 ≤ selfInter d E) ↔
      -(d / 4) ≤ μ) ∧
    (-(d / 4) ≤ μ →
      (∀ D : DivClass, InCone classF (ray μ) D → PosCone d D) ∧
      (∀ D : DivClass, PosCone d D → DualCone d (InCone classF (ray μ)) D)) := by
  constructor
  · constructor
    · intro hall
      have h := hall (ray μ) (second_inCone (ray μ))
      rw [selfInter_eq] at h
      dsimp only [ray] at h
      rw [Rat.mul_one, Rat.mul_one] at h
      exact r_sub_nonneg.mp (r_nonneg_of_mul_nonneg (by decide +kernel) h)
    · intro hμ E hE
      have ⟨hx, hy⟩ := (inCone_ray_iff μ E).mp hE
      have hy' : (-(d / 4)) * E.1 ≤ E.2 :=
        Rat.le_trans (r_mul_le_mul_of_nonneg_right hμ hx) hy
      exact ((posCone_iff d E).mpr ((inCone_ray_iff _ E).mpr ⟨hx, hy'⟩)).2.2
  · intro hμ
    constructor
    · intro D hD
      have ⟨hx, hy⟩ := (inCone_ray_iff μ D).mp hD
      exact (posCone_iff d D).mpr ((inCone_ray_iff _ D).mpr
        ⟨hx, Rat.le_trans (r_mul_le_mul_of_nonneg_right hμ hx) hy⟩)
    · intro D hD
      have ⟨hx, hy⟩ := (inCone_ray_iff _ D).mp ((posCone_iff d D).mp hD)
      have hds : dualSlope d μ ≤ -(d / 4) := by
        apply r_sub_nonneg.mp
        have heq : -(d / 4) - dualSlope d μ = μ - (-(d / 4)) := by
          dsimp only [dualSlope]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
            r_div_two_eq_add_div_four, ← Rat.add_assoc, ← Rat.add_assoc,
            Rat.neg_add_cancel, Rat.zero_add, Rat.add_comm, Rat.sub_eq_add_neg, Rat.neg_neg]
        rw [heq]
        exact r_sub_nonneg.mpr hμ
      exact ((part1 d μ).2.1 D).mpr ((inCone_ray_iff _ D).mpr
        ⟨hx, Rat.le_trans (r_mul_le_mul_of_nonneg_right hds hx) hy⟩)

/-! ### Part 5: Anticanonical nefness and ampleness criterion -/

private theorem part5 (d μ : Rat) :
    (DualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) ≤ μ) ∧
    (StrictDualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) < μ) ∧
    (d ≤ 0 → μ ≤ -(d / 4) →
      ¬ StrictDualCone d (InCone classF (ray μ)) classAntiK) := by
  have hds_le : dualSlope d μ ≤ 0 ↔ -(d / 2) ≤ μ := by
    dsimp only [dualSlope]
    constructor
    · intro h
      have h1 : (-(d / 2) - μ) + μ ≤ 0 + μ := (Rat.add_le_add_right).mpr h
      rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
      exact h1
    · intro h
      have h1 : (-(d / 2)) + (-μ) ≤ μ + (-μ) := (Rat.add_le_add_right).mpr h
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
      exact h1
  have hds_lt : dualSlope d μ < 0 ↔ -(d / 2) < μ := by
    dsimp only [dualSlope]
    constructor
    · intro h
      have h1 : (-(d / 2) - μ) + μ < 0 + μ := r_add_lt_add_right h
      rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
      exact h1
    · intro h
      have h1 : (-(d / 2)) + (-μ) < μ + (-μ) := r_add_lt_add_right h
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
      exact h1
  refine ⟨?_, ?_, ?_⟩
  · rw [(part1 d μ).2.1 classAntiK, inCone_ray_iff]
    dsimp only [classAntiK]
    rw [Rat.mul_one]
    exact ⟨fun h => hds_le.mp h.2, fun h => ⟨by decide +kernel, hds_le.mpr h⟩⟩
  · rw [(part1 d μ).2.2 classAntiK, inStrictCone_ray_iff]
    dsimp only [classAntiK]
    rw [Rat.mul_one]
    exact ⟨fun h => hds_lt.mp h.2, fun h => ⟨by decide +kernel, hds_lt.mpr h⟩⟩
  · intro hd hμ hstrict
    have hgt : -(d / 2) < μ := by
      rw [(part1 d μ).2.2 classAntiK, inStrictCone_ray_iff] at hstrict
      dsimp only [classAntiK] at hstrict
      rw [Rat.mul_one] at hstrict
      exact hds_lt.mp hstrict.2
    have hlt : -(d / 2) < -(d / 4) := r_lt_of_lt_of_le hgt hμ
    have hpos4 : 0 < d / 4 := by
      have h := r_sub_pos.mpr hlt
      have heq : -(d / 4) - -(d / 2) = d / 4 := by
        rw [Rat.sub_eq_add_neg, Rat.neg_neg, r_div_two_eq_add_div_four,
          ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      rw [heq] at h
      exact h
    have hd_pos : 0 < d := by
      have h := Rat.mul_pos (by decide +kernel : (0 : Rat) < 4) hpos4
      rw [r_mul_four_div_four] at h
      exact h
    exact (Rat.not_le.mpr hd_pos) hd

/-! ### Part 6: Explicit rational conic-bundle families over `C = ℙ¹` -/

private theorem nat_le_two_iff (e : Nat) : (e : Rat) ≤ 2 ↔ e ≤ 2 := by
  match e with
  | 0 => exact ⟨fun _ => Nat.zero_le 2, fun _ => by decide +kernel⟩
  | 1 => exact ⟨fun _ => by decide, fun _ => by decide +kernel⟩
  | 2 => exact ⟨fun _ => Nat.le_refl 2, fun _ => by decide +kernel⟩
  | n + 3 =>
    constructor
    · intro hle
      exfalso
      rw [Rat.natCast_add n 3] at hle
      have hgt : (2 : Rat) < (n : Rat) + 3 := by
        have h1 : (0 : Rat) + 2 < (n : Rat) + 3 :=
          r_add_lt_of_le_of_lt (r_nat_nonneg n) (by decide +kernel)
        rw [Rat.zero_add] at h1
        exact h1
      exact (Rat.not_le.mpr hgt) hle
    · intro hle
      exact absurd hle (by omega)

private theorem nat_lt_two_iff (e : Nat) : (e : Rat) < 2 ↔ e ≤ 1 := by
  match e with
  | 0 => exact ⟨fun _ => Nat.zero_le 1, fun _ => by decide +kernel⟩
  | 1 => exact ⟨fun _ => Nat.le_refl 1, fun _ => by decide +kernel⟩
  | n + 2 =>
    constructor
    · intro hlt
      exfalso
      rw [Rat.natCast_add n 2] at hlt
      have hge : (2 : Rat) ≤ (n : Rat) + 2 := by
        have h1 : (0 : Rat) + 2 ≤ (n : Rat) + 2 :=
          (Rat.add_le_add_right).mpr (r_nat_nonneg n)
        rw [Rat.zero_add] at h1
        exact h1
      exact (Rat.not_le.mpr hlt) hge
    · intro hle
      exact absurd hle (by omega)

private theorem hirzebruch_scale (e : Nat) :
    hirzebruchSection e = classScale (1 / 2) (ray (-2 - (e : Rat))) := by
  dsimp only [hirzebruchSection, classScale, ray]
  rw [Rat.mul_one, Rat.sub_eq_add_neg (-2), Rat.mul_add, Rat.mul_neg (1 / 2) (e : Rat)]
  have h1 : (1 / 2 : Rat) * (-2) = -1 := by decide +kernel
  have h2 : (1 / 2 : Rat) * (e : Rat) = (e : Rat) / 2 := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  rw [h1, h2, ← Rat.sub_eq_add_neg]

private theorem hirzebruch_dual_scale (e : Nat) :
    classAdd (hirzebruchSection e) (classScale (e : Rat) classF) =
      classScale (1 / 2) (ray (dualSlope 8 (-2 - (e : Rat)))) := by
  have hds : dualSlope 8 (-2 - (e : Rat)) = -2 + (e : Rat) := by
    dsimp only [dualSlope]
    have h4 : -(8 / 2 : Rat) = -4 := by decide +kernel
    rw [h4, Rat.sub_eq_add_neg (-2), Rat.sub_eq_add_neg (-4), Rat.neg_add, Rat.neg_neg,
      Rat.neg_neg, ← Rat.add_assoc]
    have h2 : (-4 : Rat) + 2 = -2 := by decide +kernel
    rw [h2]
  rw [hds]
  dsimp only [hirzebruchSection, classAdd, classScale, classF, ray]
  rw [Rat.mul_zero, Rat.add_zero, Rat.mul_one, Rat.mul_one, Rat.mul_add]
  have h1 : (1 / 2 : Rat) * (-2) = -1 := by decide +kernel
  have h2 : (1 / 2 : Rat) * (e : Rat) = (e : Rat) / 2 := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  rw [h1, h2]
  have heq : -1 - (e : Rat) / 2 + (e : Rat) = -1 + (e : Rat) / 2 := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc]
    apply congrArg (-1 + ·)
    have hsplit : (e : Rat) = (e : Rat) / 2 + (e : Rat) / 2 := (r_half_add_half (e : Rat)).symm
    conv => lhs; arg 2; rw [hsplit]
    rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]

private theorem part6_hirzebruch (e : Nat) :
    let C₀ := hirzebruchSection e
    inter 8 C₀ classF = 1 ∧
    selfInter 8 C₀ = -(e : Rat) ∧
    inter 8 C₀ classAntiK = 2 - (e : Rat) ∧
    (∀ D : DivClass,
      DualCone 8 (InCone classF C₀) D ↔
        InCone classF (classAdd C₀ (classScale (e : Rat) classF)) D) ∧
    (DualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 2) ∧
    (StrictDualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 1) := by
  dsimp only
  have hhalf : (0 : Rat) < 1 / 2 := by decide +kernel
  have hC0 := hirzebruch_scale e
  have hCone : ∀ E, InCone classF (hirzebruchSection e) E ↔
      InCone classF (ray (-2 - (e : Rat))) E := by
    intro E
    rw [hC0, inCone_scale_right hhalf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inter_classF]
    dsimp only [hirzebruchSection]
    decide +kernel
  · rw [selfInter_eq]
    dsimp only [hirzebruchSection]
    have h4h : (4 : Rat) * (1 / 2) = 2 := by decide +kernel
    have h84 : -((8 : Rat) / 4) * (1 / 2) = -1 := by decide +kernel
    rw [h4h, h84, Rat.sub_eq_add_neg (-1), Rat.sub_eq_add_neg (-1 + -((e : Rat) / 2)),
      Rat.neg_neg, Rat.add_assoc, Rat.add_comm (-((e : Rat) / 2)) 1,
      ← Rat.add_assoc (-1) 1, Rat.neg_add_cancel, Rat.zero_add,
      Rat.mul_neg, r_mul_two_div_two]
  · dsimp only [inter, hirzebruchSection, classAntiK]
    rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.mul_one]
    have h8h : (8 : Rat) * (1 / 2) = 4 := by decide +kernel
    rw [h8h, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.mul_neg, r_mul_two_div_two,
      ← Rat.add_assoc]
    have h42 : (4 : Rat) + -(2 * 1) = 2 := by decide +kernel
    rw [h42, ← Rat.sub_eq_add_neg]
  · intro D
    rw [dualCone_congr hCone D, (part1 8 (-2 - (e : Rat))).2.1 D,
      hirzebruch_dual_scale e, inCone_scale_right hhalf]
  · rw [dualCone_congr hCone classAntiK, (part5 8 (-2 - (e : Rat))).1]
    have h82 : -((8 : Rat) / 2) = -4 := by decide +kernel
    rw [h82, ← nat_le_two_iff e]
    constructor
    · intro h
      have h1 : (-4 : Rat) + ((e : Rat) + 4) ≤ (-2 - (e : Rat)) + ((e : Rat) + 4) :=
        (Rat.add_le_add_right).mpr h
      rw [← Rat.add_assoc (-4) (e : Rat), Rat.add_comm (-4) (e : Rat),
        Rat.add_assoc (e : Rat) (-4) 4, Rat.neg_add_cancel, Rat.add_zero,
        Rat.sub_eq_add_neg, Rat.add_assoc (-2), ← Rat.add_assoc (-(e : Rat)) (e : Rat),
        Rat.neg_add_cancel, Rat.zero_add] at h1
      have h2 : (-2 : Rat) + 4 = 2 := by decide +kernel
      rw [h2] at h1
      exact h1
    · intro h
      have h1 : (e : Rat) + (-(e : Rat) - 4) ≤ 2 + (-(e : Rat) - 4) :=
        (Rat.add_le_add_right).mpr h
      rw [Rat.sub_eq_add_neg (-(e : Rat)) 4, ← Rat.add_assoc (e : Rat) (-(e : Rat)),
        Rat.add_neg_cancel, Rat.zero_add, ← Rat.add_assoc 2,
        Rat.add_comm 2 (-(e : Rat)), Rat.add_assoc (-(e : Rat)) 2 (-4),
        Rat.add_comm (-(e : Rat))] at h1
      have h2 : (2 : Rat) + (-4) = -2 := by decide +kernel
      rw [h2, ← Rat.sub_eq_add_neg] at h1
      exact h1
  · rw [strictDualCone_congr hCone classAntiK, (part5 8 (-2 - (e : Rat))).2.1]
    have h82 : -((8 : Rat) / 2) = -4 := by decide +kernel
    rw [h82, ← nat_lt_two_iff e]
    constructor
    · intro h
      have h1 : (-4 : Rat) + ((e : Rat) + 4) < (-2 - (e : Rat)) + ((e : Rat) + 4) :=
        r_add_lt_add_right h
      rw [← Rat.add_assoc (-4) (e : Rat), Rat.add_comm (-4) (e : Rat),
        Rat.add_assoc (e : Rat) (-4) 4, Rat.neg_add_cancel, Rat.add_zero,
        Rat.sub_eq_add_neg, Rat.add_assoc (-2), ← Rat.add_assoc (-(e : Rat)) (e : Rat),
        Rat.neg_add_cancel, Rat.zero_add] at h1
      have h2 : (-2 : Rat) + 4 = 2 := by decide +kernel
      rw [h2] at h1
      exact h1
    · intro h
      have h1 : (e : Rat) + (-(e : Rat) - 4) < 2 + (-(e : Rat) - 4) :=
        r_add_lt_add_right h
      rw [Rat.sub_eq_add_neg (-(e : Rat)) 4, ← Rat.add_assoc (e : Rat) (-(e : Rat)),
        Rat.add_neg_cancel, Rat.zero_add, ← Rat.add_assoc 2,
        Rat.add_comm 2 (-(e : Rat)), Rat.add_assoc (-(e : Rat)) 2 (-4),
        Rat.add_comm (-(e : Rat))] at h1
      have h2 : (2 : Rat) + (-4) = -2 := by decide +kernel
      rw [h2, ← Rat.sub_eq_add_neg] at h1
      exact h1

private theorem part6_delPezzo_case (d : Rat) (F' : DivClass)
    (hS : selfInter d F' = 0) (hK : inter d F' classAntiK = 2)
    (hF : 0 < inter d F' classF) (hd : 0 < d) :
    selfInter d F' = 0 ∧
    inter d F' classAntiK = 2 ∧
    0 < inter d F' classF ∧
    (∀ D : DivClass, DualCone d (InCone classF F') D ↔ InCone classF F' D) ∧
    StrictDualCone d (InCone classF F') classAntiK := by
  have ⟨hFeq, hCone, hDual⟩ := (part3 d).2.2 F' hF hS
  have hx : 0 < F'.1 := r_pos_of_mul_pos (by decide +kernel : (0 : Rat) < 2)
    (by rw [← inter_classF d]; exact hF)
  refine ⟨hS, hK, hF, ?_, ?_⟩
  · intro D
    rw [hDual D, ← hCone D]
  · have hConeRay : ∀ E, InCone classF F' E ↔ InCone classF (ray (-(d / 4))) E := by
      intro E
      rw [hFeq, inCone_scale_right hx]
    rw [strictDualCone_congr hConeRay classAntiK, (part5 d (-(d / 4))).2.1]
    apply r_sub_pos.mp
    have heq : -(d / 4) - -(d / 2) = d / 4 := by
      rw [Rat.sub_eq_add_neg, Rat.neg_neg, r_div_two_eq_add_div_four,
        ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
    rw [heq]
    have h4 : (0 : Rat) < 1 / 4 := by decide +kernel
    have hmul : (1 / 4 : Rat) * d = d / 4 := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    rw [← hmul]
    exact Rat.mul_pos h4 hd

private theorem part6_delPezzo :
    ∀ p : Rat × DivClass,
      (p = (4, (1, -1)) ∨ p = (2, (2, -1)) ∨ p = (1, (4, -1))) →
      selfInter p.1 p.2 = 0 ∧
      inter p.1 p.2 classAntiK = 2 ∧
      0 < inter p.1 p.2 classF ∧
      (∀ D : DivClass,
        DualCone p.1 (InCone classF p.2) D ↔ InCone classF p.2 D) ∧
      StrictDualCone p.1 (InCone classF p.2) classAntiK := by
  rintro p (rfl | rfl | rfl)
  · exact part6_delPezzo_case 4 (1, -1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact part6_delPezzo_case 2 (2, -1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact part6_delPezzo_case 1 (4, -1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem main_proof : type_of% @OMA.S_mo_360798.main :=
  ⟨part1, part2, part3, part4, part5, ⟨part6_hirzebruch, part6_delPezzo⟩⟩

end OMA.P_mo_360798

theorem OMA.solution : type_of% @OMA.S_mo_360798.main :=
  OMA.P_mo_360798.main_proof
