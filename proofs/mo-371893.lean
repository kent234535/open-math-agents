/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_371893

/-!
# Proof of Spherical Space Form Structural Theorems (`mo-371893`)

Direct constructive proof of `OMA.S_mo_371893.main`:
1. `free_linear_involution_unique`: for any involution `g` in a free additive action,
   `v + g • v` is fixed and hence `0`, forcing `g • v = -v`, uniqueness of the involution, and
   its centrality.
2. `quaternion_free_spherical_action`: associativity and Euler's four-square norm
   multiplicativity follow by polynomial identities; freeness and uniqueness of the involution
   `(-1, 0, 0, 0)` follow by factoring `quatMul (q - 1) x = 0` and
   `quatMul (q - 1) (q + 1) = 0` through `quatNorm`.
3. `conjugacy_preserves_fix_complement`: direct calculation using the inverse identities
   `φ_inv (φ x) = x` and `φ (φ_inv y) = y`.
-/

namespace OMA.S_mo_371893

private theorem free_linear_involution_unique
    (G : Type) [Group G] (V : Type) [AddCommGroup V]
    (act : G → V → V)
    (h1 : ∀ v, act 1 v = v)
    (hmul : ∀ g h v, act (g * h) v = act g (act h v))
    (hadd : ∀ g v w, act g (v + w) = act g v + act g w)
    (hfree : ∀ g v, act g v = v → g = 1 ∨ v = 0)
    (hV : ∃ v : V, v ≠ 0) :
    (∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v) ∧
    (∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂) ∧
    (∀ g : G, g * g = 1 → g ≠ 1 → ∀ h : G, h * g * h⁻¹ = g) := by
  have hneg_act : ∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v := by
    intro g hg2 hgne v
    have hfix : act g (v + act g v) = v + act g v := by
      rw [hadd, ← hmul, hg2, h1, add_comm]
    rcases hfree g (v + act g v) hfix with rfl | hzero
    · exact absurd rfl hgne
    · exact eq_neg_of_add_eq_zero_right hzero
  have huniq : ∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂ := by
    intro g₁ g₂ hg₁ hne₁ hg₂ hne₂
    rcases hV with ⟨v₀, hv₀⟩
    have hinv₂ : g₂⁻¹ = g₂ := inv_eq_of_mul_eq_one_right hg₂
    have hfix : act (g₁ * g₂⁻¹) v₀ = v₀ := by
      rw [hmul, hinv₂, hneg_act g₂ hg₂ hne₂ v₀, hneg_act g₁ hg₁ hne₁ (-v₀), neg_neg]
    rcases hfree (g₁ * g₂⁻¹) v₀ hfix with heq | hz
    · exact eq_of_mul_inv_eq_one heq
    · exact absurd hz hv₀
  refine ⟨hneg_act, huniq, ?_⟩
  intro g hg2 hgne h
  have hconj2 : (h * g * h⁻¹) * (h * g * h⁻¹) = 1 := by
    calc (h * g * h⁻¹) * (h * g * h⁻¹)
        = h * g * (h⁻¹ * h) * g * h⁻¹ := by simp only [mul_assoc]
      _ = h * (g * g) * h⁻¹ := by rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
      _ = h * 1 * h⁻¹ := by rw [hg2]
      _ = 1 := by rw [mul_one, mul_inv_cancel]
  have hconj_ne : h * g * h⁻¹ ≠ 1 := by
    intro hEq
    apply hgne
    calc g = h⁻¹ * (h * g * h⁻¹) * h := by
            simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      _ = h⁻¹ * 1 * h := by rw [hEq]
      _ = 1 := by rw [mul_one, inv_mul_cancel]
  exact huniq (h * g * h⁻¹) g hconj2 hconj_ne hg2 hgne

private theorem sum_four_sq_eq_zero
    {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d : K) (h : a * a + b * b + c * c + d * d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha0 : 0 ≤ a * a := mul_self_nonneg a
  have hb0 : 0 ≤ b * b := mul_self_nonneg b
  have hc0 : 0 ≤ c * c := mul_self_nonneg c
  have hd0 : 0 ≤ d * d := mul_self_nonneg d
  have h3 : a * a + b * b + c * c = 0 ∧ d * d = 0 :=
    (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg ha0 hb0) hc0) hd0).mp h
  have h2 : a * a + b * b = 0 ∧ c * c = 0 :=
    (add_eq_zero_iff_of_nonneg (add_nonneg ha0 hb0) hc0).mp h3.1
  have h1 : a * a = 0 ∧ b * b = 0 :=
    (add_eq_zero_iff_of_nonneg ha0 hb0).mp h2.1
  exact ⟨mul_self_eq_zero.mp h1.1, mul_self_eq_zero.mp h1.2,
    mul_self_eq_zero.mp h2.2, mul_self_eq_zero.mp h3.2⟩

private theorem quaternion_free_spherical_action
    (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ p q r : K × K × K × K, quatMul (quatMul p q) r = quatMul p (quatMul q r)) ∧
    (∀ p q : K × K × K × K, quatNorm (quatMul p q) = quatNorm p * quatNorm q) ∧
    (∀ q x : K × K × K × K, quatMul q x = x →
      q = (1, 0, 0, 0) ∨ x = (0, 0, 0, 0)) ∧
    (∀ q : K × K × K × K, quatMul q q = (1, 0, 0, 0) →
      q ≠ (1, 0, 0, 0) → q = (-1, 0, 0, 0)) := by
  have hnorm_mul : ∀ p q : K × K × K × K, quatNorm (quatMul p q) = quatNorm p * quatNorm q := by
    rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
    simp only [quatMul, quatNorm]
    ring
  refine ⟨?_, hnorm_mul, ?_, ?_⟩
  · rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ ⟨r1, r2, r3, r4⟩
    simp only [quatMul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨q1, q2, q3, q4⟩ ⟨x1, x2, x3, x4⟩ hfix
    simp only [quatMul, Prod.mk.injEq] at hfix
    rcases hfix with ⟨h1, h2, h3, h4⟩
    let d : K × K × K × K := (q1 - 1, q2, q3, q4)
    have hmul0 : quatMul d (x1, x2, x3, x4) = (0, 0, 0, 0) := by
      simp only [d, quatMul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc (q1 - 1) * x1 - q2 * x2 - q3 * x3 - q4 * x4
            = (q1 * x1 - q2 * x2 - q3 * x3 - q4 * x4) - x1 := by ring
          _ = 0 := by rw [h1, sub_self]
      · calc (q1 - 1) * x2 + q2 * x1 + q3 * x4 - q4 * x3
            = (q1 * x2 + q2 * x1 + q3 * x4 - q4 * x3) - x2 := by ring
          _ = 0 := by rw [h2, sub_self]
      · calc (q1 - 1) * x3 - q2 * x4 + q3 * x1 + q4 * x2
            = (q1 * x3 - q2 * x4 + q3 * x1 + q4 * x2) - x3 := by ring
          _ = 0 := by rw [h3, sub_self]
      · calc (q1 - 1) * x4 + q2 * x3 - q3 * x2 + q4 * x1
            = (q1 * x4 + q2 * x3 - q3 * x2 + q4 * x1) - x4 := by ring
          _ = 0 := by rw [h4, sub_self]
    have hprod0 : quatNorm d * quatNorm (x1, x2, x3, x4) = 0 := by
      rw [← hnorm_mul, hmul0]
      simp [quatNorm]
    rcases mul_eq_zero.mp hprod0 with hd0 | hx0
    · rcases sum_four_sq_eq_zero (q1 - 1) q2 q3 q4 hd0 with ⟨hq1, hq2, hq3, hq4⟩
      left
      simp only [Prod.mk.injEq]
      exact ⟨sub_eq_zero.mp hq1, hq2, hq3, hq4⟩
    · rcases sum_four_sq_eq_zero x1 x2 x3 x4 hx0 with ⟨hx1, hx2, hx3, hx4⟩
      right
      simp only [Prod.mk.injEq]
      exact ⟨hx1, hx2, hx3, hx4⟩
  · rintro ⟨q1, q2, q3, q4⟩ hsq hne
    simp only [quatMul, Prod.mk.injEq] at hsq
    rcases hsq with ⟨h1, h2, h3, h4⟩
    let d₁ : K × K × K × K := (q1 - 1, q2, q3, q4)
    let d₂ : K × K × K × K := (q1 + 1, q2, q3, q4)
    have hmul0 : quatMul d₁ d₂ = (0, 0, 0, 0) := by
      simp only [d₁, d₂, quatMul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc (q1 - 1) * (q1 + 1) - q2 * q2 - q3 * q3 - q4 * q4
            = (q1 * q1 - q2 * q2 - q3 * q3 - q4 * q4) - 1 := by ring
          _ = 0 := by rw [h1, sub_self]
      · calc (q1 - 1) * q2 + q2 * (q1 + 1) + q3 * q4 - q4 * q3
            = q1 * q2 + q2 * q1 + q3 * q4 - q4 * q3 := by ring
          _ = 0 := h2
      · calc (q1 - 1) * q3 - q2 * q4 + q3 * (q1 + 1) + q4 * q2
            = q1 * q3 - q2 * q4 + q3 * q1 + q4 * q2 := by ring
          _ = 0 := h3
      · calc (q1 - 1) * q4 + q2 * q3 - q3 * q2 + q4 * (q1 + 1)
            = q1 * q4 + q2 * q3 - q3 * q2 + q4 * q1 := by ring
          _ = 0 := h4
    have hprod0 : quatNorm d₁ * quatNorm d₂ = 0 := by
      rw [← hnorm_mul, hmul0]
      simp [quatNorm]
    rcases mul_eq_zero.mp hprod0 with hd1 | hd2
    · rcases sum_four_sq_eq_zero (q1 - 1) q2 q3 q4 hd1 with ⟨hq1, hq2, hq3, hq4⟩
      exfalso
      apply hne
      simp only [Prod.mk.injEq]
      exact ⟨sub_eq_zero.mp hq1, hq2, hq3, hq4⟩
    · rcases sum_four_sq_eq_zero (q1 + 1) q2 q3 q4 hd2 with ⟨hq1, hq2, hq3, hq4⟩
      simp only [Prod.mk.injEq]
      exact ⟨eq_neg_of_add_eq_zero_left hq1, hq2, hq3, hq4⟩

private theorem conjugacy_preserves_fix_complement
    (X : Type) (φ φ_inv g : X → X)
    (hleft : ∀ x, φ_inv (φ x) = x)
    (hright : ∀ y, φ (φ_inv y) = y) :
    let h : X → X := fun y => φ (g (φ_inv y))
    (∀ x, h (φ x) = φ x ↔ g x = x) ∧
    ((∀ x, g x ≠ x) ↔ (∀ y, h y ≠ y)) ∧
    (∀ y, h y ≠ y → g (φ_inv y) ≠ φ_inv y) := by
  intro h
  have hfix : ∀ x, h (φ x) = φ x ↔ g x = x := by
    intro x
    change φ (g (φ_inv (φ x))) = φ x ↔ g x = x
    rw [hleft]
    constructor
    · intro heq
      have := congr_arg φ_inv heq
      simpa [hleft] using this
    · intro heq
      rw [heq]
  refine ⟨hfix, ?_, ?_⟩
  · constructor
    · intro hg y hy
      apply hg (φ_inv y)
      have := (hfix (φ_inv y)).mp
      rw [hright] at this
      exact this hy
    · intro hh x hx
      exact hh (φ x) ((hfix x).mpr hx)
  · intro y hy hg
    apply hy
    change φ (g (φ_inv y)) = y
    rw [hg, hright]

end OMA.S_mo_371893

theorem OMA.solution : type_of% @OMA.S_mo_371893.main :=
  ⟨fun G _ V _ act h1 hmul hadd hfree hV =>
     OMA.S_mo_371893.free_linear_involution_unique G V act h1 hmul hadd hfree hV,
   fun K _ _ _ => OMA.S_mo_371893.quaternion_free_spherical_action K,
   fun X φ φ_inv g hleft hright =>
     OMA.S_mo_371893.conjugacy_preserves_fix_complement X φ φ_inv g hleft hright⟩
