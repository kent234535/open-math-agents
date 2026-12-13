import OMAStatements.S_mo_424255
import Mathlib.Tactic.Ring

namespace OMA.P_mo_424255

open OMA.S_mo_424255

private lemma evalQ2_zero_zero {k : Type} [Field k] (F : Fin 15 → k) :
    evalQ2 F 0 0 = 0 := by
  unfold evalQ2; ring

private lemma evalC3_zero_zero {k : Type} [Field k] (F : Fin 15 → k) :
    evalC3 F 0 0 = 0 := by
  unfold evalC3; ring

private lemma evalQ2_ne_zero_imp_ne {k : Type} [Field k] (F : Fin 15 → k) {x y : k}
    (h : evalQ2 F x y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_cases hx : x = 0
  · right
    intro hy
    subst hx; subst hy
    exact h (evalQ2_zero_zero F)
  · exact Or.inl hx

private lemma evalC3_ne_zero_imp_ne {k : Type} [Field k] (F : Fin 15 → k) {x y : k}
    (h : evalC3 F x y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_cases hx : x = 0
  · right
    intro hy
    subst hx; subst hy
    exact h (evalC3_zero_zero F)
  · exact Or.inl hx

private lemma evalQuartic_singular_form {k : Type} [Field k] (F : Fin 15 → k)
    (h0 : F 0 = 0) (h1 : F 1 = 0) (h2 : F 2 = 0) (x y z : k) :
    evalQuartic F x y z = evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y := by
  unfold evalQuartic
  rw [h0, h1, h2]
  ring

private lemma quadricF4_veronese {k : Type} [Field k] (F : Fin 15 → k) (x y : k) :
    quadricF4 F (x ^ 2) (x * y) (y ^ 2) = evalF4 F x y := by
  unfold quadricF4 evalF4
  ring

private lemma quadricF4_scale {k : Type} [Field k] (F : Fin 15 → k) (t u₀ u₁ u₂ : k) :
    quadricF4 F (t * u₀) (t * u₁) (t * u₂) = t ^ 2 * quadricF4 F u₀ u₁ u₂ := by
  unfold quadricF4
  ring

private lemma evalC3_scale_right {k : Type} [Field k] (F : Fin 15 → k) (x y t : k) :
    evalC3 F (x * t) (y * t) = t ^ 3 * evalC3 F x y := by
  unfold evalC3
  ring

private lemma evalF4_scale_right {k : Type} [Field k] (F : Fin 15 → k) (x y t : k) :
    evalF4 F (x * t) (y * t) = t ^ 4 * evalF4 F x y := by
  unfold evalF4
  ring

private lemma sq_ne_zero_of_ne_zero {k : Type} [Field k] {a : k} (ha : a ≠ 0) :
    a ^ 2 ≠ 0 := by
  intro h
  have haa : a * a = 0 := by simpa [pow_two] using h
  rcases mul_eq_zero.mp haa with h0 | h0 <;> exact ha h0

private lemma not_onDelPezzo2_vertex {k : Type} [Field k] (F : Fin 15 → k) :
    ¬ onDelPezzo2 F 0 0 0 1 := by
  intro ⟨_, heq⟩
  have hq : evalQuartic F 0 0 0 = 0 := by
    unfold evalQuartic evalQ2 evalC3 evalF4
    ring
  rw [hq] at heq
  have h1 : (1 : k) ^ 2 = 1 := by ring
  rw [h1] at heq
  exact one_ne_zero heq

private lemma singular_props {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (F : Fin 15 → k)
    (x y z w : k) (h : isSingularDP2 F x y z w) :
    w = 0 ∧ evalQuartic F x y z = 0 ∧
      dQuarticDx F x y z = 0 ∧ dQuarticDy F x y z = 0 ∧ dQuarticDz F x y z = 0 := by
  rcases h with ⟨⟨_, heq⟩, h2w, hdx, hdy, hdz⟩
  have hw : w = 0 := by
    rcases mul_eq_zero.mp h2w with h2z | hwz
    · exact absurd h2z h2
    · exact hwz
  refine ⟨hw, ?_, hdx, hdy, hdz⟩
  rw [hw] at heq
  have h0 : (0 : k) ^ 2 = 0 := by ring
  rw [h0] at heq
  exact heq.symm

private lemma singular_at_P_iff {k : Type} [Field k] (F : Fin 15 → k) :
    isSingularDP2 F 0 0 1 0 ↔ F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 := by
  constructor
  · intro ⟨⟨_, heq⟩, _, hdx, hdy, _⟩
    have hq : evalQuartic F 0 0 1 = F 0 := by
      unfold evalQuartic evalQ2 evalC3 evalF4; ring
    have hdx' : dQuarticDx F 0 0 1 = F 1 := by
      unfold dQuarticDx; ring
    have hdy' : dQuarticDy F 0 0 1 = F 2 := by
      unfold dQuarticDy; ring
    rw [hq] at heq
    rw [hdx'] at hdx
    rw [hdy'] at hdy
    have h0 : F 0 = 0 := by
      have hz : (0 : k) ^ 2 = 0 := by ring
      rw [hz] at heq
      exact heq.symm
    exact ⟨h0, hdx, hdy⟩
  · intro ⟨h0, h1, h2⟩
    refine ⟨⟨Or.inr (Or.inr (Or.inl one_ne_zero)), ?_⟩, ?_, ?_, ?_, ?_⟩
    · unfold evalQuartic evalQ2 evalC3 evalF4
      rw [h0, h1, h2]
      ring
    · ring
    · unfold dQuarticDx
      rw [h1]
      ring
    · unfold dQuarticDy
      rw [h2]
      ring
    · unfold dQuarticDz evalQ2 evalC3
      rw [h0, h1, h2]
      ring

private lemma proj_regular {k : Type} [Field k] (F : Fin 15 → k)
    (h0 : F 0 = 0) (x y z w : k)
    (hon : onDelPezzo2 F x y z w) (hneP : ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w)) :
    (x ≠ 0 ∨ y ≠ 0) ∧ onQuadricCone (x ^ 2) (x * y) (y ^ 2) w := by
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst hx; subst hy
        rcases hon with ⟨hne, heq⟩
        have hq : evalQuartic F 0 0 z = 0 := by
          unfold evalQuartic evalQ2 evalC3 evalF4
          rw [h0]
          ring
        rw [hq] at heq
        have hw : w = 0 := by
          have hww : w * w = 0 := by simpa [pow_two] using heq
          rcases mul_eq_zero.mp hww with h1 | h1 <;> exact h1
        subst hw
        have hz : z ≠ 0 := by
          rcases hne with h | h | hz | h
          · exact absurd rfl h
          · exact absurd rfl h
          · exact hz
          · exact absurd rfl h
        exact absurd ⟨z, hz, by ring, by ring, by ring, by ring⟩ hneP
      · exact Or.inr hy
    · exact Or.inl hx
  refine ⟨hxy, ?_, by ring⟩
  rcases hxy with hx | hy
  · exact Or.inl (sq_ne_zero_of_ne_zero hx)
  · exact Or.inr (Or.inr (Or.inl (sq_ne_zero_of_ne_zero hy)))

private lemma veronese_well_defined {k : Type} [Field k] (p q : k × k × k × k)
    (h : equivP1112 p q) :
    equivP3 (veronese p.1 p.2.1 p.2.2.2) (veronese q.1 q.2.1 q.2.2.2) := by
  rcases h with ⟨t, ht, h1, h2, _, h4⟩
  refine ⟨t ^ 2, sq_ne_zero_of_ne_zero ht, ?_, ?_, ?_, ?_⟩
  · dsimp [veronese]; rw [h1]; ring
  · dsimp [veronese]; rw [h1, h2]; ring
  · dsimp [veronese]; rw [h2]; ring
  · dsimp [veronese]; rw [h4]

private lemma veronese_surj_punctured_cone {k : Type} [Field k] (u₀ u₁ u₂ u₃ : k)
    (hcone : onQuadricCone u₀ u₁ u₂ u₃) (hnotv : u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0) :
    ∃ x y w : k, (x ≠ 0 ∨ y ≠ 0) ∧ equivP3 (veronese x y w) (u₀, u₁, u₂, u₃) := by
  rcases hcone with ⟨_, hq⟩
  by_cases hu0 : u₀ = 0
  · subst hu0
    have hu1 : u₁ = 0 := by
      have h1 : u₁ * u₁ = 0 := by
        have hsq : u₁ ^ 2 = 0 := by rw [← hq]; ring
        simpa [pow_two] using hsq
      rcases mul_eq_zero.mp h1 with h | h <;> exact h
    subst hu1
    have hu2 : u₂ ≠ 0 := by
      rcases hnotv with h | h | h
      · exact absurd rfl h
      · exact absurd rfl h
      · exact h
    refine ⟨0, u₂, u₂ * u₃, Or.inr hu2, u₂⁻¹, inv_ne_zero hu2, ?_, ?_, ?_, ?_⟩
    · dsimp [veronese]; ring
    · dsimp [veronese]; ring
    · dsimp [veronese]
      calc u₂ = u₂⁻¹ * (u₂ * u₂) := by rw [← mul_assoc, inv_mul_cancel₀ hu2, one_mul]
        _ = u₂⁻¹ * u₂ ^ 2 := by ring
    · dsimp [veronese]
      rw [← mul_assoc, inv_mul_cancel₀ hu2, one_mul]
  · refine ⟨u₀, u₁, u₀ * u₃, Or.inl hu0, u₀⁻¹, inv_ne_zero hu0, ?_, ?_, ?_, ?_⟩
    · dsimp [veronese]
      calc u₀ = u₀⁻¹ * (u₀ * u₀) := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        _ = u₀⁻¹ * u₀ ^ 2 := by ring
    · dsimp [veronese]
      rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    · dsimp [veronese]
      calc u₂ = u₀⁻¹ * (u₀ * u₂) := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        _ = u₀⁻¹ * u₁ ^ 2 := by rw [hq]
    · dsimp [veronese]
      rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]

private lemma veronese_equiv_iff {k : Type} [Field k] (x₁ y₁ w₁ x₂ y₂ w₂ : k)
    (hxy : x₁ ≠ 0 ∨ y₁ ≠ 0) :
    equivP3 (veronese x₁ y₁ w₁) (veronese x₂ y₂ w₂) ↔
      equivP112 (x₁, y₁, w₁) (x₂, y₂, w₂) := by
  constructor
  · intro ⟨s, hs, h1, h2, h3, h4⟩
    dsimp [veronese] at h1 h2 h3 h4
    rcases hxy with hx1 | hy1
    · have hx2 : x₂ ≠ 0 := by
        intro hx2z
        rw [hx2z] at h1
        have h0 : s * x₁ ^ 2 = 0 := by
          have : (0 : k) ^ 2 = 0 := by ring
          rw [this] at h1
          exact h1.symm
        exact mul_ne_zero hs (sq_ne_zero_of_ne_zero hx1) h0
      let t := x₂ / x₁
      have ht : t ≠ 0 := div_ne_zero hx2 hx1
      have htx : x₂ = t * x₁ := by
        dsimp [t]; rw [div_mul_cancel₀ _ hx1]
      have hts : t ^ 2 = s := by
        have hmul : (t ^ 2 - s) * x₁ ^ 2 = 0 := by
          calc (t ^ 2 - s) * x₁ ^ 2 = (t * x₁) ^ 2 - s * x₁ ^ 2 := by ring
            _ = x₂ ^ 2 - s * x₁ ^ 2 := by rw [← htx]
            _ = 0 := by rw [h1]; ring
        rcases mul_eq_zero.mp hmul with hd | hx1sq
        · exact sub_eq_zero.mp hd
        · exact absurd hx1sq (sq_ne_zero_of_ne_zero hx1)
      have hty : y₂ = t * y₁ := by
        have hmul : x₂ * (y₂ - t * y₁) = 0 := by
          calc x₂ * (y₂ - t * y₁) = x₂ * y₂ - (t * x₁) * (t * y₁) := by rw [← htx]; ring
            _ = s * (x₁ * y₁) - t ^ 2 * (x₁ * y₁) := by rw [h2]; ring
            _ = 0 := by rw [hts]; ring
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hx2
        · exact sub_eq_zero.mp h
      refine ⟨t, ht, htx, hty, ?_⟩
      rw [h4, hts]
    · have hy2 : y₂ ≠ 0 := by
        intro hy2z
        rw [hy2z] at h3
        have h0 : s * y₁ ^ 2 = 0 := by
          have : (0 : k) ^ 2 = 0 := by ring
          rw [this] at h3
          exact h3.symm
        exact mul_ne_zero hs (sq_ne_zero_of_ne_zero hy1) h0
      let t := y₂ / y₁
      have ht : t ≠ 0 := div_ne_zero hy2 hy1
      have hty : y₂ = t * y₁ := by
        dsimp [t]; rw [div_mul_cancel₀ _ hy1]
      have hts : t ^ 2 = s := by
        have hmul : (t ^ 2 - s) * y₁ ^ 2 = 0 := by
          calc (t ^ 2 - s) * y₁ ^ 2 = (t * y₁) ^ 2 - s * y₁ ^ 2 := by ring
            _ = y₂ ^ 2 - s * y₁ ^ 2 := by rw [← hty]
            _ = 0 := by rw [h3]; ring
        rcases mul_eq_zero.mp hmul with hd | hy1sq
        · exact sub_eq_zero.mp hd
        · exact absurd hy1sq (sq_ne_zero_of_ne_zero hy1)
      have htx : x₂ = t * x₁ := by
        have hmul : (x₂ - t * x₁) * y₂ = 0 := by
          calc (x₂ - t * x₁) * y₂ = x₂ * y₂ - (t * x₁) * (t * y₁) := by rw [← hty]; ring
            _ = s * (x₁ * y₁) - t ^ 2 * (x₁ * y₁) := by rw [h2]; ring
            _ = 0 := by rw [hts]; ring
        rcases mul_eq_zero.mp hmul with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hy2
      refine ⟨t, ht, htx, hty, ?_⟩
      rw [h4, hts]
  · intro ⟨t, ht, h1, h2, h3⟩
    dsimp at h1 h2 h3
    refine ⟨t ^ 2, sq_ne_zero_of_ne_zero ht, ?_, ?_, ?_, ?_⟩
    · dsimp [veronese]; rw [h1]; ring
    · dsimp [veronese]; rw [h1, h2]; ring
    · dsimp [veronese]; rw [h2]; ring
    · dsimp [veronese]; rw [h3]

private lemma double_point_case {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (F : Fin 15 → k)
    (h0 : F 0 = 0) (h1 : F 1 = 0) (h2F : F 2 = 0)
    (x y w : k) (hq2 : evalQ2 F x y ≠ 0) :
    (∀ z : k, onDelPezzo2 F x y z w ↔
      (2 * evalQ2 F x y * z + evalC3 F x y) ^ 2 = discrimDP2 F x y w) ∧
    (∀ z : k, onDelPezzo2 F x y z w →
      onDelPezzo2 F x y (-z - evalC3 F x y / evalQ2 F x y) w) ∧
    (∀ z₁ z₂ : k, onDelPezzo2 F x y z₁ w → onDelPezzo2 F x y z₂ w →
      z₂ = z₁ ∨ z₂ = -z₁ - evalC3 F x y / evalQ2 F x y) ∧
    (∀ d : k, d ^ 2 = discrimDP2 F x y w →
      ∃ z : k, onDelPezzo2 F x y z w ∧
        2 * evalQ2 F x y * z + evalC3 F x y = d) := by
  have hxy : x ≠ 0 ∨ y ≠ 0 := evalQ2_ne_zero_imp_ne F hq2
  have h4q : 4 * evalQ2 F x y ≠ 0 := by
    have h4 : (4 : k) ≠ 0 := by
      have h4eq : (4 : k) = 2 * 2 := by ring
      rw [h4eq]
      exact mul_ne_zero h2 h2
    exact mul_ne_zero h4 hq2
  have h2q : 2 * evalQ2 F x y ≠ 0 := mul_ne_zero h2 hq2
  have hiff : ∀ z : k, onDelPezzo2 F x y z w ↔
      (2 * evalQ2 F x y * z + evalC3 F x y) ^ 2 = discrimDP2 F x y w := by
    intro z
    constructor
    · intro ⟨_, heq⟩
      rw [evalQuartic_singular_form F h0 h1 h2F] at heq
      unfold discrimDP2
      calc (2 * evalQ2 F x y * z + evalC3 F x y) ^ 2
          = evalC3 F x y ^ 2 - 4 * evalQ2 F x y *
              (evalF4 F x y - (evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y)) := by
              ring
        _ = evalC3 F x y ^ 2 - 4 * evalQ2 F x y * (evalF4 F x y - w ^ 2) := by
              rw [← heq]
    · intro hsq
      refine ⟨?_, ?_⟩
      · rcases hxy with hx | hy
        · exact Or.inl hx
        · exact Or.inr (Or.inl hy)
      · rw [evalQuartic_singular_form F h0 h1 h2F]
        unfold discrimDP2 at hsq
        have hmul : (4 * evalQ2 F x y) *
            (w ^ 2 - (evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y)) = 0 := by
          calc (4 * evalQ2 F x y) *
              (w ^ 2 - (evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y))
              = (evalC3 F x y ^ 2 - 4 * evalQ2 F x y * (evalF4 F x y - w ^ 2)) -
                  (2 * evalQ2 F x y * z + evalC3 F x y) ^ 2 := by ring
            _ = 0 := by rw [hsq]; ring
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h h4q
        · exact sub_eq_zero.mp h
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro z hz
    rw [hiff] at hz ⊢
    have hlin : 2 * evalQ2 F x y * (-z - evalC3 F x y / evalQ2 F x y) + evalC3 F x y =
        -(2 * evalQ2 F x y * z + evalC3 F x y) := by
      have hdiv : evalQ2 F x y * (evalC3 F x y / evalQ2 F x y) = evalC3 F x y :=
        mul_div_cancel₀ _ hq2
      calc 2 * evalQ2 F x y * (-z - evalC3 F x y / evalQ2 F x y) + evalC3 F x y
          = -2 * evalQ2 F x y * z - 2 * (evalQ2 F x y * (evalC3 F x y / evalQ2 F x y)) +
              evalC3 F x y := by ring
        _ = -2 * evalQ2 F x y * z - 2 * evalC3 F x y + evalC3 F x y := by rw [hdiv]
        _ = -(2 * evalQ2 F x y * z + evalC3 F x y) := by ring
    rw [hlin]
    calc (-(2 * evalQ2 F x y * z + evalC3 F x y)) ^ 2
        = (2 * evalQ2 F x y * z + evalC3 F x y) ^ 2 := by ring
      _ = discrimDP2 F x y w := hz
  · intro z₁ z₂ hz₁ hz₂
    rw [hiff] at hz₁ hz₂
    have hdiff : ((2 * evalQ2 F x y * z₂ + evalC3 F x y) -
        (2 * evalQ2 F x y * z₁ + evalC3 F x y)) *
        ((2 * evalQ2 F x y * z₂ + evalC3 F x y) +
        (2 * evalQ2 F x y * z₁ + evalC3 F x y)) = 0 := by
      calc _ = (2 * evalQ2 F x y * z₂ + evalC3 F x y) ^ 2 -
              (2 * evalQ2 F x y * z₁ + evalC3 F x y) ^ 2 := by ring
        _ = discrimDP2 F x y w - discrimDP2 F x y w := by rw [hz₂, hz₁]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hdiff with hminus | hplus
    · left
      have hmul : (2 * evalQ2 F x y) * (z₂ - z₁) = 0 := by
        calc (2 * evalQ2 F x y) * (z₂ - z₁)
            = (2 * evalQ2 F x y * z₂ + evalC3 F x y) -
                (2 * evalQ2 F x y * z₁ + evalC3 F x y) := by ring
          _ = 0 := hminus
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h h2q
      · exact sub_eq_zero.mp h
    · right
      have hdiv : evalQ2 F x y * (evalC3 F x y / evalQ2 F x y) = evalC3 F x y :=
        mul_div_cancel₀ _ hq2
      have hmul : (2 * evalQ2 F x y) * (z₂ - (-z₁ - evalC3 F x y / evalQ2 F x y)) = 0 := by
        calc (2 * evalQ2 F x y) * (z₂ - (-z₁ - evalC3 F x y / evalQ2 F x y))
            = 2 * evalQ2 F x y * z₂ + 2 * evalQ2 F x y * z₁ +
                2 * (evalQ2 F x y * (evalC3 F x y / evalQ2 F x y)) := by ring
          _ = 2 * evalQ2 F x y * z₂ + 2 * evalQ2 F x y * z₁ + 2 * evalC3 F x y := by rw [hdiv]
          _ = (2 * evalQ2 F x y * z₂ + evalC3 F x y) +
                (2 * evalQ2 F x y * z₁ + evalC3 F x y) := by ring
          _ = 0 := hplus
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h h2q
      · exact sub_eq_zero.mp h
  · intro d hd
    let z := (d - evalC3 F x y) / (2 * evalQ2 F x y)
    have hlin : 2 * evalQ2 F x y * z + evalC3 F x y = d := by
      dsimp [z]
      rw [mul_div_cancel₀ _ h2q]
      ring
    refine ⟨z, (hiff z).mpr ?_, hlin⟩
    rw [hlin, hd]

private lemma triple_point_case {k : Type} [Field k] (F : Fin 15 → k)
    (h0 : F 0 = 0) (h1 : F 1 = 0) (h2F : F 2 = 0)
    (hq : F 3 = 0 ∧ F 4 = 0 ∧ F 5 = 0)
    (x y w : k) (hc3 : evalC3 F x y ≠ 0) :
    let p := tripleInverse F x y w
    onDelPezzo2 F p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    ¬ equivP1112 (0, 0, 1, 0) p ∧
    equivP3 (veronese p.1 p.2.1 p.2.2.2) (veronese x y w) ∧
    (∀ z : k, onDelPezzo2 F x y z w → equivP1112 (x, y, z, w) p) := by
  have hQ2zero : ∀ a b : k, evalQ2 F a b = 0 := by
    intro a b
    unfold evalQ2
    rw [hq.1, hq.2.1, hq.2.2]
    ring
  have hxy : x ≠ 0 ∨ y ≠ 0 := evalC3_ne_zero_imp_ne F hc3
  have hpxy : x * evalC3 F x y ≠ 0 ∨ y * evalC3 F x y ≠ 0 := by
    rcases hxy with hx | hy
    · exact Or.inl (mul_ne_zero hx hc3)
    · exact Or.inr (mul_ne_zero hy hc3)
  dsimp only [tripleInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rcases hpxy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [evalQuartic_singular_form F h0 h1 h2F, hQ2zero]
      rw [evalC3_scale_right, evalF4_scale_right]
      ring
  · intro ⟨t, _, hx0, hy0, _, _⟩
    dsimp at hx0 hy0
    have hx' : x * evalC3 F x y = 0 := by rw [hx0]; ring
    have hy' : y * evalC3 F x y = 0 := by rw [hy0]; ring
    rcases hpxy with h | h
    · exact h hx'
    · exact h hy'
  · have hc3sq : evalC3 F x y ^ 2 ≠ 0 := sq_ne_zero_of_ne_zero hc3
    refine ⟨(evalC3 F x y ^ 2)⁻¹, inv_ne_zero hc3sq, ?_, ?_, ?_, ?_⟩
    · dsimp [veronese]
      calc x ^ 2 = (evalC3 F x y ^ 2)⁻¹ * (evalC3 F x y ^ 2 * x ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc3sq, one_mul]
        _ = (evalC3 F x y ^ 2)⁻¹ * (x * evalC3 F x y) ^ 2 := by ring
    · dsimp [veronese]
      calc x * y = (evalC3 F x y ^ 2)⁻¹ * (evalC3 F x y ^ 2 * (x * y)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc3sq, one_mul]
        _ = (evalC3 F x y ^ 2)⁻¹ * (x * evalC3 F x y * (y * evalC3 F x y)) := by ring
    · dsimp [veronese]
      calc y ^ 2 = (evalC3 F x y ^ 2)⁻¹ * (evalC3 F x y ^ 2 * y ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc3sq, one_mul]
        _ = (evalC3 F x y ^ 2)⁻¹ * (y * evalC3 F x y) ^ 2 := by ring
    · dsimp [veronese]
      calc w = (evalC3 F x y ^ 2)⁻¹ * (evalC3 F x y ^ 2 * w) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc3sq, one_mul]
        _ = (evalC3 F x y ^ 2)⁻¹ * (w * evalC3 F x y ^ 2) := by ring
  · intro z ⟨_, heq⟩
    rw [evalQuartic_singular_form F h0 h1 h2F, hQ2zero] at heq
    refine ⟨evalC3 F x y, hc3, by ring, by ring, ?_, by ring⟩
    dsimp
    rw [heq]
    ring

private lemma cone_case {k : Type} [Field k] (F : Fin 15 → k)
    (h0 : F 0 = 0) (h1 : F 1 = 0) (h2F : F 2 = 0)
    (hconeF : F 3 = 0 ∧ F 4 = 0 ∧ F 5 = 0 ∧ F 6 = 0 ∧ F 7 = 0 ∧ F 8 = 0 ∧ F 9 = 0) :
    (∀ u₀ u₁ u₂ u₃ : k,
      (∃ x y z w : k, onDelPezzo2 F x y z w ∧
        ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w) ∧
        equivP3 (veronese x y w) (u₀, u₁, u₂, u₃)) ↔
      (onQuadricCone u₀ u₁ u₂ u₃ ∧ u₃ ^ 2 = quadricF4 F u₀ u₁ u₂)) ∧
    (∀ x y w : k, (x ≠ 0 ∨ y ≠ 0) → w ^ 2 = evalF4 F x y →
      ∀ z : k, onDelPezzo2 F x y z w ∧ ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w)) := by
  rcases hconeF with ⟨h3, h4, h5, h6, h7, h8, h9⟩
  have hQeval : ∀ x y z : k, evalQuartic F x y z = evalF4 F x y := by
    intro x y z
    rw [evalQuartic_singular_form F h0 h1 h2F]
    unfold evalQ2 evalC3
    rw [h3, h4, h5, h6, h7, h8, h9]
    ring
  constructor
  · intro u₀ u₁ u₂ u₃
    constructor
    · intro ⟨x, y, z, w, hon, hneP, ⟨t, ht, hu0, hu1, hu2, hu3⟩⟩
      dsimp [veronese] at hu0 hu1 hu2 hu3
      have hreg := proj_regular F h0 x y z w hon hneP
      rcases hreg with ⟨hxy, _⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases hxy with hx | hy
        · left
          rw [hu0]
          exact mul_ne_zero ht (sq_ne_zero_of_ne_zero hx)
        · right; right; left
          rw [hu2]
          exact mul_ne_zero ht (sq_ne_zero_of_ne_zero hy)
      · rw [hu0, hu1, hu2]; ring
      · rw [hu0, hu1, hu2, hu3, quadricF4_scale, quadricF4_veronese]
        have hw : w ^ 2 = evalF4 F x y := by
          rw [← hQeval x y z]
          exact hon.2
        calc (t * w) ^ 2 = t ^ 2 * w ^ 2 := by ring
          _ = t ^ 2 * evalF4 F x y := by rw [hw]
    · intro ⟨hcone, hq4⟩
      have hnotv : u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0 := by
        by_cases hu0 : u₀ = 0
        · by_cases hu1 : u₁ = 0
          · by_cases hu2 : u₂ = 0
            · subst hu0; subst hu1; subst hu2
              have hqf0 : quadricF4 F 0 0 0 = 0 := by unfold quadricF4; ring
              rw [hqf0] at hq4
              have hu3 : u₃ = 0 := by
                have h33 : u₃ * u₃ = 0 := by simpa [pow_two] using hq4
                rcases mul_eq_zero.mp h33 with h | h <;> exact h
              exfalso
              rcases hcone.1 with h | h | h | h
              · exact h rfl
              · exact h rfl
              · exact h rfl
              · exact h hu3
            · exact Or.inr (Or.inr hu2)
          · exact Or.inr (Or.inl hu1)
        · exact Or.inl hu0
      rcases veronese_surj_punctured_cone u₀ u₁ u₂ u₃ hcone hnotv with
        ⟨x, y, w, hxy, ⟨t, ht, hu0, hu1, hu2, hu3⟩⟩
      dsimp [veronese] at hu0 hu1 hu2 hu3
      have hw : w ^ 2 = evalF4 F x y := by
        rw [hu0, hu1, hu2, hu3, quadricF4_scale, quadricF4_veronese] at hq4
        have ht2 : t ^ 2 ≠ 0 := sq_ne_zero_of_ne_zero ht
        have hmul : t ^ 2 * (w ^ 2 - evalF4 F x y) = 0 := by
          calc t ^ 2 * (w ^ 2 - evalF4 F x y) = (t * w) ^ 2 - t ^ 2 * evalF4 F x y := by ring
            _ = 0 := by rw [hq4]; ring
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h ht2
        · exact sub_eq_zero.mp h
      refine ⟨x, y, 0, w, ?_, ?_, t, ht, hu0, hu1, hu2, hu3⟩
      · refine ⟨?_, ?_⟩
        · rcases hxy with hx | hy
          · exact Or.inl hx
          · exact Or.inr (Or.inl hy)
        · rw [hQeval, hw]
      · intro ⟨s, _, hx0, hy0, _, _⟩
        dsimp at hx0 hy0
        have hx' : x = 0 := by rw [hx0]; ring
        have hy' : y = 0 := by rw [hy0]; ring
        rcases hxy with hx | hy
        · exact hx hx'
        · exact hy hy'
  · intro x y w hxy hw z
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases hxy with hx | hy
      · exact Or.inl hx
      · exact Or.inr (Or.inl hy)
    · rw [hQeval, hw]
    · intro ⟨s, _, hx0, hy0, _, _⟩
      dsimp at hx0 hy0
      have hx' : x = 0 := by rw [hx0]; ring
      have hy' : y = 0 := by rw [hy0]; ring
      rcases hxy with hx | hy
      · exact hx hx'
      · exact hy hy'

end OMA.P_mo_424255

theorem OMA.solution : type_of% @OMA.S_mo_424255.main := by
  intro k _ h2 F
  refine ⟨OMA.P_mo_424255.not_onDelPezzo2_vertex F,
    OMA.P_mo_424255.singular_props h2 F,
    OMA.P_mo_424255.singular_at_P_iff F, ?_⟩
  intro hSing
  have h012 := (OMA.P_mo_424255.singular_at_P_iff F).mp hSing
  refine ⟨OMA.P_mo_424255.proj_regular F h012.1,
    OMA.P_mo_424255.veronese_well_defined,
    OMA.P_mo_424255.veronese_surj_punctured_cone,
    OMA.P_mo_424255.veronese_equiv_iff,
    OMA.P_mo_424255.double_point_case h2 F h012.1 h012.2.1 h012.2.2,
    OMA.P_mo_424255.triple_point_case F h012.1 h012.2.1 h012.2.2,
    OMA.P_mo_424255.cone_case F h012.1 h012.2.1 h012.2.2⟩
