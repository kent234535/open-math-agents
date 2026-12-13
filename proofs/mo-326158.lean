import OMAStatements.S_mo_326158

/-!
# Proof for MO 326158: Satake / Deligne-Lusztig correspondence for GL(2, F_q) and GL(3, F_5)
-/

namespace OMA.P_mo_326158

open OMA.S_mo_326158

section GL2Algebra

variable {K : Type*} [Field K]

private lemma gl2_ext {g h : GL2 K} (ha : g.a = h.a) (hb : g.b = h.b)
    (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g; cases h; simp only [GL2.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

private lemma mul_a (g h : GL2 K) : (g * h).a = g.a * h.a + g.b * h.c := rfl
private lemma mul_b (g h : GL2 K) : (g * h).b = g.a * h.b + g.b * h.d := rfl
private lemma mul_c (g h : GL2 K) : (g * h).c = g.c * h.a + g.d * h.c := rfl
private lemma mul_d (g h : GL2 K) : (g * h).d = g.c * h.b + g.d * h.d := rfl

private lemma tr_mul_comm (g h : GL2 K) : (g * h).tr = (h * g).tr := by
  change (g.a * h.a + g.b * h.c) + (g.c * h.b + g.d * h.d) =
         (h.a * g.a + h.b * g.c) + (h.c * g.b + h.d * g.d)
  ring

private lemma det_mul (g h : GL2 K) : (g * h).det = g.det * h.det := by
  change (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
         (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c) =
         (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c)
  ring

private lemma det_one : (1 : GL2 K).det = 1 := by
  change (1 : K) * 1 - 0 * 0 = 1
  ring

private lemma det_inv (g : GL2 K) : (g⁻¹).det = (g.det)⁻¹ := by
  have h : (g⁻¹).det * g.det = 1 := by
    rw [← det_mul, inv_mul_cancel, det_one]
  exact eq_inv_of_mul_eq_one_left h

private lemma tr_conj (h g : GL2 K) : (h * g * h⁻¹).tr = g.tr := by
  rw [tr_mul_comm (h * g) h⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma det_conj (h g : GL2 K) : (h * g * h⁻¹).det = g.det := by
  rw [det_mul, det_mul, det_inv]
  have hd : h.det ≠ 0 := h.det_ne_zero
  calc h.det * g.det * h.det⁻¹ = g.det * (h.det * h.det⁻¹) := by ring
    _ = g.det * 1 := by rw [mul_inv_cancel₀ hd]
    _ = g.det := mul_one _

private lemma charPoly_conj (h g : GL2 K) (x : K) :
    (h * g * h⁻¹).charPoly x = g.charPoly x := by
  simp only [GL2.charPoly, tr_conj, det_conj]

private lemma isScalar_comm {g : GL2 K} (hg : GL2.IsScalar g) (h : GL2 K) :
    h * g = g * h := by
  rcases hg with ⟨hb, hc, had⟩
  apply gl2_ext
  · change h.a * g.a + h.b * g.c = g.a * h.a + g.b * h.c
    rw [hb, hc]; ring
  · change h.a * g.b + h.b * g.d = g.a * h.b + g.b * h.d
    rw [hb, had]; ring
  · change h.c * g.a + h.d * g.c = g.c * h.a + g.d * h.c
    rw [hc, had]; ring
  · change h.c * g.b + h.d * g.d = g.c * h.b + g.d * h.d
    rw [hb, hc]; ring

private lemma isScalar_conj {g : GL2 K} (hg : GL2.IsScalar g) (h : GL2 K) :
    GL2.IsScalar (h * g * h⁻¹) := by
  rw [isScalar_comm hg h, mul_inv_cancel_right]
  exact hg

private lemma eq_of_add_self_mul_self {a₁ a₂ : K}
    (hadd : a₁ + a₁ = a₂ + a₂) (hmul : a₁ * a₁ = a₂ * a₂) : a₁ = a₂ := by
  have hsq : (a₁ - a₂) * (a₁ - a₂) = 0 := by
    calc (a₁ - a₂) * (a₁ - a₂)
        = a₁ * a₁ - (a₁ + a₁) * a₂ + a₂ * a₂ := by ring
      _ = a₂ * a₂ - (a₂ + a₂) * a₂ + a₂ * a₂ := by rw [hmul, hadd]
      _ = 0 := by ring
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)

private def companion (t d : K) (hd : d ≠ 0) : GL2 K :=
  ⟨0, -d, 1, t, by
    have h : (0 : K) * t - (-d) * 1 = d := by ring
    rw [h]; exact hd⟩

private lemma companion_tr (t d : K) (hd : d ≠ 0) : (companion t d hd).tr = t := by
  change (0 : K) + t = t; ring

private lemma companion_det (t d : K) (hd : d ≠ 0) : (companion t d hd).det = d := by
  change (0 : K) * t - (-d) * 1 = d; ring

private lemma not_isScalar_companion (t d : K) (hd : d ≠ 0) :
    ¬ GL2.IsScalar (companion t d hd) := by
  rintro ⟨_, hc, _⟩
  exact one_ne_zero hc

private lemma conj_companion_of_vec (g : GL2 K) (v₁ v₂ : K)
    (hdet : v₁ * (g.c * v₁ + g.d * v₂) - (g.a * v₁ + g.b * v₂) * v₂ ≠ 0) :
    GL2.IsConj g (companion g.tr g.det g.det_ne_zero) := by
  let P : GL2 K := ⟨v₁, g.a * v₁ + g.b * v₂, v₂, g.c * v₁ + g.d * v₂, hdet⟩
  refine ⟨P⁻¹, ?_⟩
  have hmul : g * P = P * companion g.tr g.det g.det_ne_zero := by
    apply gl2_ext
    · change g.a * v₁ + g.b * v₂ = v₁ * 0 + (g.a * v₁ + g.b * v₂) * 1
      ring
    · change g.a * (g.a * v₁ + g.b * v₂) + g.b * (g.c * v₁ + g.d * v₂) =
             v₁ * -(g.a * g.d - g.b * g.c) + (g.a * v₁ + g.b * v₂) * (g.a + g.d)
      ring
    · change g.c * v₁ + g.d * v₂ = v₂ * 0 + (g.c * v₁ + g.d * v₂) * 1
      ring
    · change g.c * (g.a * v₁ + g.b * v₂) + g.d * (g.c * v₁ + g.d * v₂) =
             v₂ * -(g.a * g.d - g.b * g.c) + (g.c * v₁ + g.d * v₂) * (g.a + g.d)
      ring
  rw [inv_inv, mul_assoc, hmul, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma conj_companion_of_not_isScalar [DecidableEq K] {g : GL2 K}
    (hns : ¬ GL2.IsScalar g) :
    GL2.IsConj g (companion g.tr g.det g.det_ne_zero) := by
  by_cases hc : g.c ≠ 0
  · apply conj_companion_of_vec g 1 0
    have h : 1 * (g.c * 1 + g.d * 0) - (g.a * 1 + g.b * 0) * 0 = g.c := by ring
    rw [h]; exact hc
  · push Not at hc
    by_cases hb : g.b ≠ 0
    · apply conj_companion_of_vec g 0 1
      have h : 0 * (g.c * 0 + g.d * 1) - (g.a * 0 + g.b * 1) * 1 = -g.b := by ring
      rw [h]; exact neg_ne_zero.mpr hb
    · push Not at hb
      have had : g.a ≠ g.d := fun h => hns ⟨hb, hc, h⟩
      apply conj_companion_of_vec g 1 1
      have h : 1 * (g.c * 1 + g.d * 1) - (g.a * 1 + g.b * 1) * 1 = g.d - g.a := by
        rw [hb, hc]; ring
      rw [h]; exact sub_ne_zero.mpr had.symm

private lemma isConj_iff [DecidableEq K] (g₁ g₂ : GL2 K) :
    GL2.IsConj g₁ g₂ ↔
      g₁.tr = g₂.tr ∧ g₁.det = g₂.det ∧ (GL2.IsScalar g₁ ↔ GL2.IsScalar g₂) := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(tr_conj h g₁).symm, (det_conj h g₁).symm, ?_⟩
    constructor
    · intro h1; exact isScalar_conj h1 h
    · intro h2
      have := isScalar_conj h2 h⁻¹
      simpa [mul_assoc] using this
  · rintro ⟨htr, hdet, hsc⟩
    by_cases h1 : GL2.IsScalar g₁
    · have h2 : GL2.IsScalar g₂ := hsc.mp h1
      rcases h1 with ⟨hb₁, hc₁, had₁⟩
      rcases h2 with ⟨hb₂, hc₂, had₂⟩
      have hadd : g₁.a + g₁.a = g₂.a + g₂.a := by
        have := htr
        simp only [GL2.tr, ← had₁, ← had₂] at this
        exact this
      have hmul : g₁.a * g₁.a = g₂.a * g₂.a := by
        have := hdet
        simp only [GL2.det, hb₁, hc₁, hb₂, hc₂, ← had₁, ← had₂] at this
        simpa using this
      have ha : g₁.a = g₂.a := eq_of_add_self_mul_self hadd hmul
      have heq : g₁ = g₂ := gl2_ext ha (hb₁.trans hb₂.symm) (hc₁.trans hc₂.symm)
        (had₁.symm.trans (ha.trans had₂))
      rw [heq]
      exact (GL2.conjSetoid K).iseqv.refl g₂
    · have h2 : ¬ GL2.IsScalar g₂ := fun h => h1 (hsc.mpr h)
      have hc1 := conj_companion_of_not_isScalar h1
      have hc2 := conj_companion_of_not_isScalar h2
      have hceq : companion g₁.tr g₁.det g₁.det_ne_zero =
                  companion g₂.tr g₂.det g₂.det_ne_zero := by
        apply gl2_ext <;> simp [companion, htr, hdet]
      rw [hceq] at hc1
      exact (GL2.conjSetoid K).iseqv.trans hc1 ((GL2.conjSetoid K).iseqv.symm hc2)

end GL2Algebra

section Partition

variable {K : Type*} [Field K]

private lemma charPoly_factor {g : GL2 K} {r₁ r₂ : K}
    (htr : g.tr = r₁ + r₂) (hdet : g.det = r₁ * r₂) (x : K) :
    g.charPoly x = (x - r₁) * (x - r₂) := by
  simp only [GL2.charPoly, htr, hdet]; ring

private lemma charPoly_eq_zero_iff {g : GL2 K} {r₁ r₂ : K}
    (htr : g.tr = r₁ + r₂) (hdet : g.det = r₁ * r₂) (x : K) :
    g.charPoly x = 0 ↔ x = r₁ ∨ x = r₂ := by
  rw [charPoly_factor htr hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma root_ne_zero {g : GL2 K} {r : K} (hr : g.charPoly r = 0) : r ≠ 0 := by
  intro h0
  subst h0
  have : g.det = 0 := by simpa [GL2.charPoly] using hr
  exact g.det_ne_zero this

private lemma isScalar_tr_det {g : GL2 K} (hs : GL2.IsScalar g) :
    g.tr = g.a + g.a ∧ g.det = g.a * g.a := by
  rcases hs with ⟨hb, hc, had⟩
  constructor
  · simp [GL2.tr, ← had]
  · simp [GL2.det, hb, hc, ← had]

private lemma gl2_partition [DecidableEq K] (g : GL2 K) :
    (GL2.IsScalar g ∨ GL2.IsJordan g ∨ GL2.IsSplitReg g ∨ GL2.IsElliptic g) ∧
    ¬ (GL2.IsScalar g ∧ GL2.IsJordan g) ∧
    ¬ (GL2.IsScalar g ∧ GL2.IsSplitReg g) ∧
    ¬ (GL2.IsScalar g ∧ GL2.IsElliptic g) ∧
    ¬ (GL2.IsJordan g ∧ GL2.IsSplitReg g) ∧
    ¬ (GL2.IsJordan g ∧ GL2.IsElliptic g) ∧
    ¬ (GL2.IsSplitReg g ∧ GL2.IsElliptic g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hs : GL2.IsScalar g
    · exact Or.inl hs
    · by_cases he : GL2.IsElliptic g
      · exact Or.inr (Or.inr (Or.inr he))
      · unfold GL2.IsElliptic at he
        push Not at he
        rcases he with ⟨r, hr⟩
        let r' := g.tr - r
        have htr : g.tr = r + r' := by dsimp only [r']; ring
        have hdet : g.det = r * r' := by
          dsimp only [r']
          have h0 : r ^ 2 - g.tr * r + g.det = 0 := hr
          calc g.det = (r ^ 2 - g.tr * r + g.det) + r * (g.tr - r) := by ring
            _ = 0 + r * (g.tr - r) := by rw [h0]
            _ = r * (g.tr - r) := zero_add _
        by_cases hrr : r = r'
        · rw [← hrr] at htr hdet
          exact Or.inr (Or.inl ⟨hs, r, htr, hdet⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨r, r', hrr, htr, hdet⟩))
  · rintro ⟨hs, ⟨hns, _⟩⟩; exact hns hs
  · rintro ⟨hs, ⟨r₁, r₂, hne, htr, hdet⟩⟩
    obtain ⟨htr', hdet'⟩ := isScalar_tr_det hs
    have h1 : g.charPoly r₁ = 0 := (charPoly_eq_zero_iff htr hdet r₁).mpr (Or.inl rfl)
    have h2 : g.charPoly r₂ = 0 := (charPoly_eq_zero_iff htr hdet r₂).mpr (Or.inr rfl)
    have hr1 : r₁ = g.a := by
      rcases (charPoly_eq_zero_iff htr' hdet' r₁).mp h1 with h | h <;> exact h
    have hr2 : r₂ = g.a := by
      rcases (charPoly_eq_zero_iff htr' hdet' r₂).mp h2 with h | h <;> exact h
    exact hne (hr1.trans hr2.symm)
  · rintro ⟨hs, he⟩
    obtain ⟨htr', hdet'⟩ := isScalar_tr_det hs
    exact he g.a ((charPoly_eq_zero_iff htr' hdet' g.a).mpr (Or.inl rfl))
  · rintro ⟨⟨_, r, htr', hdet'⟩, ⟨r₁, r₂, hne, htr, hdet⟩⟩
    have h1 : g.charPoly r₁ = 0 := (charPoly_eq_zero_iff htr hdet r₁).mpr (Or.inl rfl)
    have h2 : g.charPoly r₂ = 0 := (charPoly_eq_zero_iff htr hdet r₂).mpr (Or.inr rfl)
    have hr1 : r₁ = r := by
      rcases (charPoly_eq_zero_iff htr' hdet' r₁).mp h1 with h | h <;> exact h
    have hr2 : r₂ = r := by
      rcases (charPoly_eq_zero_iff htr' hdet' r₂).mp h2 with h | h <;> exact h
    exact hne (hr1.trans hr2.symm)
  · rintro ⟨⟨_, r, htr', hdet'⟩, he⟩
    exact he r ((charPoly_eq_zero_iff htr' hdet' r).mpr (Or.inl rfl))
  · rintro ⟨⟨r₁, r₂, _, htr, hdet⟩, he⟩
    exact he r₁ ((charPoly_eq_zero_iff htr hdet r₁).mpr (Or.inl rfl))

private lemma roots_eq_pair [Fintype K] [DecidableEq K] {g : GL2 K} {r₁ r₂ : K}
    (htr : g.tr = r₁ + r₂) (hdet : g.det = r₁ * r₂) :
    Finset.univ.filter (fun r : K => g.charPoly r = 0) = {r₁, r₂} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact charPoly_eq_zero_iff htr hdet x

private lemma roots_eq_singleton [Fintype K] [DecidableEq K] {g : GL2 K} {r : K}
    (htr : g.tr = r + r) (hdet : g.det = r * r) :
    Finset.univ.filter (fun x : K => g.charPoly x = 0) = {r} := by
  rw [roots_eq_pair htr hdet]
  simp

private lemma roots_eq_empty [Fintype K] [DecidableEq K] {g : GL2 K}
    (he : GL2.IsElliptic g) :
    Finset.univ.filter (fun x : K => g.charPoly x = 0) = ∅ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  exact he x

end Partition

section CardinalityAndCentralizers

private lemma card_subtype_add_compl {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Fintype.card { x : α // p x } + Fintype.card { x : α // ¬ p x } = Fintype.card α := by
  rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl p)]

private lemma card_subtype_ne_elem {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  let e : Unit ⊕ { x : α // x ≠ a } ≃ α :=
    { toFun := fun
        | Sum.inl _ => a
        | Sum.inr x => x.1
      invFun := fun x => if h : x = a then Sum.inl () else Sum.inr ⟨x, h⟩
      left_inv := fun
        | Sum.inl () => by simp
        | Sum.inr ⟨x, hx⟩ => by simp [hx]
      right_inv := fun x => by
        by_cases h : x = a
        · simp [h]
        · simp [h] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit] at hcard
  omega

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma card_col2_indep (v : { v : K × K // v ≠ (0, 0) }) :
    Fintype.card { w : K × K // v.1.1 * w.2 - w.1 * v.1.2 ≠ 0 } =
      Fintype.card K * Fintype.card K - Fintype.card K := by
  have hdep : Fintype.card { w : K × K // v.1.1 * w.2 - w.1 * v.1.2 = 0 } = Fintype.card K := by
    let e : K ≃ { w : K × K // v.1.1 * w.2 - w.1 * v.1.2 = 0 } :=
      { toFun := fun t => ⟨(t * v.1.1, t * v.1.2), by ring⟩
        invFun := fun w => if v.1.1 ≠ 0 then w.1.1 / v.1.1 else w.1.2 / v.1.2
        left_inv := fun t => by
          by_cases ha : v.1.1 ≠ 0
          · simp [ha, mul_div_cancel_right₀ t ha]
          · push Not at ha
            have hc : v.1.2 ≠ 0 := fun hc => v.2 (Prod.ext ha hc)
            simp [ha, mul_div_cancel_right₀ t hc]
        right_inv := fun w => by
          apply Subtype.ext
          by_cases ha : v.1.1 ≠ 0
          · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
            apply Prod.ext
            · exact div_mul_cancel₀ w.1.1 ha
            · have hw : v.1.1 * w.1.2 = w.1.1 * v.1.2 := sub_eq_zero.mp w.2
              calc w.1.1 / v.1.1 * v.1.2 = (w.1.1 * v.1.2) / v.1.1 := by rw [div_mul_eq_mul_div]
                _ = (v.1.1 * w.1.2) / v.1.1 := by rw [hw]
                _ = w.1.2 := mul_div_cancel_left₀ w.1.2 ha
          · push Not at ha
            have hc : v.1.2 ≠ 0 := fun hc => v.2 (Prod.ext ha hc)
            simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]
            apply Prod.ext
            · have hw : w.1.1 * v.1.2 = 0 := by
                rcases v with ⟨⟨a, c⟩, _⟩
                rcases w with ⟨⟨b, d⟩, hwd⟩
                dsimp only at ha hwd ⊢
                rw [ha, zero_mul, zero_sub, neg_eq_zero] at hwd
                exact hwd
              have hw1 : w.1.1 = 0 := (mul_eq_zero.mp hw).resolve_right hc
              rw [mul_zero, hw1]
            · exact div_mul_cancel₀ w.1.2 hc }
    exact (Fintype.card_congr e).symm
  have hsum : Fintype.card { w : K × K // v.1.1 * w.2 - w.1 * v.1.2 ≠ 0 } +
      Fintype.card { w : K × K // v.1.1 * w.2 - w.1 * v.1.2 = 0 } = Fintype.card (K × K) := by
    rw [add_comm]
    exact card_subtype_add_compl (fun w : K × K => v.1.1 * w.2 - w.1 * v.1.2 = 0)
  rw [hdep, Fintype.card_prod] at hsum
  omega

private lemma card_gl2 :
    Fintype.card (GL2 K) =
      Fintype.card K * (Fintype.card K - 1) ^ 2 * (Fintype.card K + 1) := by
  let e : GL2 K ≃ Σ v : { v : K × K // v ≠ (0, 0) },
      { w : K × K // v.1.1 * w.2 - w.1 * v.1.2 ≠ 0 } :=
    { toFun := fun g =>
        ⟨⟨(g.a, g.c), fun h => by
          have ha : g.a = 0 := congrArg Prod.fst h
          have hc : g.c = 0 := congrArg Prod.snd h
          have : g.a * g.d - g.b * g.c = 0 := by rw [ha, hc]; ring
          exact g.det_ne_zero this⟩,
         ⟨(g.b, g.d), g.det_ne_zero⟩⟩
      invFun := fun p => ⟨p.1.1.1, p.2.1.1, p.1.1.2, p.2.1.2, p.2.2⟩
      left_inv := fun g => by cases g; rfl
      right_inv := fun ⟨⟨⟨a, c⟩, _⟩, ⟨⟨b, d⟩, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [card_col2_indep]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hv : Fintype.card { v : K × K // v ≠ (0, 0) } = Fintype.card K * Fintype.card K - 1 := by
    rw [card_subtype_ne_elem, Fintype.card_prod]
  rw [hv]
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card K = k + 2 := ⟨Fintype.card K - 2, by omega⟩
  rw [hk]
  have h1 : (k + 2) * (k + 2) - 1 = (k + 1) * (k + 3) := by
    have : (k + 2) * (k + 2) = (k + 1) * (k + 3) + 1 := by ring
    omega
  have h2 : (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) := by
    have : (k + 2) * (k + 2) = (k + 2) * (k + 1) + (k + 2) := by ring
    omega
  have h3 : k + 2 - 1 = k + 1 := by omega
  rw [h1, h2, h3]
  ring

private def centralizerConjEquiv (h g : GL2 K) :
    GL2.centralizer g ≃ GL2.centralizer (h * g * h⁻¹) where
  toFun x := ⟨h * x.1 * h⁻¹, by
    have hx := x.2
    calc h * x.1 * h⁻¹ * (h * g * h⁻¹)
        = h * (x.1 * g) * h⁻¹ := by group
      _ = h * (g * x.1) * h⁻¹ := by rw [hx]
      _ = h * g * h⁻¹ * (h * x.1 * h⁻¹) := by group⟩
  invFun y := ⟨h⁻¹ * y.1 * h, by
    have hy := y.2
    calc h⁻¹ * y.1 * h * g
        = h⁻¹ * (y.1 * (h * g * h⁻¹)) * h := by group
      _ = h⁻¹ * ((h * g * h⁻¹) * y.1) * h := by rw [hy]
      _ = g * (h⁻¹ * y.1 * h) := by group⟩
  left_inv x := by apply Subtype.ext; group
  right_inv y := by apply Subtype.ext; group

private lemma card_centralizer_of_isConj {g₁ g₂ : GL2 K} (h : GL2.IsConj g₁ g₂) :
    Fintype.card (GL2.centralizer g₁) = Fintype.card (GL2.centralizer g₂) := by
  rcases h with ⟨k, rfl⟩
  exact Fintype.card_congr (centralizerConjEquiv k g₁)

private lemma card_centralizer_scalar {g : GL2 K} (hs : GL2.IsScalar g) :
    Fintype.card (GL2.centralizer g) =
      Fintype.card K * (Fintype.card K - 1) ^ 2 * (Fintype.card K + 1) := by
  let e : GL2.centralizer g ≃ GL2 K :=
    { toFun := fun x => x.1
      invFun := fun h => ⟨h, isScalar_comm hs h⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_gl2]

private lemma card_centralizer_jordan {g : GL2 K} (hj : GL2.IsJordan g) :
    Fintype.card (GL2.centralizer g) = Fintype.card K * (Fintype.card K - 1) := by
  rcases hj with ⟨hns, r, htr, hdet⟩
  have hr : r ≠ 0 := by
    intro h0; subst h0
    have : g.det = 0 := by simpa using hdet
    exact g.det_ne_zero this
  let J : GL2 K := ⟨r, 1, 0, r, by simpa using mul_ne_zero hr hr⟩
  have hJns : ¬ GL2.IsScalar J := by rintro ⟨hb, _, _⟩; exact one_ne_zero hb
  have hconj : GL2.IsConj g J := by
    rw [isConj_iff]
    refine ⟨htr, ?_, ⟨fun hs => (hns hs).elim, fun hs => (hJns hs).elim⟩⟩
    change g.det = r * r - 1 * 0
    rw [hdet]; ring
  rw [card_centralizer_of_isConj hconj]
  let e : GL2.centralizer J ≃ Kˣ × K :=
    { toFun := fun x =>
        have hc : x.1.c = 0 := by
          have h1 := congrArg GL2.a x.2
          change x.1.a * r + x.1.b * 0 = r * x.1.a + 1 * x.1.c at h1
          have : x.1.c = 0 := by
            calc x.1.c = (r * x.1.a + 1 * x.1.c) - (x.1.a * r + x.1.b * 0) := by ring
              _ = 0 := by rw [← h1, sub_self]
          exact this
        have ha : x.1.a ≠ 0 := by
          intro h0
          have : x.1.det = 0 := by simp [GL2.det, h0, hc]
          exact x.1.det_ne_zero this
        (Units.mk0 x.1.a ha, x.1.b)
      invFun := fun p =>
        ⟨⟨(p.1 : K), p.2, 0, (p.1 : K), by simp⟩, by
          apply gl2_ext
          · change (p.1 : K) * r + p.2 * 0 = r * (p.1 : K) + 1 * 0; ring
          · change (p.1 : K) * 1 + p.2 * r = r * p.2 + 1 * (p.1 : K); ring
          · change 0 * r + (p.1 : K) * 0 = 0 * (p.1 : K) + r * 0; ring
          · change 0 * 1 + (p.1 : K) * r = 0 * p.2 + r * (p.1 : K); ring⟩
      left_inv := fun x => by
        have hc : x.1.c = 0 := by
          have h1 := congrArg GL2.a x.2
          change x.1.a * r + x.1.b * 0 = r * x.1.a + 1 * x.1.c at h1
          calc x.1.c = (r * x.1.a + 1 * x.1.c) - (x.1.a * r + x.1.b * 0) := by ring
            _ = 0 := by rw [← h1, sub_self]
        have had : x.1.a = x.1.d := by
          have h2 := congrArg GL2.b x.2
          change x.1.a * 1 + x.1.b * r = r * x.1.b + 1 * x.1.d at h2
          calc x.1.a = (x.1.a * 1 + x.1.b * r) - r * x.1.b := by ring
            _ = (r * x.1.b + 1 * x.1.d) - r * x.1.b := by rw [h2]
            _ = x.1.d := by ring
        apply Subtype.ext
        exact gl2_ext rfl rfl hc.symm had
      right_inv := fun p => by
        apply Prod.ext
        · exact Units.ext rfl
        · rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_units, mul_comm]

private lemma card_centralizer_split {g : GL2 K} (hs : GL2.IsSplitReg g) :
    Fintype.card (GL2.centralizer g) = (Fintype.card K - 1) ^ 2 := by
  have hns : ¬ GL2.IsScalar g := fun h => (gl2_partition g).2.2.1 ⟨h, hs⟩
  rcases hs with ⟨r₁, r₂, hne, htr, hdet⟩
  have hr1 : r₁ ≠ 0 := fun h0 => by
    subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
  have hr2 : r₂ ≠ 0 := fun h0 => by
    subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
  let D : GL2 K := ⟨r₁, 0, 0, r₂, by simpa using mul_ne_zero hr1 hr2⟩
  have hDns : ¬ GL2.IsScalar D := by rintro ⟨_, _, had⟩; exact hne had
  have hconj : GL2.IsConj g D := by
    rw [isConj_iff]
    refine ⟨htr, ?_, ⟨fun h => (hns h).elim, fun h => (hDns h).elim⟩⟩
    change g.det = r₁ * r₂ - 0 * 0
    rw [hdet]; ring
  rw [card_centralizer_of_isConj hconj]
  let e : GL2.centralizer D ≃ Kˣ × Kˣ :=
    { toFun := fun x =>
        have hb : x.1.b = 0 := by
          have h1 := congrArg GL2.b x.2
          change x.1.a * 0 + x.1.b * r₂ = r₁ * x.1.b + 0 * x.1.d at h1
          have hmul : x.1.b * (r₂ - r₁) = 0 := by
            calc x.1.b * (r₂ - r₁) = (x.1.a * 0 + x.1.b * r₂) - (r₁ * x.1.b + 0 * x.1.d) := by ring
              _ = 0 := by rw [h1, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)
        have hc : x.1.c = 0 := by
          have h1 := congrArg GL2.c x.2
          change x.1.c * r₁ + x.1.d * 0 = 0 * x.1.a + r₂ * x.1.c at h1
          have hmul : x.1.c * (r₁ - r₂) = 0 := by
            calc x.1.c * (r₁ - r₂) = (x.1.c * r₁ + x.1.d * 0) - (0 * x.1.a + r₂ * x.1.c) := by ring
              _ = 0 := by rw [h1, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
        have hdetx : x.1.a * x.1.d ≠ 0 := by
          have := x.1.det_ne_zero
          simp only [hb, hc, mul_zero, sub_zero] at this
          exact this
        (Units.mk0 x.1.a (left_ne_zero_of_mul hdetx),
         Units.mk0 x.1.d (right_ne_zero_of_mul hdetx))
      invFun := fun p =>
        ⟨⟨(p.1 : K), 0, 0, (p.2 : K), by simp⟩, by
          apply gl2_ext
          · change (p.1 : K) * r₁ + 0 * 0 = r₁ * (p.1 : K) + 0 * 0; ring
          · change (p.1 : K) * 0 + 0 * r₂ = r₁ * 0 + 0 * (p.2 : K); ring
          · change 0 * r₁ + (p.2 : K) * 0 = 0 * (p.1 : K) + r₂ * 0; ring
          · change 0 * 0 + (p.2 : K) * r₂ = 0 * 0 + r₂ * (p.2 : K); ring⟩
      left_inv := fun x => by
        have hb : x.1.b = 0 := by
          have h1 := congrArg GL2.b x.2
          change x.1.a * 0 + x.1.b * r₂ = r₁ * x.1.b + 0 * x.1.d at h1
          have hmul : x.1.b * (r₂ - r₁) = 0 := by
            calc x.1.b * (r₂ - r₁) = (x.1.a * 0 + x.1.b * r₂) - (r₁ * x.1.b + 0 * x.1.d) := by ring
              _ = 0 := by rw [h1, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)
        have hc : x.1.c = 0 := by
          have h1 := congrArg GL2.c x.2
          change x.1.c * r₁ + x.1.d * 0 = 0 * x.1.a + r₂ * x.1.c at h1
          have hmul : x.1.c * (r₁ - r₂) = 0 := by
            calc x.1.c * (r₁ - r₂) = (x.1.c * r₁ + x.1.d * 0) - (0 * x.1.a + r₂ * x.1.c) := by ring
              _ = 0 := by rw [h1, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
        apply Subtype.ext
        exact gl2_ext rfl hb.symm hc.symm rfl
      right_inv := fun p => by
        apply Prod.ext <;> exact Units.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_units, sq]

private lemma card_centralizer_elliptic {g : GL2 K} (he : GL2.IsElliptic g) :
    Fintype.card (GL2.centralizer g) = Fintype.card K ^ 2 - 1 := by
  have hns : ¬ GL2.IsScalar g := fun h => (gl2_partition g).2.2.2.1 ⟨h, he⟩
  let C := companion g.tr g.det g.det_ne_zero
  have hconj : GL2.IsConj g C := conj_companion_of_not_isScalar hns
  rw [card_centralizer_of_isConj hconj]
  let e : GL2.centralizer C ≃ { p : K × K // p ≠ (0, 0) } :=
    { toFun := fun x =>
        ⟨(x.1.a, x.1.c), fun h0 => by
          have ha : x.1.a = 0 := congrArg Prod.fst h0
          have hc : x.1.c = 0 := congrArg Prod.snd h0
          have : x.1.det = 0 := by simp [GL2.det, ha, hc]
          exact x.1.det_ne_zero this⟩
      invFun := fun p =>
        ⟨⟨p.1.1, -g.det * p.1.2, p.1.2, p.1.1 + g.tr * p.1.2, by
          by_cases hz : p.1.2 = 0
          · have hx : p.1.1 ≠ 0 := fun hx => p.2 (Prod.ext hx hz)
            have hq : p.1.1 * (p.1.1 + g.tr * p.1.2) - (-g.det * p.1.2) * p.1.2 = p.1.1 * p.1.1 := by
              rw [hz]; ring
            rw [hq]; exact mul_ne_zero hx hx
          · intro hzero
            have hpoly : g.charPoly (-p.1.1 / p.1.2) = 0 := by
              have hnum : p.1.1 * (p.1.1 + g.tr * p.1.2) - (-g.det * p.1.2) * p.1.2 = 0 := hzero
              unfold GL2.charPoly
              have hdiv : (-p.1.1 / p.1.2) ^ 2 - g.tr * (-p.1.1 / p.1.2) + g.det =
                  (p.1.1 * (p.1.1 + g.tr * p.1.2) - (-g.det * p.1.2) * p.1.2) / (p.1.2 ^ 2) := by
                have hz2 : p.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hz
                field_simp [hz, hz2]
                ring
              rw [hdiv, hnum, zero_div]
            exact he (-p.1.1 / p.1.2) hpoly⟩, by
          apply gl2_ext
          · change p.1.1 * 0 + (-g.det * p.1.2) * 1 = 0 * p.1.1 + -g.det * p.1.2; ring
          · change p.1.1 * -g.det + (-g.det * p.1.2) * g.tr =
                   0 * (-g.det * p.1.2) + -g.det * (p.1.1 + g.tr * p.1.2); ring
          · change p.1.2 * 0 + (p.1.1 + g.tr * p.1.2) * 1 = 1 * p.1.1 + g.tr * p.1.2; ring
          · change p.1.2 * -g.det + (p.1.1 + g.tr * p.1.2) * g.tr =
                   1 * (-g.det * p.1.2) + g.tr * (p.1.1 + g.tr * p.1.2); ring⟩
      left_inv := fun x => by
        have hb : x.1.b = -g.det * x.1.c := by
          have h1 := congrArg GL2.a x.2
          change x.1.a * 0 + x.1.b * 1 = 0 * x.1.a + -g.det * x.1.c at h1
          simpa using h1
        have hd : x.1.d = x.1.a + g.tr * x.1.c := by
          have h2 := congrArg GL2.c x.2
          change x.1.c * 0 + x.1.d * 1 = 1 * x.1.a + g.tr * x.1.c at h2
          simpa using h2
        apply Subtype.ext
        exact gl2_ext rfl hb.symm rfl hd.symm
      right_inv := fun p => by apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, card_subtype_ne_elem, Fintype.card_prod, sq]

end CardinalityAndCentralizers

section SatakeBijectionAndCounts

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def unitRoots (g : GL2 K) : Finset Kˣ :=
  Finset.univ.filter (fun u : Kˣ => g.charPoly (u : K) = 0)

private lemma card_unitRoots (g : GL2 K) :
    (unitRoots g).card = (Finset.univ.filter (fun r : K => g.charPoly r = 0)).card := by
  apply Finset.card_bij (fun (u : Kˣ) _ => (u : K))
  · intro u hu
    simp only [unitRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact Units.ext h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨Units.mk0 r (root_ne_zero hr), ?_, rfl⟩
    simp only [unitRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr

private lemma unitRoots_eq_pair {g : GL2 K} {u₁ u₂ : Kˣ}
    (htr : g.tr = (u₁ : K) + (u₂ : K)) (hdet : g.det = (u₁ : K) * (u₂ : K)) :
    unitRoots g = {u₁, u₂} := by
  ext u
  simp only [unitRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [charPoly_eq_zero_iff htr hdet (u : K)]
  constructor
  · rintro (h | h)
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma unitRoots_eq_singleton {g : GL2 K} {u : Kˣ}
    (htr : g.tr = (u : K) + (u : K)) (hdet : g.det = (u : K) * (u : K)) :
    unitRoots g = {u} := by
  rw [unitRoots_eq_pair htr hdet]; simp

private lemma unitRoots_eq_empty {g : GL2 K} (he : GL2.IsElliptic g) :
    unitRoots g = ∅ := by
  ext u
  simp only [unitRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  exact he (u : K)

private def toIrrep (g : GL2 K) : IrrepParam K :=
  if hs : g.b = 0 ∧ g.c = 0 ∧ g.a = g.d then
    IrrepParam.oneDim (Units.mk0 g.a (by
      intro h0
      have : g.det = 0 := by simp [GL2.det, h0, hs.1]
      exact g.det_ne_zero this))
  else
    let U := unitRoots g
    if h2 : U.card = 2 then
      IrrepParam.principalSeries ⟨U, h2⟩
    else if h1 : U.card = 1 then
      IrrepParam.steinberg (Units.mk0 (∑ u ∈ U, (u : K)) (by
        rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
        rw [hu, Finset.sum_singleton]
        exact u.ne_zero))
    else
      IrrepParam.cuspidal ⟨(g.tr, Units.mk0 g.det g.det_ne_zero), by
        intro r hr
        have hmem : Units.mk0 r (root_ne_zero hr) ∈ U := by
          simp only [U, unitRoots, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hr
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨_, hmem⟩
        rcases (gl2_partition g).1 with hsc | hj | hsp | hell
        · exact hs hsc
        · rcases hj with ⟨_, r₀, htr, hdet⟩
          have hr0 : r₀ ≠ 0 := fun h0 => by
            subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
          have hU : U = {Units.mk0 r₀ hr0} := unitRoots_eq_singleton htr hdet
          exact h1 (by rw [hU, Finset.card_singleton])
        · rcases hsp with ⟨r₁, r₂, hne, htr, hdet⟩
          have hr1 : r₁ ≠ 0 := fun h0 => by
            subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
          have hr2 : r₂ ≠ 0 := fun h0 => by
            subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
          have hU : U = {Units.mk0 r₁ hr1, Units.mk0 r₂ hr2} := unitRoots_eq_pair htr hdet
          have hne' : Units.mk0 r₁ hr1 ≠ Units.mk0 r₂ hr2 := fun h => hne (congrArg Units.val h)
          exact h2 (by rw [hU, Finset.card_pair hne'])
        · exact hell r hr⟩

private lemma toIrrep_family (g : GL2 K) : irrepFamily (toIrrep g) = g.family := by
  unfold toIrrep GL2.family
  by_cases hs : g.b = 0 ∧ g.c = 0 ∧ g.a = g.d
  · rw [dif_pos hs, if_pos hs]; rfl
  · rw [dif_neg hs, if_neg hs]
    dsimp only
    rw [← card_unitRoots]
    by_cases h2 : (unitRoots g).card = 2
    · rw [dif_pos h2, if_pos h2]; rfl
    · rw [dif_neg h2, if_neg h2]
      by_cases h1 : (unitRoots g).card = 1
      · rw [dif_pos h1, if_pos h1]; rfl
      · rw [dif_neg h1, if_neg h1]; rfl

private lemma toIrrep_conj {g₁ g₂ : GL2 K} (h : GL2.IsConj g₁ g₂) :
    toIrrep g₁ = toIrrep g₂ := by
  obtain ⟨htr, hdet, hsc⟩ := (isConj_iff g₁ g₂).mp h
  have hcp : ∀ x : K, g₁.charPoly x = g₂.charPoly x := fun x => by
    simp only [GL2.charPoly, htr, hdet]
  have hU : unitRoots g₁ = unitRoots g₂ := by
    ext u; simp only [unitRoots, Finset.mem_filter, Finset.mem_univ, true_and, hcp]
  unfold toIrrep
  by_cases hs1 : g₁.b = 0 ∧ g₁.c = 0 ∧ g₁.a = g₁.d
  · have hs2 : g₂.b = 0 ∧ g₂.c = 0 ∧ g₂.a = g₂.d := hsc.mp hs1
    rw [dif_pos hs1, dif_pos hs2]
    congr 1
    apply Units.ext
    have h1 := isScalar_tr_det hs1
    have h2 := isScalar_tr_det hs2
    exact eq_of_add_self_mul_self (h1.1.symm.trans (htr.trans h2.1))
      (h1.2.symm.trans (hdet.trans h2.2))
  · have hs2 : ¬ (g₂.b = 0 ∧ g₂.c = 0 ∧ g₂.a = g₂.d) := fun h => hs1 (hsc.mpr h)
    rw [dif_neg hs1, dif_neg hs2]
    by_cases h2 : (unitRoots g₁).card = 2
    · have h2' : (unitRoots g₂).card = 2 := by rw [← hU]; exact h2
      rw [dif_pos h2, dif_pos h2']
      congr 1; apply Subtype.ext; exact hU
    · have h2' : (unitRoots g₂).card ≠ 2 := by rw [← hU]; exact h2
      rw [dif_neg h2, dif_neg h2']
      by_cases h1 : (unitRoots g₁).card = 1
      · have h1' : (unitRoots g₂).card = 1 := by rw [← hU]; exact h1
        rw [dif_pos h1, dif_pos h1']
        congr 1; apply Units.ext; simp [hU]
      · have h1' : (unitRoots g₂).card ≠ 1 := by rw [← hU]; exact h1
        rw [dif_neg h1, dif_neg h1']
        congr 1; apply Subtype.ext
        apply Prod.ext
        · exact htr
        · exact Units.ext hdet

private def fromIrrepMat : IrrepParam K → GL2 K
  | IrrepParam.oneDim a =>
      ⟨(a : K), 0, 0, (a : K), by simp⟩
  | IrrepParam.steinberg a =>
      ⟨(a : K), 1, 0, (a : K), by simp⟩
  | IrrepParam.principalSeries S =>
      companion (∑ u ∈ S.1, (u : K)) (∏ u ∈ S.1, (u : K))
        (Finset.prod_ne_zero_iff.mpr fun u _ => u.ne_zero)
  | IrrepParam.cuspidal p =>
      companion p.1.1 (p.1.2 : K) p.1.2.ne_zero

private lemma toIrrep_fromIrrepMat (ρ : IrrepParam K) : toIrrep (fromIrrepMat ρ) = ρ := by
  cases ρ with
  | oneDim a =>
    unfold toIrrep fromIrrepMat
    rw [dif_pos ⟨rfl, rfl, rfl⟩]
    congr 1; exact Units.ext rfl
  | steinberg a =>
    let g : GL2 K := fromIrrepMat (IrrepParam.steinberg a)
    have hns : ¬ (g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) := fun h => one_ne_zero h.1
    have htr : g.tr = (a : K) + (a : K) := rfl
    have hdet : g.det = (a : K) * (a : K) := by
      change (a : K) * (a : K) - 1 * 0 = (a : K) * (a : K); ring
    have hU : unitRoots g = {a} := unitRoots_eq_singleton htr hdet
    change toIrrep g = IrrepParam.steinberg a
    unfold toIrrep
    rw [dif_neg hns, dif_neg (by rw [hU, Finset.card_singleton]; decide),
        dif_pos (by rw [hU, Finset.card_singleton])]
    congr 1; apply Units.ext
    simp [hU]
  | principalSeries S =>
    rcases S with ⟨S, hS⟩
    rcases Finset.card_eq_two.mp hS with ⟨u₁, u₂, hne, rfl⟩
    let g : GL2 K := fromIrrepMat (IrrepParam.principalSeries ⟨{u₁, u₂}, hS⟩)
    have hns : ¬ (g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) :=
      not_isScalar_companion _ _ (Finset.prod_ne_zero_iff.mpr fun u _ => u.ne_zero)
    have htr : g.tr = (u₁ : K) + (u₂ : K) := by
      dsimp only [g, fromIrrepMat]
      rw [companion_tr, Finset.sum_pair hne]
    have hdet : g.det = (u₁ : K) * (u₂ : K) := by
      dsimp only [g, fromIrrepMat]
      rw [companion_det, Finset.prod_pair hne]
    have hU : unitRoots g = {u₁, u₂} := unitRoots_eq_pair htr hdet
    change toIrrep g = IrrepParam.principalSeries ⟨{u₁, u₂}, hS⟩
    unfold toIrrep
    rw [dif_neg hns, dif_pos (by rw [hU]; exact hS)]
    congr 1; apply Subtype.ext; exact hU
  | cuspidal p =>
    rcases p with ⟨⟨t, d⟩, hp⟩
    let g : GL2 K := fromIrrepMat (IrrepParam.cuspidal ⟨(t, d), hp⟩)
    have hns : ¬ (g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) := not_isScalar_companion _ _ d.ne_zero
    have hell : GL2.IsElliptic g := by
      intro r
      have htr : g.tr = t := companion_tr t (d : K) d.ne_zero
      have hdet : g.det = (d : K) := companion_det t (d : K) d.ne_zero
      change r ^ 2 - g.tr * r + g.det ≠ 0
      rw [htr, hdet]
      exact hp r
    have hU : unitRoots g = ∅ := unitRoots_eq_empty hell
    change toIrrep g = IrrepParam.cuspidal ⟨(t, d), hp⟩
    unfold toIrrep
    rw [dif_neg hns, dif_neg (by rw [hU, Finset.card_empty]; decide), dif_neg (by rw [hU, Finset.card_empty]; decide)]
    congr 1; apply Subtype.ext
    apply Prod.ext
    · exact companion_tr t (d : K) d.ne_zero
    · exact Units.ext (companion_det t (d : K) d.ne_zero)

private lemma isConj_fromIrrepMat_toIrrep (g : GL2 K) :
    GL2.IsConj (fromIrrepMat (toIrrep g)) g := by
  rw [isConj_iff]
  rcases (gl2_partition g).1 with hs | hj | hsp | hell
  · have hto : toIrrep g = IrrepParam.oneDim (Units.mk0 g.a (by
      intro h0
      have : g.det = 0 := by simp [GL2.det, h0, hs.1]
      exact g.det_ne_zero this)) := by
      unfold GL2.IsScalar at hs
      unfold toIrrep; rw [dif_pos hs]
    rw [hto]
    obtain ⟨htr, hdet⟩ := isScalar_tr_det hs
    refine ⟨?_, ?_, ⟨fun _ => hs, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    · change g.a + g.a = g.tr; exact htr.symm
    · change g.a * g.a - 0 * 0 = g.det; rw [hdet]; ring
  · rcases hj with ⟨hns, r, htr, hdet⟩
    have hr : r ≠ 0 := fun h0 => by subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
    let u := Units.mk0 r hr
    have hU : unitRoots g = {u} := unitRoots_eq_singleton htr hdet
    have hto : toIrrep g = IrrepParam.steinberg u := by
      unfold GL2.IsScalar at hns
      unfold toIrrep
      rw [dif_neg hns, dif_neg (by rw [hU, Finset.card_singleton]; decide),
          dif_pos (by rw [hU, Finset.card_singleton])]
      congr 1; apply Units.ext; simp [hU]
    rw [hto]
    have hns' : ¬ GL2.IsScalar (fromIrrepMat (IrrepParam.steinberg u)) := fun h => one_ne_zero h.1
    refine ⟨?_, ?_, ⟨fun h => (hns' h).elim, fun h => (hns h).elim⟩⟩
    · change r + r = g.tr; exact htr.symm
    · change r * r - 1 * 0 = g.det; rw [hdet]; ring
  · have hns : ¬ GL2.IsScalar g := fun h => (gl2_partition g).2.2.1 ⟨h, hsp⟩
    rcases hsp with ⟨r₁, r₂, hne, htr, hdet⟩
    have hr1 : r₁ ≠ 0 := fun h0 => by subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
    have hr2 : r₂ ≠ 0 := fun h0 => by subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
    let u₁ := Units.mk0 r₁ hr1
    let u₂ := Units.mk0 r₂ hr2
    have hne' : u₁ ≠ u₂ := fun h => hne (congrArg Units.val h)
    have hU : unitRoots g = {u₁, u₂} := unitRoots_eq_pair htr hdet
    have h2 : (unitRoots g).card = 2 := by rw [hU, Finset.card_pair hne']
    have hto : toIrrep g = IrrepParam.principalSeries ⟨unitRoots g, h2⟩ := by
      unfold GL2.IsScalar at hns
      unfold toIrrep; rw [dif_neg hns, dif_pos h2]
    rw [hto]
    have hns' : ¬ GL2.IsScalar (fromIrrepMat (IrrepParam.principalSeries ⟨unitRoots g, h2⟩)) :=
      not_isScalar_companion _ _ (Finset.prod_ne_zero_iff.mpr fun u _ => u.ne_zero)
    refine ⟨?_, ?_, ⟨fun h => (hns' h).elim, fun h => (hns h).elim⟩⟩
    · dsimp only [fromIrrepMat]
      rw [companion_tr, hU, Finset.sum_pair hne']; exact htr.symm
    · dsimp only [fromIrrepMat]
      rw [companion_det, hU, Finset.prod_pair hne']; exact hdet.symm
  · have hns : ¬ GL2.IsScalar g := fun h => (gl2_partition g).2.2.2.1 ⟨h, hell⟩
    have hU : unitRoots g = ∅ := unitRoots_eq_empty hell
    have hto : toIrrep g = IrrepParam.cuspidal ⟨(g.tr, Units.mk0 g.det g.det_ne_zero), hell⟩ := by
      unfold GL2.IsScalar at hns
      unfold toIrrep
      rw [dif_neg hns, dif_neg (by rw [hU, Finset.card_empty]; decide),
          dif_neg (by rw [hU, Finset.card_empty]; decide)]
    rw [hto]
    have hns' : ¬ GL2.IsScalar (fromIrrepMat (IrrepParam.cuspidal ⟨(g.tr, Units.mk0 g.det g.det_ne_zero), hell⟩)) :=
      not_isScalar_companion _ _ g.det_ne_zero
    refine ⟨?_, ?_, ⟨fun h => (hns' h).elim, fun h => (hns h).elim⟩⟩
    · exact companion_tr g.tr g.det g.det_ne_zero
    · exact companion_det g.tr g.det g.det_ne_zero

private def satakeEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    GL2.ConjClass K ≃ IrrepParam K where
  toFun := Quotient.lift toIrrep (fun _ _ h => toIrrep_conj h)
  invFun ρ := Quotient.mk (GL2.conjSetoid K) (fromIrrepMat ρ)
  left_inv c := Quotient.inductionOn c fun g =>
    Quotient.sound (isConj_fromIrrepMat_toIrrep g)
  right_inv ρ := toIrrep_fromIrrepMat ρ

private lemma card_oneDim :
    Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.scalarOrOneDim } =
      Fintype.card K - 1 := by
  let e : { ρ : IrrepParam K // irrepFamily ρ = GL2Family.scalarOrOneDim } ≃ Kˣ :=
    { toFun := fun ⟨ρ, h⟩ =>
        match ρ, h with
        | IrrepParam.oneDim a, _ => a
      invFun := fun a => ⟨IrrepParam.oneDim a, rfl⟩
      left_inv := fun ⟨ρ, h⟩ => by cases ρ <;> first | rfl | cases h
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_units]

private lemma card_steinberg :
    Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.jordanOrSteinberg } =
      Fintype.card K - 1 := by
  let e : { ρ : IrrepParam K // irrepFamily ρ = GL2Family.jordanOrSteinberg } ≃ Kˣ :=
    { toFun := fun ⟨ρ, h⟩ =>
        match ρ, h with
        | IrrepParam.steinberg a, _ => a
      invFun := fun a => ⟨IrrepParam.steinberg a, rfl⟩
      left_inv := fun ⟨ρ, h⟩ => by cases ρ <;> first | rfl | cases h
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_units]

private lemma card_pairs_units :
    Fintype.card { S : Finset Kˣ // S.card = 2 } =
      (Fintype.card K - 1) * (Fintype.card K - 2) / 2 := by
  let e : { S : Finset Kˣ // S.card = 2 } ≃
      (Finset.univ : Finset Kˣ).powersetCard 2 :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_units, Nat.choose_two_right]
  have hsub : Fintype.card K - 1 - 1 = Fintype.card K - 2 := by omega
  rw [hsub]

private lemma card_principalSeries :
    Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.splitOrPrincipal } =
      (Fintype.card K - 1) * (Fintype.card K - 2) / 2 := by
  let e : { ρ : IrrepParam K // irrepFamily ρ = GL2Family.splitOrPrincipal } ≃
      { S : Finset Kˣ // S.card = 2 } :=
    { toFun := fun ⟨ρ, h⟩ =>
        match ρ, h with
        | IrrepParam.principalSeries S, _ => S
      invFun := fun S => ⟨IrrepParam.principalSeries S, rfl⟩
      left_inv := fun ⟨ρ, h⟩ => by cases ρ <;> first | rfl | cases h
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_pairs_units]

private lemma card_irred_quads :
    Fintype.card { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 } =
      Fintype.card K * (Fintype.card K - 1) / 2 := by
  let Red := { p : K × Kˣ // ¬ ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 }
  let eRed : Kˣ ⊕ { S : Finset Kˣ // S.card = 2 } ≃ Red :=
    { toFun := fun x =>
        match x with
        | Sum.inl u =>
            ⟨((u : K) + (u : K), u * u), by
              push Not
              refine ⟨(u : K), ?_⟩
              simp only [Units.val_mul]; ring⟩
        | Sum.inr S =>
            ⟨(∑ u ∈ S.1, (u : K), ∏ u ∈ S.1, u), by
              push Not
              rcases Finset.card_eq_two.mp S.2 with ⟨u₁, u₂, hne, hS⟩
              refine ⟨(u₁ : K), ?_⟩
              rw [hS, Finset.sum_pair hne, Finset.prod_pair hne]
              simp only [Units.val_mul]; ring⟩
      invFun := fun p =>
        let g : GL2 K := companion p.1.1 (p.1.2 : K) p.1.2.ne_zero
        let U := unitRoots g
        if h2 : U.card = 2 then Sum.inr ⟨U, h2⟩
        else Sum.inl (Units.mk0 (∑ u ∈ U, (u : K)) (by
          have hp := p.2
          push Not at hp
          rcases hp with ⟨r, hr⟩
          have hr_cp : g.charPoly r = 0 := by
            unfold GL2.charPoly
            rw [companion_tr, companion_det]
            exact hr
          have hns : ¬ GL2.IsScalar g := not_isScalar_companion _ _ _
          rcases (gl2_partition g).1 with hsc | hj | hsp | hell
          · exact (hns hsc).elim
          · rcases hj with ⟨_, r₀, htr, hdet⟩
            have hr0 : r₀ ≠ 0 := fun h0 => by
              subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
            have hU : U = {Units.mk0 r₀ hr0} := unitRoots_eq_singleton htr hdet
            rw [hU, Finset.sum_singleton]
            exact hr0
          · rcases hsp with ⟨r₁, r₂, hne, htr, hdet⟩
            have hr1 : r₁ ≠ 0 := fun h0 => by
              subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
            have hr2 : r₂ ≠ 0 := fun h0 => by
              subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
            have hU : U = {Units.mk0 r₁ hr1, Units.mk0 r₂ hr2} := unitRoots_eq_pair htr hdet
            have hne' : Units.mk0 r₁ hr1 ≠ Units.mk0 r₂ hr2 := fun h => hne (congrArg Units.val h)
            exact (h2 (by rw [hU, Finset.card_pair hne'])).elim
          · exact (hell r hr_cp).elim))
      left_inv := fun x => by
        cases x with
        | inl u =>
          dsimp only
          have htr : (companion ((u : K) + (u : K)) ((u * u : Kˣ) : K) (u * u).ne_zero).tr =
              (u : K) + (u : K) := companion_tr _ _ _
          have hdet : (companion ((u : K) + (u : K)) ((u * u : Kˣ) : K) (u * u).ne_zero).det =
              (u : K) * (u : K) := by
            rw [companion_det]; exact Units.val_mul u u
          have hU : unitRoots (companion ((u : K) + (u : K)) ((u * u : Kˣ) : K) (u * u).ne_zero) =
              {u} := unitRoots_eq_singleton htr hdet
          rw [dif_neg (by rw [hU, Finset.card_singleton]; decide)]
          congr 1; apply Units.ext
          change ∑ x ∈ unitRoots (companion ((u : K) + (u : K)) ((u * u : Kˣ) : K) (u * u).ne_zero),
            (x : K) = (u : K)
          rw [hU, Finset.sum_singleton]
        | inr S =>
          rcases S with ⟨S, hS⟩
          rcases Finset.card_eq_two.mp hS with ⟨u₁, u₂, hne, rfl⟩
          dsimp only
          let P : Kˣ := ∏ u ∈ ({u₁, u₂} : Finset Kˣ), u
          have htr : (companion (∑ u ∈ ({u₁, u₂} : Finset Kˣ), (u : K)) (P : K) P.ne_zero).tr =
              (u₁ : K) + (u₂ : K) := by
            rw [companion_tr, Finset.sum_pair hne]
          have hdet : (companion (∑ u ∈ ({u₁, u₂} : Finset Kˣ), (u : K)) (P : K) P.ne_zero).det =
              (u₁ : K) * (u₂ : K) := by
            rw [companion_det]
            change ((∏ u ∈ ({u₁, u₂} : Finset Kˣ), u : Kˣ) : K) = (u₁ : K) * (u₂ : K)
            rw [Finset.prod_pair hne]; exact Units.val_mul u₁ u₂
          have hU : unitRoots (companion (∑ u ∈ ({u₁, u₂} : Finset Kˣ), (u : K)) (P : K) P.ne_zero) =
              {u₁, u₂} :=
            unitRoots_eq_pair htr hdet
          rw [dif_pos (by rw [hU]; exact hS)]
          congr 1; apply Subtype.ext; exact hU
      right_inv := fun p => by
        rcases p with ⟨⟨t, d⟩, hp⟩
        let g : GL2 K := companion t (d : K) d.ne_zero
        have htr_g : g.tr = t := companion_tr t (d : K) d.ne_zero
        have hdet_g : g.det = (d : K) := companion_det t (d : K) d.ne_zero
        have hns : ¬ GL2.IsScalar g := not_isScalar_companion _ _ _
        have hex : ∃ r : K, g.charPoly r = 0 := by
          push Not at hp
          rcases hp with ⟨r, hr⟩
          exact ⟨r, by unfold GL2.charPoly; rw [htr_g, hdet_g]; exact hr⟩
        rcases (gl2_partition g).1 with hsc | hj | hsp | hell
        · exact (hns hsc).elim
        · rcases hj with ⟨_, r₀, htr, hdet⟩
          have hr0 : r₀ ≠ 0 := fun h0 => by
            subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
          let u := Units.mk0 r₀ hr0
          have hU : unitRoots g = {u} := unitRoots_eq_singleton htr hdet
          dsimp only
          rw [dif_neg (by rw [hU, Finset.card_singleton]; decide)]
          apply Subtype.ext
          have hU' : unitRoots (companion t (d : K) d.ne_zero) = {u} := hU
          apply Prod.ext
          · change (∑ x ∈ unitRoots (companion t (d : K) d.ne_zero), (x : K)) +
                   (∑ x ∈ unitRoots (companion t (d : K) d.ne_zero), (x : K)) = t
            rw [hU', Finset.sum_singleton]
            exact htr.symm.trans htr_g
          · apply Units.ext
            change (∑ x ∈ unitRoots (companion t (d : K) d.ne_zero), (x : K)) *
                   (∑ x ∈ unitRoots (companion t (d : K) d.ne_zero), (x : K)) = (d : K)
            rw [hU', Finset.sum_singleton]
            exact hdet.symm.trans hdet_g
        · rcases hsp with ⟨r₁, r₂, hne, htr, hdet⟩
          have hr1 : r₁ ≠ 0 := fun h0 => by
            subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
          have hr2 : r₂ ≠ 0 := fun h0 => by
            subst h0; exact g.det_ne_zero (by change g.det = 0; rw [hdet]; ring)
          let u₁ := Units.mk0 r₁ hr1
          let u₂ := Units.mk0 r₂ hr2
          have hne' : u₁ ≠ u₂ := fun h => hne (congrArg Units.val h)
          have hU : unitRoots g = {u₁, u₂} := unitRoots_eq_pair htr hdet
          dsimp only
          rw [dif_pos (by rw [hU, Finset.card_pair hne'])]
          apply Subtype.ext
          have hU' : unitRoots (companion t (d : K) d.ne_zero) = {u₁, u₂} := hU
          apply Prod.ext
          · change ∑ x ∈ unitRoots (companion t (d : K) d.ne_zero), (x : K) = t
            rw [hU', Finset.sum_pair hne']
            exact htr.symm.trans htr_g
          · apply Units.ext
            change ((∏ x ∈ unitRoots (companion t (d : K) d.ne_zero), x : Kˣ) : K) = (d : K)
            rw [hU', Finset.prod_pair hne', Units.val_mul]
            exact hdet.symm.trans hdet_g
        · rcases hex with ⟨r, hr⟩
          exact (hell r hr).elim }
  have hRed : Fintype.card Red =
      (Fintype.card K - 1) + (Fintype.card K - 1) * (Fintype.card K - 2) / 2 := by
    rw [← Fintype.card_congr eRed, Fintype.card_sum, Fintype.card_units, card_pairs_units]
  have hsum : Fintype.card { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 } +
      Fintype.card Red = Fintype.card (K × Kˣ) :=
    card_subtype_add_compl (fun p : K × Kˣ => ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0)
  rw [hRed, Fintype.card_prod, Fintype.card_units] at hsum
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card K = k + 2 := ⟨Fintype.card K - 2, by omega⟩
  rw [hk] at hsum ⊢
  have hd1 : 2 ∣ (k + 1) * k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * m, by ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  have hd2 : 2 ∣ (k + 2) * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + 1) * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hsub2 : k + 2 - 2 = k := by omega
  rw [hsub1] at hsum ⊢
  rw [hsub2] at hsum
  have hmul : 2 * ((k + 1) + (k + 1) * k / 2 + (k + 2) * (k + 1) / 2) =
      2 * ((k + 2) * (k + 1)) := by
    rw [mul_add, mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    ring
  have heq : (k + 1) + (k + 1) * k / 2 + (k + 2) * (k + 1) / 2 = (k + 2) * (k + 1) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
  omega

private lemma card_cuspidal :
    Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.ellipticOrCuspidal } =
      Fintype.card K * (Fintype.card K - 1) / 2 := by
  let e : { ρ : IrrepParam K // irrepFamily ρ = GL2Family.ellipticOrCuspidal } ≃
      { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 } :=
    { toFun := fun ⟨ρ, h⟩ =>
        match ρ, h with
        | IrrepParam.cuspidal p, _ => p
      invFun := fun p => ⟨IrrepParam.cuspidal p, rfl⟩
      left_inv := fun ⟨ρ, h⟩ => by cases ρ <;> first | rfl | cases h
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_irred_quads]

private lemma card_irrepParam :
    Fintype.card (IrrepParam K) = Fintype.card K ^ 2 - 1 := by
  rw [Fintype.card_congr (irrepParamSumEquiv K), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_units, card_pairs_units, card_irred_quads]
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card K = k + 2 := ⟨Fintype.card K - 2, by omega⟩
  rw [hk]
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hsub2 : k + 2 - 2 = k := by omega
  rw [hsub1, hsub2]
  have hd1 : 2 ∣ (k + 1) * k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * m, by ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  have hd2 : 2 ∣ (k + 2) * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + 1) * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
  have hsq : (k + 2) ^ 2 - 1 = (k + 1) * (k + 3) := by
    have : (k + 2) ^ 2 = (k + 1) * (k + 3) + 1 := by ring
    omega
  rw [hsq]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc 2 * (k + 1 + (k + 1) + ((k + 1) * k / 2 + (k + 2) * (k + 1) / 2))
      = 2 * (k + 1) + 2 * (k + 1) +
        (2 * ((k + 1) * k / 2) + 2 * ((k + 2) * (k + 1) / 2)) := by ring
    _ = 2 * (k + 1) + 2 * (k + 1) + ((k + 1) * k + (k + 2) * (k + 1)) := by
        rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    _ = 2 * ((k + 1) * (k + 3)) := by ring

private lemma burnside_gl2 :
    (∑ ρ : IrrepParam K, (irrepDim ρ) ^ 2) = Fintype.card (GL2 K) := by
  rw [Fintype.sum_equiv (irrepParamSumEquiv K) _
      (fun x => (irrepDim ((irrepParamSumEquiv K).symm x)) ^ 2)
      (fun ρ => by simp)]
  simp only [Fintype.sum_sum_type, irrepParamSumEquiv, Equiv.coe_fn_symm_mk, irrepDim]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_units, card_pairs_units, card_irred_quads]
  rw [card_gl2]
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card K = k + 2 := ⟨Fintype.card K - 2, by omega⟩
  rw [hk]
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hsub2 : k + 2 - 2 = k := by omega
  rw [hsub1, hsub2]
  have hd1 : 2 ∣ (k + 1) * k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * m, by ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  have hd2 : 2 ∣ (k + 2) * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + 1) * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, mul_add, mul_add]
  rw [← mul_assoc 2 ((k + 1) * k / 2), Nat.mul_div_cancel' hd1]
  rw [← mul_assoc 2 ((k + 2) * (k + 1) / 2), Nat.mul_div_cancel' hd2]
  ring

end SatakeBijectionAndCounts

end OMA.P_mo_326158

theorem OMA.solution : type_of% @OMA.S_mo_326158.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨OMA.P_mo_326158.card_gl2, OMA.P_mo_326158.gl2_partition, OMA.P_mo_326158.isConj_iff⟩
  · intro K _ _ _ g
    exact ⟨OMA.P_mo_326158.card_centralizer_scalar,
           OMA.P_mo_326158.card_centralizer_jordan,
           OMA.P_mo_326158.card_centralizer_split,
           OMA.P_mo_326158.card_centralizer_elliptic⟩
  · intro K _ _ _
    exact ⟨⟨OMA.P_mo_326158.satakeEquiv K, OMA.P_mo_326158.toIrrep_family⟩,
           OMA.P_mo_326158.card_oneDim,
           OMA.P_mo_326158.card_steinberg,
           OMA.P_mo_326158.card_principalSeries,
           OMA.P_mo_326158.card_cuspidal,
           OMA.P_mo_326158.card_irrepParam,
           OMA.P_mo_326158.burnside_gl2⟩
  · norm_num [Fin.sum_univ_eight, OMA.S_mo_326158.gl3F5Counts, OMA.S_mo_326158.gl3F5ClassSizes, OMA.S_mo_326158.gl3F5Dims]
