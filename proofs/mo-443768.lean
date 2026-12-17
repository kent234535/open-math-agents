import OMAStatements.S_mo_443768

open OMA.S_mo_443768
open scoped Classical

private def p2Setoid (K : Type) [Field K] :
    Setoid { p : K × K × K // p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 } where
  r := @p2Rel K _
  iseqv :=
    { refl := fun _ => ⟨1, one_ne_zero, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm⟩
      symm := fun {u v} ⟨c, hc, h0, h1, h2⟩ =>
        ⟨c⁻¹, inv_ne_zero hc,
          by rw [h0, ← mul_assoc, inv_mul_cancel₀ hc, one_mul],
          by rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul],
          by rw [h2, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩
      trans := fun {u v w} ⟨c₁, hc₁, h0, h1, h2⟩ ⟨c₂, hc₂, g0, g1, g2⟩ =>
        ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂,
          by rw [h0, g0, mul_assoc],
          by rw [h1, g1, mul_assoc],
          by rw [h2, g2, mul_assoc]⟩ }

private lemma p2Rel_of_quot_eq {K : Type} [Field K]
    {u v : { p : K × K × K // p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 }}
    (h : Quot.mk p2Rel u = Quot.mk p2Rel v) : p2Rel u v := by
  let _ : Setoid { p : K × K × K // p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 } := p2Setoid K
  exact Quotient.exact
    (congrArg (Quot.lift (fun w => ⟦w⟧) (fun _ _ hr => Quotient.sound hr)) h)

private lemma mul_sq_eq_sq_mul {K : Type} [Field K] (a b : K) :
    a * a * (b * b) = a * b * (a * b) := by
  calc a * a * (b * b)
      = a * (a * (b * b)) := mul_assoc _ _ _
    _ = a * (b * (a * b)) := by rw [mul_left_comm a b b]
    _ = a * b * (a * b) := (mul_assoc _ _ _).symm

private lemma strictTransform_on_cone {K : Type} [Field K] (p : StrictTransform K) :
    p.1.1.1 * p.1.1.2.1 = p.1.1.2.2 * p.1.1.2.2 := by
  rcases p.2 with ⟨v, _, hxy, hxz, hyz, hconic⟩
  by_cases hv0 : v.1.1 = 0
  · have hv2sq : v.1.2.2 * v.1.2.2 = 0 := by rw [← hconic, hv0, zero_mul]
    have hv2 : v.1.2.2 = 0 := mul_self_eq_zero.mp hv2sq
    have hv1 : v.1.2.1 ≠ 0 := by
      rcases v.2 with h | h | h
      · exact absurd hv0 h
      · exact h
      · exact absurd hv2 h
    have hx : p.1.1.1 = 0 := by
      have : p.1.1.1 * v.1.2.1 = 0 := by rw [hxy, hv0, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hv1
    have hz : p.1.1.2.2 = 0 := by
      have : p.1.1.2.2 * v.1.2.1 = 0 := by rw [← hyz, hv2, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hv1
    rw [hx, hz, zero_mul, mul_zero]
  · apply mul_right_cancel₀ (mul_ne_zero hv0 hv0)
    calc (p.1.1.1 * p.1.1.2.1) * (v.1.1 * v.1.1)
        = (p.1.1.1 * v.1.1) * (p.1.1.2.1 * v.1.1) := by
          rw [mul_assoc, mul_left_comm p.1.1.2.1 v.1.1 v.1.1, ← mul_assoc,
              mul_assoc p.1.1.1 v.1.1 (p.1.1.2.1 * v.1.1)]
      _ = (p.1.1.1 * v.1.1) * (p.1.1.1 * v.1.2.1) := by rw [← hxy]
      _ = (p.1.1.1 * p.1.1.1) * (v.1.1 * v.1.2.1) := by
          rw [mul_assoc, mul_left_comm v.1.1 p.1.1.1 v.1.2.1, ← mul_assoc,
              mul_assoc p.1.1.1 p.1.1.1 (v.1.1 * v.1.2.1)]
      _ = (p.1.1.1 * p.1.1.1) * (v.1.2.2 * v.1.2.2) := by rw [hconic]
      _ = (p.1.1.1 * v.1.2.2) * (p.1.1.1 * v.1.2.2) := mul_sq_eq_sq_mul _ _
      _ = (p.1.1.2.2 * v.1.1) * (p.1.1.2.2 * v.1.1) := by rw [hxz]
      _ = (p.1.1.2.2 * p.1.1.2.2) * (v.1.1 * v.1.1) := (mul_sq_eq_sq_mul _ _).symm

private def chart0Pt {K : Type} [Field K] (x t : K) : StrictTransform K :=
  ⟨((x, x * t * t, x * t), Quot.mk p2Rel ⟨(1, t * t, t), Or.inl one_ne_zero⟩),
    ⟨⟨(1, t * t, t), Or.inl one_ne_zero⟩, rfl,
      by rw [mul_one, mul_assoc],
      by rw [mul_one],
      by rw [mul_assoc, mul_assoc, mul_left_comm t t t],
      by rw [one_mul]⟩⟩

private def chart1Pt {K : Type} [Field K] (y s : K) : StrictTransform K :=
  ⟨((y * s * s, y, y * s), Quot.mk p2Rel ⟨(s * s, 1, s), Or.inr (Or.inl one_ne_zero)⟩),
    ⟨⟨(s * s, 1, s), Or.inr (Or.inl one_ne_zero)⟩, rfl,
      by rw [mul_one, mul_assoc],
      by rw [mul_assoc, mul_assoc, mul_left_comm s s s],
      by rw [mul_one],
      by rw [mul_one]⟩⟩

private def fromBundle {K : Type} [Field K] : O_P1_neg2 K → StrictTransform K :=
  Quot.lift
    (fun u => match u with
      | Sum.inl (x, t) => chart0Pt x t
      | Sum.inr (y, s) => chart1Pt y s)
    (by
      intro u v ⟨x, t, ht, hu, hv⟩
      subst hu; subst hv
      apply Subtype.ext
      apply Prod.ext
      · show (x, x * t * t, x * t) =
          (t * t * x * t⁻¹ * t⁻¹, t * t * x, t * t * x * t⁻¹)
        have h1 : t * t * x * t⁻¹ * t⁻¹ = x := by
          calc t * t * x * t⁻¹ * t⁻¹
              = x * (t * t) * t⁻¹ * t⁻¹ := by rw [mul_comm (t * t) x]
            _ = x * (t * (t * t⁻¹)) * t⁻¹ := by rw [mul_assoc x (t * t) t⁻¹, mul_assoc t t t⁻¹]
            _ = x * (t * t⁻¹) := by rw [mul_inv_cancel₀ ht, mul_one, mul_assoc, mul_inv_cancel₀ ht]
            _ = x := by rw [mul_inv_cancel₀ ht, mul_one]
        have h2 : t * t * x = x * t * t := by
          rw [mul_comm (t * t) x, mul_assoc]
        have h3 : t * t * x * t⁻¹ = x * t := by
          calc t * t * x * t⁻¹
              = x * (t * t) * t⁻¹ := by rw [mul_comm (t * t) x]
            _ = x * (t * (t * t⁻¹)) := by rw [mul_assoc, mul_assoc]
            _ = x * t := by rw [mul_inv_cancel₀ ht, mul_one]
        rw [h1, h3, h2]
      · apply Quot.sound
        refine ⟨t * t, mul_ne_zero ht ht, ?_, ?_, ?_⟩
        · show (1 : K) = t * t * (t⁻¹ * t⁻¹)
          calc (1 : K) = (t * t⁻¹) * (t * t⁻¹) := by rw [mul_inv_cancel₀ ht, one_mul]
            _ = t * t * (t⁻¹ * t⁻¹) := (mul_sq_eq_sq_mul t t⁻¹).symm
        · show t * t = t * t * 1
          rw [mul_one]
        · show t = t * t * t⁻¹
          rw [mul_assoc, mul_inv_cancel₀ ht, mul_one])

private noncomputable def toBundle {K : Type} [Field K] (p : StrictTransform K) : O_P1_neg2 K :=
  let v := Classical.choose p.2
  if v.1.1 ≠ 0 then
    Quot.mk glueRel (Sum.inl (p.1.1.1, v.1.2.2 / v.1.1))
  else
    Quot.mk glueRel (Sum.inr (p.1.1.2.1, v.1.2.2 / v.1.2.1))

private lemma fromBundle_toBundle {K : Type} [Field K] (p : StrictTransform K) :
    fromBundle (toBundle p) = p := by
  unfold toBundle
  dsimp only
  have hv := Classical.choose_spec p.2
  rcases hv with ⟨hq, hxy, hxz, hyz, hconic⟩
  split_ifs with hv0
  · apply Subtype.ext
    apply Prod.ext
    · show (p.1.1.1,
            p.1.1.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
              ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1),
            p.1.1.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1)) = p.1.1
      have hz : p.1.1.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) =
          p.1.1.2.2 := by
        apply mul_right_cancel₀ hv0
        rw [mul_assoc, div_mul_cancel₀ _ hv0, hxz]
      have hy : p.1.1.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
          ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) = p.1.1.2.1 := by
        apply mul_right_cancel₀ (mul_ne_zero hv0 hv0)
        calc p.1.1.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
              ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
              ((Classical.choose p.2).1.1 * (Classical.choose p.2).1.1)
            = p.1.1.1 * (((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
                ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
                ((Classical.choose p.2).1.1 * (Classical.choose p.2).1.1)) := by
              rw [mul_assoc p.1.1.1, mul_assoc p.1.1.1]
          _ = p.1.1.1 * (((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1 *
                (Classical.choose p.2).1.1) *
                ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1 *
                (Classical.choose p.2).1.1)) := by rw [mul_sq_eq_sq_mul]
          _ = p.1.1.1 * ((Classical.choose p.2).1.2.2 * (Classical.choose p.2).1.2.2) := by
              rw [div_mul_cancel₀ _ hv0]
          _ = p.1.1.1 * ((Classical.choose p.2).1.1 * (Classical.choose p.2).1.2.1) := by
              rw [← hconic]
          _ = (p.1.1.1 * (Classical.choose p.2).1.2.1) * (Classical.choose p.2).1.1 := by
              rw [mul_comm (Classical.choose p.2).1.1 (Classical.choose p.2).1.2.1, ← mul_assoc]
          _ = p.1.1.2.1 * ((Classical.choose p.2).1.1 * (Classical.choose p.2).1.1) := by
              rw [hxy, mul_assoc]
      rw [hy, hz]
    · show Quot.mk p2Rel ⟨(1,
            ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
              ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1),
            (Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1),
            Or.inl one_ne_zero⟩ = p.1.2
      refine Eq.trans ?_ hq
      apply Quot.sound
      refine ⟨(Classical.choose p.2).1.1⁻¹, inv_ne_zero hv0, ?_, ?_, ?_⟩
      · exact (inv_mul_cancel₀ hv0).symm
      · show ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
            ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) =
            (Classical.choose p.2).1.1⁻¹ * (Classical.choose p.2).1.2.1
        apply mul_right_cancel₀ (mul_ne_zero hv0 hv0)
        calc ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
              ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
              ((Classical.choose p.2).1.1 * (Classical.choose p.2).1.1)
            = (((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
                (Classical.choose p.2).1.1) *
              (((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1) *
                (Classical.choose p.2).1.1) := mul_sq_eq_sq_mul _ _
          _ = (Classical.choose p.2).1.2.2 * (Classical.choose p.2).1.2.2 := by
              rw [div_mul_cancel₀ _ hv0]
          _ = (Classical.choose p.2).1.1 * (Classical.choose p.2).1.2.1 := hconic.symm
          _ = (Classical.choose p.2).1.1⁻¹ * (Classical.choose p.2).1.2.1 *
              ((Classical.choose p.2).1.1 * (Classical.choose p.2).1.1) := by
              rw [mul_comm (Classical.choose p.2).1.1⁻¹ (Classical.choose p.2).1.2.1,
                  mul_assoc (Classical.choose p.2).1.2.1 (Classical.choose p.2).1.1⁻¹ _,
                  ← mul_assoc (Classical.choose p.2).1.1⁻¹ (Classical.choose p.2).1.1 _,
                  inv_mul_cancel₀ hv0, one_mul, mul_comm]
      · show (Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.1 =
            (Classical.choose p.2).1.1⁻¹ * (Classical.choose p.2).1.2.2
        rw [div_eq_mul_inv, mul_comm]
  · have hv0' : (Classical.choose p.2).1.1 = 0 := Classical.not_not.mp hv0
    have hv2sq : (Classical.choose p.2).1.2.2 * (Classical.choose p.2).1.2.2 = 0 := by
      rw [← hconic, hv0', zero_mul]
    have hv2 : (Classical.choose p.2).1.2.2 = 0 := mul_self_eq_zero.mp hv2sq
    have hv1 : (Classical.choose p.2).1.2.1 ≠ 0 := by
      rcases (Classical.choose p.2).2 with h | h | h
      · exact absurd hv0' h
      · exact h
      · exact absurd hv2 h
    have hx : p.1.1.1 = 0 := by
      have : p.1.1.1 * (Classical.choose p.2).1.2.1 = 0 := by rw [hxy, hv0', mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hv1
    have hz : p.1.1.2.2 = 0 := by
      have : p.1.1.2.2 * (Classical.choose p.2).1.2.1 = 0 := by rw [← hyz, hv2, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hv1
    have hs : (Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1 = 0 := by
      rw [hv2, zero_div]
    apply Subtype.ext
    apply Prod.ext
    · show (p.1.1.2.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1) *
              ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1),
            p.1.1.2.1,
            p.1.1.2.1 * ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1)) = p.1.1
      rw [hs, mul_zero, mul_zero]
      exact Prod.ext hx.symm (Prod.ext rfl hz.symm)
    · show Quot.mk p2Rel ⟨(((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1) *
              ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1),
            1, (Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1),
            Or.inr (Or.inl one_ne_zero)⟩ = p.1.2
      refine Eq.trans ?_ hq
      apply Quot.sound
      refine ⟨(Classical.choose p.2).1.2.1⁻¹, inv_ne_zero hv1, ?_, ?_, ?_⟩
      · show ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1) *
            ((Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1) =
            (Classical.choose p.2).1.2.1⁻¹ * (Classical.choose p.2).1.1
        rw [hs, hv0', mul_zero, mul_zero]
      · exact (inv_mul_cancel₀ hv1).symm
      · show (Classical.choose p.2).1.2.2 / (Classical.choose p.2).1.2.1 =
            (Classical.choose p.2).1.2.1⁻¹ * (Classical.choose p.2).1.2.2
        rw [hs, hv2, mul_zero]

private lemma toBundle_fromBundle {K : Type} [Field K] (q : O_P1_neg2 K) :
    toBundle (fromBundle q) = q := by
  refine Quot.ind (β := fun q => toBundle (fromBundle q) = q) (fun u => ?_) q
  cases u with
  | inl xt =>
    rcases xt with ⟨x, t⟩
    show toBundle (chart0Pt x t) = Quot.mk glueRel (Sum.inl (x, t))
    unfold toBundle
    dsimp only
    have hq : Quot.mk p2Rel (Classical.choose (chart0Pt x t).2) =
        Quot.mk p2Rel ⟨(1, t * t, t), Or.inl one_ne_zero⟩ :=
      (Classical.choose_spec (chart0Pt x t).2).1
    rcases p2Rel_of_quot_eq hq with ⟨c, hc, hv0, _, hv2⟩
    have hv0' : (Classical.choose (chart0Pt x t).2).1.1 = c := by rw [hv0, mul_one]
    have hv0ne : (Classical.choose (chart0Pt x t).2).1.1 ≠ 0 := by rw [hv0']; exact hc
    rw [if_pos hv0ne]
    have ht : (Classical.choose (chart0Pt x t).2).1.2.2 /
        (Classical.choose (chart0Pt x t).2).1.1 = t := by
      rw [hv2, hv0', mul_div_cancel_left₀ t hc]
    rw [ht]
    rfl
  | inr ys =>
    rcases ys with ⟨y, s⟩
    show toBundle (chart1Pt y s) = Quot.mk glueRel (Sum.inr (y, s))
    unfold toBundle
    dsimp only
    have hq : Quot.mk p2Rel (Classical.choose (chart1Pt y s).2) =
        Quot.mk p2Rel ⟨(s * s, 1, s), Or.inr (Or.inl one_ne_zero)⟩ :=
      (Classical.choose_spec (chart1Pt y s).2).1
    rcases p2Rel_of_quot_eq hq with ⟨c, hc, hv0, _, hv2⟩
    by_cases hs : s = 0
    · have hv0' : (Classical.choose (chart1Pt y s).2).1.1 = 0 := by
        rw [hv0, hs, mul_zero, mul_zero]
      rw [if_neg (not_not.mpr hv0')]
      have hv2' : (Classical.choose (chart1Pt y s).2).1.2.2 = 0 := by rw [hv2, hs, mul_zero]
      have hdiv : (Classical.choose (chart1Pt y s).2).1.2.2 /
          (Classical.choose (chart1Pt y s).2).1.2.1 = 0 := by rw [hv2', zero_div]
      rw [hdiv, hs]
      rfl
    · have hv0ne : (Classical.choose (chart1Pt y s).2).1.1 ≠ 0 := by
        rw [hv0]; exact mul_ne_zero hc (mul_ne_zero hs hs)
      rw [if_pos hv0ne]
      have hdiv : (Classical.choose (chart1Pt y s).2).1.2.2 /
          (Classical.choose (chart1Pt y s).2).1.1 = s⁻¹ := by
        apply mul_right_cancel₀ hv0ne
        rw [div_mul_cancel₀ _ hv0ne, hv2, hv0]
        rw [mul_comm s⁻¹ (c * (s * s)), mul_assoc c (s * s) s⁻¹,
            mul_assoc s s s⁻¹, mul_inv_cancel₀ hs, mul_one]
      rw [hdiv]
      apply Quot.sound
      refine ⟨y * s * s, s⁻¹, inv_ne_zero hs, rfl, ?_⟩
      congr 1
      apply Prod.ext
      · show y = s⁻¹ * s⁻¹ * (y * s * s)
        calc y = y * (s * s⁻¹ * (s * s⁻¹)) := by rw [mul_inv_cancel₀ hs, mul_one, mul_one]
          _ = y * (s * s * (s⁻¹ * s⁻¹)) := by rw [← mul_sq_eq_sq_mul s s⁻¹]
          _ = s⁻¹ * s⁻¹ * (y * s * s) := by
            rw [mul_comm (s⁻¹ * s⁻¹) (y * s * s), mul_assoc (y * s) s (s⁻¹ * s⁻¹),
                mul_assoc y s (s * (s⁻¹ * s⁻¹)), ← mul_assoc s s (s⁻¹ * s⁻¹)]
      · exact (inv_inv s).symm

private lemma isZeroSection_toBundle_iff {K : Type} [Field K] (p : StrictTransform K) :
    IsZeroSection (toBundle p) ↔ p.1.1 = (0, 0, 0) := by
  constructor
  · rintro (⟨t, ht⟩ | ⟨s, hs⟩)
    · have h := congrArg (fun z => (fromBundle z).1.1) ht
      rw [fromBundle_toBundle] at h
      simpa [fromBundle, chart0Pt] using h
    · have h := congrArg (fun z => (fromBundle z).1.1) hs
      rw [fromBundle_toBundle] at h
      simpa [fromBundle, chart1Pt] using h
  · intro hp
    have hx : p.1.1.1 = 0 := by rw [hp]
    have hy : p.1.1.2.1 = 0 := by rw [hp]
    unfold toBundle
    dsimp only
    split_ifs
    · exact Or.inl ⟨_, congrArg (fun a => Quot.mk glueRel (Sum.inl (a, _))) hx⟩
    · exact Or.inr ⟨_, congrArg (fun a => Quot.mk glueRel (Sum.inr (a, _))) hy⟩

private lemma veronese_nonzero {K : Type} [Field K] {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0 := by
  rcases h with ha | hb
  · exact Or.inl (mul_ne_zero ha ha)
  · exact Or.inr (Or.inl (mul_ne_zero hb hb))

private def fromP1 {K : Type} [Field K] :
    P1 K → { p : StrictTransform K // p.1.1 = (0, 0, 0) } :=
  Quot.lift
    (fun u =>
      ⟨⟨((0, 0, 0), Quot.mk p2Rel ⟨(u.1.1 * u.1.1, u.1.2 * u.1.2, u.1.1 * u.1.2),
          veronese_nonzero u.2⟩),
        ⟨⟨(u.1.1 * u.1.1, u.1.2 * u.1.2, u.1.1 * u.1.2), veronese_nonzero u.2⟩, rfl,
          by rw [zero_mul, zero_mul],
          by rw [zero_mul, zero_mul],
          by rw [zero_mul, zero_mul],
          mul_sq_eq_sq_mul u.1.1 u.1.2⟩⟩,
        rfl⟩)
    (by
      intro u v ⟨c, hc, h1, h2⟩
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Quot.sound
      refine ⟨c * c, mul_ne_zero hc hc, ?_, ?_, ?_⟩
      · show u.1.1 * u.1.1 = c * c * (v.1.1 * v.1.1)
        rw [h1, mul_sq_eq_sq_mul]
      · show u.1.2 * u.1.2 = c * c * (v.1.2 * v.1.2)
        rw [h2, mul_sq_eq_sq_mul]
      · show u.1.1 * u.1.2 = c * c * (v.1.1 * v.1.2)
        rw [h1, h2, mul_assoc c v.1.1 (c * v.1.2), mul_left_comm v.1.1 c v.1.2, ← mul_assoc])

private noncomputable def toP1 {K : Type} [Field K]
    (e : { p : StrictTransform K // p.1.1 = (0, 0, 0) }) : P1 K :=
  let v := Classical.choose e.1.2
  if hv0 : v.1.1 ≠ 0 then
    Quot.mk p1Rel ⟨(v.1.1, v.1.2.2), Or.inl hv0⟩
  else
    Quot.mk p1Rel ⟨(v.1.2.2, v.1.2.1), Or.inr (by
      have hv := Classical.choose_spec e.1.2
      have hv0' : v.1.1 = 0 := Classical.not_not.mp hv0
      have hv2 : v.1.2.2 = 0 := mul_self_eq_zero.mp (by rw [← hv.2.2.2.2, hv0', zero_mul])
      rcases v.2 with h | h | h
      · exact absurd hv0' h
      · exact h
      · exact absurd hv2 h)⟩

private lemma fromP1_toP1 {K : Type} [Field K]
    (e : { p : StrictTransform K // p.1.1 = (0, 0, 0) }) :
    fromP1 (toP1 e) = e := by
  unfold toP1
  dsimp only
  have hv := Classical.choose_spec e.1.2
  rcases hv with ⟨hq, _, _, _, hconic⟩
  split_ifs with hv0
  · apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext e.2.symm
    show Quot.mk p2Rel ⟨((Classical.choose e.1.2).1.1 * (Classical.choose e.1.2).1.1,
            (Classical.choose e.1.2).1.2.2 * (Classical.choose e.1.2).1.2.2,
            (Classical.choose e.1.2).1.1 * (Classical.choose e.1.2).1.2.2), _⟩ = e.1.1.2
    refine Eq.trans ?_ hq
    apply Quot.sound
    exact ⟨(Classical.choose e.1.2).1.1, hv0, rfl, hconic.symm, rfl⟩
  · have hv0' : (Classical.choose e.1.2).1.1 = 0 := Classical.not_not.mp hv0
    have hv2 : (Classical.choose e.1.2).1.2.2 = 0 :=
      mul_self_eq_zero.mp (by rw [← hconic, hv0', zero_mul])
    have hv1 : (Classical.choose e.1.2).1.2.1 ≠ 0 := by
      rcases (Classical.choose e.1.2).2 with h | h | h
      · exact absurd hv0' h
      · exact h
      · exact absurd hv2 h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext e.2.symm
    show Quot.mk p2Rel ⟨((Classical.choose e.1.2).1.2.2 * (Classical.choose e.1.2).1.2.2,
            (Classical.choose e.1.2).1.2.1 * (Classical.choose e.1.2).1.2.1,
            (Classical.choose e.1.2).1.2.2 * (Classical.choose e.1.2).1.2.1), _⟩ = e.1.1.2
    refine Eq.trans ?_ hq
    apply Quot.sound
    refine ⟨(Classical.choose e.1.2).1.2.1, hv1, ?_, rfl, ?_⟩
    · show (Classical.choose e.1.2).1.2.2 * (Classical.choose e.1.2).1.2.2 =
          (Classical.choose e.1.2).1.2.1 * (Classical.choose e.1.2).1.1
      rw [hv2, hv0', mul_zero, mul_zero]
    · show (Classical.choose e.1.2).1.2.2 * (Classical.choose e.1.2).1.2.1 =
          (Classical.choose e.1.2).1.2.1 * (Classical.choose e.1.2).1.2.2
      rw [hv2, zero_mul, mul_zero]

private lemma toP1_eq_veronese {K : Type} [Field K]
    (e : { p : StrictTransform K // p.1.1 = (0, 0, 0) })
    {a b : K} (hab : a ≠ 0 ∨ b ≠ 0)
    (he : e.1.1.2 = Quot.mk p2Rel ⟨(a * a, b * b, a * b), veronese_nonzero hab⟩) :
    toP1 e = Quot.mk p1Rel ⟨(a, b), hab⟩ := by
  unfold toP1
  dsimp only
  have hq : Quot.mk p2Rel (Classical.choose e.1.2) =
      Quot.mk p2Rel ⟨(a * a, b * b, a * b), veronese_nonzero hab⟩ :=
    (Classical.choose_spec e.1.2).1.trans he
  rcases p2Rel_of_quot_eq hq with ⟨c, hc, hv0, hv1, hv2⟩
  dsimp only at hv0 hv1 hv2
  split_ifs with hv0ne
  · have ha : a ≠ 0 := by
      intro h0
      apply hv0ne
      rw [hv0, h0, mul_zero, mul_zero]
    apply Quot.sound
    refine ⟨c * a, mul_ne_zero hc ha, ?_, ?_⟩
    · show (Classical.choose e.1.2).1.1 = c * a * a
      rw [hv0, mul_assoc]
    · show (Classical.choose e.1.2).1.2.2 = c * a * b
      rw [hv2, mul_assoc]
  · have ha : a = 0 := by
      by_contra ha0
      exact hv0ne (by rw [hv0]; exact mul_ne_zero hc (mul_ne_zero ha0 ha0))
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    apply Quot.sound
    refine ⟨c * b, mul_ne_zero hc hb, ?_, ?_⟩
    · show (Classical.choose e.1.2).1.2.2 = c * b * a
      rw [hv2, ha, zero_mul, mul_zero, mul_zero]
    · show (Classical.choose e.1.2).1.2.1 = c * b * b
      rw [hv1, mul_assoc]

private lemma toP1_fromP1 {K : Type} [Field K] (u : P1 K) :
    toP1 (fromP1 u) = u :=
  Quot.ind (β := fun u => toP1 (fromP1 u) = u)
    (fun ⟨⟨a, b⟩, hab⟩ => toP1_eq_veronese (fromP1 (Quot.mk p1Rel ⟨(a, b), hab⟩)) hab rfl) u

private lemma cone_nonzero_xy {K : Type} [Field K] (q : ConeA1 K) (hq : q ≠ coneOrigin K) :
    q.1.1 ≠ 0 ∨ q.1.2.1 ≠ 0 := by
  by_cases hx : q.1.1 = 0
  · by_cases hy : q.1.2.1 = 0
    · exfalso
      have hz : q.1.2.2 = 0 := mul_self_eq_zero.mp (by rw [← q.2, hx, zero_mul])
      apply hq
      apply Subtype.ext
      exact Prod.ext hx (Prod.ext hy hz)
    · exact Or.inr hy
  · exact Or.inl hx

private noncomputable def liftOffOrigin {K : Type} [Field K]
    (q : { q : ConeA1 K // q ≠ coneOrigin K }) : StrictTransform K :=
  if q.1.1.1 ≠ 0 then
    chart0Pt q.1.1.1 (q.1.1.2.2 / q.1.1.1)
  else
    chart1Pt q.1.1.2.1 (q.1.1.2.2 / q.1.1.2.1)

private lemma liftOffOrigin_proj {K : Type} [Field K]
    (q : { q : ConeA1 K // q ≠ coneOrigin K }) :
    (liftOffOrigin q).1.1 = q.1.1 := by
  unfold liftOffOrigin
  split_ifs with hx
  · show (q.1.1.1, q.1.1.1 * (q.1.1.2.2 / q.1.1.1) * (q.1.1.2.2 / q.1.1.1),
          q.1.1.1 * (q.1.1.2.2 / q.1.1.1)) = q.1.1
    have hz : q.1.1.1 * (q.1.1.2.2 / q.1.1.1) = q.1.1.2.2 := by
      rw [mul_comm, div_mul_cancel₀ _ hx]
    have hy : q.1.1.1 * (q.1.1.2.2 / q.1.1.1) * (q.1.1.2.2 / q.1.1.1) = q.1.1.2.1 := by
      rw [hz]
      apply mul_right_cancel₀ hx
      rw [mul_assoc, div_mul_cancel₀ _ hx, ← q.1.2, mul_comm]
    rw [hy, hz]
  · have hx' : q.1.1.1 = 0 := Classical.not_not.mp hx
    have hy : q.1.1.2.1 ≠ 0 := (cone_nonzero_xy q.1 q.2).resolve_left hx
    have hz : q.1.1.2.2 = 0 := mul_self_eq_zero.mp (by rw [← q.1.2, hx', zero_mul])
    show (q.1.1.2.1 * (q.1.1.2.2 / q.1.1.2.1) * (q.1.1.2.2 / q.1.1.2.1),
          q.1.1.2.1, q.1.1.2.1 * (q.1.1.2.2 / q.1.1.2.1)) = q.1.1
    rw [hz, zero_div, mul_zero, mul_zero]
    exact Prod.ext hx'.symm (Prod.ext rfl hz.symm)

private lemma liftOffOrigin_unique {K : Type} [Field K]
    (p : StrictTransform K) (_hp : p.1.1 ≠ (0, 0, 0))
    (q : { q : ConeA1 K // q ≠ coneOrigin K }) (hqp : q.1.1 = p.1.1) :
    liftOffOrigin q = p := by
  apply Subtype.ext
  apply Prod.ext
  · rw [liftOffOrigin_proj, hqp]
  · rcases p.2 with ⟨v, hq2, hxy, hxz, hyz, hconic⟩
    unfold liftOffOrigin
    split_ifs with hx
    · have hpx : p.1.1.1 ≠ 0 := by rwa [← hqp]
      have hv0 : v.1.1 ≠ 0 := by
        intro hv0'
        have hv1 : v.1.2.1 = 0 := by
          have : p.1.1.1 * v.1.2.1 = 0 := by rw [hxy, hv0', mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hpx
        have hv2 : v.1.2.2 = 0 := by
          have : p.1.1.1 * v.1.2.2 = 0 := by rw [hxz, hv0', mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hpx
        rcases v.2 with h | h | h
        · exact h hv0'
        · exact h hv1
        · exact h hv2
      show Quot.mk p2Rel ⟨(1, (q.1.1.2.2 / q.1.1.1) * (q.1.1.2.2 / q.1.1.1),
            q.1.1.2.2 / q.1.1.1), Or.inl one_ne_zero⟩ = p.1.2
      rw [← hq2, hqp]
      apply Quot.sound
      refine ⟨v.1.1⁻¹, inv_ne_zero hv0, ?_, ?_, ?_⟩
      · exact (inv_mul_cancel₀ hv0).symm
      · show (p.1.1.2.2 / p.1.1.1) * (p.1.1.2.2 / p.1.1.1) = v.1.1⁻¹ * v.1.2.1
        have hratio : p.1.1.2.2 / p.1.1.1 = v.1.2.2 / v.1.1 := by
          apply mul_right_cancel₀ hpx
          rw [div_mul_cancel₀ _ hpx]
          apply mul_right_cancel₀ hv0
          rw [mul_assoc, mul_comm p.1.1.1 v.1.1, ← mul_assoc, div_mul_cancel₀ _ hv0,
              mul_comm v.1.2.2 p.1.1.1, hxz]
        rw [hratio]
        apply mul_right_cancel₀ (mul_ne_zero hv0 hv0)
        calc (v.1.2.2 / v.1.1) * (v.1.2.2 / v.1.1) * (v.1.1 * v.1.1)
            = ((v.1.2.2 / v.1.1) * v.1.1) * ((v.1.2.2 / v.1.1) * v.1.1) :=
              mul_sq_eq_sq_mul _ _
          _ = v.1.2.2 * v.1.2.2 := by rw [div_mul_cancel₀ _ hv0]
          _ = v.1.1 * v.1.2.1 := hconic.symm
          _ = v.1.1⁻¹ * v.1.2.1 * (v.1.1 * v.1.1) := by
              rw [mul_comm v.1.1⁻¹ v.1.2.1, mul_assoc v.1.2.1 v.1.1⁻¹ (v.1.1 * v.1.1),
                  ← mul_assoc v.1.1⁻¹ v.1.1 v.1.1, inv_mul_cancel₀ hv0, one_mul, mul_comm]
      · show p.1.1.2.2 / p.1.1.1 = v.1.1⁻¹ * v.1.2.2
        apply mul_right_cancel₀ hpx
        rw [div_mul_cancel₀ _ hpx]
        apply mul_right_cancel₀ hv0
        rw [mul_assoc v.1.1⁻¹ v.1.2.2 p.1.1.1, mul_assoc v.1.1⁻¹ (v.1.2.2 * p.1.1.1) v.1.1,
            mul_comm (v.1.2.2 * p.1.1.1) v.1.1, ← mul_assoc v.1.1⁻¹ v.1.1 (v.1.2.2 * p.1.1.1),
            inv_mul_cancel₀ hv0, one_mul, mul_comm v.1.2.2 p.1.1.1, hxz]
    · have hpx : p.1.1.1 = 0 := by rw [← hqp]; exact Classical.not_not.mp hx
      have hpy : p.1.1.2.1 ≠ 0 := by
        rw [← hqp]; exact (cone_nonzero_xy q.1 q.2).resolve_left hx
      have hpz : p.1.1.2.2 = 0 := by
        have hcone := strictTransform_on_cone p
        rw [hpx, zero_mul] at hcone
        exact mul_self_eq_zero.mp hcone.symm
      have hv0 : v.1.1 = 0 := by
        have : p.1.1.2.1 * v.1.1 = 0 := by rw [← hxy, hpx, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hpy
      have hv2 : v.1.2.2 = 0 := by
        have : p.1.1.2.1 * v.1.2.2 = 0 := by rw [hyz, hpz, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hpy
      have hv1 : v.1.2.1 ≠ 0 := by
        rcases v.2 with h | h | h
        · exact absurd hv0 h
        · exact h
        · exact absurd hv2 h
      show Quot.mk p2Rel ⟨((q.1.1.2.2 / q.1.1.2.1) * (q.1.1.2.2 / q.1.1.2.1), 1,
            q.1.1.2.2 / q.1.1.2.1), Or.inr (Or.inl one_ne_zero)⟩ = p.1.2
      rw [← hq2, hqp, hpz, zero_div, mul_zero]
      apply Quot.sound
      refine ⟨v.1.2.1⁻¹, inv_ne_zero hv1, ?_, ?_, ?_⟩
      · rw [hv0, mul_zero]
      · exact (inv_mul_cancel₀ hv1).symm
      · rw [hv2, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_443768.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨hy, hx, _⟩
      have hz : p.1.2.2 = 0 := mul_self_eq_zero.mp (by rw [← p.2, hx, zero_mul])
      apply Subtype.ext
      exact Prod.ext hx (Prod.ext hy hz)
    · rintro rfl
      refine ⟨rfl, rfl, ?_⟩
      show -(2 * (0 : K)) = 0
      rw [mul_zero, neg_zero]
  · exact strictTransform_on_cone
  · refine ⟨toBundle, fromBundle, fromBundle_toBundle, toBundle_fromBundle, ?_, ?_,
      isZeroSection_toBundle_iff⟩
    · intro x t; rfl
    · intro y s; rfl
  · refine ⟨toP1, fromP1, fromP1_toP1, toP1_fromP1, ?_⟩
    intro a b h
    exact ⟨veronese_nonzero h, rfl⟩
  · exact ⟨liftOffOrigin, liftOffOrigin_proj, liftOffOrigin_unique⟩
  · intro t ht
    rw [mul_neg]
    congr 1
    calc t * t * (t⁻¹ * t⁻¹)
        = (t * t⁻¹) * (t * t⁻¹) := mul_sq_eq_sq_mul t t⁻¹
      _ = 1 := by rw [mul_inv_cancel₀ ht, one_mul]
  · intro a b h
    refine ⟨veronese_nonzero h, fun lam => ?_⟩
    refine ⟨⟨(a * a, b * b, a * b), veronese_nonzero h⟩, rfl, ?_, ?_, ?_, ?_⟩
    · rw [mul_assoc lam (a * a) (b * b), mul_assoc lam (b * b) (a * a), mul_comm (a * a) (b * b)]
    · rw [mul_assoc lam (a * a) (a * b), mul_assoc lam (a * b) (a * a), mul_comm (a * a) (a * b)]
    · rw [mul_assoc lam (b * b) (a * b), mul_assoc lam (a * b) (b * b), mul_comm (b * b) (a * b)]
    · exact mul_sq_eq_sq_mul a b
