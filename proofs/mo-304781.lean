import OMAStatements.S_mo_304781

namespace OMA.P_mo_304781

open OMA.S_mo_304781

private theorem add_div_eq {F : Type} [Field F] (x y z : F) : (x + y) / z = x / z + y / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem sub_div_eq {F : Type} [Field F] (x y z : F) : (x - y) / z = x / z - y / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

/-! ### 1. Fricke-Markov locus and strict hyperbolic trace bound -/

private theorem sq_over_pair {F : Type} [Field F] (s u v w : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (s / (v * w)) * (s / (v * w)) =
      (s * s * (u * u)) / ((u * v * w) * (u * v * w)) := by
  have huvw : u * v * w ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) hw
  have hvw : v * w ≠ 0 := mul_ne_zero hv hw
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hvw hvw) (mul_ne_zero huvw huvw)]
  have h1 : (u * v * w) * (u * v * w) = (v * w) * (v * w) * (u * u) := by
    rw [mul_assoc u v w, mul_assoc u (v * w), mul_left_comm (v * w) u (v * w),
      ← mul_assoc u u, mul_comm (u * u)]
  rw [h1, ← mul_assoc (s * s), mul_right_comm (s * s) ((v * w) * (v * w)) (u * u)]

private theorem fricke_of_lambda {F : Type} [Field F] (L : LambdaTriple F)
    (ha : L.a ≠ 0) (hb : L.b ≠ 0) (hc : L.c ≠ 0) :
    frickePoly (lambdaToTrace L) = 0 := by
  unfold frickePoly lambdaToTrace
  dsimp only
  set s := L.a * L.a + L.b * L.b + L.c * L.c
  have hx := sq_over_pair s L.a L.b L.c ha hb hc
  have hy : (s / (L.c * L.a)) * (s / (L.c * L.a)) =
      (s * s * (L.b * L.b)) / ((L.a * L.b * L.c) * (L.a * L.b * L.c)) := by
    have h := sq_over_pair s L.b L.c L.a hb hc ha
    have hcyc : L.b * L.c * L.a = L.a * L.b * L.c := by
      rw [mul_comm (L.b * L.c) L.a, ← mul_assoc]
    rwa [hcyc] at h
  have hz : (s / (L.a * L.b)) * (s / (L.a * L.b)) =
      (s * s * (L.c * L.c)) / ((L.a * L.b * L.c) * (L.a * L.b * L.c)) := by
    have h := sq_over_pair s L.c L.a L.b hc ha hb
    have hcyc : L.c * L.a * L.b = L.a * L.b * L.c := by
      rw [mul_assoc L.c, mul_comm L.c (L.a * L.b)]
    rwa [hcyc] at h
  have hxyz : (s / (L.b * L.c)) * (s / (L.c * L.a)) * (s / (L.a * L.b)) =
      (s * s * s) / ((L.a * L.b * L.c) * (L.a * L.b * L.c)) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1
    have h1 : L.b * L.c * (L.c * L.a) * (L.a * L.b) = (L.a * L.b * L.c) * (L.a * L.b * L.c) := by
      rw [mul_comm L.c L.a, ← mul_assoc (L.b * L.c) L.a L.c, mul_comm (L.b * L.c) L.a,
        ← mul_assoc L.a L.b L.c, mul_assoc (L.a * L.b * L.c) L.c (L.a * L.b),
        mul_comm L.c (L.a * L.b)]
    exact h1
  rw [hx, hy, hz, hxyz, ← add_div_eq, ← add_div_eq, ← sub_div_eq]
  have hnum : s * s * (L.a * L.a) + s * s * (L.b * L.b) + s * s * (L.c * L.c) - s * s * s = 0 := by
    rw [← mul_add, ← mul_add, sub_self]
  rw [hnum, zero_div]

private theorem rat_sq_nonneg (x : ℚ) : 0 ≤ x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx hx
  · have h := mul_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)
    rwa [neg_mul_neg] at h

private theorem rat_mul_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  lt_of_le_of_ne (mul_nonneg (le_of_lt hx) (le_of_lt hy))
    (Ne.symm (mul_ne_zero (ne_of_gt hx) (ne_of_gt hy)))

private theorem rat_trace_gt_two (u v w : ℚ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    2 < (u * u + v * v + w * w) / (v * w) := by
  have hvw : 0 < v * w := rat_mul_pos hv hw
  have hvw_ne : v * w ≠ 0 := ne_of_gt hvw
  have hdiff : (u * u + v * v + w * w) - 2 * (v * w) = u * u + (v - w) * (v - w) := by
    rw [two_mul, sub_mul, mul_sub, mul_sub, mul_comm w v]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [add_comm (w * w) (-(v * w) + -(v * w)), ← add_assoc (-(v * w)) (-(v * w)) (w * w),
      add_assoc (-(v * w))]
  have hpos : 0 < ((u * u + v * v + w * w) - 2 * (v * w)) * (v * w)⁻¹ := by
    rw [hdiff]
    have hinv : 0 < (v * w)⁻¹ := by
      rcases lt_trichotomy (0 : ℚ) (v * w)⁻¹ with h | h | h
      · exact h
      · exfalso
        have h1 : (v * w) * (v * w)⁻¹ = 1 := mul_inv_cancel₀ hvw_ne
        rw [← h, mul_zero] at h1
        exact (by decide : (0 : ℚ) ≠ 1) h1
      · exfalso
        have hneg : 0 < -(v * w)⁻¹ := neg_pos.mpr h
        have h1 : 0 < (v * w) * (-(v * w)⁻¹) := rat_mul_pos hvw hneg
        rw [mul_neg, mul_inv_cancel₀ hvw_ne] at h1
        exact (by decide : ¬((0 : ℚ) < -1)) h1
    exact rat_mul_pos (add_pos_of_pos_of_nonneg (rat_mul_pos hu hu) (rat_sq_nonneg (v - w))) hinv
  have hrew : ((u * u + v * v + w * w) - 2 * (v * w)) * (v * w)⁻¹ =
      (u * u + v * v + w * w) / (v * w) - 2 := by
    rw [sub_mul, ← div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hvw_ne, mul_one]
  rw [hrew] at hpos
  exact sub_pos.mp hpos

private theorem trace_gt_two (L : LambdaTriple ℚ) (ha : 0 < L.a) (hb : 0 < L.b) (hc : 0 < L.c) :
    2 < (lambdaToTrace L).x ∧ 2 < (lambdaToTrace L).y ∧ 2 < (lambdaToTrace L).z := by
  unfold lambdaToTrace
  dsimp only
  refine ⟨rat_trace_gt_two L.a L.b L.c ha hb hc, ?_, ?_⟩
  · have h := rat_trace_gt_two L.b L.c L.a hb hc ha
    have hsum : L.b * L.b + L.c * L.c + L.a * L.a = L.a * L.a + L.b * L.b + L.c * L.c := by
      rw [add_comm (L.b * L.b + L.c * L.c) (L.a * L.a), ← add_assoc]
    rwa [hsum] at h
  · have h := rat_trace_gt_two L.c L.a L.b hc ha hb
    have hsum : L.c * L.c + L.a * L.a + L.b * L.b = L.a * L.a + L.b * L.b + L.c * L.c := by
      rw [add_assoc (L.c * L.c), add_comm (L.c * L.c)]
    rwa [hsum] at h

/-! ### 2. Equivariance between cluster A-mutation and pants-geodesic exchange -/

private theorem trace_ext {F : Type} {T₁ T₂ : TraceTriple F}
    (hx : T₁.x = T₂.x) (hy : T₁.y = T₂.y) (hz : T₁.z = T₂.z) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only at hx hy hz; subst hx; subst hy; subst hz; rfl

private theorem lambda_ext {F : Type} {L₁ L₂ : LambdaTriple F}
    (ha : L₁.a = L₂.a) (hb : L₁.b = L₂.b) (hc : L₁.c = L₂.c) : L₁ = L₂ := by
  cases L₁; cases L₂; simp only at ha hb hc; subst ha; subst hb; subst hc; rfl

private theorem cluster_pants_equivariance {F : Type} [Field F] (L : LambdaTriple F)
    (ha : L.a ≠ 0) (hb : L.b ≠ 0) (hc : L.c ≠ 0)
    (hp : L.b * L.b + L.c * L.c ≠ 0)
    (hs : L.a * L.a + L.b * L.b + L.c * L.c ≠ 0) :
    lambdaToTrace (mutateA1 L) = mutateT1 (lambdaToTrace L) ∧
    (lambdaToTrace L).x * (mutateT1 (lambdaToTrace L)).x =
      (lambdaToTrace L).y * (lambdaToTrace L).y + (lambdaToTrace L).z * (lambdaToTrace L).z ∧
    (lambdaToTrace L).x + (mutateT1 (lambdaToTrace L)).x =
      (lambdaToTrace L).y * (lambdaToTrace L).z ∧
    mutateA1 (mutateA1 L) = L ∧
    mutateT1 (mutateT1 (lambdaToTrace L)) = lambdaToTrace L := by
  set p := L.b * L.b + L.c * L.c
  set s := L.a * L.a + L.b * L.b + L.c * L.c
  have ha2 : L.a * L.a ≠ 0 := mul_ne_zero ha ha
  have hbc : L.b * L.c ≠ 0 := mul_ne_zero hb hc
  have hca : L.c * L.a ≠ 0 := mul_ne_zero hc ha
  have hab : L.a * L.b ≠ 0 := mul_ne_zero ha hb
  have hxne : (lambdaToTrace L).x ≠ 0 := div_ne_zero hs hbc
  have hs' : (p / L.a) * (p / L.a) + L.b * L.b + L.c * L.c = (p * s) / (L.a * L.a) := by
    have hp' : L.b * L.b + L.c * L.c = (p * (L.a * L.a)) / (L.a * L.a) := (mul_div_cancel_right₀ p ha2).symm
    rw [div_mul_div_comm, add_assoc, hp', ← add_div_eq]
    congr 1
    rw [← mul_add, add_comm p (L.a * L.a), ← add_assoc]
  have hyz_sum : (s / (L.c * L.a)) * (s / (L.c * L.a)) + (s / (L.a * L.b)) * (s / (L.a * L.b)) =
      (s * s * p) / ((L.a * L.a) * (L.b * L.b) * (L.c * L.c)) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    have h1 : (s * s) / ((L.c * L.a) * (L.c * L.a)) =
        (s * s * (L.b * L.b)) / ((L.a * L.a) * (L.b * L.b) * (L.c * L.c)) := by
      have hden : (L.a * L.a) * (L.b * L.b) * (L.c * L.c) = ((L.c * L.a) * (L.c * L.a)) * (L.b * L.b) := by
        rw [mul_assoc L.c L.a (L.c * L.a), mul_left_comm L.a L.c L.a, ← mul_assoc L.c L.c (L.a * L.a),
          mul_comm (L.c * L.c) (L.a * L.a), mul_right_comm (L.a * L.a) (L.c * L.c) (L.b * L.b)]
      rw [hden, mul_div_mul_right _ _ (mul_ne_zero hb hb)]
    have h2 : (s * s) / ((L.a * L.b) * (L.a * L.b)) =
        (s * s * (L.c * L.c)) / ((L.a * L.a) * (L.b * L.b) * (L.c * L.c)) := by
      have hden : (L.a * L.a) * (L.b * L.b) * (L.c * L.c) = ((L.a * L.b) * (L.a * L.b)) * (L.c * L.c) := by
        congr 1
        rw [mul_assoc L.a L.b, mul_left_comm L.b L.a, ← mul_assoc L.a L.a]
      rw [hden, mul_div_mul_right _ _ (mul_ne_zero hc hc)]
    rw [h1, h2, ← add_div_eq, ← mul_add]
  have heq : lambdaToTrace (mutateA1 L) = mutateT1 (lambdaToTrace L) := by
    apply trace_ext
    · unfold lambdaToTrace mutateA1 mutateT1
      dsimp only
      rw [hs', hyz_sum, div_div, div_div_div_eq,
        div_eq_div_iff (mul_ne_zero ha2 hbc) (mul_ne_zero (mul_ne_zero (mul_ne_zero ha2 (mul_ne_zero hb hb)) (mul_ne_zero hc hc)) hs)]
      have hden : (L.a * L.a) * (L.b * L.b) * (L.c * L.c) = (L.a * L.a) * (L.b * L.c) * (L.b * L.c) := by
        rw [mul_assoc (L.a * L.a), mul_assoc (L.a * L.a), mul_assoc L.b L.c, mul_left_comm L.c L.b,
          ← mul_assoc L.b L.b]
      rw [hden]
      have h1 : ∀ A B C D : F, A * B * (C * D * B) = B * B * A * D * C := by
        intro A B C D
        rw [mul_right_comm C D B, ← mul_assoc (A * B), mul_comm C B, ← mul_assoc (A * B) B C,
          mul_comm A B, mul_right_comm B A B, mul_right_comm (B * B * A) C D]
      exact h1 p s (L.a * L.a * (L.b * L.c)) (L.b * L.c)
    · unfold lambdaToTrace mutateA1 mutateT1
      dsimp only
      rw [hs', mul_div_assoc', div_div_div_eq,
        div_eq_div_iff (mul_ne_zero ha2 (mul_ne_zero hc hp)) hca]
      rw [mul_comm p s, mul_assoc s p, mul_assoc s (p * L.a), mul_assoc p L.a (L.c * L.a),
        mul_left_comm L.a L.c L.a, mul_comm p (L.c * (L.a * L.a)), mul_comm L.c (L.a * L.a),
        mul_assoc (L.a * L.a) L.c p]
    · unfold lambdaToTrace mutateA1 mutateT1
      dsimp only
      rw [hs', div_mul_eq_mul_div, div_div_div_eq,
        div_eq_div_iff (mul_ne_zero ha2 (mul_ne_zero hp hb)) hab]
      have hcomm : p * s * L.a * (L.a * L.b) = s * (L.a * L.a * (p * L.b)) := by
        rw [mul_assoc (p * s) L.a, ← mul_assoc L.a L.a L.b, mul_comm p s,
          mul_assoc s p, mul_left_comm p (L.a * L.a) L.b]
      exact hcomm
  have hmul : (lambdaToTrace L).x * (mutateT1 (lambdaToTrace L)).x =
      (lambdaToTrace L).y * (lambdaToTrace L).y + (lambdaToTrace L).z * (lambdaToTrace L).z := by
    unfold mutateT1
    dsimp only
    exact mul_div_cancel₀ _ hxne
  have hadd : (lambdaToTrace L).x + (mutateT1 (lambdaToTrace L)).x =
      (lambdaToTrace L).y * (lambdaToTrace L).z := by
    have hf := fricke_of_lambda L ha hb hc
    unfold frickePoly at hf
    have hsum : (lambdaToTrace L).x * ((lambdaToTrace L).x + (mutateT1 (lambdaToTrace L)).x) =
        (lambdaToTrace L).x * ((lambdaToTrace L).y * (lambdaToTrace L).z) := by
      rw [mul_add, hmul, ← add_assoc, ← mul_assoc]
      exact sub_eq_zero.mp hf
    exact mul_left_cancel₀ hxne hsum
  have hinvA : mutateA1 (mutateA1 L) = L := by
    apply lambda_ext
    · unfold mutateA1
      dsimp only
      exact div_div_eq_mul_div p p L.a ▸ (by rw [mul_comm, mul_div_cancel_right₀ L.a hp])
    · rfl
    · rfl
  have hinvT : mutateT1 (mutateT1 (lambdaToTrace L)) = lambdaToTrace L := by
    apply trace_ext
    · unfold mutateT1
      dsimp only
      have hyz_ne : (lambdaToTrace L).y * (lambdaToTrace L).y +
          (lambdaToTrace L).z * (lambdaToTrace L).z ≠ 0 := by
        unfold lambdaToTrace
        dsimp only
        rw [hyz_sum]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hs hs) hp)
          (mul_ne_zero (mul_ne_zero ha2 (mul_ne_zero hb hb)) (mul_ne_zero hc hc))
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hyz_ne]
    · rfl
    · rfl
  exact ⟨heq, hmul, hadd, hinvA, hinvT⟩

/-! ### 3. Shear coordinates to hyperbolic geodesic traces -/

private theorem shear_trace_id {F : Type} [Field F] (u v w : F)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    (u * u + v * v + w * w) / (v * w) =
      v / w + (v / w)⁻¹ + (v / w)⁻¹ * ((w / u) * (w / u))⁻¹ := by
  rw [inv_div, mul_inv, inv_div, div_mul_div_comm, div_mul_div_comm]
  have h1 : v / w = (v * v) / (v * w) := by
    rw [mul_div_mul_left v w hv]
  have h2 : w / v = (w * w) / (v * w) := by
    rw [mul_comm v w, mul_div_mul_left w v hw]
  have h3 : (w * (u * u)) / (v * (w * w)) = (u * u) / (v * w) := by
    rw [mul_left_comm v w w, mul_div_mul_left (u * u) (v * w) hw]
  rw [h1, h2, h3, ← add_div_eq, ← add_div_eq, add_comm (v * v + w * w) (u * u), ← add_assoc]

private theorem shear_to_trace {F : Type} [Field F] (L : LambdaTriple F)
    (ha : L.a ≠ 0) (hb : L.b ≠ 0) (hc : L.c ≠ 0) :
    let s := shearFromLambda L
    s.1 * s.2.1 * s.2.2 = 1 ∧
    (lambdaToTrace L).x = s.1 + s.1⁻¹ + s.1⁻¹ * (s.2.1 * s.2.1)⁻¹ ∧
    (lambdaToTrace L).y = s.2.1 + s.2.1⁻¹ + s.2.1⁻¹ * (s.2.2 * s.2.2)⁻¹ ∧
    (lambdaToTrace L).z = s.2.2 + s.2.2⁻¹ + s.2.2⁻¹ * (s.1 * s.1)⁻¹ := by
  dsimp only [shearFromLambda, lambdaToTrace]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_div_comm, div_mul_div_comm]
    have hnum : L.b * L.c * L.a = L.c * L.a * L.b := by
      rw [mul_assoc L.b, mul_comm L.b]
    rw [hnum, div_self (mul_ne_zero (mul_ne_zero hc ha) hb)]
  · exact shear_trace_id L.a L.b L.c hb hc
  · have h := shear_trace_id L.b L.c L.a hc ha
    have hsum : L.b * L.b + L.c * L.c + L.a * L.a = L.a * L.a + L.b * L.b + L.c * L.c := by
      rw [add_comm (L.b * L.b + L.c * L.c) (L.a * L.a), ← add_assoc]
    rwa [hsum] at h
  · have h := shear_trace_id L.c L.a L.b ha hb
    have hsum : L.c * L.c + L.a * L.a + L.b * L.b = L.a * L.a + L.b * L.b + L.c * L.c := by
      rw [add_assoc (L.c * L.c), add_comm (L.c * L.c)]
    rwa [hsum] at h

/-! ### 4. Fenchel-Nielsen Dehn twist as transverse cluster exchange -/

private theorem dehnTwist_preserves_fricke {F : Type} [Field F] (T : TraceTriple F)
    (hf : frickePoly T = 0) :
    frickePoly (dehnTwist1 T) = 0 ∧
    (T.y ≠ 0 → dehnTwist1 T = ⟨T.x, T.z, (T.x * T.x + T.z * T.z) / T.y⟩) := by
  constructor
  · unfold frickePoly dehnTwist1
    dsimp only
    unfold frickePoly at hf
    have hid :
        T.x * T.x + T.z * T.z + (T.x * T.z - T.y) * (T.x * T.z - T.y) -
          T.x * T.z * (T.x * T.z - T.y) =
        T.x * T.x + T.y * T.y + T.z * T.z - T.x * T.y * T.z := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm T.y (T.x * T.z), mul_right_comm T.x T.z T.y]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      have hcancel : ∀ A B C D E : F,
          A + (B + (C + (-D + (-D + (E + (-C + D)))))) = A + (E + (B + -D)) := by
        intro A B C D E
        rw [add_left_comm E (-C), add_left_comm (-D) (-C), add_left_comm (-D) (-C),
          ← add_assoc C (-C), add_neg_cancel, zero_add]
        rw [add_comm E D, ← add_assoc (-D) D E, neg_add_cancel, zero_add]
        rw [add_comm (-D) E, add_left_comm B E]
      exact hcancel (T.x * T.x) (T.z * T.z) (T.x * T.z * (T.x * T.z)) (T.x * T.y * T.z) (T.y * T.y)
    rw [hid, hf]
  · intro hy
    apply trace_ext
    · rfl
    · rfl
    unfold dehnTwist1
    dsimp only
    rw [eq_div_iff hy]
    unfold frickePoly at hf
    have h := sub_eq_zero.mp hf
    rw [sub_mul, mul_right_comm T.x T.z T.y]
    have hrear : T.x * T.y * T.z - T.y * T.y = T.x * T.x + T.z * T.z := by
      rw [← h, add_comm (T.x * T.x) (T.y * T.y), add_assoc (T.y * T.y), add_comm (T.y * T.y),
        add_sub_cancel_right]
    exact hrear

/-! ### 5. Three-step Markov cluster Laurent phenomenon -/

private theorem laurent_three_step {F : Type} [Field F] (L : LambdaTriple F)
    (ha : L.a ≠ 0) (hb : L.b ≠ 0)
    (hp : L.b * L.b + L.c * L.c ≠ 0) :
    let L3 := mutateA1 (mutateA2 (mutateA1 L))
    L3.a * (L.a * L.a * L.a * (L.b * L.b)) =
      (L.b * L.b + L.c * L.c) * (L.b * L.b + L.c * L.c) * (L.b * L.b + L.c * L.c) +
      2 * (L.a * L.a) * (L.c * L.c) * (L.b * L.b + L.c * L.c) +
      (L.a * L.a) * (L.a * L.a) * (L.c * L.c) := by
  dsimp only [mutateA1, mutateA2]
  set p := L.b * L.b + L.c * L.c
  set a2 := L.a * L.a
  set b2 := L.b * L.b
  set c2 := L.c * L.c
  have ha2 : a2 ≠ 0 := mul_ne_zero ha ha
  have hb2 : b2 ≠ 0 := mul_ne_zero hb hb
  have hb2_eq : ((p / L.a) * (p / L.a) + c2) / L.b = (p * p + a2 * c2) / (a2 * L.b) := by
    have h1 : (p / L.a) * (p / L.a) + c2 = (p * p + a2 * c2) / a2 := by
      rw [div_mul_div_comm, add_div_eq, mul_div_cancel_left₀ c2 ha2]
    rw [h1, div_div]
  rw [hb2_eq, div_mul_div_comm]
  have hpoly : ∀ (q u v w : F), q = v + w →
      (q * q + u * w) * (q * q + u * w) + u * u * v * w =
      q * (q * q * q + 2 * u * w * q + u * u * w) := by
    intro q u v w hq
    rw [add_mul, mul_add, mul_add, two_mul, add_mul, add_mul, mul_add, mul_add]
    have ht1 : q * q * (q * q) = q * (q * q * q) := by rw [mul_assoc q q q, mul_assoc q q (q * q)]
    have ht2 : q * q * (u * w) + u * w * (q * q) = q * (u * w * q) + q * (u * w * q) := by
      rw [mul_comm (q * q) (u * w), ← mul_assoc q (u * w) q, mul_comm q (u * w), mul_assoc (u * w) q q]
    have ht3 : u * w * (u * w) + u * u * v * w = q * (u * u * w) := by
      have k1 : u * w * (u * w) = w * (u * u * w) := by
        rw [mul_comm u w, mul_assoc w u (w * u), mul_comm w u, ← mul_assoc u u w]
      have k2 : u * u * v * w = v * (u * u * w) := by
        rw [mul_right_comm (u * u) v w, mul_comm (u * u * w) v]
      rw [k1, k2, ← add_mul, add_comm w v, ← hq]
    rw [ht1, add_assoc (q * (q * q * q)), ← add_assoc (q * q * (u * w)), ht2,
      ← add_assoc (q * (q * q * q)),
      add_assoc (q * (q * q * q) + (q * (u * w * q) + q * (u * w * q))),
      ht3, ← mul_add q (u * w * q) (u * w * q)]
  have hnum_eq :
      (p * p + a2 * c2) * (p * p + a2 * c2) / ((a2 * L.b) * (a2 * L.b)) + c2 =
      (p * (p * p * p + 2 * a2 * c2 * p + a2 * a2 * c2)) / (a2 * a2 * b2) := by
    have hden : (a2 * L.b) * (a2 * L.b) = a2 * a2 * b2 := by
      rw [mul_assoc a2 L.b, mul_left_comm L.b a2, ← mul_assoc a2 a2]
    rw [hden, ← hpoly p a2 b2 c2 rfl, add_div_eq,
      mul_div_cancel_left₀ c2 (mul_ne_zero (mul_ne_zero ha2 ha2) hb2)]
  rw [hnum_eq]
  rw [div_div_div_eq, mul_assoc, div_mul_eq_mul_div]
  have htop : p * ((p * p * p + 2 * a2 * c2 * p + a2 * a2 * c2) * L.a) * (a2 * L.a * b2) =
      (p * p * p + 2 * a2 * c2 * p + a2 * a2 * c2) * (a2 * a2 * b2 * p) := by
    set Q := p * p * p + 2 * a2 * c2 * p + a2 * a2 * c2
    have ha4 : L.a * (a2 * L.a * b2) = a2 * a2 * b2 := by
      rw [← mul_assoc L.a (a2 * L.a) b2, mul_left_comm L.a a2 L.a]
    rw [← mul_assoc p Q L.a, mul_assoc (p * Q) L.a, ha4, mul_comm p Q,
      mul_assoc Q p, mul_comm p (a2 * a2 * b2)]
  rw [htop, mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha2 ha2) hb2) hp)]

end OMA.P_mo_304781

theorem OMA.solution : type_of% @OMA.S_mo_304781.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ L ha hb hc
    exact OMA.P_mo_304781.fricke_of_lambda L ha hb hc
  · exact OMA.P_mo_304781.trace_gt_two
  · intro F _ L ha hb hc hp hs
    exact OMA.P_mo_304781.cluster_pants_equivariance L ha hb hc hp hs
  · intro F _ L ha hb hc
    exact OMA.P_mo_304781.shear_to_trace L ha hb hc
  · intro F _ T hf
    exact OMA.P_mo_304781.dehnTwist_preserves_fricke T hf
  · intro F _ L ha hb hp
    exact OMA.P_mo_304781.laurent_three_step L ha hb hp
