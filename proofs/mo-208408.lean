import OMAStatements.S_mo_208408

namespace OMA.P_mo_208408

open OMA.S_mo_208408

noncomputable section

private lemma deg_ne_bot_iff {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x : L} : C.deg x ≠ ⊥ ↔ x ≠ 0 := by
  rw [ne_eq, C.deg_eq_bot_iff]

private lemma deg_sub_le {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (x y : L) : C.deg (x - y) ≤ max (C.deg x) (C.deg y) := by
  rw [sub_eq_add_neg, ← C.deg_neg y]
  exact C.deg_add_le x (-y)

private lemma deg_add_eq_right {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x y : L} (h : C.deg x < C.deg y) :
    C.deg (x + y) = C.deg y := by
  apply le_antisymm
  · exact le_trans (C.deg_add_le x y) (max_le h.le le_rfl)
  · by_contra hlt
    push Not at hlt
    have hy : y = (x + y) + (-x) := by ring
    have hle : C.deg y ≤ max (C.deg (x + y)) (C.deg (-x)) := by
      conv_lhs => rw [hy]
      exact C.deg_add_le (x + y) (-x)
    rw [C.deg_neg] at hle
    exact not_lt_of_ge hle (max_lt hlt h)

private lemma deg_add_eq_left {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x y : L} (h : C.deg y < C.deg x) :
    C.deg (x + y) = C.deg x := by
  rw [add_comm]
  exact deg_add_eq_right C h

private lemma deg_sub_eq_left {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x y : L} (h : C.deg y < C.deg x) :
    C.deg (x - y) = C.deg x := by
  rw [sub_eq_add_neg]
  apply deg_add_eq_left C
  rwa [C.deg_neg]

private lemma deg_embed_ne_zero {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {p : Polynomial K} (hp : p ≠ 0) :
    C.deg (C.embed p) = ((p.natDegree : ℤ) : WithBot ℤ) := by
  rw [C.deg_embed, Polynomial.degree_eq_natDegree hp]
  rfl

private lemma embed_eq_zero_iff {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {p : Polynomial K} :
    C.embed p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have h1 := deg_embed_ne_zero C hp
    rw [h, C.deg_zero] at h1
    exact WithBot.bot_ne_coe h1
  · intro h
    rw [h, map_zero]

private lemma embed_injective {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {p q : Polynomial K} (h : C.embed p = C.embed q) : p = q := by
  have h0 : C.embed (p - q) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((embed_eq_zero_iff C).mp h0)

private lemma deg_C {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {c : K} (hc : c ≠ 0) :
    C.deg (C.embed (Polynomial.C c)) = (0 : WithBot ℤ) := by
  have hp : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
  rw [deg_embed_ne_zero C hp, Polynomial.natDegree_C]
  rfl

private lemma deg_one {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) : C.deg 1 = (0 : WithBot ℤ) := by
  have h := deg_C C (one_ne_zero : (1 : K) ≠ 0)
  simpa using h

private lemma deg_two {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (h2 : (2 : K) ≠ 0) :
    C.deg (C.embed (2 : Polynomial K)) = (0 : WithBot ℤ) := by
  rw [← map_ofNat Polynomial.C 2]
  exact deg_C C h2

private lemma deg_div_add {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (x : L) {y : L} (hy : y ≠ 0) :
    C.deg (x / y) + C.deg y = C.deg x := by
  rw [← C.deg_mul, div_mul_cancel₀ _ hy]

private lemma deg_div_lt_zero {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x y : L} (hy : y ≠ 0) (h : C.deg x < C.deg y) :
    C.deg (x / y) < (0 : WithBot ℤ) := by
  have hyb : C.deg y ≠ ⊥ := (deg_ne_bot_iff C).mpr hy
  cases hdy : C.deg y with
  | bot => exact absurd hdy hyb
  | coe n =>
      cases hdx : C.deg x with
      | bot =>
          have hx0 : x = 0 := (C.deg_eq_bot_iff x).mp hdx
          rw [hx0, zero_div, C.deg_zero]
          exact WithBot.bot_lt_coe 0
      | coe m =>
          have hmn : m < n := by
            rw [hdx, hdy] at h
            exact WithBot.coe_lt_coe.mp h
          have hx0 : x ≠ 0 := (deg_ne_bot_iff C).mp (by rw [hdx]; exact WithBot.coe_ne_bot)
          have hq0 : x / y ≠ 0 := div_ne_zero hx0 hy
          cases hdq : C.deg (x / y) with
          | bot => exact absurd hdq ((deg_ne_bot_iff C).mpr hq0)
          | coe k =>
              have hsum := deg_div_add C x hy
              rw [hdq, hdy, hdx] at hsum
              have hkn : k + n = m := WithBot.coe_inj.mp hsum
              have hk0 : k < 0 := by omega
              exact WithBot.coe_lt_coe.mpr hk0

private lemma deg_inv_ge_one {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x : L} (hx0 : x ≠ 0) (hx : C.deg x < (0 : WithBot ℤ)) :
    (1 : WithBot ℤ) ≤ C.deg x⁻¹ := by
  cases hdx : C.deg x with
  | bot => exact absurd hdx ((deg_ne_bot_iff C).mpr hx0)
  | coe m =>
      have hm : m < 0 := by
        rw [hdx] at hx
        exact WithBot.coe_lt_coe.mp hx
      cases hdi : C.deg x⁻¹ with
      | bot => exact absurd hdi ((deg_ne_bot_iff C).mpr (inv_ne_zero hx0))
      | coe k =>
          have hmul : C.deg (x⁻¹ * x) = (0 : WithBot ℤ) := by
            rw [inv_mul_cancel₀ hx0, deg_one]
          rw [C.deg_mul, hdi, hdx] at hmul
          have hkm : k + m = 0 := WithBot.coe_inj.mp hmul
          have hk1 : (1 : ℤ) ≤ k := by omega
          exact WithBot.coe_le_coe.mpr hk1

private lemma floor_unique {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x : L} {q : Polynomial K}
    (h : C.deg (x - C.embed q) < (0 : WithBot ℤ)) : C.floor x = q := by
  by_contra hne
  have hsub : C.floor x - q ≠ 0 := sub_ne_zero.mpr hne
  have hge : (0 : WithBot ℤ) ≤ C.deg (C.embed (C.floor x - q)) := by
    rw [deg_embed_ne_zero C hsub]
    exact WithBot.coe_le_coe.mpr (Int.natCast_nonneg _)
  have heq : C.embed (C.floor x - q) = (x - C.embed q) - (x - C.embed (C.floor x)) := by
    rw [map_sub]; ring
  have hlt : C.deg (C.embed (C.floor x - q)) < (0 : WithBot ℤ) := by
    rw [heq]
    exact lt_of_le_of_lt (deg_sub_le C _ _) (max_lt h (C.deg_sub_floor x))
  exact not_lt_of_ge hge hlt

private lemma deg_floor_eq {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x : L} (hx : (0 : WithBot ℤ) ≤ C.deg x) :
    C.deg (C.embed (C.floor x)) = C.deg x := by
  have heq : C.embed (C.floor x) = x - (x - C.embed (C.floor x)) := by ring
  rw [heq]
  exact deg_sub_eq_left C (lt_of_lt_of_le (C.deg_sub_floor x) hx)

private lemma deg_embed_lt_iff {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (p q : Polynomial K) :
    C.deg (C.embed p) < C.deg (C.embed q) ↔ p.degree < q.degree := by
  rw [C.deg_embed, C.deg_embed]
  cases hp : p.degree <;> cases hq : q.degree <;> simp

-- Part 1: SL2 action and discriminant invariance

private lemma sl2_mul_act_alg {R : Type} [CommRing R]
    (a b c p1 q1 r1 s1 p2 q2 r2 s2 : R) :
    (a * (p1 * p2 + q1 * r2) ^ 2 + b * (p1 * p2 + q1 * r2) * (r1 * p2 + s1 * r2) +
        c * (r1 * p2 + s1 * r2) ^ 2 =
      (a * p1 ^ 2 + b * p1 * r1 + c * r1 ^ 2) * p2 ^ 2 +
        (2 * a * p1 * q1 + b * (p1 * s1 + q1 * r1) + 2 * c * r1 * s1) * p2 * r2 +
        (a * q1 ^ 2 + b * q1 * s1 + c * s1 ^ 2) * r2 ^ 2) ∧
    (2 * a * (p1 * p2 + q1 * r2) * (p1 * q2 + q1 * s2) +
        b * ((p1 * p2 + q1 * r2) * (r1 * q2 + s1 * s2) + (p1 * q2 + q1 * s2) * (r1 * p2 + s1 * r2)) +
        2 * c * (r1 * p2 + s1 * r2) * (r1 * q2 + s1 * s2) =
      2 * (a * p1 ^ 2 + b * p1 * r1 + c * r1 ^ 2) * p2 * q2 +
        (2 * a * p1 * q1 + b * (p1 * s1 + q1 * r1) + 2 * c * r1 * s1) * (p2 * s2 + q2 * r2) +
        2 * (a * q1 ^ 2 + b * q1 * s1 + c * s1 ^ 2) * r2 * s2) ∧
    (a * (p1 * q2 + q1 * s2) ^ 2 + b * (p1 * q2 + q1 * s2) * (r1 * q2 + s1 * s2) +
        c * (r1 * q2 + s1 * s2) ^ 2 =
      (a * p1 ^ 2 + b * p1 * r1 + c * r1 ^ 2) * q2 ^ 2 +
        (2 * a * p1 * q1 + b * (p1 * s1 + q1 * r1) + 2 * c * r1 * s1) * q2 * s2 +
        (a * q1 ^ 2 + b * q1 * s1 + c * s1 ^ 2) * s2 ^ 2) := by
  refine ⟨by ring, by ring, by ring⟩

private lemma sl2_disc_alg {R : Type} [CommRing R] (a b c p q r s : R) :
    (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) ^ 2 -
      4 * (a * p ^ 2 + b * p * r + c * r ^ 2) *
        (a * q ^ 2 + b * q * s + c * s ^ 2) =
      (p * s - q * r) ^ 2 * (b ^ 2 - 4 * a * c) := by
  ring

private lemma sl2_action_and_disc (K : Type) [Field K] (M₁ M₂ : SL2 K) (f : BinQuadForm K) :
    (SL2.id K).act f = f ∧
    (M₁.mul M₂).act f = M₂.act (M₁.act f) ∧
    (M₁.act f).disc = f.disc := by
  refine ⟨?_, ?_, ?_⟩
  · cases f
    unfold SL2.act SL2.id
    congr 1 <;> ring
  · rcases f with ⟨a, b, c⟩
    rcases M₁ with ⟨p1, q1, r1, s1, _⟩
    rcases M₂ with ⟨p2, q2, r2, s2, _⟩
    dsimp only [SL2.act, SL2.mul]
    rcases sl2_mul_act_alg a b c p1 q1 r1 s1 p2 q2 r2 s2 with ⟨ha, hb, hc⟩
    rw [ha, hb, hc]
  · rcases f with ⟨a, b, c⟩
    rcases M₁ with ⟨p, q, r, s, hdet⟩
    dsimp only [BinQuadForm.disc, SL2.act]
    rw [sl2_disc_alg a b c p q r s, hdet]
    ring

-- Part 2: Reduction symmetry, rho closure, and bijectivity

private lemma reduction_theory (K L : Type) [Field K] [Field L] (hchar : (2 : K) ≠ 0)
    (C : LaurentCompletion K L) (D : Polynomial K) (sqrtD : L)
    (hD : C.embed D = sqrtD ^ 2) (hnsq : ∀ p : Polynomial K, p ^ 2 ≠ D)
    (f : BinQuadForm K) (hf : IsReduced C sqrtD f) :
    f.c ≠ 0 ∧
    C.deg (sqrtD - C.embed f.b) < C.deg (C.embed f.c) ∧
    C.deg (C.embed f.c) < C.deg sqrtD ∧
    (1 : WithBot ℤ) ≤ C.deg (C.embed (rhoQuot C sqrtD f)) ∧
    IsReduced C sqrtD (rho C sqrtD f) ∧
    rhoInv C sqrtD (rho C sqrtD f) = f ∧
    rho C sqrtD (rhoInv C sqrtD f) = f := by
  rcases hf with ⟨hdisc, ha0, hba, haD⟩
  have h20 : (2 : Polynomial K) ≠ 0 := by
    intro h
    have h1 : Polynomial.C (2 : K) = 0 := by rw [map_ofNat]; exact h
    exact hchar (Polynomial.C_eq_zero.mp h1)
  have h2L : C.embed (2 : Polynomial K) ≠ 0 := by
    intro h
    exact h20 ((embed_eq_zero_iff C).mp h)
  have haL : C.embed f.a ≠ 0 := by
    intro h
    exact ha0 ((embed_eq_zero_iff C).mp h)
  have hc0 : f.c ≠ 0 := by
    intro hc
    have hfb : f.disc = f.b ^ 2 := by
      unfold BinQuadForm.disc
      rw [hc]
      ring
    have heq : C.embed (f.b ^ 2) = C.embed D := by
      rw [← hfb, hdisc, hD]
    exact hnsq f.b (embed_injective C heq)
  have hcL : C.embed f.c ≠ 0 := by
    intro h
    exact hc0 ((embed_eq_zero_iff C).mp h)
  have hsqrt0 : sqrtD ≠ 0 := by
    intro hs
    have h0 : C.deg (C.embed f.a) < ⊥ := by
      rw [hs, C.deg_zero] at haD
      exact haD
    exact not_lt_bot h0
  have h2aL : C.embed (2 * f.a) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h2L haL
  have h2cL : C.embed (2 * f.c) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h2L hcL
  have hdeg_plus : C.deg (sqrtD + C.embed f.b) = C.deg sqrtD := by
    have h2s : C.deg (C.embed (2 : Polynomial K) * sqrtD) = C.deg sqrtD := by
      rw [C.deg_mul, deg_two C hchar, zero_add]
    have heq : sqrtD + C.embed f.b = C.embed (2 : Polynomial K) * sqrtD - (sqrtD - C.embed f.b) := by
      have h2eq : C.embed (2 : Polynomial K) = (2 : L) := map_ofNat C.embed 2
      rw [h2eq]
      ring
    rw [heq]
    have hlt : C.deg (sqrtD - C.embed f.b) < C.deg (C.embed (2 : Polynomial K) * sqrtD) := by
      rw [h2s]
      exact lt_trans hba haD
    rw [deg_sub_eq_left C hlt, h2s]
  have hprod : (sqrtD - C.embed f.b) * (sqrtD + C.embed f.b) =
      -(C.embed (2 : Polynomial K) * C.embed (2 : Polynomial K) * C.embed f.a * C.embed f.c) := by
    have hd : C.embed f.b ^ 2 - C.embed (4 * f.a * f.c) = sqrtD ^ 2 := by
      rw [← map_pow, ← map_sub]
      exact hdisc
    have h4 : C.embed (4 * f.a * f.c) =
        C.embed (2 : Polynomial K) * C.embed (2 : Polynomial K) * C.embed f.a * C.embed f.c := by
      have h4p : (4 : Polynomial K) * f.a * f.c = 2 * 2 * f.a * f.c := by ring
      rw [h4p, map_mul, map_mul, map_mul]
    rw [← h4]
    calc
      (sqrtD - C.embed f.b) * (sqrtD + C.embed f.b) = sqrtD ^ 2 - C.embed f.b ^ 2 := by ring
      _ = (C.embed f.b ^ 2 - C.embed (4 * f.a * f.c)) - C.embed f.b ^ 2 := by rw [hd]
      _ = -C.embed (4 * f.a * f.c) := by ring
  have hdeg_eq : C.deg (sqrtD - C.embed f.b) + C.deg sqrtD =
      C.deg (C.embed f.a) + C.deg (C.embed f.c) := by
    have h1 := congrArg C.deg hprod
    rw [C.deg_mul, hdeg_plus, C.deg_neg, C.deg_mul, C.deg_mul, C.deg_mul,
        deg_two C hchar, zero_add, zero_add] at h1
    exact h1
  have hbc : C.deg (sqrtD - C.embed f.b) < C.deg (C.embed f.c) := by
    cases hda : C.deg (C.embed f.a) with
    | bot => exact absurd hda ((deg_ne_bot_iff C).mpr haL)
    | coe da =>
        cases hdc : C.deg (C.embed f.c) with
        | bot => exact absurd hdc ((deg_ne_bot_iff C).mpr hcL)
        | coe dc =>
            cases hdD : C.deg sqrtD with
            | bot => exact absurd hdD ((deg_ne_bot_iff C).mpr hsqrt0)
            | coe dD =>
                cases hdb : C.deg (sqrtD - C.embed f.b) with
                | bot => exact WithBot.bot_lt_coe dc
                | coe db =>
                    rw [hdb, hdD, hda, hdc] at hdeg_eq
                    rw [hda, hdD] at haD
                    have h1 : db + dD = da + dc := WithBot.coe_inj.mp hdeg_eq
                    have h2 : da < dD := WithBot.coe_lt_coe.mp haD
                    exact WithBot.coe_lt_coe.mpr (by omega)
  have hcD : C.deg (C.embed f.c) < C.deg sqrtD := by
    cases hda : C.deg (C.embed f.a) with
    | bot => exact absurd hda ((deg_ne_bot_iff C).mpr haL)
    | coe da =>
        cases hdc : C.deg (C.embed f.c) with
        | bot => exact absurd hdc ((deg_ne_bot_iff C).mpr hcL)
        | coe dc =>
            cases hdD : C.deg sqrtD with
            | bot => exact absurd hdD ((deg_ne_bot_iff C).mpr hsqrt0)
            | coe dD =>
                cases hdb : C.deg (sqrtD - C.embed f.b) with
                | bot =>
                    have h0 : sqrtD = C.embed f.b := sub_eq_zero.mp ((C.deg_eq_bot_iff _).mp hdb)
                    have hsq : f.b ^ 2 = D := embed_injective C (by rw [map_pow, ← h0, hD])
                    exact absurd hsq (hnsq f.b)
                | coe db =>
                    rw [hdb, hdD, hda, hdc] at hdeg_eq
                    rw [hdb, hda] at hba
                    have h1 : db + dD = da + dc := WithBot.coe_inj.mp hdeg_eq
                    have h2 : db < da := WithBot.coe_lt_coe.mp hba
                    exact WithBot.coe_lt_coe.mpr (by omega)
  have hdeg2c : C.deg (C.embed (2 * f.c)) = C.deg (C.embed f.c) := by
    rw [map_mul, C.deg_mul, deg_two C hchar, zero_add]
  have hdeg2a : C.deg (C.embed (2 * f.a)) = C.deg (C.embed f.a) := by
    rw [map_mul, C.deg_mul, deg_two C hchar, zero_add]
  let q := (sqrtD + C.embed f.b) / C.embed (2 * f.c)
  have hdeg_q : (1 : WithBot ℤ) ≤ C.deg q := by
    have hsum : C.deg q + C.deg (C.embed f.c) = C.deg sqrtD := by
      rw [← hdeg2c, deg_div_add C _ h2cL, hdeg_plus]
    cases hdc : C.deg (C.embed f.c) with
    | bot => exact absurd hdc ((deg_ne_bot_iff C).mpr hcL)
    | coe dc =>
        cases hdD : C.deg sqrtD with
        | bot => exact absurd hdD ((deg_ne_bot_iff C).mpr hsqrt0)
        | coe dD =>
            cases hdq : C.deg q with
            | bot =>
                rw [hdq, hdc, hdD] at hsum
                exact absurd hsum WithBot.bot_ne_coe
            | coe dq =>
                rw [hdq, hdc, hdD] at hsum
                rw [hdc, hdD] at hcD
                have h1 : dq + dc = dD := WithBot.coe_inj.mp hsum
                have h2 : dc < dD := WithBot.coe_lt_coe.mp hcD
                exact WithBot.coe_le_coe.mpr (by omega)
  have hdeg_s : (1 : WithBot ℤ) ≤ C.deg (C.embed (rhoQuot C sqrtD f)) := by
    have h0 : (0 : WithBot ℤ) ≤ C.deg q := le_trans (WithBot.coe_le_coe.mpr (by omega)) hdeg_q
    change (1 : WithBot ℤ) ≤ C.deg (C.embed (C.floor q))
    rw [deg_floor_eq C h0]
    exact hdeg_q
  have hred_rho : IsReduced C sqrtD (rho C sqrtD f) := by
    let s := rhoQuot C sqrtD f
    have hdisc_rho : (rho C sqrtD f).disc = f.disc :=
      (sl2_action_and_disc K (SL2.step s) (SL2.id K) f).2.2
    have ha_rho : (rho C sqrtD f).a = f.c := by
      unfold rho SL2.act SL2.step
      ring
    have hb_rho : (rho C sqrtD f).b = -f.b + 2 * f.c * s := by
      unfold rho SL2.act SL2.step
      change 2 * f.a * 0 * (-1) + f.b * (0 * s + (-1) * 1) + 2 * f.c * 1 * s = -f.b + 2 * f.c * s
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdisc_rho, hdisc]
    · rw [ha_rho]; exact hc0
    · rw [ha_rho, hb_rho]
      have hdiff : sqrtD - C.embed (-f.b + 2 * f.c * s) =
          C.embed (2 * f.c) * (q - C.embed (C.floor q)) := by
        rw [map_add, map_neg, map_mul]
        have hqmul : C.embed (2 * f.c) * q = sqrtD + C.embed f.b := mul_div_cancel₀ _ h2cL
        change sqrtD - (-C.embed f.b + C.embed (2 * f.c) * C.embed (C.floor q)) =
          C.embed (2 * f.c) * (q - C.embed (C.floor q))
        rw [mul_sub, hqmul]
        ring
      rw [hdiff, C.deg_mul, hdeg2c]
      have hlt0 : C.deg (q - C.embed (C.floor q)) < (0 : WithBot ℤ) := C.deg_sub_floor q
      cases hdc : C.deg (C.embed f.c) with
      | bot => exact absurd hdc ((deg_ne_bot_iff C).mpr hcL)
      | coe dc =>
          cases hdr : C.deg (q - C.embed (C.floor q)) with
          | bot => exact WithBot.bot_lt_coe dc
          | coe dr =>
              rw [hdr] at hlt0
              have hdr0 : dr < 0 := WithBot.coe_lt_coe.mp hlt0
              rw [← WithBot.coe_add]
              exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [ha_rho]; exact hcD
  have hinv1 : rhoInv C sqrtD (rho C sqrtD f) = f := by
    let s := rhoQuot C sqrtD f
    have ha_rho : (rho C sqrtD f).a = f.c := by
      unfold rho SL2.act SL2.step; ring
    have hb_rho : (rho C sqrtD f).b = -f.b + 2 * f.c * s := by
      unfold rho SL2.act SL2.step
      change 2 * f.a * 0 * (-1) + f.b * (0 * s + (-1) * 1) + 2 * f.c * 1 * s = -f.b + 2 * f.c * s
      ring
    have hq_inv : rhoInvQuot C sqrtD (rho C sqrtD f) = s := by
      unfold rhoInvQuot
      rw [ha_rho, hb_rho]
      apply floor_unique C
      have hdiff : (sqrtD + C.embed (-f.b + 2 * f.c * s)) / C.embed (2 * f.c) - C.embed s =
          (sqrtD - C.embed f.b) / C.embed (2 * f.c) := by
        rw [eq_div_iff h2cL, sub_mul, div_mul_cancel₀ _ h2cL, map_add, map_neg, map_mul]
        ring
      rw [hdiff]
      apply deg_div_lt_zero C h2cL
      rw [hdeg2c]
      exact hbc
    unfold rhoInv
    rw [hq_inv]
    unfold rho
    have hmul : ((SL2.step s).mul (SL2.stepInv s)) = SL2.id K := by
      unfold SL2.mul SL2.step SL2.stepInv SL2.id
      congr 1 <;> ring
    rw [← (sl2_action_and_disc K (SL2.step s) (SL2.stepInv s) f).2.1, hmul,
        (sl2_action_and_disc K (SL2.id K) (SL2.id K) f).1]
  have hinv2 : rho C sqrtD (rhoInv C sqrtD f) = f := by
    let s' := rhoInvQuot C sqrtD f
    have hc_inv : (rhoInv C sqrtD f).c = f.a := by
      unfold rhoInv SL2.act SL2.stepInv; ring
    have hb_inv : (rhoInv C sqrtD f).b = -f.b + 2 * f.a * s' := by
      unfold rhoInv SL2.act SL2.stepInv
      change 2 * f.a * s' * 1 + f.b * (s' * 0 + 1 * (-1)) + 2 * f.c * (-1) * 0 = -f.b + 2 * f.a * s'
      ring
    have hq_fwd : rhoQuot C sqrtD (rhoInv C sqrtD f) = s' := by
      unfold rhoQuot
      rw [hc_inv, hb_inv]
      apply floor_unique C
      have hdiff : (sqrtD + C.embed (-f.b + 2 * f.a * s')) / C.embed (2 * f.a) - C.embed s' =
          (sqrtD - C.embed f.b) / C.embed (2 * f.a) := by
        rw [eq_div_iff h2aL, sub_mul, div_mul_cancel₀ _ h2aL, map_add, map_neg, map_mul]
        ring
      rw [hdiff]
      apply deg_div_lt_zero C h2aL
      rw [hdeg2a]
      exact hba
    unfold rho
    rw [hq_fwd]
    unfold rhoInv
    have hmul : ((SL2.stepInv s').mul (SL2.step s')) = SL2.id K := by
      unfold SL2.mul SL2.step SL2.stepInv SL2.id
      congr 1 <;> ring
    rw [← (sl2_action_and_disc K (SL2.stepInv s') (SL2.step s') f).2.1, hmul,
        (sl2_action_and_disc K (SL2.id K) (SL2.id K) f).1]
  exact ⟨hc0, hbc, hcD, hdeg_s, hred_rho, hinv1, hinv2⟩

-- Part 3: Disproof of even cycle length (cycle of length 1 for D = X^2 - 4)

private lemma odd_cycle_counterexample (K L : Type) [Field K] [Field L] (hchar : (2 : K) ≠ 0)
    (C : LaurentCompletion K L) (sqrtD : L)
    (hD : C.embed (Polynomial.X ^ 2 - 4) = sqrtD ^ 2)
    (happrox : C.deg (sqrtD - C.embed Polynomial.X) < (0 : WithBot ℤ)) :
    (∀ p : Polynomial K, p ^ 2 ≠ Polynomial.X ^ 2 - 4) ∧
    IsReduced C sqrtD ⟨1, Polynomial.X, 1⟩ ∧
    rho C sqrtD ⟨1, Polynomial.X, 1⟩ = ⟨1, Polynomial.X, 1⟩ := by
  have hnsq : ∀ p : Polynomial K, p ^ 2 ≠ Polynomial.X ^ 2 - 4 := by
    intro p hp
    have hdegD : (Polynomial.X ^ 2 - (4 : Polynomial K)).degree = (2 : WithBot ℕ) := by
      have h4 : (4 : Polynomial K) = Polynomial.C (4 : K) := (map_ofNat Polynomial.C 4).symm
      rw [h4]
      exact Polynomial.degree_X_pow_sub_C (by omega : 0 < 2) (4 : K)
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : 2 ≠ 0)] at hp
      have hbot : (Polynomial.X ^ 2 - (4 : Polynomial K)).degree = ⊥ := by
        rw [← hp, Polynomial.degree_zero]
      rw [hdegD] at hbot
      exact WithBot.coe_ne_bot hbot
    have hdegp : p.natDegree = 1 := by
      have h1 : (p ^ 2).natDegree = (Polynomial.X ^ 2 - (4 : Polynomial K)).natDegree :=
        congrArg Polynomial.natDegree hp
      have hnatD : (Polynomial.X ^ 2 - (4 : Polynomial K)).natDegree = 2 :=
        Polynomial.natDegree_eq_of_degree_eq_some hdegD
      rw [Polynomial.natDegree_pow, hnatD] at h1
      omega
    have hp_lin : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdegp)
    set a := p.coeff 1
    set b := p.coeff 0
    have hsq : (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 2 =
        Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * a * b) * Polynomial.X +
        Polynomial.C (b ^ 2) := by
      rw [map_pow, map_mul, map_mul, map_pow, map_ofNat]
      ring
    have heq : Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * a * b) * Polynomial.X +
        Polynomial.C (b ^ 2) = Polynomial.X ^ 2 - 4 := by
      rw [← hsq, ← hp_lin, hp]
    have hc2 : a = 1 ∨ a = -1 := by
      have h := congrArg (fun q : Polynomial K => q.coeff 2) heq
      simp [Polynomial.coeff_X_pow, -map_pow] at h
      exact h
    have hc1 : ((2 : K) = 0 ∨ a = 0) ∨ b = 0 := by
      have h := congrArg (fun q : Polynomial K => q.coeff 1) heq
      simp [Polynomial.coeff_X_pow, -map_pow] at h
      exact h
    have hc0 : b ^ 2 = -4 := by
      have h := congrArg (fun q : Polynomial K => q.coeff 0) heq
      simp [Polynomial.coeff_X_pow, -map_pow] at h
      exact h
    have ha0 : a ≠ 0 := by
      rcases hc2 with ha1 | ha1
      · rw [ha1]; exact one_ne_zero
      · rw [ha1]; exact neg_ne_zero.mpr one_ne_zero
    have hb0 : b = 0 := by
      rcases hc1 with (h2 | ha) | hb
      · exact absurd h2 hchar
      · exact absurd ha ha0
      · exact hb
    rw [hb0, zero_pow (by omega : 2 ≠ 0)] at hc0
    have h40 : (2 : K) * 2 = 0 := by
      have : (4 : K) = 0 := by
        have h := congrArg Neg.neg hc0
        simpa using h.symm
      have h22 : (2 : K) * 2 = 4 := by ring
      rw [h22, this]
    exact hchar ((mul_self_eq_zero).mp h40)
  have hdegX : C.deg (C.embed (Polynomial.X : Polynomial K)) = (1 : WithBot ℤ) := by
    rw [deg_embed_ne_zero C Polynomial.X_ne_zero, Polynomial.natDegree_X]
    rfl
  have hdegSqrt : C.deg sqrtD = (1 : WithBot ℤ) := by
    have heq : sqrtD = C.embed Polynomial.X + (sqrtD - C.embed Polynomial.X) := by ring
    rw [heq]
    have hlt : C.deg (sqrtD - C.embed Polynomial.X) < C.deg (C.embed (Polynomial.X : Polynomial K)) := by
      rw [hdegX]
      exact lt_trans happrox (WithBot.coe_lt_coe.mpr (by omega))
    rw [deg_add_eq_left C hlt, hdegX]
  have hred : IsReduced C sqrtD ⟨1, Polynomial.X, 1⟩ := by
    refine ⟨?_, one_ne_zero, ?_, ?_⟩
    · unfold BinQuadForm.disc
      simpa using hD
    · rw [map_one, deg_one]
      exact happrox
    · rw [map_one, deg_one, hdegSqrt]
      exact WithBot.coe_lt_coe.mpr (by omega)
  have hfix : rho C sqrtD ⟨1, Polynomial.X, 1⟩ = ⟨1, Polynomial.X, 1⟩ := by
    have h2L : C.embed (2 : Polynomial K) ≠ 0 := by
      intro h
      have h0 : (2 : Polynomial K) = 0 := (embed_eq_zero_iff C).mp h
      have h1 : Polynomial.C (2 : K) = 0 := by rw [map_ofNat]; exact h0
      exact hchar (Polynomial.C_eq_zero.mp h1)
    have hq : rhoQuot C sqrtD ⟨1, Polynomial.X, 1⟩ = Polynomial.X := by
      unfold rhoQuot
      apply floor_unique C
      have hdiff : (sqrtD + C.embed Polynomial.X) / C.embed (2 * (1 : Polynomial K)) -
          C.embed Polynomial.X = (sqrtD - C.embed Polynomial.X) / C.embed (2 : Polynomial K) := by
        rw [mul_one, eq_div_iff h2L, sub_mul, div_mul_cancel₀ _ h2L]
        have h2eq : C.embed (2 : Polynomial K) = (2 : L) := map_ofNat C.embed 2
        rw [h2eq]
        ring
      rw [hdiff]
      apply deg_div_lt_zero C h2L
      rw [deg_two C hchar]
      exact happrox
    unfold rho
    rw [hq]
    unfold SL2.act SL2.step
    congr 1 <;> ring
  exact ⟨hnsq, hred, hfix⟩

-- Part 4: Function-field Serret theorem

private lemma gaussIter_succ {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (n : ℕ) (x : L) :
    gaussIter C (n + 1) x = gaussIter C n (gaussStep C x) := rfl

private lemma serret_of_deg_lt {K L : Type} [Field K] [Field L]
    (comp : LaurentCompletion K L) :
    ∀ (N : ℕ) (A B C D : Polynomial K) (u : K),
      u ≠ 0 →
      A * D - B * C = Polynomial.C u →
      C ≠ 0 →
      C.natDegree = N →
      D.degree < C.degree →
      ∀ x y : L,
        (1 : WithBot ℤ) ≤ comp.deg x →
        y = (comp.embed A * x + comp.embed B) / (comp.embed C * x + comp.embed D) →
        ∃ (m : ℕ) (c : K), c ≠ 0 ∧ gaussIter comp m y = comp.embed (Polynomial.C c) * x := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro A B C D u hu hdet hC hCN hDC x y hx hy
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, comp.deg_zero] at hx
        exact not_le_of_gt (WithBot.bot_lt_coe 1) hx
      have hCL : comp.embed C ≠ 0 := fun h => hC ((embed_eq_zero_iff comp).mp h)
      have hdegC : comp.deg (comp.embed C) = ((N : ℤ) : WithBot ℤ) := by
        rw [deg_embed_ne_zero comp hC, hCN]
      have hdegD_lt_C : comp.deg (comp.embed D) < comp.deg (comp.embed C) :=
        (deg_embed_lt_iff comp D C).mpr hDC
      have hdegCx : comp.deg (comp.embed C) < comp.deg (comp.embed C * x) := by
        rw [comp.deg_mul, hdegC]
        cases hdx : comp.deg x with
        | bot => exact absurd hdx ((deg_ne_bot_iff comp).mpr hx0)
        | coe dx =>
            rw [hdx] at hx
            have h1 : (1 : ℤ) ≤ dx := WithBot.coe_le_coe.mp hx
            rw [← WithBot.coe_add]
            exact WithBot.coe_lt_coe.mpr (by omega)
      have hdeg_den : comp.deg (comp.embed C * x + comp.embed D) = comp.deg (comp.embed C * x) :=
        deg_add_eq_left comp (lt_trans hdegD_lt_C hdegCx)
      have hden0 : comp.embed C * x + comp.embed D ≠ 0 := by
        intro h0
        rw [h0, comp.deg_zero] at hdeg_den
        exact (deg_ne_bot_iff comp).mpr (mul_ne_zero hCL hx0) hdeg_den.symm
      by_cases hN0 : N = 0
      · have hCdeg0 : C.natDegree = 0 := hCN.trans hN0
        have hD0 : D = 0 := by
          by_contra hDne
          rw [Polynomial.degree_eq_natDegree hDne, Polynomial.degree_eq_natDegree hC, hCdeg0] at hDC
          exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hDC)
        have hC_eq : C = Polynomial.C (C.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hCdeg0
        have hc0 : C.coeff 0 ≠ 0 := by
          intro h
          rw [h, map_zero] at hC_eq
          exact hC hC_eq
        have hBC : -B * C = Polynomial.C u := by
          rw [hD0] at hdet
          simpa using hdet
        have hB0 : B ≠ 0 := by
          intro h
          rw [h, neg_zero, zero_mul] at hBC
          exact hu (Polynomial.C_eq_zero.mp hBC.symm)
        have hBdeg0 : B.natDegree = 0 := by
          have h1 : ((-B) * C).natDegree = (Polynomial.C u).natDegree := congrArg Polynomial.natDegree hBC
          rw [Polynomial.natDegree_mul (neg_ne_zero.mpr hB0) hC, Polynomial.natDegree_neg,
              hCdeg0, Polynomial.natDegree_C] at h1
          omega
        have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hBdeg0
        have hb0 : B.coeff 0 ≠ 0 := by
          intro h
          rw [h, map_zero] at hB_eq
          exact hB0 hB_eq
        let q : Polynomial K := Polynomial.C (C.coeff 0)⁻¹ * A
        have hdiff : y - comp.embed q = comp.embed (Polynomial.C (B.coeff 0 / C.coeff 0)) / x := by
          rw [hy, hD0, map_zero, add_zero]
          have hCemb : comp.embed C = comp.embed (Polynomial.C (C.coeff 0)) := by rw [← hC_eq]
          have hBemb : comp.embed B = comp.embed (Polynomial.C (B.coeff 0)) := by rw [← hB_eq]
          have hcinv : comp.embed (Polynomial.C (C.coeff 0)⁻¹) = (comp.embed (Polynomial.C (C.coeff 0)))⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
          have hqemb : comp.embed q = (comp.embed (Polynomial.C (C.coeff 0)))⁻¹ * comp.embed A := by
            show comp.embed (Polynomial.C (C.coeff 0)⁻¹ * A) = _
            rw [map_mul, hcinv]
          have hbcemb : comp.embed (Polynomial.C (B.coeff 0 / C.coeff 0)) =
              comp.embed (Polynomial.C (B.coeff 0)) / comp.embed (Polynomial.C (C.coeff 0)) := by
            rw [div_eq_mul_inv, map_mul, map_mul, hcinv, ← div_eq_mul_inv]
          rw [hqemb, hbcemb, ← hCemb, ← hBemb]
          have hCx0 : comp.embed C * x ≠ 0 := mul_ne_zero hCL hx0
          rw [div_div, eq_div_iff hCx0, sub_mul, div_mul_cancel₀ _ hCx0]
          calc
            comp.embed A * x + comp.embed B - (comp.embed C)⁻¹ * comp.embed A * (comp.embed C * x)
                = comp.embed A * x + comp.embed B - ((comp.embed C)⁻¹ * comp.embed C) * comp.embed A * x := by ring
            _ = comp.embed A * x + comp.embed B - 1 * comp.embed A * x := by rw [inv_mul_cancel₀ hCL]
            _ = comp.embed B := by ring
        have hfl : comp.floor y = q := by
          apply floor_unique comp
          rw [hdiff]
          apply deg_div_lt_zero comp hx0
          rw [deg_C comp (div_ne_zero hb0 hc0)]
          exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (by omega)) hx
        refine ⟨1, C.coeff 0 / B.coeff 0, div_ne_zero hc0 hb0, ?_⟩
        rw [gaussIter_succ]
        change gaussStep comp y = comp.embed (Polynomial.C (C.coeff 0 / B.coeff 0)) * x
        unfold gaussStep
        rw [hfl, hdiff]
        have h1 : comp.embed (Polynomial.C (C.coeff 0 / B.coeff 0)) =
            (comp.embed (Polynomial.C (B.coeff 0 / C.coeff 0)))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← map_mul, ← map_mul, div_mul_div_cancel₀ hb0, div_self hc0, map_one, map_one]
        rw [inv_div, div_eq_mul_inv, mul_comm, h1]
      · have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
        let q := A / C
        let R := A % C
        let S := B - q * D
        have hdiv : C * q + R = A := EuclideanDomain.div_add_mod A C
        have hdet' : C * S - D * R = Polynomial.C (-u) := by
          have h1 : C * S - D * R = -(A * D - B * C) := by
            have : R = A - C * q := eq_sub_of_add_eq' hdiv
            show C * (B - q * D) - D * R = -(A * D - B * C)
            rw [this]
            ring
          rw [h1, hdet, map_neg]
        have hRC : R.degree < C.degree := Polynomial.degree_mod_lt A hC
        have hR0 : R ≠ 0 := by
          intro hR
          rw [hR, mul_zero, sub_zero] at hdet'
          have hS0 : S ≠ 0 := by
            intro hS
            rw [hS, mul_zero] at hdet'
            exact neg_ne_zero.mpr hu (Polynomial.C_eq_zero.mp hdet'.symm)
          have h1 : (C * S).natDegree = (Polynomial.C (-u)).natDegree :=
            congrArg Polynomial.natDegree hdet'
          rw [Polynomial.natDegree_mul hC hS0, hCN, Polynomial.natDegree_C] at h1
          omega
        have hSR : S.degree < R.degree := by
          by_contra hle
          push Not at hle
          have hS0 : S ≠ 0 := by
            intro hS
            rw [hS, Polynomial.degree_zero] at hle
            rw [Polynomial.degree_eq_natDegree hR0] at hle
            exact not_le_of_gt (WithBot.bot_lt_coe R.natDegree) hle
          have hDR_lt : (D * R).degree < (C * S).degree := by
            by_cases hD0 : D = 0
            · rw [hD0, zero_mul, Polynomial.degree_zero,
                  Polynomial.degree_eq_natDegree (mul_ne_zero hC hS0)]
              exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_mul, Polynomial.degree_mul,
                  Polynomial.degree_eq_natDegree hD0, Polynomial.degree_eq_natDegree hR0,
                  Polynomial.degree_eq_natDegree hC, Polynomial.degree_eq_natDegree hS0]
              rw [Polynomial.degree_eq_natDegree hD0, Polynomial.degree_eq_natDegree hC] at hDC
              rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hS0] at hle
              have h1 : D.natDegree < C.natDegree := WithBot.coe_lt_coe.mp hDC
              have h2 : R.natDegree ≤ S.natDegree := WithBot.coe_le_coe.mp hle
              exact_mod_cast (by omega : D.natDegree + R.natDegree < C.natDegree + S.natDegree)
          have hu_lt : (Polynomial.C (-u)).degree < (C * S).degree := by
            rw [Polynomial.degree_C (neg_ne_zero.mpr hu),
                Polynomial.degree_eq_natDegree (mul_ne_zero hC hS0),
                Polynomial.natDegree_mul hC hS0, hCN]
            exact_mod_cast (by omega : 0 < N + S.natDegree)
          have hCS_eq : C * S = D * R + Polynomial.C (-u) := eq_add_of_sub_eq' hdet'
          have hmax : (C * S).degree ≤ max (D * R).degree (Polynomial.C (-u)).degree := by
            rw [hCS_eq]
            exact Polynomial.degree_add_le _ _
          exact not_lt_of_ge hmax (max_lt hDR_lt hu_lt)
        have hSC : S.degree < C.degree := lt_trans hSR hRC
        have hdiff : y - comp.embed q =
            (comp.embed R * x + comp.embed S) / (comp.embed C * x + comp.embed D) := by
          rw [hy]
          have hAq : comp.embed A - comp.embed q * comp.embed C = comp.embed R := by
            rw [← map_mul, ← map_sub]
            congr 1
            have : A - q * C = R := by
              rw [mul_comm]
              exact sub_eq_of_eq_add' hdiv.symm
            exact this
          have hBq : comp.embed B - comp.embed q * comp.embed D = comp.embed S := by
            rw [← map_mul, ← map_sub]
          rw [eq_div_iff hden0, sub_mul, div_mul_cancel₀ _ hden0]
          calc
            comp.embed A * x + comp.embed B - comp.embed q * (comp.embed C * x + comp.embed D)
                = (comp.embed A - comp.embed q * comp.embed C) * x +
                    (comp.embed B - comp.embed q * comp.embed D) := by ring
            _ = comp.embed R * x + comp.embed S := by rw [hAq, hBq]
        have hdeg_num_lt : comp.deg (comp.embed R * x + comp.embed S) <
            comp.deg (comp.embed C * x + comp.embed D) := by
          rw [hdeg_den]
          apply lt_of_le_of_lt (comp.deg_add_le _ _)
          apply max_lt
          · rw [comp.deg_mul, comp.deg_mul]
            have hRC' : comp.deg (comp.embed R) < comp.deg (comp.embed C) :=
              (deg_embed_lt_iff comp R C).mpr hRC
            cases hdR : comp.deg (comp.embed R) with
            | bot =>
                rw [WithBot.bot_add, hdegC]
                cases hdx : comp.deg x with
                | bot => exact absurd hdx ((deg_ne_bot_iff comp).mpr hx0)
                | coe dx =>
                    rw [← WithBot.coe_add]
                    exact WithBot.bot_lt_coe _
            | coe dR =>
                cases hdx : comp.deg x with
                | bot => exact absurd hdx ((deg_ne_bot_iff comp).mpr hx0)
                | coe dx =>
                    rw [hdR, hdegC] at hRC'
                    have h1 : dR < (N : ℤ) := WithBot.coe_lt_coe.mp hRC'
                    rw [hdegC, ← WithBot.coe_add, ← WithBot.coe_add]
                    exact WithBot.coe_lt_coe.mpr (by omega)
          · exact lt_trans ((deg_embed_lt_iff comp S C).mpr hSC) hdegCx
        have hfl : comp.floor y = q := by
          apply floor_unique comp
          rw [hdiff]
          exact deg_div_lt_zero comp hden0 hdeg_num_lt
        have hstep : gaussStep comp y =
            (comp.embed C * x + comp.embed D) / (comp.embed R * x + comp.embed S) := by
          unfold gaussStep
          rw [hfl, hdiff, inv_div]
        have hRN_lt : R.natDegree < N := by
          rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hC, hCN] at hRC
          exact WithBot.coe_lt_coe.mp hRC
        rcases ih R.natDegree hRN_lt C D R S (-u) (neg_ne_zero.mpr hu) hdet' hR0 rfl hSR x
            (gaussStep comp y) hx hstep with ⟨m', c, hc, hm'⟩
        exact ⟨m' + 1, c, hc, hm'⟩

private def convTuple {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L) (x : L) :
    ℕ → Polynomial K × Polynomial K × Polynomial K × Polynomial K
  | 0 => (1, 0, C.floor x, 1)
  | k + 1 =>
      let (p', q', p, q) := convTuple C x k
      let a := C.floor (gaussIter C (k + 1) x)
      (p, q, a * p + p', a * q + q')

private lemma isIrrational_gaussStep {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) {x : L} (hx : IsIrrational C x) :
    IsIrrational C (gaussStep C x) := by
  intro p q hq hEq
  have hsub0 : x - C.embed (C.floor x) ≠ 0 := by
    intro h0
    have := hx (C.floor x) 1 one_ne_zero
    rw [map_one, one_mul] at this
    exact this (sub_eq_zero.mp h0)
  unfold gaussStep at hEq
  have h1 : C.embed p * (x - C.embed (C.floor x)) = C.embed q := by
    have hmul := congrArg (fun z => z * (x - C.embed (C.floor x))) hEq
    simp only [mul_assoc, inv_mul_cancel₀ hsub0, mul_one] at hmul
    exact hmul.symm
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp, map_zero, zero_mul] at h1
    exact hq ((embed_eq_zero_iff C).mp h1.symm)
  have h2 : C.embed p * x = C.embed (p * C.floor x + q) := by
    rw [map_add, map_mul]
    calc
      C.embed p * x = C.embed p * (x - C.embed (C.floor x)) + C.embed p * C.embed (C.floor x) := by ring
      _ = C.embed q + C.embed p * C.embed (C.floor x) := by rw [h1]
      _ = C.embed p * C.embed (C.floor x) + C.embed q := by ring
  exact hx (p * C.floor x + q) p hp0 h2

private lemma isIrrational_gaussIter {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (n : ℕ) {x : L} (hx : IsIrrational C x) :
    IsIrrational C (gaussIter C n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (isIrrational_gaussStep C hx)

private lemma deg_gaussIter_succ {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (n : ℕ) {x : L} (hx : IsIrrational C x) :
    (1 : WithBot ℤ) ≤ C.deg (gaussIter C (n + 1) x) := by
  induction n generalizing x with
  | zero =>
      change (1 : WithBot ℤ) ≤ C.deg (gaussStep C x)
      unfold gaussStep
      have hsub0 : x - C.embed (C.floor x) ≠ 0 := by
        intro h0
        have := hx (C.floor x) 1 one_ne_zero
        rw [map_one, one_mul] at this
        exact this (sub_eq_zero.mp h0)
      exact deg_inv_ge_one C hsub0 (C.deg_sub_floor x)
  | succ n ih =>
      exact ih (isIrrational_gaussStep C hx)

private lemma convTuple_props {K L : Type} [Field K] [Field L]
    (C : LaurentCompletion K L) (x : L) (hx : IsIrrational C x) :
    ∀ k : ℕ,
      let (p', q', p, q) := convTuple C x k
      (p * q' - p' * q = Polynomial.C ((-1 : K) ^ (k + 1))) ∧
      q ≠ 0 ∧
      q'.degree < q.degree ∧
      k ≤ q.natDegree ∧
      (C.embed q * gaussIter C (k + 1) x + C.embed q' ≠ 0) ∧
      x = (C.embed p * gaussIter C (k + 1) x + C.embed p') /
            (C.embed q * gaussIter C (k + 1) x + C.embed q') := by
  intro k
  induction k with
  | zero =>
      dsimp only [convTuple]
      have hsub0 : x - C.embed (C.floor x) ≠ 0 := by
        intro h0
        have := hx (C.floor x) 1 one_ne_zero
        rw [map_one, one_mul] at this
        exact this (sub_eq_zero.mp h0)
      have hx1 : gaussIter C 1 x = (x - C.embed (C.floor x))⁻¹ := rfl
      have hx1_ne : gaussIter C 1 x ≠ 0 := by rw [hx1]; exact inv_ne_zero hsub0
      refine ⟨by simp, one_ne_zero, by simp, Nat.zero_le _, ?_, ?_⟩
      · rw [map_one, map_zero, one_mul, add_zero]
        exact hx1_ne
      · rw [map_one, map_zero, one_mul, add_zero, hx1, eq_div_iff (inv_ne_zero hsub0)]
        have h1 : x * (x - C.embed (C.floor x))⁻¹ - C.embed (C.floor x) * (x - C.embed (C.floor x))⁻¹ = 1 := by
          rw [← sub_mul, mul_inv_cancel₀ hsub0]
        calc
          x * (x - C.embed (C.floor x))⁻¹
              = (x * (x - C.embed (C.floor x))⁻¹ - C.embed (C.floor x) * (x - C.embed (C.floor x))⁻¹) +
                  C.embed (C.floor x) * (x - C.embed (C.floor x))⁻¹ := by ring
          _ = 1 + C.embed (C.floor x) * (x - C.embed (C.floor x))⁻¹ := by rw [h1]
          _ = C.embed (C.floor x) * (x - C.embed (C.floor x))⁻¹ + 1 := by ring
  | succ k ih =>
      rcases hprev : convTuple C x k with ⟨p', q', p, q⟩
      rw [hprev] at ih
      rcases ih with ⟨hdet, hq0, hqq', hkq, hden0, hx_eq⟩
      change let (p₁, q₁, p₂, q₂) := (let (p', q', p, q) := convTuple C x k;
          let a := C.floor (gaussIter C (k + 1) x); (p, q, a * p + p', a * q + q')); _
      rw [hprev]
      dsimp only
      set xk := gaussIter C (k + 1) x
      set a := C.floor xk
      have hxk_irr : IsIrrational C xk := isIrrational_gaussIter C (k + 1) hx
      have hsub0 : xk - C.embed a ≠ 0 := by
        intro h0
        have := hxk_irr a 1 one_ne_zero
        rw [map_one, one_mul] at this
        exact this (sub_eq_zero.mp h0)
      have hxk_deg : (1 : WithBot ℤ) ≤ C.deg xk := deg_gaussIter_succ C k hx
      have ha_deg_ge1 : (1 : WithBot ℤ) ≤ C.deg (C.embed a) := by
        rw [deg_floor_eq C (le_trans (WithBot.coe_le_coe.mpr (by omega)) hxk_deg)]
        exact hxk_deg
      have ha0 : a ≠ 0 := by
        intro h
        rw [h, map_zero, C.deg_zero] at ha_deg_ge1
        exact not_le_of_gt (WithBot.bot_lt_coe 1) ha_deg_ge1
      have ha_nat : 1 ≤ a.natDegree := by
        rw [deg_embed_ne_zero C ha0] at ha_deg_ge1
        exact Int.ofNat_le.mp (WithBot.coe_le_coe.mp ha_deg_ge1)
      have hq_lt_aq : q.degree < (a * q).degree := by
        rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree (mul_ne_zero ha0 hq0),
            Polynomial.natDegree_mul ha0 hq0]
        exact_mod_cast (by omega : q.natDegree < a.natDegree + q.natDegree)
      have hq'_lt_aq : q'.degree < (a * q).degree := lt_trans hqq' hq_lt_aq
      have hdeg_aq : (a * q + q').degree = (a * q).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt hq'_lt_aq
      have haqq'_ne : a * q + q' ≠ 0 := by
        intro h0
        rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree (mul_ne_zero ha0 hq0)] at hdeg_aq
        exact WithBot.bot_ne_coe hdeg_aq
      have hnat_aq : (a * q + q').natDegree = a.natDegree + q.natDegree := by
        have h1 := hdeg_aq
        rw [Polynomial.degree_eq_natDegree haqq'_ne,
            Polynomial.degree_eq_natDegree (mul_ne_zero ha0 hq0),
            Polynomial.natDegree_mul ha0 hq0] at h1
        exact WithBot.coe_inj.mp h1
      have hxk_next : gaussIter C (k + 2) x = (xk - C.embed a)⁻¹ := by
        have hiter : ∀ m (z : L), gaussIter C (m + 1) z = gaussStep C (gaussIter C m z) := by
          intro m
          induction m with
          | zero => intro z; rfl
          | succ m ihm => intro z; exact ihm (gaussStep C z)
        exact hiter (k + 1) x
      have hxk_rel : xk = C.embed a + (gaussIter C (k + 2) x)⁻¹ := by
        rw [hxk_next, inv_inv]
        ring
      have hxk2_ne : gaussIter C (k + 2) x ≠ 0 := by
        rw [hxk_next]
        exact inv_ne_zero hsub0
      have hden_rel : (C.embed (a * q + q') * gaussIter C (k + 2) x + C.embed q) =
          (C.embed q * xk + C.embed q') * gaussIter C (k + 2) x := by
        rw [map_add, map_mul, hxk_rel, add_mul, mul_add, add_mul, add_mul,
            mul_assoc (C.embed q) (gaussIter C (k + 2) x)⁻¹,
            inv_mul_cancel₀ hxk2_ne, mul_one]
        ring
      have hnum_rel : (C.embed (a * p + p') * gaussIter C (k + 2) x + C.embed p) =
          (C.embed p * xk + C.embed p') * gaussIter C (k + 2) x := by
        rw [map_add, map_mul, hxk_rel, add_mul, mul_add, add_mul, add_mul,
            mul_assoc (C.embed p) (gaussIter C (k + 2) x)⁻¹,
            inv_mul_cancel₀ hxk2_ne, mul_one]
        ring
      refine ⟨?_, haqq'_ne, ?_, ?_, ?_, ?_⟩
      · have h1 : (a * p + p') * q - p * (a * q + q') = -(p * q' - p' * q) := by ring
        rw [h1, hdet, ← map_neg, pow_succ]
        congr 1
        ring
      · rw [hdeg_aq]
        exact hq_lt_aq
      · rw [hnat_aq]
        omega
      · rw [hden_rel]
        exact mul_ne_zero hden0 hxk2_ne
      · rw [hnum_rel, hden_rel, mul_div_mul_right _ _ hxk2_ne]
        exact hx_eq

private lemma serret_full (K L : Type) [Field K] [Field L] (C : LaurentCompletion K L)
    (α β γ δ : Polynomial K) (u : K) (hu : u ≠ 0) (hdet : α * δ - β * γ = Polynomial.C u)
    (x y : L) (hx : IsIrrational C x)
    (hy : y = (C.embed α * x + C.embed β) / (C.embed γ * x + C.embed δ)) :
    ∃ (m n : ℕ) (c : K), c ≠ 0 ∧
      gaussIter C m y = C.embed (Polynomial.C c) * gaussIter C n x := by
  have hw0 : C.embed γ * x + C.embed δ ≠ 0 := by
    intro h0
    by_cases hγ : γ = 0
    · rw [hγ, map_zero, zero_mul, zero_add] at h0
      have hδ : δ = 0 := (embed_eq_zero_iff C).mp h0
      rw [hγ, hδ, mul_zero, mul_zero, sub_self] at hdet
      exact hu (Polynomial.C_eq_zero.mp hdet.symm)
    · have h1 : C.embed γ * x = C.embed (-δ) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left h0
      exact hx (-δ) γ hγ h1
  cases hdw : C.deg (C.embed γ * x + C.embed δ) with
  | bot => exact absurd hdw ((deg_ne_bot_iff C).mpr hw0)
  | coe W =>
      let k : ℕ := Int.toNat (max 2 ((γ.natDegree : ℤ) - W + 3))
      have hk2 : 2 ≤ k := by
        change 2 ≤ Int.toNat (max 2 ((γ.natDegree : ℤ) - W + 3))
        omega
      have hkW : (γ.natDegree : ℤ) - W + 3 ≤ (k : ℤ) := by
        change (γ.natDegree : ℤ) - W + 3 ≤ (Int.toNat (max 2 ((γ.natDegree : ℤ) - W + 3)) : ℤ)
        omega
      rcases hprev : convTuple C x k with ⟨p', q', p, q⟩
      have hprops := convTuple_props C x hx k
      rw [hprev] at hprops
      rcases hprops with ⟨hdet_pq, hq0, hqq', hkq, hden_pq0, hx_eq⟩
      set xk := gaussIter C (k + 1) x
      have hxk_deg : (1 : WithBot ℤ) ≤ C.deg xk := deg_gaussIter_succ C k hx
      have hqL : C.embed q ≠ 0 := fun h => hq0 ((embed_eq_zero_iff C).mp h)
      have hdeg_den_pq : C.deg (C.embed q * xk + C.embed q') = C.deg (C.embed q) + C.deg xk := by
        have h1 : C.deg (C.embed q') < C.deg (C.embed q) := (deg_embed_lt_iff C q' q).mpr hqq'
        have h2 : C.deg (C.embed q) < C.deg (C.embed q * xk) := by
          rw [C.deg_mul, deg_embed_ne_zero C hq0]
          cases hdxk : C.deg xk with
          | bot =>
              rw [hdxk] at hxk_deg
              exact absurd hxk_deg (not_le_of_gt (WithBot.bot_lt_coe 1))
          | coe dxk =>
              rw [hdxk] at hxk_deg
              have hle : (1 : ℤ) ≤ dxk := WithBot.coe_le_coe.mp hxk_deg
              rw [← WithBot.coe_add]
              exact WithBot.coe_lt_coe.mpr (by omega)
        rw [deg_add_eq_left C (lt_trans h1 h2), C.deg_mul]
      have happrox_q : C.deg (C.embed q * x - C.embed p) < ((-(q.natDegree : ℤ) : ℤ) : WithBot ℤ) := by
        have hdiff : C.embed q * x - C.embed p =
            C.embed (q * p' - p * q') / (C.embed q * xk + C.embed q') := by
          rw [hx_eq, eq_div_iff hden_pq0, sub_mul, mul_assoc, div_mul_cancel₀ _ hden_pq0,
              map_sub, map_mul, map_mul]
          ring
        have hnum : q * p' - p * q' = Polynomial.C (-((-1 : K) ^ (k + 1))) := by
          have : q * p' - p * q' = -(p * q' - p' * q) := by ring
          rw [this, hdet_pq, map_neg]
        rw [hdiff, hnum]
        have hnum0 : -((-1 : K) ^ (k + 1)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        have hsum := deg_div_add C (C.embed (Polynomial.C (-((-1 : K) ^ (k + 1))))) hden_pq0
        rw [deg_C C hnum0, hdeg_den_pq, deg_embed_ne_zero C hq0] at hsum
        cases hdxk : C.deg xk with
        | bot =>
            rw [hdxk] at hxk_deg
            exact absurd hxk_deg (not_le_of_gt (WithBot.bot_lt_coe 1))
        | coe dxk =>
            rw [hdxk] at hxk_deg hsum
            have hle : (1 : ℤ) ≤ dxk := WithBot.coe_le_coe.mp hxk_deg
            cases hdd : C.deg (C.embed (Polynomial.C (-((-1 : K) ^ (k + 1)))) / (C.embed q * xk + C.embed q')) with
            | bot => exact WithBot.bot_lt_coe _
            | coe dd =>
                rw [hdd] at hsum
                have h1 : dd + ((q.natDegree : ℤ) + dxk) = 0 := WithBot.coe_inj.mp hsum
                exact WithBot.coe_lt_coe.mpr (by omega)
      have happrox_q' : C.deg (C.embed q' * x - C.embed p') ≤ ((-(q.natDegree : ℤ) : ℤ) : WithBot ℤ) := by
        have hdiff : C.embed q' * x - C.embed p' =
            (C.embed (p * q' - p' * q) * xk) / (C.embed q * xk + C.embed q') := by
          rw [hx_eq, eq_div_iff hden_pq0, sub_mul, mul_assoc, div_mul_cancel₀ _ hden_pq0,
              map_sub, map_mul, map_mul]
          ring
        rw [hdiff, hdet_pq]
        have hnum0 : (-1 : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        have hsum := deg_div_add C (C.embed (Polynomial.C ((-1 : K) ^ (k + 1))) * xk) hden_pq0
        rw [C.deg_mul, deg_C C hnum0, zero_add, hdeg_den_pq, deg_embed_ne_zero C hq0] at hsum
        cases hdxk : C.deg xk with
        | bot =>
            rw [hdxk] at hxk_deg
            exact absurd hxk_deg (not_le_of_gt (WithBot.bot_lt_coe 1))
        | coe dxk =>
            rw [hdxk] at hsum
            cases hdd : C.deg (C.embed (Polynomial.C ((-1 : K) ^ (k + 1))) * xk / (C.embed q * xk + C.embed q')) with
            | bot => exact bot_le
            | coe dd =>
                rw [hdd] at hsum
                have h1 : dd + ((q.natDegree : ℤ) + dxk) = dxk := WithBot.coe_inj.mp hsum
                exact WithBot.coe_le_coe.mpr (by omega)
      let Ak := α * p + β * q
      let Bk := α * p' + β * q'
      let Ck := γ * p + δ * q
      let Dk := γ * p' + δ * q'
      have hdeg_Ck : C.deg (C.embed Ck) = (((q.natDegree : ℤ) + W : ℤ) : WithBot ℤ) := by
        have heq : C.embed Ck = C.embed q * (C.embed γ * x + C.embed δ) -
            C.embed γ * (C.embed q * x - C.embed p) := by
          show C.embed (γ * p + δ * q) = _
          rw [map_add, map_mul, map_mul]
          ring
        rw [heq]
        have h1 : C.deg (C.embed q * (C.embed γ * x + C.embed δ)) =
            (((q.natDegree : ℤ) + W : ℤ) : WithBot ℤ) := by
          rw [C.deg_mul, deg_embed_ne_zero C hq0, hdw]
          rfl
        have h2 : C.deg (C.embed γ * (C.embed q * x - C.embed p)) <
            C.deg (C.embed q * (C.embed γ * x + C.embed δ)) := by
          rw [h1, C.deg_mul]
          by_cases hγ : γ = 0
          · rw [hγ, map_zero, C.deg_zero, WithBot.bot_add]
            exact WithBot.bot_lt_coe _
          · rw [deg_embed_ne_zero C hγ]
            cases hd : C.deg (C.embed q * x - C.embed p) with
            | bot => rw [WithBot.add_bot]; exact WithBot.bot_lt_coe _
            | coe d =>
                rw [hd] at happrox_q
                have hdlt : d < -(q.natDegree : ℤ) := WithBot.coe_lt_coe.mp happrox_q
                rw [← WithBot.coe_add]
                exact WithBot.coe_lt_coe.mpr (by omega)
        rw [deg_sub_eq_left C h2, h1]
      have hdeg_Dk_lt : C.deg (C.embed Dk) < C.deg (C.embed Ck) := by
        rw [hdeg_Ck]
        have heq : C.embed Dk = C.embed q' * (C.embed γ * x + C.embed δ) -
            C.embed γ * (C.embed q' * x - C.embed p') := by
          show C.embed (γ * p' + δ * q') = _
          rw [map_add, map_mul, map_mul]
          ring
        rw [heq]
        apply lt_of_le_of_lt (deg_sub_le C _ _)
        apply max_lt
        · rw [C.deg_mul, hdw]
          by_cases hq'0 : q' = 0
          · rw [hq'0, map_zero, C.deg_zero, WithBot.bot_add]
            exact WithBot.bot_lt_coe _
          · rw [deg_embed_ne_zero C hq'0]
            rw [Polynomial.degree_eq_natDegree hq'0, Polynomial.degree_eq_natDegree hq0] at hqq'
            have h1 : q'.natDegree < q.natDegree := WithBot.coe_lt_coe.mp hqq'
            rw [← WithBot.coe_add]
            exact WithBot.coe_lt_coe.mpr (by omega)
        · rw [C.deg_mul]
          by_cases hγ : γ = 0
          · rw [hγ, map_zero, C.deg_zero, WithBot.bot_add]
            exact WithBot.bot_lt_coe _
          · rw [deg_embed_ne_zero C hγ]
            cases hd : C.deg (C.embed q' * x - C.embed p') with
            | bot => rw [WithBot.add_bot]; exact WithBot.bot_lt_coe _
            | coe d =>
                rw [hd] at happrox_q'
                have hdle : d ≤ -(q.natDegree : ℤ) := WithBot.coe_le_coe.mp happrox_q'
                rw [← WithBot.coe_add]
                exact WithBot.coe_lt_coe.mpr (by omega)
      have hCk0 : Ck ≠ 0 := by
        intro h0
        rw [h0, map_zero, C.deg_zero] at hdeg_Ck
        exact WithBot.bot_ne_coe hdeg_Ck
      have hDkCk : Dk.degree < Ck.degree := (deg_embed_lt_iff C Dk Ck).mp hdeg_Dk_lt
      have hdet_k : Ak * Dk - Bk * Ck = Polynomial.C (u * (-1 : K) ^ (k + 1)) := by
        have h1 : Ak * Dk - Bk * Ck = (α * δ - β * γ) * (p * q' - p' * q) := by
          show (α * p + β * q) * (γ * p' + δ * q') - (α * p' + β * q') * (γ * p + δ * q) = _
          ring
        rw [h1, hdet, hdet_pq, ← map_mul]
      have hy_k : y = (C.embed Ak * xk + C.embed Bk) / (C.embed Ck * xk + C.embed Dk) := by
        rw [hy, hx_eq]
        have hnum : C.embed α * (C.embed p * xk + C.embed p') +
            C.embed β * (C.embed q * xk + C.embed q') =
            C.embed Ak * xk + C.embed Bk := by
          show _ = C.embed (α * p + β * q) * xk + C.embed (α * p' + β * q')
          rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul]
          ring
        have hden : C.embed γ * (C.embed p * xk + C.embed p') +
            C.embed δ * (C.embed q * xk + C.embed q') =
            C.embed Ck * xk + C.embed Dk := by
          show _ = C.embed (γ * p + δ * q) * xk + C.embed (γ * p' + δ * q')
          rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul]
          ring
        have hnum_div : C.embed α * ((C.embed p * xk + C.embed p') / (C.embed q * xk + C.embed q')) + C.embed β =
            (C.embed Ak * xk + C.embed Bk) / (C.embed q * xk + C.embed q') := by
          rw [eq_div_iff hden_pq0, add_mul, mul_assoc, div_mul_cancel₀ _ hden_pq0, hnum]
        have hden_div : C.embed γ * ((C.embed p * xk + C.embed p') / (C.embed q * xk + C.embed q')) + C.embed δ =
            (C.embed Ck * xk + C.embed Dk) / (C.embed q * xk + C.embed q') := by
          rw [eq_div_iff hden_pq0, add_mul, mul_assoc, div_mul_cancel₀ _ hden_pq0, hden]
        rw [hnum_div, hden_div, div_div_div_cancel_right₀ hden_pq0]
      have huk0 : u * (-1 : K) ^ (k + 1) ≠ 0 :=
        mul_ne_zero hu (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      rcases serret_of_deg_lt C Ck.natDegree Ak Bk Ck Dk (u * (-1 : K) ^ (k + 1)) huk0
          hdet_k hCk0 rfl hDkCk xk y hxk_deg hy_k with ⟨m, c, hc, hm⟩
      exact ⟨m, k + 1, c, hc, hm⟩

end

end OMA.P_mo_208408

theorem OMA.solution : type_of% @OMA.S_mo_208408.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ M₁ M₂ f
    exact OMA.P_mo_208408.sl2_action_and_disc K M₁ M₂ f
  · intro K L _ _ hchar C D sqrtD hD hnsq f hf
    exact OMA.P_mo_208408.reduction_theory K L hchar C D sqrtD hD hnsq f hf
  · intro K L _ _ hchar C sqrtD
    dsimp only
    intro hD happrox
    exact OMA.P_mo_208408.odd_cycle_counterexample K L hchar C sqrtD hD happrox
  · intro K L _ _ C α β γ δ u hu hdet x y hx hy
    exact OMA.P_mo_208408.serret_full K L C α β γ δ u hu hdet x y hx hy
