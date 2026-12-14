import OMAStatements.S_mo_223309

open OMA.S_mo_223309

namespace OMA.P_mo_223309

/-! ### Auxiliary lemmas for `castObj`, `castTot`, and `dTot` -/

private theorem castObj_rfl {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p : Int} {q : Nat} (x : K.obj p q) :
    castObj K rfl rfl x = x := rfl

private theorem castObj_castObj {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ p₃ : Int} {q₁ q₂ q₃ : Nat}
    (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂) (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃)
    (x : K.obj p₁ q₁) :
    castObj K hp₂ hq₂ (castObj K hp₁ hq₁ x) = castObj K (hp₁.trans hp₂) (hq₁.trans hq₂) x := by
  subst hp₁; subst hq₁; subst hp₂; subst hq₂; rfl

private theorem castObj_zero {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    castObj K hp hq (0 : K.obj p₁ q₁) = 0 := by
  subst hp; subst hq; rfl

private theorem castObj_add {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (x y : K.obj p₁ q₁) :
    castObj K hp hq (x + y) = castObj K hp hq x + castObj K hp hq y := by
  subst hp; subst hq; rfl

private theorem castObj_sub {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (x y : K.obj p₁ q₁) :
    castObj K hp hq (x - y) = castObj K hp hq x - castObj K hp hq y := by
  subst hp; subst hq; rfl

private theorem castObj_neg {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : K.obj p₁ q₁) :
    castObj K hp hq (-x) = -castObj K hp hq x := by
  subst hp; subst hq; rfl

private theorem castObj_smul {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (a : R) (x : K.obj p₁ q₁) :
    castObj K hp hq (a • x) = a • castObj K hp hq x := by
  subst hp; subst hq; rfl

private theorem castObj_zsmul {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (c : Int) (x : K.obj p₁ q₁) :
    castObj K hp hq (c • x) = c • castObj K hp hq x := by
  subst hp; subst hq; rfl

private theorem castObj_eq_iff {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : K.obj p₁ q₁) (y : K.obj p₂ q₂) :
    castObj K hp hq x = y ↔ x = castObj K hp.symm hq.symm y := by
  subst hp; subst hq; rfl

private theorem castObj_d_h {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : K.obj p₁ q₁) :
    K.d_h p₂ q₂ (castObj K hp hq x) =
      castObj K (by omega : p₁ + 1 = p₂ + 1) hq (K.d_h p₁ q₁ x) := by
  subst hp; subst hq; rfl

private theorem castObj_d_v {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : K.obj p₁ q₁) :
    K.d_v p₂ q₂ (castObj K hp hq x) =
      castObj K hp (by omega : q₁ + 1 = q₂ + 1) (K.d_v p₁ q₁ x) := by
  subst hp; subst hq; rfl

private theorem castTot_rfl {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r : Int} (x : Tot K r) :
    castTot K rfl x = x := rfl

private theorem castTot_apply {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r₁ r₂ : Int} (hr : r₁ = r₂) (x : Tot K r₁) (q : Fin (N + 1)) :
    castTot K hr x q = castObj K (by omega : r₁ - q.1 = r₂ - q.1) rfl (x q) := by
  subst hr; rfl

private theorem castTot_add {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r₁ r₂ : Int} (hr : r₁ = r₂) (x y : Tot K r₁) :
    castTot K hr (x + y) = castTot K hr x + castTot K hr y := by
  subst hr; rfl

private theorem castTot_sub {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r₁ r₂ : Int} (hr : r₁ = r₂) (x y : Tot K r₁) :
    castTot K hr (x - y) = castTot K hr x - castTot K hr y := by
  subst hr; rfl

private theorem castTot_dTot {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r₁ r₂ : Int} (hr : r₁ = r₂) (x : Tot K r₁) :
    castTot K (by omega : r₁ + 1 = r₂ + 1) (dTot K r₁ x) = dTot K r₂ (castTot K hr x) := by
  subst hr; rfl

private theorem dTot_zero {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N) (r : Int) :
    dTot K r 0 = 0 := by
  funext q
  simp only [dTot, Pi.zero_apply]
  split_ifs
  · rw [map_zero, castObj_zero]
  · rw [map_zero, map_zero, castObj_zero, castObj_zero, smul_zero, add_zero]

private theorem dTot_add {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (x y : Tot K r) :
    dTot K r (x + y) = dTot K r x + dTot K r y := by
  funext q
  simp only [dTot, Pi.add_apply]
  split_ifs
  · rw [map_add, castObj_add]
  · rw [map_add, map_add, castObj_add, castObj_add, smul_add]
    rw [add_add_add_comm]

private theorem dTot_sub {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (x y : Tot K r) :
    dTot K r (x - y) = dTot K r x - dTot K r y := by
  funext q
  simp only [dTot, Pi.sub_apply]
  split_ifs
  · rw [map_sub, castObj_sub]
  · rw [map_sub, map_sub, castObj_sub, castObj_sub, smul_sub, add_sub_add_comm]

private theorem dTot_smul {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (a : R) (x : Tot K r) :
    dTot K r (a • x) = a • dTot K r x := by
  funext q
  simp only [dTot, Pi.smul_apply]
  split_ifs
  · rw [LinearMap.map_smul, castObj_smul]
  · rw [LinearMap.map_smul, LinearMap.map_smul, castObj_smul, castObj_smul, smul_add,
      smul_comm ((-1 : Int) ^ q.1) a]

private def singleTot {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (m : Nat) (u : K.obj (r - m) m) : Tot K r :=
  fun q =>
    if hq : q.1 = m then
      castObj K (by omega : r - (m : Int) = r - (q.1 : Int)) hq.symm u
    else 0

private theorem singleTot_self {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (m : Nat) (hm : m < N + 1) (u : K.obj (r - m) m) :
    singleTot K r m u ⟨m, hm⟩ = u := by
  simp [singleTot, castObj_rfl]

private theorem singleTot_ne {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (m : Nat) (u : K.obj (r - m) m) (q : Fin (N + 1)) (hq : q.1 ≠ m) :
    singleTot K r m u q = 0 := by
  simp [singleTot, hq]

private theorem dTot_embedBot_zero {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (w : K.obj r 0) :
    dTot K r (embedBot K r w) ⟨0, Nat.zero_lt_succ N⟩ =
      castObj K (by omega : r + 1 = (r + 1) - (0 : Nat)) rfl (K.d_h r 0 w) := by
  simp only [dTot, embedBot, ↓reduceDIte]
  rw [castObj_d_h, castObj_castObj]

private theorem dTot_embedBot_pos {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (w : K.obj r 0) (q : Fin (N + 1)) (hq : 0 < q.1) :
    dTot K r (embedBot K r w) q =
      if hq1 : q.1 = 1 then
        castObj K (by omega : r = (r + 1) - (q.1 : Int)) (by omega : 0 + 1 = q.1) (K.d_v r 0 w)
      else 0 := by
  have hq0 : q.1 ≠ 0 := by omega
  simp only [dTot, dif_neg hq0, embedBot]
  rw [map_zero, castObj_zero, smul_zero, zero_add]
  by_cases hq1 : q.1 = 1
  · simp only [dif_pos hq1]
    have hqm : q.1 - 1 = 0 := by omega
    simp only [dif_pos hqm]
    rw [castObj_d_v, castObj_castObj]
  · simp only [dif_neg hq1]
    have hqm : q.1 - 1 ≠ 0 := by omega
    simp only [dif_neg hqm]
    rw [map_zero, castObj_zero]

/-! ### Part 2 (first half): `dTot ∘ dTot = 0` -/

private theorem neg_one_pow_add_succ (m : Nat) :
    (-1 : Int) ^ (m + 1) + (-1 : Int) ^ m = 0 := by
  rw [pow_succ, mul_neg, mul_one, neg_add_cancel]

private theorem dTot_sq {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (x : Tot K r) :
    dTot K (r + 1) (dTot K r x) = 0 := by
  funext q
  simp only [Pi.zero_apply]
  by_cases hq0 : q.1 = 0
  · simp only [dTot, dif_pos hq0]
    rw [castObj_d_h, castObj_castObj]
    have h0 : K.d_h (r - (q.1 : Int) + 1) q.1 (K.d_h (r - (q.1 : Int)) q.1 (x q)) = 0 :=
      K.d_h_sq (r - q.1) q.1 (x q)
    rw [h0, castObj_zero]
  · simp only [dTot, dif_neg hq0]
    by_cases hq1 : q.1 = 1
    · have hqm0 : q.1 - 1 = 0 := by omega
      simp only [dif_pos hqm0]
      rw [map_add, LinearMap.map_smul_of_tower, castObj_d_h, castObj_d_h, castObj_d_v,
        castObj_add, castObj_zsmul, castObj_castObj, castObj_castObj, castObj_castObj, smul_add]
      have hdh2 : K.d_h (r - (q.1 : Int) + 1) q.1 (K.d_h (r - (q.1 : Int)) q.1 (x q)) = 0 :=
        K.d_h_sq (r - q.1) q.1 (x q)
      rw [hdh2, castObj_zero, smul_zero, smul_zero, zero_add]
      have hcomm := K.comm (r - (q.1 - 1 : Nat)) (q.1 - 1) (x ⟨q.1 - 1, by omega⟩)
      rw [← hcomm]
      have hsign : (-1 : Int) ^ q.1 = -1 := by rw [hq1, pow_one]
      rw [hsign, neg_one_zsmul, neg_add_cancel]
    · have hqm0 : q.1 - 1 ≠ 0 := by omega
      simp only [dif_neg hqm0]
      rw [map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
        castObj_d_h, castObj_d_h, castObj_d_v, castObj_d_v,
        castObj_add, castObj_add, castObj_zsmul, castObj_zsmul,
        castObj_castObj, castObj_castObj, castObj_castObj, castObj_castObj, smul_add]
      have hdh2 : K.d_h (r - (q.1 : Int) + 1) q.1 (K.d_h (r - (q.1 : Int)) q.1 (x q)) = 0 :=
        K.d_h_sq (r - q.1) q.1 (x q)
      have hdv2 : K.d_v (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1 + 1)
          (K.d_v (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1) (x ⟨q.1 - 1 - 1, by omega⟩)) = 0 :=
        K.d_v_sq (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1) (x ⟨q.1 - 1 - 1, by omega⟩)
      rw [hdh2, castObj_zero, smul_zero, smul_zero, zero_add]
      have hdv2' : K.d_v (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1 + 1)
          (K.d_v (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1) (x ⟨q.1 - 1 - 1, by omega⟩)) = 0 := hdv2
      have hdv_cast :
          castObj K (by omega : r - (q.1 - 1 - 1 : Nat) = r + 1 + 1 - q.1)
            (by omega : q.1 - 1 - 1 + 1 + 1 = q.1)
            (K.d_v (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1 + 1)
              (K.d_v (r - (q.1 - 1 - 1 : Nat)) (q.1 - 1 - 1) (x ⟨q.1 - 1 - 1, by omega⟩))) = 0 := by
        rw [hdv2', castObj_zero]
      rw [hdv_cast, add_zero]
      have hcomm := K.comm (r - (q.1 - 1 : Nat)) (q.1 - 1) (x ⟨q.1 - 1, by omega⟩)
      rw [← hcomm]
      rw [← add_zsmul]
      have hsum : (-1 : Int) ^ q.1 + (-1 : Int) ^ (q.1 - 1) = 0 := by
        have hqeq : q.1 = (q.1 - 1) + 1 := by omega
        conv_lhs => rw [hqeq]
        exact neg_one_pow_add_succ (q.1 - 1)
      rw [hsum, zero_zsmul]

/-! ### Core Ascent (Staircase) and Descent Lemmas -/

private lemma dTot_apply_zero {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (x : Tot K r) :
    dTot K r x ⟨0, Nat.zero_lt_succ N⟩ =
      castObj K (by omega : r - (0 : Nat) + 1 = r + 1 - (0 : Nat)) rfl
        (K.d_h (r - (0 : Nat)) 0 (x ⟨0, Nat.zero_lt_succ N⟩)) := by
  simp only [dTot, ↓reduceDIte]

private lemma dTot_apply_pos {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (r : Int) (x : Tot K r) (q : Fin (N + 1)) (hq : q.1 ≠ 0) :
    dTot K r x q =
      ((-1 : Int) ^ q.1) •
        castObj K (by omega : r - (q.1 : Int) + 1 = r + 1 - (q.1 : Int)) rfl
          (K.d_h (r - (q.1 : Int)) q.1 (x q)) +
      castObj K (by omega : r - ((q.1 - 1 : Nat) : Int) = r + 1 - (q.1 : Int))
        (by omega : q.1 - 1 + 1 = q.1)
        (K.d_v (r - ((q.1 - 1 : Nat) : Int)) (q.1 - 1) (x ⟨q.1 - 1, by omega⟩)) := by
  simp only [dTot, dif_neg hq]

private theorem staircase_bot_cocycle {R : Type} [CommRing R] {N : Nat} (hN : 1 ≤ N)
    (K : DoubleComplex R N) (p : Int) (z₀ : K.obj p N) (w : K.obj (p + N + 1) 0)
    (hs : IsStaircase K p z₀ w) :
    IsE2BotCocycle K (p + N + 1) w := by
  rcases hs with ⟨z, _, hpos, hbot⟩
  have hsq0 := congrFun (dTot_sq K (p + N) z) ⟨0, Nat.zero_lt_succ N⟩
  have hsq1 := congrFun (dTot_sq K (p + N) z) ⟨1, by omega⟩
  simp only [Pi.zero_apply] at hsq0 hsq1
  have hbot' : dTot K (p + N) z ⟨0, Nat.zero_lt_succ N⟩ =
      castObj K (by omega : p + N + 1 = (p + N : Int) + 1 - (0 : Nat)) rfl w :=
    (castObj_eq_iff K _ _ _ _).mp hbot
  constructor
  · rw [dTot_apply_pos K (p + N + 1) (dTot K (p + N) z) ⟨1, by omega⟩ Nat.one_ne_zero] at hsq1
    rw [hpos ⟨1, by omega⟩ Nat.zero_lt_one, map_zero, castObj_zero, smul_zero, zero_add] at hsq1
    dsimp only at hsq1
    rw [hbot', castObj_d_v, castObj_castObj] at hsq1
    have h1 := (castObj_eq_iff K _ _ _ _).mp hsq1
    rw [castObj_zero] at h1
    exact h1
  · rw [dTot_apply_zero K (p + N + 1) (dTot K (p + N) z)] at hsq0
    rw [hbot', castObj_d_h, castObj_castObj] at hsq0
    have h0 := (castObj_eq_iff K _ _ _ _).mp hsq0
    rw [castObj_zero] at h0
    exact h0

private theorem staircase_exists {R : Type} [CommRing R] {N : Nat} (hN : 1 ≤ N)
    (K : DoubleComplex R N) (hvc : VerticalConcentrated K)
    (p : Int) (z₀ : K.obj p N) (hcoc : IsE2TopCocycle K hN p z₀) :
    ∃ w : K.obj (p + N + 1) 0, IsE2BotCocycle K (p + N + 1) w ∧ IsStaircase K p z₀ w := by
  rcases hcoc with ⟨u, hu⟩
  -- Build z by downward induction on k from N down to 1
  have hstep : ∀ k : Nat, 1 ≤ k → k ≤ N →
      ∃ z : Tot K (p + N),
        castObj K (by omega : (p + N : Int) - (N : Int) = p) rfl (z ⟨N, Nat.lt_succ_self N⟩) = z₀ ∧
        (∀ q : Fin (N + 1), k ≤ q.1 → dTot K (p + N) z q = 0) := by
    intro k
    induction hdiff : N - k generalizing k with
    | zero =>
      intro hk1 hkN
      have hk_eq : k = N := by omega
      subst k
      let z : Tot K (p + N) :=
        singleTot K (p + N) N (castObj K (by omega : p = (p + N : Int) - (N : Int)) rfl z₀) +
        singleTot K (p + N) (N - 1)
          (-((-1 : Int) ^ N) • castObj K (by omega : p + 1 = (p + N : Int) - (N - 1 : Nat)) rfl u)
      refine ⟨z, ?_, ?_⟩
      · simp only [z, Pi.add_apply, singleTot_self]
        rw [singleTot_ne K (p + N) (N - 1) _ ⟨N, Nat.lt_succ_self N⟩ (by show N ≠ N - 1; omega),
          add_zero, castObj_castObj, castObj_rfl]
      · intro q hq
        have hqN : q.1 = N := Nat.le_antisymm (Nat.lt_succ_iff.mp q.2) hq
        have hq_eq : q = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hqN
        rw [hq_eq]
        simp only [dTot, show N ≠ 0 by omega, ↓reduceDIte, z, Pi.add_apply, singleTot_self]
        rw [singleTot_ne K (p + N) (N - 1) _ ⟨N, Nat.lt_succ_self N⟩ (by show N ≠ N - 1; omega),
          singleTot_ne K (p + N) N _ ⟨N - 1, by omega⟩ (by show N - 1 ≠ N; omega), add_zero, zero_add]
        rw [neg_zsmul, LinearMap.map_neg, LinearMap.map_smul_of_tower, castObj_d_h, castObj_d_v,
          castObj_neg, castObj_zsmul, castObj_castObj, castObj_castObj]
        have hu' : castObj K (by omega : p + 1 = (p + N : Int) + 1 - (N : Int))
            (by omega : N - 1 + 1 = N) (K.d_v (p + 1) (N - 1) u) =
            castObj K (by omega : p + 1 = (p + N : Int) + 1 - (N : Int)) rfl (K.d_h p N z₀) := by
          rw [← hu, castObj_castObj]
        rw [hu', add_neg_cancel]
    | succ d ih =>
      intro hk1 hkN
      have hk1' : 1 ≤ k + 1 := by omega
      have hkN' : k + 1 ≤ N := by omega
      rcases ih (k + 1) (by omega) hk1' hkN' with ⟨z, htop, hvan⟩
      -- At q = k (0 < k < N), let t = (-1)^k • d_h(z_k). Show d_v(t) = 0.
      have hsq := congrFun (dTot_sq K (p + N) z) ⟨k + 1, by omega⟩
      simp only [Pi.zero_apply] at hsq
      have hk1_ne : k + 1 ≠ 0 := by omega
      have hk_ne : k ≠ 0 := by omega
      rw [dTot_apply_pos K (p + N + 1) (dTot K (p + N) z) ⟨k + 1, by omega⟩ hk1_ne] at hsq
      rw [hvan ⟨k + 1, by omega⟩ le_rfl, map_zero, castObj_zero, smul_zero, zero_add] at hsq
      have hdv_zero : K.d_v ((p + N : Int) + 1 - (k : Int)) k (dTot K (p + N) z ⟨k, by omega⟩) = 0 := by
        have h1 := (castObj_eq_iff K _ _ _ _).mp hsq
        rw [castObj_zero] at h1
        exact h1
      rcases hvc ((p + N : Int) + 1 - (k : Int)) k (by omega) (by omega)
        (dTot K (p + N) z ⟨k, by omega⟩) hdv_zero with ⟨v, hv⟩
      let z' : Tot K (p + N) :=
        z - singleTot K (p + N) (k - 1)
          (castObj K (by omega : (p + N : Int) + 1 - (k : Int) = (p + N : Int) - (k - 1 : Nat)) rfl v)
      refine ⟨z', ?_, ?_⟩
      · simp only [z', Pi.sub_apply]
        rw [singleTot_ne K (p + N) (k - 1) _ ⟨N, Nat.lt_succ_self N⟩ (by show N ≠ k - 1; omega), sub_zero]
        exact htop
      · intro q hq
        rw [dTot_sub]
        simp only [Pi.sub_apply]
        by_cases hqk : q.1 = k
        · have hq_eq : q = ⟨k, by omega⟩ := Fin.ext hqk
          rw [hq_eq]
          simp only [dTot, dif_neg hk_ne, singleTot_self]
          rw [singleTot_ne K (p + N) (k - 1) _ ⟨k, by omega⟩ (by show k ≠ k - 1; omega),
            map_zero, castObj_zero, smul_zero, zero_add,
            castObj_d_v, castObj_castObj, hv]
          simp only [dTot, dif_neg hk_ne, sub_self]
        · have hqgt : k + 1 ≤ q.1 := by omega
          rw [hvan q hqgt]
          have hq0 : q.1 ≠ 0 := by omega
          simp only [dTot, dif_neg hq0]
          rw [singleTot_ne K (p + N) (k - 1) _ q (by omega),
            singleTot_ne K (p + N) (k - 1) _ ⟨q.1 - 1, by omega⟩ (by show q.1 - 1 ≠ k - 1; omega),
            map_zero, map_zero, castObj_zero, castObj_zero, smul_zero, add_zero, sub_self]
  rcases hstep 1 le_rfl hN with ⟨z, htop, hvan⟩
  let w : K.obj (p + N + 1) 0 :=
    castObj K (by omega : (p + N : Int) + 1 - (0 : Nat) = p + N + 1) rfl
      (dTot K (p + N) z ⟨0, Nat.zero_lt_succ N⟩)
  have hs : IsStaircase K p z₀ w := ⟨z, htop, fun q hq => hvan q hq, rfl⟩
  exact ⟨w, staircase_bot_cocycle hN K p z₀ w hs, hs⟩

private theorem descent_lemma {R : Type} [CommRing R] {N : Nat} (hN : 1 ≤ N)
    (K : DoubleComplex R N) (hvc : VerticalConcentrated K)
    (r : Int) (x : Tot K r)
    (hpos : ∀ q : Fin (N + 1), 0 < q.1 → dTot K r x q = 0)
    (htop : x ⟨N, Nat.lt_succ_self N⟩ = 0) :
    ∃ (y : Tot K (r - 1)) (b : K.obj r 0),
      K.d_v r 0 b = 0 ∧
      x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y) = embedBot K r b := by
  have hstep : ∀ k : Nat, 1 ≤ k → k ≤ N →
      ∀ x : Tot K r,
        (∀ q : Fin (N + 1), 0 < q.1 → dTot K r x q = 0) →
        (∀ q : Fin (N + 1), k ≤ q.1 → x q = 0) →
        ∃ y : Tot K (r - 1),
          ∀ q : Fin (N + 1), 1 ≤ q.1 →
            (x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y)) q = 0 := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ m ih =>
      intro _ hmN x hxpos hxvan
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨0, fun q hq => ?_⟩
        rw [dTot_zero, Pi.sub_apply, castTot_apply, Pi.zero_apply, castObj_zero, sub_zero]
        exact hxvan q hq
      · -- 0 < m < N; show d_v(x_m) = 0 from (dTot x)_{m+1} = 0
        have hm1 : 1 ≤ m := by omega
        have hmN' : m ≤ N := by omega
        have hd := hxpos ⟨m + 1, by omega⟩ (Nat.succ_pos m)
        simp only [dTot, show m + 1 ≠ 0 by omega, ↓reduceDIte] at hd
        rw [hxvan ⟨m + 1, by omega⟩ le_rfl, map_zero, castObj_zero, smul_zero, zero_add] at hd
        have hdv0 : K.d_v (r - (m : Int)) m (x ⟨m, by omega⟩) = 0 := by
          have h1 := (castObj_eq_iff K _ _ _ _).mp hd
          rw [castObj_zero] at h1
          exact h1
        rcases hvc (r - (m : Int)) m (by omega) (by omega) (x ⟨m, by omega⟩) hdv0 with ⟨v, hv⟩
        let y₁ : Tot K (r - 1) :=
          singleTot K (r - 1) (m - 1)
            (castObj K (by omega : r - (m : Int) = (r - 1 : Int) - (m - 1 : Nat)) rfl v)
        let x₁ : Tot K r := x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y₁)
        have hx₁pos : ∀ q : Fin (N + 1), 0 < q.1 → dTot K r x₁ q = 0 := by
          intro q hq
          rw [dTot_sub, Pi.sub_apply, hxpos q hq, ← castTot_dTot K (by omega : (r - 1 : Int) + 1 = r),
            dTot_sq, castTot_apply, Pi.zero_apply, castObj_zero, sub_self]
        have hx₁van : ∀ q : Fin (N + 1), m ≤ q.1 → x₁ q = 0 := by
          intro q hq
          simp only [x₁, Pi.sub_apply, castTot_apply]
          by_cases hqm : q.1 = m
          · have hq_eq : q = ⟨m, by omega⟩ := Fin.ext hqm
            rw [hq_eq]
            simp only [dTot, show m ≠ 0 by omega, ↓reduceDIte, y₁, singleTot_self]
            rw [singleTot_ne K (r - 1) (m - 1) _ ⟨m, by omega⟩ (by show m ≠ m - 1; omega),
              map_zero, castObj_zero, smul_zero, zero_add,
              castObj_d_v, castObj_castObj, castObj_castObj, hv, sub_self]
          · have hqm1 : m + 1 ≤ q.1 := by omega
            rw [hxvan q hqm1]
            have hq0 : q.1 ≠ 0 := by omega
            simp only [dTot, dif_neg hq0, y₁]
            rw [singleTot_ne K (r - 1) (m - 1) _ q (by omega),
              singleTot_ne K (r - 1) (m - 1) _ ⟨q.1 - 1, by omega⟩ (by show q.1 - 1 ≠ m - 1; omega),
              map_zero, map_zero, castObj_zero, castObj_zero, smul_zero, add_zero, castObj_zero,
              sub_self]
        rcases ih hm1 hmN' x₁ hx₁pos hx₁van with ⟨y₂, hy₂⟩
        refine ⟨y₁ + y₂, fun q hq => ?_⟩
        have heq : x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) (y₁ + y₂)) =
            x₁ - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y₂) := by
          rw [dTot_add, castTot_add, sub_sub]
        rw [heq]
        exact hy₂ q hq
  have hvanN : ∀ q : Fin (N + 1), N ≤ q.1 → x q = 0 := by
    intro q hq
    have hq_eq : q = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp q.2) hq)
    subst hq_eq
    exact htop
  rcases hstep N hN le_rfl x hpos hvanN with ⟨y, hy⟩
  let x' : Tot K r := x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y)
  let b : K.obj r 0 := castObj K (by omega : r - (0 : Nat) = r) rfl (x' ⟨0, Nat.zero_lt_succ N⟩)
  have hx'eq : x' = embedBot K r b := by
    funext q
    by_cases hq0 : q.1 = 0
    · have hq_eq : q = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hq0
      subst hq_eq
      simp only [embedBot, ↓reduceDIte, b]
      rw [castObj_castObj, castObj_rfl]
    · simp only [embedBot, dif_neg hq0]
      exact hy q (by omega)
  have hdvb : K.d_v r 0 b = 0 := by
    have hdx' : dTot K r x' ⟨1, by omega⟩ = 0 := by
      simp only [x']
      rw [dTot_sub, Pi.sub_apply, hpos ⟨1, by omega⟩ Nat.zero_lt_one,
        ← castTot_dTot K (by omega : (r - 1 : Int) + 1 = r), dTot_sq,
        castTot_apply, Pi.zero_apply, castObj_zero, sub_self]
    rw [hx'eq, dTot_embedBot_pos K r b ⟨1, by omega⟩ Nat.zero_lt_one] at hdx'
    simp only [↓reduceDIte] at hdx'
    have h1 := (castObj_eq_iff K _ _ _ _).mp hdx'
    rw [castObj_zero] at h1
    exact h1
  exact ⟨y, b, hdvb, hx'eq⟩

/-! ### Part 1 (remaining): Well-definedness and linearity of `d_{N+1}^{p, N}` -/

private theorem staircase_well_defined {R : Type} [CommRing R] {N : Nat} (hN : 1 ≤ N)
    (K : DoubleComplex R N) (hvc : VerticalConcentrated K)
    (p : Int) (z₀ z₀' : K.obj p N) (w w' : K.obj (p + N + 1) 0)
    (hs : IsStaircase K p z₀ w) (hs' : IsStaircase K p z₀' w')
    (hcob : IsE2TopCoboundary K hN p (z₀ - z₀')) :
    IsE2BotCoboundary K (p + N + 1) (w - w') := by
  rcases hs with ⟨z, htop, hpos, hbot⟩
  rcases hs' with ⟨z', htop', hpos', hbot'⟩
  rcases hcob with ⟨u, v, huv⟩
  let y₀ : Tot K (p + N - 1) :=
    singleTot K (p + N - 1) N
      (((-1 : Int) ^ N) • castObj K (by omega : p - 1 = (p + N - 1 : Int) - (N : Int)) rfl v) +
    singleTot K (p + N - 1) (N - 1)
      (castObj K (by omega : p = (p + N - 1 : Int) - (N - 1 : Nat)) rfl u)
  let Δ : Tot K (p + N) :=
    (z - z') - castTot K (by omega : (p + N - 1 : Int) + 1 = p + N) (dTot K (p + N - 1) y₀)
  have hΔpos : ∀ q : Fin (N + 1), 0 < q.1 → dTot K (p + N) Δ q = 0 := by
    intro q hq
    simp only [Δ]
    rw [dTot_sub, dTot_sub, Pi.sub_apply, Pi.sub_apply, hpos q hq, hpos' q hq, sub_self,
      ← castTot_dTot K (by omega : (p + N - 1 : Int) + 1 = p + N), dTot_sq,
      castTot_apply, Pi.zero_apply, castObj_zero, sub_self]
  have hΔtop : Δ ⟨N, Nat.lt_succ_self N⟩ = 0 := by
    simp only [Δ, Pi.sub_apply, castTot_apply]
    have hzz' : z ⟨N, Nat.lt_succ_self N⟩ - z' ⟨N, Nat.lt_succ_self N⟩ =
        castObj K (by omega : p = (p + N : Int) - (N : Int)) rfl (z₀ - z₀') := by
      rw [castObj_sub, (castObj_eq_iff K _ _ _ _).mp htop, (castObj_eq_iff K _ _ _ _).mp htop']
    rw [hzz']
    simp only [dTot, show N ≠ 0 by omega, ↓reduceDIte, y₀, Pi.add_apply, singleTot_self]
    rw [singleTot_ne K (p + N - 1) (N - 1) _ ⟨N, Nat.lt_succ_self N⟩ (by show N ≠ N - 1; omega),
        singleTot_ne K (p + N - 1) N _ ⟨N - 1, by omega⟩ (by show N - 1 ≠ N; omega), add_zero, zero_add]
    simp only [LinearMap.map_smul_of_tower, castObj_add, castObj_zsmul, castObj_d_h, castObj_d_v,
      castObj_castObj, ← mul_zsmul]
    have hsq1 : ((-1 : Int) ^ N) * ((-1 : Int) ^ N) = 1 := by
      rw [← mul_pow]; simp
    rw [hsq1, one_zsmul, huv, castObj_add, castObj_castObj, castObj_castObj]
    exact sub_eq_zero.mpr (add_comm _ _)
  rcases descent_lemma hN K hvc (p + N) Δ hΔpos hΔtop with ⟨y₁, b, hdvb, hΔeq⟩
  have hbot_eq : dTot K (p + N) Δ ⟨0, Nat.zero_lt_succ N⟩ =
      castObj K (by omega : p + N + 1 = (p + N : Int) + 1 - (0 : Nat)) rfl (w - w') := by
    simp only [Δ]
    rw [dTot_sub, dTot_sub, Pi.sub_apply, Pi.sub_apply,
      ← castTot_dTot K (by omega : (p + N - 1 : Int) + 1 = p + N), dTot_sq,
      castTot_apply, Pi.zero_apply, castObj_zero, sub_zero,
      (castObj_eq_iff K _ _ _ _).mp hbot, (castObj_eq_iff K _ _ _ _).mp hbot', castObj_sub]
  have hdΔ : dTot K (p + N) Δ ⟨0, Nat.zero_lt_succ N⟩ =
      dTot K (p + N) (embedBot K (p + N) b) ⟨0, Nat.zero_lt_succ N⟩ := by
    conv_rhs =>
      rw [← hΔeq, dTot_sub, Pi.sub_apply,
        ← castTot_dTot K (by omega : (p + N - 1 : Int) + 1 = p + N), dTot_sq,
        castTot_apply, Pi.zero_apply, castObj_zero, sub_zero]
  rw [hbot_eq, dTot_embedBot_zero] at hdΔ
  refine ⟨castObj K (by omega : p + N = (p + N + 1) - 1) rfl b, ?_, ?_⟩
  · rw [castObj_d_v, hdvb, castObj_zero]
  · rw [castObj_d_h, castObj_castObj]
    have h1 := (castObj_eq_iff K _ _ _ _).mp hdΔ
    simpa [castObj_castObj] using h1

private theorem staircase_linear {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    (p : Int) (a b : R) (z₁ z₂ : K.obj p N) (w₁ w₂ : K.obj (p + N + 1) 0)
    (hs₁ : IsStaircase K p z₁ w₁) (hs₂ : IsStaircase K p z₂ w₂) :
    IsStaircase K p (a • z₁ + b • z₂) (a • w₁ + b • w₂) := by
  rcases hs₁ with ⟨x₁, htop₁, hpos₁, hbot₁⟩
  rcases hs₂ with ⟨x₂, htop₂, hpos₂, hbot₂⟩
  refine ⟨a • x₁ + b • x₂, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, castObj_add, castObj_smul, htop₁, htop₂]
  · intro q hq
    rw [dTot_add, dTot_smul, dTot_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      hpos₁ q hq, hpos₂ q hq, smul_zero, smul_zero, add_zero]
  · rw [dTot_add, dTot_smul, dTot_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      castObj_add, castObj_smul, castObj_smul, hbot₁, hbot₂]

/-! ### Part 2 (second half): Exact hypercohomology short exact sequence -/

private theorem hypercohom_exact {R : Type} [CommRing R] {N : Nat} (hN : 1 ≤ N)
    (K : DoubleComplex R N) (hvc : VerticalConcentrated K) (r : Int) :
    (∀ (z₀ : K.obj (r - N) N) (w : K.obj (r - N + N + 1) 0),
      IsStaircase K (r - N) z₀ w →
      (IsE2BotCoboundary K (r - N + N + 1) w ↔
        ∃ x : Tot K r, dTot K r x = 0 ∧ x ⟨N, Nat.lt_succ_self N⟩ = z₀)) ∧
    (∀ (x : Tot K r), dTot K r x = 0 →
      (IsE2TopCoboundary K hN (r - N) (x ⟨N, Nat.lt_succ_self N⟩) ↔
        ∃ (w : K.obj r 0) (y : Tot K (r - 1)),
          IsE2BotCocycle K r w ∧
          x - embedBot K r w =
            castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y))) ∧
    (∀ (w : K.obj r 0), IsE2BotCocycle K r w →
      ((∃ y : Tot K (r - 1),
          embedBot K r w =
            castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y)) ↔
        ∃ (z₀ : K.obj (r - N - 1) N) (w' : K.obj (r - N - 1 + N + 1) 0),
          IsStaircase K (r - N - 1) z₀ w' ∧
          IsE2BotCoboundary K r
            (w - castObj K (by omega : r - N - 1 + N + 1 = r) rfl w'))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (2a) ker(d_{N+1}) = image of H^r(Tot K) → E_2^{r-N, N}
    intro z₀ w hs
    constructor
    · rintro ⟨b, hdvb, hwb⟩
      rcases hs with ⟨z, htop, hpos, hbot⟩
      let x : Tot K r :=
        castTot K (by omega : (r - (N : Int)) + (N : Int) = r) z -
        embedBot K r (castObj K (by omega : r - (N : Int) + (N : Int) + 1 - 1 = r) rfl b)
      refine ⟨x, ?_, ?_⟩
      · funext q
        simp only [x, dTot_sub, Pi.sub_apply, Pi.zero_apply]
        by_cases hq0 : q.1 = 0
        · have hq_eq : q = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hq0
          subst hq_eq
          rw [← castTot_dTot K (by omega : (r - (N : Int)) + (N : Int) = r), castTot_apply,
            dTot_embedBot_zero, (castObj_eq_iff K _ _ _ _).mp hbot, hwb,
            castObj_d_h, castObj_castObj, castObj_castObj, castObj_castObj, sub_self]
        · rw [← castTot_dTot K (by omega : (r - (N : Int)) + (N : Int) = r), castTot_apply,
            hpos q (by omega), castObj_zero, dTot_embedBot_pos K r _ q (by omega)]
          split_ifs
          · rw [castObj_d_v, hdvb, castObj_zero, castObj_zero, sub_self]
          · simp
      · simp only [x, Pi.sub_apply, castTot_apply, embedBot, show N ≠ 0 by omega, ↓reduceDIte,
          sub_zero]
        exact htop
    · rintro ⟨x, hx0, hxtop⟩
      have hs0 : IsStaircase K (r - N) z₀ 0 := by
        refine ⟨castTot K (by omega : r = (r - (N : Int)) + (N : Int)) x, ?_, ?_, ?_⟩
        · rw [castTot_apply, castObj_castObj, castObj_rfl]
          exact hxtop
        · intro q hq
          rw [← castTot_dTot K (by omega : r = (r - (N : Int)) + (N : Int)), hx0,
            castTot_apply, Pi.zero_apply, castObj_zero]
        · rw [← castTot_dTot K (by omega : r = (r - (N : Int)) + (N : Int)), hx0,
            castTot_apply, Pi.zero_apply, castObj_zero, castObj_zero]
      have hcob0 : IsE2TopCoboundary K hN (r - N) (z₀ - z₀) := by
        rw [sub_self]
        exact ⟨0, 0, by simp [map_zero, castObj_zero]⟩
      have hres := staircase_well_defined hN K hvc (r - N) z₀ z₀ w 0 hs hs0 hcob0
      simpa using hres
  · -- (2b) Kernel of H^r(Tot K) → E_2^{r-N, N} = image of E_2^{r, 0} → H^r(Tot K)
    intro x hx0
    constructor
    · rintro ⟨u, v, huv⟩
      let y₀ : Tot K (r - 1) :=
        singleTot K (r - 1) N
          (((-1 : Int) ^ N) • castObj K (by omega : r - (N : Int) - 1 = (r - 1 : Int) - (N : Int)) rfl v) +
        singleTot K (r - 1) (N - 1)
          (castObj K (by omega : r - (N : Int) = (r - 1 : Int) - (N - 1 : Nat)) rfl u)
      let x' : Tot K r := x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y₀)
      have hx'0 : dTot K r x' = 0 := by
        simp only [x']
        rw [dTot_sub, hx0, ← castTot_dTot K (by omega : (r - 1 : Int) + 1 = r), dTot_sq]
        funext q; simp [castTot_apply, castObj_zero]
      have hx'top : x' ⟨N, Nat.lt_succ_self N⟩ = 0 := by
        simp only [x', Pi.sub_apply, castTot_apply]
        simp only [dTot, show N ≠ 0 by omega, ↓reduceDIte, y₀, Pi.add_apply, singleTot_self]
        rw [singleTot_ne K (r - 1) (N - 1) _ ⟨N, Nat.lt_succ_self N⟩ (by show N ≠ N - 1; omega),
            singleTot_ne K (r - 1) N _ ⟨N - 1, by omega⟩ (by show N - 1 ≠ N; omega), add_zero, zero_add]
        simp only [LinearMap.map_smul_of_tower, castObj_add, castObj_zsmul, castObj_d_h, castObj_d_v,
          castObj_castObj, ← mul_zsmul]
        have hsq1 : ((-1 : Int) ^ N) * ((-1 : Int) ^ N) = 1 := by
          rw [← mul_pow]; simp
        rw [hsq1, one_zsmul, huv]
        exact sub_eq_zero.mpr (add_comm _ _)
      rcases descent_lemma hN K hvc r x' (fun q _ => by rw [hx'0]; rfl) hx'top with
        ⟨y₁, w, hdvw, hx'eq⟩
      have hdhw : K.d_h r 0 w = 0 := by
        have h0 := congrFun (dTot_sub K r x' (castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y₁)))
          ⟨0, Nat.zero_lt_succ N⟩
        rw [hx'eq, dTot_embedBot_zero, hx'0,
          ← castTot_dTot K (by omega : (r - 1 : Int) + 1 = r), dTot_sq] at h0
        simp only [Pi.zero_apply, Pi.sub_apply, castTot_apply, castObj_zero, sub_self] at h0
        have h1 := (castObj_eq_iff K _ _ _ _).mp h0; rw [castObj_zero] at h1; exact h1
      refine ⟨w, y₀ + y₁, ⟨hdvw, hdhw⟩, ?_⟩
      rw [dTot_add, castTot_add]
      have hsub : x - castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y₀) -
          castTot K (by omega : (r - 1 : Int) + 1 = r) (dTot K (r - 1) y₁) = embedBot K r w := hx'eq
      rw [sub_sub] at hsub
      exact sub_eq_of_eq_add' (eq_add_of_sub_eq hsub)
    · rintro ⟨w, y, _, hxy⟩
      have htop := congrFun hxy ⟨N, Nat.lt_succ_self N⟩
      simp only [Pi.sub_apply, embedBot, show N ≠ 0 by omega, ↓reduceDIte, sub_zero,
        castTot_apply] at htop
      rw [htop]
      simp only [dTot, show N ≠ 0 by omega, ↓reduceDIte]
      rw [castObj_add, castObj_zsmul, castObj_castObj, castObj_castObj]
      refine ⟨castObj K (by omega : (r - 1 : Int) - (N - 1 : Nat) = r - (N : Int)) rfl
          (y ⟨N - 1, by omega⟩),
        ((-1 : Int) ^ N) •
          castObj K (by omega : (r - 1 : Int) - (N : Int) = r - (N : Int) - 1) rfl
          (y ⟨N, Nat.lt_succ_self N⟩), ?_⟩
      rw [LinearMap.map_smul_of_tower, castObj_d_h, castObj_d_v, castObj_zsmul,
        castObj_castObj, castObj_castObj, add_comm]
  · -- (2c) Kernel of E_2^{r, 0} → H^r(Tot K) = im(d_{N+1}^{r-N-1, N})
    intro w _
    constructor
    · rintro ⟨y, hy⟩
      let y' : Tot K (r - N - 1 + N) := castTot K (by omega : r - 1 = r - (N : Int) - 1 + (N : Int)) y
      let z₀ : K.obj (r - N - 1) N :=
        castObj K (by omega : (r - (N : Int) - 1 + (N : Int)) - (N : Int) = r - (N : Int) - 1) rfl
          (y' ⟨N, Nat.lt_succ_self N⟩)
      let w' : K.obj (r - N - 1 + N + 1) 0 :=
        castObj K (by omega : r = r - (N : Int) - 1 + (N : Int) + 1) rfl w
      refine ⟨z₀, w', ⟨y', rfl, ?_, ?_⟩, ?_⟩
      · intro q hq
        rw [← castTot_dTot K (by omega : r - 1 = r - (N : Int) - 1 + (N : Int)),
          castTot_apply]
        have hyq := congrFun hy q
        rw [castTot_apply] at hyq
        simp only [embedBot, show q.1 ≠ 0 by omega, ↓reduceDIte] at hyq
        have h0 : dTot K (r - 1) y q = 0 := by
          have h1 := (castObj_eq_iff K _ _ _ _).mp hyq.symm
          rw [castObj_zero] at h1
          exact h1
        rw [h0, castObj_zero]
      · rw [← castTot_dTot K (by omega : r - 1 = r - (N : Int) - 1 + (N : Int)),
          castTot_apply, castObj_castObj]
        have hy0 := congrFun hy ⟨0, Nat.zero_lt_succ N⟩
        rw [castTot_apply] at hy0
        simp only [embedBot, ↓reduceDIte] at hy0
        have h0 : dTot K (r - 1) y ⟨0, Nat.zero_lt_succ N⟩ =
            castObj K (by omega : r = (r - 1 : Int) + 1 - (0 : Nat)) rfl w := by
          have h1 := (castObj_eq_iff K _ _ _ _).mp hy0.symm
          simpa [castObj_castObj] using h1
        rw [h0, castObj_castObj]
      · simp only [w', castObj_castObj, castObj_rfl, sub_self]
        exact ⟨0, map_zero _, by rw [map_zero, castObj_zero]⟩
    · rintro ⟨z₀, w', ⟨y', _, hpos', hbot'⟩, ⟨b, hdvb, hwb⟩⟩
      let y : Tot K (r - 1) :=
        castTot K (by omega : r - (N : Int) - 1 + (N : Int) = r - 1) y' + embedBot K (r - 1) b
      refine ⟨y, ?_⟩
      funext q
      rw [castTot_apply, dTot_add, Pi.add_apply, castObj_add]
      by_cases hq0 : q.1 = 0
      · have hq_eq : q = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hq0
        subst hq_eq
        simp only [embedBot, ↓reduceDIte]
        rw [← castTot_dTot K (by omega : r - (N : Int) - 1 + (N : Int) = r - 1),
          castTot_apply, dTot_embedBot_zero, castObj_castObj, castObj_castObj,
          (castObj_eq_iff K _ _ _ _).mp hbot', castObj_castObj]
        have hweq : w = castObj K (by omega : r - (N : Int) - 1 + (N : Int) + 1 = r) rfl w' +
            castObj K (by omega : r - 1 + 1 = r) rfl (K.d_h (r - 1) 0 b) :=
          eq_add_of_sub_eq' (by simpa [add_comm] using hwb)
        rw [hweq, castObj_add, castObj_castObj, castObj_castObj]
      · simp only [embedBot, dif_neg hq0]
        rw [← castTot_dTot K (by omega : r - (N : Int) - 1 + (N : Int) = r - 1),
          castTot_apply, hpos' q (by omega), castObj_zero, castObj_zero, zero_add,
          dTot_embedBot_pos K (r - 1) b q (by omega)]
        split_ifs
        · rw [hdvb, castObj_zero, castObj_zero]
        · rw [castObj_zero]

/-! ### Part 3: Explicit Čech–Koszul double complex on `ℙ^1` via `ℤ →₀ k` -/

private theorem p1_h0_neg (k : Type) [CommRing k] (d : ℤ) (hd : d < 0)
    (s : P1U0 k × P1U1 k d) (h : checkDiff k d s = 0) :
    s = (⟨0, by simp⟩, ⟨0, by simp⟩) := by
  have heq : s.1.1 = s.2.1 := (sub_eq_zero.mp h).symm
  have h1 : s.1.1 = 0 := by
    ext m
    by_contra hne
    have hge : 0 ≤ m := s.1.2 m hne
    have hle : m ≤ d := s.2.2 m (by rwa [← heq])
    omega
  have h2 : s.2.1 = 0 := by rw [← heq, h1]
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

private theorem p1_h1_ge_neg_one (k : Type) [CommRing k] (d : ℤ) (hd : -1 ≤ d)
    (f : ℤ →₀ k) :
    ∃ s : P1U0 k × P1U1 k d, checkDiff k d s = f := by
  let fPos : ℤ →₀ k := f.filter (fun m => 0 ≤ m)
  let fNeg : ℤ →₀ k := f.filter (fun m => m < 0)
  have hPos : ∀ m : ℤ, (-fPos) m ≠ 0 → 0 ≤ m := by
    intro m hm
    have hm' : fPos m ≠ 0 := by simpa using hm
    by_contra hlt
    simp [fPos, Finsupp.filter_apply_neg, hlt] at hm'
  have hNeg : ∀ m : ℤ, fNeg m ≠ 0 → m ≤ d := by
    intro m hm
    by_contra hgt
    have hnot : ¬ (m < 0) := by omega
    simp [fNeg, Finsupp.filter_apply_neg, hnot] at hm
  refine ⟨(⟨-fPos, hPos⟩, ⟨fNeg, hNeg⟩), ?_⟩
  ext m
  simp only [checkDiff, sub_neg_eq_add, fPos, fNeg]
  by_cases hm : 0 ≤ m
  · have hlt : ¬ (m < 0) := by omega
    simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hm, hlt]
  · have hlt : m < 0 := by omega
    simp [Finsupp.filter_apply_neg, Finsupp.filter_apply_pos, hm, hlt]

private theorem p1_h0_zero (k : Type) [CommRing k] (s : P1U0 k × P1U1 k 0) :
    checkDiff k 0 s = 0 ↔
      ∃ c : k, s.1.1 = Finsupp.single 0 c ∧ s.2.1 = Finsupp.single 0 c := by
  constructor
  · intro h
    have heq : s.1.1 = s.2.1 := (sub_eq_zero.mp h).symm
    refine ⟨s.1.1 0, ?_, ?_⟩
    · ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Finsupp.single_eq_of_ne hm]
        by_contra hne
        have hge : 0 ≤ m := s.1.2 m hne
        have hle : m ≤ 0 := s.2.2 m (by rwa [← heq])
        omega
    · rw [← heq]
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Finsupp.single_eq_of_ne hm]
        by_contra hne
        have hge : 0 ≤ m := s.1.2 m hne
        have hle : m ≤ 0 := s.2.2 m (by rwa [← heq])
        omega
  · rintro ⟨c, h1, h2⟩
    simp [checkDiff, h1, h2]

private theorem p1_h1_neg_two (k : Type) [CommRing k] (f : ℤ →₀ k) :
    (∃ s : P1U0 k × P1U1 k (-2), checkDiff k (-2) s = f) ↔ f (-1) = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [← hs]
    have h1 : s.1.1 (-1) = 0 := by
      by_contra hne
      have := s.1.2 (-1) hne
      omega
    have h2 : s.2.1 (-1) = 0 := by
      by_contra hne
      have := s.2.2 (-1) hne
      omega
    simp [checkDiff, h1, h2]
  · intro hf
    let fPos : ℤ →₀ k := f.filter (fun m => 0 ≤ m)
    let fNeg : ℤ →₀ k := f.filter (fun m => m ≤ -2)
    have hPos : ∀ m : ℤ, (-fPos) m ≠ 0 → 0 ≤ m := by
      intro m hm
      have hm' : fPos m ≠ 0 := by simpa using hm
      by_contra hlt
      simp [fPos, Finsupp.filter_apply_neg, hlt] at hm'
    have hNeg : ∀ m : ℤ, fNeg m ≠ 0 → m ≤ -2 := by
      intro m hm
      by_contra hgt
      simp [fNeg, Finsupp.filter_apply_neg, hgt] at hm
    refine ⟨(⟨-fPos, hPos⟩, ⟨fNeg, hNeg⟩), ?_⟩
    ext m
    simp only [checkDiff, sub_neg_eq_add, fPos, fNeg]
    by_cases hm0 : 0 ≤ m
    · have hm2 : ¬ (m ≤ -2) := by omega
      simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hm0, hm2]
    · by_cases hm2 : m ≤ -2
      · simp [Finsupp.filter_apply_neg, Finsupp.filter_apply_pos, hm0, hm2]
      · have hm1 : m = -1 := by omega
        subst hm1
        simp [Finsupp.filter_apply_neg, hm2, hf]

/-! ### Explicit Koszul double complex on `ℙ^1` -/

private theorem finsupp_nsmul_zero_at {k : Type} [CommRing k] (n : ℕ) (f : ℤ →₀ k) (m : ℤ)
    (h : f m = 0) : (n • f) m = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Finsupp.add_apply, ih, h, add_zero]

private theorem finsupp_zsmul_zero_at {k : Type} [CommRing k] (n : ℤ) (f : ℤ →₀ k) (m : ℤ)
    (h : f m = 0) : (n • f) m = 0 := by
  cases n with
  | ofNat n =>
    change ((n : ℤ) • f) m = 0
    rw [natCast_zsmul]
    exact finsupp_nsmul_zero_at n f m h
  | negSucc n =>
    rw [negSucc_zsmul, Finsupp.neg_apply, finsupp_nsmul_zero_at (n + 1) f m h, neg_zero]

private noncomputable instance instAddCommGroupP1U0 (k : Type) [CommRing k] :
    AddCommGroup (P1U0 k) where
  add f g := ⟨f.1 + g.1, fun m hm => by
    by_cases hf : f.1 m = 0
    · exact g.2 m (by simpa [hf] using hm)
    · exact f.2 m hf⟩
  zero := ⟨0, by simp⟩
  neg f := ⟨-f.1, fun m hm => f.2 m (by simpa using hm)⟩
  sub f g := ⟨f.1 - g.1, fun m hm => by
    by_cases hf : f.1 m = 0
    · exact g.2 m (by simpa [hf] using hm)
    · exact f.2 m hf⟩
  nsmul n f := ⟨n • f.1, fun m hm => f.2 m (fun h => hm (finsupp_nsmul_zero_at n f.1 m h))⟩
  zsmul n f := ⟨n • f.1, fun m hm => f.2 m (fun h => hm (finsupp_zsmul_zero_at n f.1 m h))⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

private instance instAddCommGroupPUnit : AddCommGroup PUnit where
  add _ _ := PUnit.unit
  zero := PUnit.unit
  neg _ := PUnit.unit
  sub _ _ := PUnit.unit
  nsmul _ _ := PUnit.unit
  zsmul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private instance instModulePUnit (k : Type) [CommRing k] : Module k PUnit where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

private instance instModuleProd {k A B : Type} [CommRing k] [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] : Module k (A × B) where
  smul c x := (c • x.1, c • x.2)
  one_smul x := Prod.ext (one_smul k x.1) (one_smul k x.2)
  mul_smul c₁ c₂ x := Prod.ext (mul_smul c₁ c₂ x.1) (mul_smul c₁ c₂ x.2)
  smul_zero c := Prod.ext (smul_zero c) (smul_zero c)
  smul_add c x y := Prod.ext (smul_add c x.1 y.1) (smul_add c x.2 y.2)
  add_smul c₁ c₂ x := Prod.ext (add_smul c₁ c₂ x.1) (add_smul c₁ c₂ x.2)
  zero_smul x := Prod.ext (zero_smul k x.1) (zero_smul k x.2)

private noncomputable instance instModuleFinsuppInt (k : Type) [CommRing k] :
    Module k (ℤ →₀ k) where
  smul c f := f.mapRange (fun a => c * a) (mul_zero c)
  one_smul f := by
    ext m; change (f.mapRange (fun a => (1 : k) * a) (mul_zero 1)) m = f m; simp
  mul_smul c₁ c₂ f := by
    ext m
    change (f.mapRange (fun a => (c₁ * c₂) * a) (mul_zero (c₁ * c₂))) m =
      ((f.mapRange (fun a => c₂ * a) (mul_zero c₂)).mapRange (fun a => c₁ * a) (mul_zero c₁)) m
    simp [mul_assoc]
  smul_zero c := by
    ext m; change ((0 : ℤ →₀ k).mapRange (fun a => c * a) (mul_zero c)) m = 0; simp
  smul_add c f g := by
    ext m
    change ((f + g).mapRange (fun a => c * a) (mul_zero c)) m =
      (f.mapRange (fun a => c * a) (mul_zero c)) m + (g.mapRange (fun a => c * a) (mul_zero c)) m
    simp [mul_add]
  add_smul c₁ c₂ f := by
    ext m
    change (f.mapRange (fun a => (c₁ + c₂) * a) (mul_zero (c₁ + c₂))) m =
      (f.mapRange (fun a => c₁ * a) (mul_zero c₁)) m + (f.mapRange (fun a => c₂ * a) (mul_zero c₂)) m
    simp [add_mul]
  zero_smul f := by
    ext m; change (f.mapRange (fun a => (0 : k) * a) (mul_zero 0)) m = 0; simp

private noncomputable instance instModuleP1U0 (k : Type) [CommRing k] :
    Module k (P1U0 k) where
  smul c f := ⟨c • f.1, fun m hm => f.2 m (fun h => by change (f.1.mapRange (fun a => c * a) (mul_zero c)) m ≠ 0 at hm; rw [Finsupp.mapRange_apply, h, mul_zero] at hm; exact hm rfl)⟩
  one_smul f := Subtype.ext (one_smul k f.1)
  mul_smul c₁ c₂ f := Subtype.ext (mul_smul c₁ c₂ f.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c f g := Subtype.ext (smul_add c f.1 g.1)
  add_smul c₁ c₂ f := Subtype.ext (add_smul c₁ c₂ f.1)
  zero_smul f := Subtype.ext (zero_smul k f.1)

private noncomputable instance instAddCommGroupP1U1 (k : Type) [CommRing k] (d : ℤ) :
    AddCommGroup (P1U1 k d) where
  add f g := ⟨f.1 + g.1, fun m hm => by
    by_cases hf : f.1 m = 0
    · exact g.2 m (by simpa [hf] using hm)
    · exact f.2 m hf⟩
  zero := ⟨0, by simp⟩
  neg f := ⟨-f.1, fun m hm => f.2 m (by simpa using hm)⟩
  sub f g := ⟨f.1 - g.1, fun m hm => by
    by_cases hf : f.1 m = 0
    · exact g.2 m (by simpa [hf] using hm)
    · exact f.2 m hf⟩
  nsmul n f := ⟨n • f.1, fun m hm => f.2 m (fun h => hm (finsupp_nsmul_zero_at n f.1 m h))⟩
  zsmul n f := ⟨n • f.1, fun m hm => f.2 m (fun h => hm (finsupp_zsmul_zero_at n f.1 m h))⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

private noncomputable instance instModuleP1U1 (k : Type) [CommRing k] (d : ℤ) :
    Module k (P1U1 k d) where
  smul c f := ⟨c • f.1, fun m hm => f.2 m (fun h => by change (f.1.mapRange (fun a => c * a) (mul_zero c)) m ≠ 0 at hm; rw [Finsupp.mapRange_apply, h, mul_zero] at hm; exact hm rfl)⟩
  one_smul f := Subtype.ext (one_smul k f.1)
  mul_smul c₁ c₂ f := Subtype.ext (mul_smul c₁ c₂ f.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c f g := Subtype.ext (smul_add c f.1 g.1)
  add_smul c₁ c₂ f := Subtype.ext (add_smul c₁ c₂ f.1)
  zero_smul f := Subtype.ext (zero_smul k f.1)

private lemma p1u0_add_val {k : Type} [CommRing k] (f g : P1U0 k) : (f + g).1 = f.1 + g.1 := rfl
private lemma p1u0_zero_val {k : Type} [CommRing k] : (0 : P1U0 k).1 = 0 := rfl
private lemma p1u0_neg_val {k : Type} [CommRing k] (f : P1U0 k) : (-f).1 = -f.1 := rfl
private lemma p1u0_smul_val {k : Type} [CommRing k] (c : k) (f : P1U0 k) : (c • f).1 = c • f.1 := rfl
private lemma p1u1_add_val {k : Type} [CommRing k] {d : ℤ} (f g : P1U1 k d) : (f + g).1 = f.1 + g.1 := rfl
private lemma p1u1_zero_val {k : Type} [CommRing k] {d : ℤ} : (0 : P1U1 k d).1 = 0 := rfl
private lemma p1u1_neg_val {k : Type} [CommRing k] {d : ℤ} (f : P1U1 k d) : (-f).1 = -f.1 := rfl
private lemma p1u1_smul_val {k : Type} [CommRing k] {d : ℤ} (c : k) (f : P1U1 k d) : (c • f).1 = c • f.1 := rfl

private noncomputable def shiftUp {k : Type} [CommRing k] (f : ℤ →₀ k) : ℤ →₀ k :=
  f.mapDomain (fun m => m + 1)

private theorem shiftUp_apply {k : Type} [CommRing k] (f : ℤ →₀ k) (m : ℤ) :
    shiftUp f m = f (m - 1) := by
  have hinj : Function.Injective (fun n : ℤ => n + 1) := fun _ _ h => add_right_cancel h
  have heq : m = (m - 1) + 1 := by omega
  conv_lhs => rw [heq]
  exact Finsupp.mapDomain_apply hinj f (m - 1)

private theorem shiftUp_add {k : Type} [CommRing k] (f g : ℤ →₀ k) :
    shiftUp (f + g) = shiftUp f + shiftUp g :=
  Finsupp.mapDomain_add

private theorem shiftUp_smul {k : Type} [CommRing k] (c : k) (f : ℤ →₀ k) :
    shiftUp (c • f) = c • shiftUp f := by
  ext m
  rw [shiftUp_apply]
  change (f.mapRange (fun a => c * a) (mul_zero c)) (m - 1) =
    ((shiftUp f).mapRange (fun a => c * a) (mul_zero c)) m
  simp [shiftUp_apply]

private theorem shiftUp_sub {k : Type} [CommRing k] (f g : ℤ →₀ k) :
    shiftUp (f - g) = shiftUp f - shiftUp g := by
  ext m; simp [shiftUp_apply]

private theorem shiftUp_neg {k : Type} [CommRing k] (f : ℤ →₀ k) :
    shiftUp (-f) = -shiftUp f := by
  ext m; simp [shiftUp_apply]

private theorem shiftUp_single {k : Type} [CommRing k] (m : ℤ) (c : k) :
    shiftUp (Finsupp.single m c) = Finsupp.single (m + 1) c :=
  Finsupp.mapDomain_single

private noncomputable def shiftU0 {k : Type} [CommRing k] (f : P1U0 k) : P1U0 k :=
  ⟨shiftUp f.1, fun m hm => by
    rw [shiftUp_apply] at hm
    have := f.2 (m - 1) hm
    omega⟩

private noncomputable def shiftU1 {k : Type} [CommRing k] {d : ℤ} (f : P1U1 k d) : P1U1 k (d + 1) :=
  ⟨shiftUp f.1, fun m hm => by
    rw [shiftUp_apply] at hm
    have := f.2 (m - 1) hm
    omega⟩

private def liftU1 {k : Type} [CommRing k] {d : ℤ} (f : P1U1 k d) : P1U1 k (d + 1) :=
  ⟨f.1, fun m hm => by have := f.2 m hm; omega⟩

private abbrev koszulObj (k : Type) [CommRing k] (p : Int) (q : Nat) : Type :=
  match p, q with
  | Int.ofNat 0, 0 => P1U0 k × P1U1 k (-2)
  | Int.ofNat 0, 1 => ℤ →₀ k
  | Int.ofNat 1, 0 => (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1))
  | Int.ofNat 1, 1 => (ℤ →₀ k) × (ℤ →₀ k)
  | Int.ofNat 2, 0 => P1U0 k × P1U1 k 0
  | Int.ofNat 2, 1 => ℤ →₀ k
  | _, _ => PUnit

private noncomputable abbrev koszulACG (k : Type) [CommRing k] (p : Int) (q : Nat) :
    AddCommGroup (koszulObj k p q) :=
  match p, q with
  | Int.ofNat 0, 0 => Prod.instAddCommGroup
  | Int.ofNat 0, 1 => Finsupp.instAddCommGroup
  | Int.ofNat 1, 0 => Prod.instAddCommGroup
  | Int.ofNat 1, 1 => Prod.instAddCommGroup
  | Int.ofNat 2, 0 => Prod.instAddCommGroup
  | Int.ofNat 2, 1 => Finsupp.instAddCommGroup
  | Int.ofNat (_ + 3), _ => instAddCommGroupPUnit
  | Int.negSucc _, _ => instAddCommGroupPUnit
  | Int.ofNat 0, _ + 2 => instAddCommGroupPUnit
  | Int.ofNat 1, _ + 2 => instAddCommGroupPUnit
  | Int.ofNat 2, _ + 2 => instAddCommGroupPUnit

private abbrev instModulePUnitACG (k : Type) [CommRing k] :
    @Module k PUnit _ instAddCommGroupPUnit.toAddCommMonoid where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

private abbrev instModuleProdACG {k A B : Type} [CommRing k] [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] :
    @Module k (A × B) _ (@Prod.instAddCommGroup A B _ _).toAddCommMonoid where
  smul c x := (c • x.1, c • x.2)
  one_smul x := Prod.ext (one_smul k x.1) (one_smul k x.2)
  mul_smul c₁ c₂ x := Prod.ext (mul_smul c₁ c₂ x.1) (mul_smul c₁ c₂ x.2)
  smul_zero c := Prod.ext (smul_zero c) (smul_zero c)
  smul_add c x y := Prod.ext (smul_add c x.1 y.1) (smul_add c x.2 y.2)
  add_smul c₁ c₂ x := Prod.ext (add_smul c₁ c₂ x.1) (add_smul c₁ c₂ x.2)
  zero_smul x := Prod.ext (zero_smul k x.1) (zero_smul k x.2)

private noncomputable abbrev instModuleFinsuppIntACG (k : Type) [CommRing k] :
    @Module k (ℤ →₀ k) _ Finsupp.instAddCommGroup.toAddCommMonoid where
  smul c f := f.mapRange (fun a => c * a) (mul_zero c)
  one_smul f := by
    ext m; change (f.mapRange (fun a => (1 : k) * a) (mul_zero 1)) m = f m; simp
  mul_smul c₁ c₂ f := by
    ext m
    change (f.mapRange (fun a => (c₁ * c₂) * a) (mul_zero (c₁ * c₂))) m =
      ((f.mapRange (fun a => c₂ * a) (mul_zero c₂)).mapRange (fun a => c₁ * a) (mul_zero c₁)) m
    simp [mul_assoc]
  smul_zero c := by
    ext m; change ((0 : ℤ →₀ k).mapRange (fun a => c * a) (mul_zero c)) m = 0; simp
  smul_add c f g := by
    ext m
    change ((f + g).mapRange (fun a => c * a) (mul_zero c)) m =
      (f.mapRange (fun a => c * a) (mul_zero c)) m + (g.mapRange (fun a => c * a) (mul_zero c)) m
    simp [mul_add]
  add_smul c₁ c₂ f := by
    ext m
    change (f.mapRange (fun a => (c₁ + c₂) * a) (mul_zero (c₁ + c₂))) m =
      (f.mapRange (fun a => c₁ * a) (mul_zero c₁)) m + (f.mapRange (fun a => c₂ * a) (mul_zero c₂)) m
    simp [add_mul]
  zero_smul f := by
    ext m; change (f.mapRange (fun a => (0 : k) * a) (mul_zero 0)) m = 0; simp

private theorem finsupp_smul_apply {k : Type} [CommRing k] (c : k) (f : ℤ →₀ k) (m : ℤ) :
    (c • f) m = c * f m :=
  Finsupp.mapRange_apply


private noncomputable abbrev koszulMod (k : Type) [CommRing k] (p : Int) (q : Nat) :
    @Module k (koszulObj k p q) _ (koszulACG k p q).toAddCommMonoid :=
  match p, q with
  | Int.ofNat 0, 0 => instModuleProdACG
  | Int.ofNat 0, 1 => instModuleFinsuppIntACG k
  | Int.ofNat 1, 0 => instModuleProdACG
  | Int.ofNat 1, 1 => instModuleProdACG
  | Int.ofNat 2, 0 => instModuleProdACG
  | Int.ofNat 2, 1 => instModuleFinsuppIntACG k
  | Int.ofNat (_ + 3), _ => instModulePUnitACG k
  | Int.negSucc _, _ => instModulePUnitACG k
  | Int.ofNat 0, _ + 2 => instModulePUnitACG k
  | Int.ofNat 1, _ + 2 => instModulePUnitACG k
  | Int.ofNat 2, _ + 2 => instModulePUnitACG k

private noncomputable def koszulDh00 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 0 0) (koszulObj k 1 0)
      (koszulACG k 0 0).toAddCommMonoid (koszulACG k 1 0).toAddCommMonoid
      (koszulMod k 0 0) (koszulMod k 1 0) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 0 0) (koszulObj k 1 0)
    (koszulACG k 0 0).toAddCommMonoid (koszulACG k 1 0).toAddCommMonoid
    (koszulMod k 0 0) (koszulMod k 1 0)
    (@AddHom.mk (koszulObj k 0 0) (koszulObj k 1 0) (koszulACG k 0 0).toAdd (koszulACG k 1 0).toAdd
      (fun s => ((shiftU0 s.1, shiftU1 s.2), (-s.1, -liftU1 s.2)))
      (fun x y => by
        apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
        · exact shiftUp_add x.1.1 y.1.1
        · exact shiftUp_add x.2.1 y.2.1
        · exact neg_add x.1.1 y.1.1
        · exact neg_add x.2.1 y.2.1))
    (fun c x => by
      dsimp only [koszulACG, koszulMod, instModuleProdACG]
      apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
      · exact shiftUp_smul c x.1.1
      · exact shiftUp_smul c x.2.1
      · exact (smul_neg c x.1.1).symm
      · exact (smul_neg c x.2.1).symm)

private noncomputable def koszulDh01 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 0 1) (koszulObj k 1 1)
      (koszulACG k 0 1).toAddCommMonoid (koszulACG k 1 1).toAddCommMonoid
      (koszulMod k 0 1) (koszulMod k 1 1) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 0 1) (koszulObj k 1 1)
    (koszulACG k 0 1).toAddCommMonoid (koszulACG k 1 1).toAddCommMonoid
    (koszulMod k 0 1) (koszulMod k 1 1)
    (@AddHom.mk (koszulObj k 0 1) (koszulObj k 1 1) (koszulACG k 0 1).toAdd (koszulACG k 1 1).toAdd
      (fun (f : ℤ →₀ k) => (shiftUp f, -f))
      (fun x y => by
        let x' : ℤ →₀ k := x
        let y' : ℤ →₀ k := y
        change (shiftUp (x' + y'), -(x' + y')) = (shiftUp x', -x') + (shiftUp y', -y')
        exact Prod.ext (shiftUp_add x' y') (neg_add x' y')))
    (fun c x => by
      let x' : ℤ →₀ k := x
      change (shiftUp (c • x'), -(c • x')) = (c • shiftUp x', c • (-x'))
      apply Prod.ext <;> apply Finsupp.ext <;> intro m
      · rw [shiftUp_apply, finsupp_smul_apply, finsupp_smul_apply, shiftUp_apply]
      · rw [Finsupp.neg_apply, finsupp_smul_apply, finsupp_smul_apply, Finsupp.neg_apply, mul_neg])

private noncomputable def koszulDh10 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 1 0) (koszulObj k 2 0)
      (koszulACG k 1 0).toAddCommMonoid (koszulACG k 2 0).toAddCommMonoid
      (koszulMod k 1 0) (koszulMod k 2 0) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 1 0) (koszulObj k 2 0)
    (koszulACG k 1 0).toAddCommMonoid (koszulACG k 2 0).toAddCommMonoid
    (koszulMod k 1 0) (koszulMod k 2 0)
    (@AddHom.mk (koszulObj k 1 0) (koszulObj k 2 0) (koszulACG k 1 0).toAdd (koszulACG k 2 0).toAdd
      (fun s => (s.1.1 + shiftU0 s.2.1, liftU1 s.1.2 + shiftU1 s.2.2))
      (fun x y => by
        let x' : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := x
        let y' : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := y
        change ((x' + y').1.1 + shiftU0 (x' + y').2.1, liftU1 (x' + y').1.2 + shiftU1 (x' + y').2.2) =
          (x'.1.1 + shiftU0 x'.2.1, liftU1 x'.1.2 + shiftU1 x'.2.2) +
          (y'.1.1 + shiftU0 y'.2.1, liftU1 y'.1.2 + shiftU1 y'.2.2)
        apply Prod.ext <;> apply Subtype.ext <;> apply Finsupp.ext <;> intro m
        · change (x'.1.1 + y'.1.1).1 m + shiftUp (x'.2.1 + y'.2.1).1 m =
            (x'.1.1.1 m + shiftUp x'.2.1.1 m) + (y'.1.1.1 m + shiftUp y'.2.1.1 m)
          rw [p1u0_add_val, p1u0_add_val, Finsupp.add_apply, shiftUp_apply, Finsupp.add_apply,
              shiftUp_apply, shiftUp_apply]
          exact add_add_add_comm (x'.1.1.1 m) (y'.1.1.1 m) (x'.2.1.1 (m - 1)) (y'.2.1.1 (m - 1))
        · change (x'.1.2 + y'.1.2).1 m + shiftUp (x'.2.2 + y'.2.2).1 m =
            (x'.1.2.1 m + shiftUp x'.2.2.1 m) + (y'.1.2.1 m + shiftUp y'.2.2.1 m)
          rw [p1u1_add_val, p1u1_add_val, Finsupp.add_apply, shiftUp_apply, Finsupp.add_apply,
              shiftUp_apply, shiftUp_apply]
          exact add_add_add_comm (x'.1.2.1 m) (y'.1.2.1 m) (x'.2.2.1 (m - 1)) (y'.2.2.1 (m - 1))))
    (fun c x => by
      let x' : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := x
      change ((c • x').1.1 + shiftU0 (c • x').2.1, liftU1 (c • x').1.2 + shiftU1 (c • x').2.2) =
        c • (x'.1.1 + shiftU0 x'.2.1, liftU1 x'.1.2 + shiftU1 x'.2.2)
      apply Prod.ext <;> apply Subtype.ext <;> apply Finsupp.ext <;> intro m
      · change (c • x'.1.1).1 m + shiftUp (c • x'.2.1).1 m = (c • (x'.1.1.1 + shiftUp x'.2.1.1)) m
        rw [p1u0_smul_val, p1u0_smul_val, shiftUp_apply, finsupp_smul_apply, finsupp_smul_apply,
            finsupp_smul_apply, Finsupp.add_apply, shiftUp_apply, mul_add]
      · change (c • x'.1.2).1 m + shiftUp (c • x'.2.2).1 m = (c • (x'.1.2.1 + shiftUp x'.2.2.1)) m
        rw [p1u1_smul_val, p1u1_smul_val, shiftUp_apply, finsupp_smul_apply, finsupp_smul_apply,
            finsupp_smul_apply, Finsupp.add_apply, shiftUp_apply, mul_add])

private noncomputable def koszulDh11 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 1 1) (koszulObj k 2 1)
      (koszulACG k 1 1).toAddCommMonoid (koszulACG k 2 1).toAddCommMonoid
      (koszulMod k 1 1) (koszulMod k 2 1) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 1 1) (koszulObj k 2 1)
    (koszulACG k 1 1).toAddCommMonoid (koszulACG k 2 1).toAddCommMonoid
    (koszulMod k 1 1) (koszulMod k 2 1)
    (@AddHom.mk (koszulObj k 1 1) (koszulObj k 2 1)
      (koszulACG k 1 1).toAdd (koszulACG k 2 1).toAdd
      (fun s => s.1 + shiftUp s.2)
      (fun x y => by
        let x' : (ℤ →₀ k) × (ℤ →₀ k) := x
        let y' : (ℤ →₀ k) × (ℤ →₀ k) := y
        change (x'.1 + y'.1) + shiftUp (x'.2 + y'.2) = (x'.1 + shiftUp x'.2) + (y'.1 + shiftUp y'.2)
        apply Finsupp.ext; intro m
        simp only [Finsupp.add_apply, shiftUp_apply]
        exact add_add_add_comm (x'.1 m) (y'.1 m) (x'.2 (m - 1)) (y'.2 (m - 1))))
    (fun c x => by
      let x' : (ℤ →₀ k) × (ℤ →₀ k) := x
      change (c • x'.1) + shiftUp (c • x'.2) = c • (x'.1 + shiftUp x'.2)
      apply Finsupp.ext; intro m
      rw [Finsupp.add_apply, shiftUp_apply, finsupp_smul_apply, finsupp_smul_apply,
          finsupp_smul_apply, Finsupp.add_apply, shiftUp_apply, mul_add])

private noncomputable def koszulDh (k : Type) [CommRing k] (p : Int) (q : Nat) :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k p q) (koszulObj k (p + 1) q)
      (koszulACG k p q).toAddCommMonoid (koszulACG k (p + 1) q).toAddCommMonoid
      (koszulMod k p q) (koszulMod k (p + 1) q) :=
  match p, q with
  | Int.ofNat 0, 0 => koszulDh00 k
  | Int.ofNat 0, 1 => koszulDh01 k
  | Int.ofNat 1, 0 => koszulDh10 k
  | Int.ofNat 1, 1 => koszulDh11 k
  | Int.ofNat 2, _ => 0
  | Int.ofNat (_ + 3), _ => 0
  | Int.negSucc _, _ => 0
  | Int.ofNat 0, _ + 2 => 0
  | Int.ofNat 1, _ + 2 => 0

private noncomputable def koszulDv00 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 0 0) (koszulObj k 0 1)
      (koszulACG k 0 0).toAddCommMonoid (koszulACG k 0 1).toAddCommMonoid
      (koszulMod k 0 0) (koszulMod k 0 1) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 0 0) (koszulObj k 0 1)
    (koszulACG k 0 0).toAddCommMonoid (koszulACG k 0 1).toAddCommMonoid
    (koszulMod k 0 0) (koszulMod k 0 1)
    (@AddHom.mk (koszulObj k 0 0) (koszulObj k 0 1)
      (koszulACG k 0 0).toAdd (koszulACG k 0 1).toAdd
      (checkDiff k (-2))
      (fun x y => by
        let x' : P1U0 k × P1U1 k (-2) := x
        let y' : P1U0 k × P1U1 k (-2) := y
        change checkDiff k (-2) (x' + y') = checkDiff k (-2) x' + checkDiff k (-2) y'
        apply Finsupp.ext; intro m
        simp only [checkDiff, Prod.fst_add, Prod.snd_add, p1u0_add_val, p1u1_add_val,
                   Finsupp.sub_apply, Finsupp.add_apply]
        exact add_sub_add_comm (x'.2.1 m) (y'.2.1 m) (x'.1.1 m) (y'.1.1 m)))
    (fun c x => by
      let x' : P1U0 k × P1U1 k (-2) := x
      change checkDiff k (-2) (c • x') = c • checkDiff k (-2) x'
      apply Finsupp.ext; intro m
      change (c • x'.2).1 m - (c • x'.1).1 m = (c • (x'.2.1 - x'.1.1)) m
      rw [p1u1_smul_val, p1u0_smul_val, finsupp_smul_apply, finsupp_smul_apply,
          finsupp_smul_apply, Finsupp.sub_apply, mul_sub])

private noncomputable def koszulDv10 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 1 0) (koszulObj k 1 1)
      (koszulACG k 1 0).toAddCommMonoid (koszulACG k 1 1).toAddCommMonoid
      (koszulMod k 1 0) (koszulMod k 1 1) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 1 0) (koszulObj k 1 1)
    (koszulACG k 1 0).toAddCommMonoid (koszulACG k 1 1).toAddCommMonoid
    (koszulMod k 1 0) (koszulMod k 1 1)
    (@AddHom.mk (koszulObj k 1 0) (koszulObj k 1 1)
      (koszulACG k 1 0).toAdd (koszulACG k 1 1).toAdd
      (fun s => (checkDiff k (-1) s.1, checkDiff k (-1) s.2))
      (fun x y => by
        let x' : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := x
        let y' : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := y
        change (checkDiff k (-1) (x' + y').1, checkDiff k (-1) (x' + y').2) =
          (checkDiff k (-1) x'.1, checkDiff k (-1) x'.2) + (checkDiff k (-1) y'.1, checkDiff k (-1) y'.2)
        apply Prod.ext <;> apply Finsupp.ext <;> intro m
        · simp only [checkDiff, Prod.fst_add, Prod.snd_add, p1u0_add_val, p1u1_add_val,
                     Finsupp.sub_apply, Finsupp.add_apply]
          exact add_sub_add_comm (x'.1.2.1 m) (y'.1.2.1 m) (x'.1.1.1 m) (y'.1.1.1 m)
        · simp only [checkDiff, Prod.fst_add, Prod.snd_add, p1u0_add_val, p1u1_add_val,
                     Finsupp.sub_apply, Finsupp.add_apply]
          exact add_sub_add_comm (x'.2.2.1 m) (y'.2.2.1 m) (x'.2.1.1 m) (y'.2.1.1 m)))
    (fun c x => by
      let x' : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := x
      change (checkDiff k (-1) (c • x').1, checkDiff k (-1) (c • x').2) =
        c • (checkDiff k (-1) x'.1, checkDiff k (-1) x'.2)
      apply Prod.ext <;> apply Finsupp.ext <;> intro m
      · change (c • x'.1.2).1 m - (c • x'.1.1).1 m = (c • (x'.1.2.1 - x'.1.1.1)) m
        rw [p1u1_smul_val, p1u0_smul_val, finsupp_smul_apply, finsupp_smul_apply,
            finsupp_smul_apply, Finsupp.sub_apply, mul_sub]
      · change (c • x'.2.2).1 m - (c • x'.2.1).1 m = (c • (x'.2.2.1 - x'.2.1.1)) m
        rw [p1u1_smul_val, p1u0_smul_val, finsupp_smul_apply, finsupp_smul_apply,
            finsupp_smul_apply, Finsupp.sub_apply, mul_sub])

private noncomputable def koszulDv20 (k : Type) [CommRing k] :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k 2 0) (koszulObj k 2 1)
      (koszulACG k 2 0).toAddCommMonoid (koszulACG k 2 1).toAddCommMonoid
      (koszulMod k 2 0) (koszulMod k 2 1) :=
  @LinearMap.mk k k _ _ (RingHom.id k) (koszulObj k 2 0) (koszulObj k 2 1)
    (koszulACG k 2 0).toAddCommMonoid (koszulACG k 2 1).toAddCommMonoid
    (koszulMod k 2 0) (koszulMod k 2 1)
    (@AddHom.mk (koszulObj k 2 0) (koszulObj k 2 1)
      (koszulACG k 2 0).toAdd (koszulACG k 2 1).toAdd
      (checkDiff k 0)
      (fun x y => by
        let x' : P1U0 k × P1U1 k 0 := x
        let y' : P1U0 k × P1U1 k 0 := y
        change checkDiff k 0 (x' + y') = checkDiff k 0 x' + checkDiff k 0 y'
        apply Finsupp.ext; intro m
        simp only [checkDiff, Prod.fst_add, Prod.snd_add, p1u0_add_val, p1u1_add_val,
                   Finsupp.sub_apply, Finsupp.add_apply]
        exact add_sub_add_comm (x'.2.1 m) (y'.2.1 m) (x'.1.1 m) (y'.1.1 m)))
    (fun c x => by
      let x' : P1U0 k × P1U1 k 0 := x
      change checkDiff k 0 (c • x') = c • checkDiff k 0 x'
      apply Finsupp.ext; intro m
      change (c • x'.2).1 m - (c • x'.1).1 m = (c • (x'.2.1 - x'.1.1)) m
      rw [p1u1_smul_val, p1u0_smul_val, finsupp_smul_apply, finsupp_smul_apply,
          finsupp_smul_apply, Finsupp.sub_apply, mul_sub])

private noncomputable def koszulDv (k : Type) [CommRing k] (p : Int) (q : Nat) :
    @LinearMap k k _ _ (RingHom.id k) (koszulObj k p q) (koszulObj k p (q + 1))
      (koszulACG k p q).toAddCommMonoid (koszulACG k p (q + 1)).toAddCommMonoid
      (koszulMod k p q) (koszulMod k p (q + 1)) :=
  match p, q with
  | Int.ofNat 0, 0 => koszulDv00 k
  | Int.ofNat 1, 0 => koszulDv10 k
  | Int.ofNat 2, 0 => koszulDv20 k
  | Int.ofNat 0, _ + 1 => 0
  | Int.ofNat 1, _ + 1 => 0
  | Int.ofNat 2, _ + 1 => 0
  | Int.ofNat (_ + 3), _ => 0
  | Int.negSucc _, _ => 0

private lemma koszulDh_map_zero (k : Type) [CommRing k] (p : Int) (q : Nat) :
    (koszulDh k p q) (koszulACG k p q).zero = (koszulACG k (p + 1) q).zero := by
  let _ : AddCommGroup (koszulObj k p q) := koszulACG k p q
  let _ : AddCommGroup (koszulObj k (p + 1) q) := koszulACG k (p + 1) q
  let _ : Module k (koszulObj k p q) := koszulMod k p q
  let _ : Module k (koszulObj k (p + 1) q) := koszulMod k (p + 1) q
  exact LinearMap.map_zero (koszulDh k p q)

private lemma koszulDv_map_zero (k : Type) [CommRing k] (p : Int) (q : Nat) :
    (koszulDv k p q) (koszulACG k p q).zero = (koszulACG k p (q + 1)).zero := by
  let _ : AddCommGroup (koszulObj k p q) := koszulACG k p q
  let _ : AddCommGroup (koszulObj k p (q + 1)) := koszulACG k p (q + 1)
  let _ : Module k (koszulObj k p q) := koszulMod k p q
  let _ : Module k (koszulObj k p (q + 1)) := koszulMod k p (q + 1)
  exact LinearMap.map_zero (koszulDv k p q)

private lemma koszulDh_neg (k : Type) [CommRing k] (n q : Nat) (x : koszulObj k (Int.negSucc n) q) :
    (koszulDh k (Int.negSucc n) q) x = (koszulACG k (Int.negSucc n + 1) q).zero := by
  dsimp only [koszulDh]
  let _ : AddCommGroup (koszulObj k (Int.negSucc n) q) := koszulACG k (Int.negSucc n) q
  let _ : AddCommGroup (koszulObj k (Int.negSucc n + 1) q) := koszulACG k (Int.negSucc n + 1) q
  let _ : Module k (koszulObj k (Int.negSucc n) q) := koszulMod k (Int.negSucc n) q
  let _ : Module k (koszulObj k (Int.negSucc n + 1) q) := koszulMod k (Int.negSucc n + 1) q
  exact LinearMap.zero_apply x

private lemma koszulDv_neg (k : Type) [CommRing k] (n q : Nat) (x : koszulObj k (Int.negSucc n) q) :
    (koszulDv k (Int.negSucc n) q) x = (koszulACG k (Int.negSucc n) (q + 1)).zero := by
  dsimp only [koszulDv]

private noncomputable def koszulP1 (k : Type) [CommRing k] : DoubleComplex k 1 where
  obj := koszulObj k
  addCommGroup := koszulACG k
  module := koszulMod k
  d_h := koszulDh k
  d_v := koszulDv k
  d_h_sq p q x := by
    match p, q with
    | Int.ofNat 0, 0 =>
      let s : P1U0 k × P1U1 k (-2) := x
      show koszulDh k (Int.ofNat 1) 0 (koszulDh k (Int.ofNat 0) 0 s) = (koszulACG k (Int.ofNat 2) 0).zero
      dsimp only [koszulDh, koszulDh00, koszulDh10, koszulACG, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : shiftU0 (-s.1) = -shiftU0 s.1 := by
        apply Subtype.ext; rw [p1u0_neg_val]; dsimp only [shiftU0]; rw [p1u0_neg_val]; exact shiftUp_neg s.1.1
      have h2 : shiftU1 (-liftU1 s.2) = -liftU1 (shiftU1 s.2) := by
        apply Subtype.ext; rw [p1u1_neg_val]; dsimp only [shiftU1]; rw [p1u1_neg_val]; exact shiftUp_neg s.2.1
      rw [h1, h2]
      exact Prod.ext (add_neg_cancel (shiftU0 s.1)) (add_neg_cancel (liftU1 (shiftU1 s.2)))
    | Int.ofNat 0, 1 =>
      let f : ℤ →₀ k := x
      show koszulDh k (Int.ofNat 1) 1 (koszulDh k (Int.ofNat 0) 1 f) = (koszulACG k (Int.ofNat 2) 1).zero
      dsimp only [koszulDh, koszulDh01, koszulDh11, koszulACG, LinearMap.coe_mk, AddHom.coe_mk]
      rw [shiftUp_neg f]
      exact @add_neg_cancel (ℤ →₀ k) (koszulACG k (Int.ofNat 2) 1).toAddGroup (shiftUp f)
    | Int.ofNat 1, 0 => rfl
    | Int.ofNat 1, 1 => rfl
    | Int.ofNat 2, 0 => rfl
    | Int.ofNat 2, 1 => rfl
    | Int.ofNat (_ + 3), _ => rfl
    | Int.negSucc n, q =>
      rw [koszulDh_neg]
      exact koszulDh_map_zero k (Int.negSucc n + 1) q
    | Int.ofNat 0, _ + 2 => rfl
    | Int.ofNat 1, _ + 2 => rfl
    | Int.ofNat 2, _ + 2 => rfl
  d_v_sq p q x := by
    match p, q with
    | Int.ofNat 0, 0 => rfl
    | Int.ofNat 1, 0 => rfl
    | Int.ofNat 2, 0 => rfl
    | Int.ofNat 0, _ + 1 => rfl
    | Int.ofNat 1, _ + 1 => rfl
    | Int.ofNat 2, _ + 1 => rfl
    | Int.ofNat (_ + 3), _ => rfl
    | Int.negSucc _, _ => rfl
  comm p q x := by
    match p, q with
    | Int.ofNat 0, 0 =>
      show koszulDv k (Int.ofNat 1) 0 (koszulDh k (Int.ofNat 0) 0 x) =
        koszulDh k (Int.ofNat 0) 1 (koszulDv k (Int.ofNat 0) 0 x)
      dsimp only [koszulDh, koszulDh00, koszulDh01, koszulDv, koszulDv00, koszulDv10, LinearMap.coe_mk, AddHom.coe_mk, checkDiff, shiftU0, shiftU1, liftU1]
      apply Prod.ext
      · exact (shiftUp_sub x.2.1 x.1.1).symm
      · apply Finsupp.ext; intro m
        change -x.2.1 m - -x.1.1 m = -(x.2.1 m - x.1.1 m)
        rw [neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    | Int.ofNat 1, 0 =>
      show koszulDv k (Int.ofNat 2) 0 (koszulDh k (Int.ofNat 1) 0 x) =
        koszulDh k (Int.ofNat 1) 1 (koszulDv k (Int.ofNat 1) 0 x)
      dsimp only [koszulDh, koszulDh10, koszulDh11, koszulDv, koszulDv10, koszulDv20, LinearMap.coe_mk, AddHom.coe_mk, checkDiff, shiftU0, shiftU1, liftU1]
      apply Finsupp.ext; intro m
      change (x.1.2.1 m + shiftUp x.2.2.1 m) - (x.1.1.1 m + shiftUp x.2.1.1 m) =
        (x.1.2.1 m - x.1.1.1 m) + shiftUp (x.2.2.1 - x.2.1.1) m
      simp [shiftUp_apply, add_sub_add_comm]
    | Int.ofNat 0, _ + 1 => rfl
    | Int.ofNat 1, _ + 1 => rfl
    | Int.ofNat 2, 0 => rfl
    | Int.ofNat 2, _ + 1 => rfl
    | Int.ofNat (_ + 3), _ => rfl
    | Int.negSucc n, q =>
      rw [koszulDh_neg, koszulDv_neg]
      exact (koszulDv_map_zero k (Int.negSucc n + 1) q).trans
        (koszulDh_map_zero k (Int.negSucc n) (q + 1)).symm
  d_v_top p x := by
    match p with
    | Int.ofNat 0 => rfl
    | Int.ofNat 1 => rfl
    | Int.ofNat 2 => rfl
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl

private lemma koszulP1_dv_00 (k : Type) [CommRing k] (s : (koszulP1 k).obj 0 0) :
    (koszulP1 k).d_v 0 0 s = checkDiff k (-2) s := rfl

private lemma koszulP1_dv_10 (k : Type) [CommRing k] (s : (koszulP1 k).obj 1 0) :
    (koszulP1 k).d_v 1 0 s = (checkDiff k (-1) s.1, checkDiff k (-1) s.2) := rfl

private lemma koszulP1_dv_20 (k : Type) [CommRing k] (s : (koszulP1 k).obj 2 0) :
    (koszulP1 k).d_v 2 0 s = checkDiff k 0 s := rfl

private lemma koszulP1_dh_01 (k : Type) [CommRing k] (f : (koszulP1 k).obj 0 1) :
    (koszulP1 k).d_h 0 1 f = (shiftUp (f : ℤ →₀ k), -(f : ℤ →₀ k)) := by
  apply Prod.ext
  · rfl
  · apply Finsupp.ext; intro m; rfl

private lemma koszulP1_dh_10 (k : Type) [CommRing k] (s : (koszulP1 k).obj 1 0) :
    (koszulP1 k).d_h 1 0 s = (s.1.1 + shiftU0 s.2.1, liftU1 s.1.2 + shiftU1 s.2.2) := rfl

private lemma koszulP1_zero_00 (k : Type) [CommRing k] :
    (0 : (koszulP1 k).obj 0 0) = (⟨0, by simp⟩, ⟨0, by simp⟩) := by
  change (0 : P1U0 k × P1U1 k (-2)) = _
  apply Prod.ext
  · apply Subtype.ext; exact p1u0_zero_val
  · apply Subtype.ext; exact p1u1_zero_val

private lemma koszulP1_zero_01 (k : Type) [CommRing k] :
    (0 : (koszulP1 k).obj 0 1) = (0 : ℤ →₀ k) :=
  rfl

private lemma koszulP1_zero_10 (k : Type) [CommRing k] :
    (0 : (koszulP1 k).obj 1 0) = ((⟨0, by simp⟩, ⟨0, by simp⟩), (⟨0, by simp⟩, ⟨0, by simp⟩)) := by
  change (0 : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1))) = _
  apply Prod.ext <;> apply Prod.ext
  · apply Subtype.ext; exact p1u0_zero_val
  · apply Subtype.ext; exact p1u1_zero_val
  · apply Subtype.ext; exact p1u0_zero_val
  · apply Subtype.ext; exact p1u1_zero_val

private lemma koszulP1_zero_11 (k : Type) [CommRing k] :
    (0 : (koszulP1 k).obj 1 1) = ((0 : ℤ →₀ k), (0 : ℤ →₀ k)) :=
  rfl

private lemma koszulP1_zero_20 (k : Type) [CommRing k] :
    (0 : (koszulP1 k).obj 2 0) = (⟨0, by simp⟩, ⟨0, by simp⟩) := by
  change (0 : P1U0 k × P1U1 k 0) = _
  apply Prod.ext
  · apply Subtype.ext; exact p1u0_zero_val
  · apply Subtype.ext; exact p1u1_zero_val

private lemma koszulP1_zero_21 (k : Type) [CommRing k] :
    (0 : (koszulP1 k).obj 2 1) = (0 : ℤ →₀ k) :=
  rfl

private lemma koszulP1_sub_01 (k : Type) [CommRing k] (a b : (koszulP1 k).obj 0 1) :
    a - b = (a : ℤ →₀ k) - (b : ℤ →₀ k) := by
  dsimp only [instAddCommGroupObj, koszulP1, koszulACG]

private noncomputable def eTopP1 (k : Type) [CommRing k] (c : k) : (koszulP1 k).obj 0 1 :=
  Finsupp.single (-1) c

private noncomputable def eBotP1 (k : Type) [CommRing k] (c : k) : (koszulP1 k).obj 2 0 :=
  (⟨Finsupp.single 0 c, fun m hm => by
      by_cases h : m = 0
      · omega
      · rw [Finsupp.single_eq_of_ne h] at hm; exact absurd rfl hm⟩,
   ⟨Finsupp.single 0 c, fun m hm => by
      by_cases h : m = 0
      · omega
      · rw [Finsupp.single_eq_of_ne h] at hm; exact absurd rfl hm⟩)

private theorem castTot_zero {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {r₁ r₂ : Int} (hr : r₁ = r₂) :
    castTot K hr (0 : Tot K r₁) = 0 := by
  subst hr; rfl

private theorem castObj_injective {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)
    {p₁ p₂ : Int} {q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) {x y : K.obj p₁ q₁}
    (h : castObj K hp hq x = castObj K hp hq y) : x = y := by
  subst hp; subst hq; simpa [castObj_rfl] using h

private theorem koszul_staircase (k : Type) [CommRing k] (c : k) :
    IsStaircase (koszulP1 k) 0 (eTopP1 k c) (eBotP1 k (-c)) := by
  let s0 : P1U0 k :=
    ⟨Finsupp.single 0 (-c), fun m hm => by
      by_cases h : m = 0
      · omega
      · rw [Finsupp.single_eq_of_ne h] at hm; exact absurd rfl hm⟩
  let s1 : P1U1 k (-1) :=
    ⟨Finsupp.single (-1) (-c), fun m hm => by
      by_cases h : m = -1
      · omega
      · rw [Finsupp.single_eq_of_ne h] at hm; exact absurd rfl hm⟩
  let zBot : (koszulP1 k).obj 1 0 := ((s0, ⟨0, by simp⟩), (⟨0, by simp⟩, s1))
  let z : Tot (koszulP1 k) (0 + (1 : Nat)) := fun q =>
    match q with
    | ⟨0, _⟩ => castObj (koszulP1 k) (by omega : (1 : Int) = (0 : Int) + (1 : Nat) - (0 : Nat)) rfl zBot
    | ⟨1, _⟩ => castObj (koszulP1 k) (by omega : (0 : Int) = (0 : Int) + (1 : Nat) - (1 : Nat)) rfl (eTopP1 k c)
  refine ⟨z, ?_, ?_, ?_⟩
  · dsimp only [z]
    exact castObj_rfl (koszulP1 k) (eTopP1 k c)
  · intro q hq
    have hq1 : q = ⟨1, by decide⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp q.2) hq)
    rw [hq1]
    apply castObj_injective (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) + 1 - (1 : Nat) = 1) rfl
    rw [castObj_zero]
    simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul]
    rw [castObj_add, castObj_neg, castObj_castObj, castObj_castObj]
    rw [← castObj_d_h (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) - (1 : Nat) = 0) rfl]
    rw [← castObj_d_v (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) - ((1 - 1 : Nat) : Int) = 1) (by decide : (1 - 1 : Nat) = 0)]
    have hz1 : castObj (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) - (1 : Nat) = 0) rfl
        (z ⟨1, by decide⟩) = eTopP1 k c := by
      dsimp only [z]; rw [castObj_castObj, castObj_rfl]
    have hz0 : castObj (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) - ((1 - 1 : Nat) : Int) = 1)
        (by decide : (1 - 1 : Nat) = 0) (z ⟨1 - 1, by decide⟩) = zBot := by
      change castObj (koszulP1 k) (by omega) rfl (castObj (koszulP1 k) (by omega) rfl zBot) = zBot
      rw [castObj_castObj, castObj_rfl]
    rw [hz1, hz0, koszulP1_dh_01, koszulP1_dv_10]
    dsimp only [eTopP1, zBot, checkDiff, s0, s1]
    have h1 : shiftUp (Finsupp.single (-1 : ℤ) c) = Finsupp.single 0 c := by
      rw [shiftUp_single]; rfl
    have h2 : (0 : ℤ →₀ k) - Finsupp.single 0 (-c) = Finsupp.single 0 c := by
      rw [zero_sub, ← Finsupp.single_neg, neg_neg]
    have h3 : Finsupp.single (-1 : ℤ) (-c) - 0 = -Finsupp.single (-1 : ℤ) c := by
      rw [sub_zero, Finsupp.single_neg]
    rw [h1, h2, h3]
    exact neg_add_cancel ((Finsupp.single 0 c, -Finsupp.single (-1 : ℤ) c) : (koszulP1 k).obj 1 1)
  · apply castObj_injective (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) + 1 = 2) rfl
    rw [castObj_rfl]
    simp only [dTot, ↓reduceDIte, castObj_castObj]
    rw [← castObj_d_h (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) - (0 : Nat) = 1) rfl]
    have hz0 : castObj (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) - (0 : Nat) = 1) rfl
        (z ⟨0, by decide⟩) = zBot := by
      dsimp only [z]; rw [castObj_castObj, castObj_rfl]
    rw [hz0, koszulP1_dh_10, castObj_rfl]
    apply Prod.ext
    · apply Subtype.ext
      change (zBot.1.1 + shiftU0 zBot.2.1).1 = (eBotP1 k (-c)).1.1
      rw [p1u0_add_val]
      change Finsupp.single 0 (-c) + shiftUp 0 = Finsupp.single 0 (-c)
      simp [shiftUp]
    · apply Subtype.ext
      change (liftU1 zBot.1.2 + shiftU1 zBot.2.2).1 = (eBotP1 k (-c)).2.1
      rw [p1u1_add_val]
      change 0 + shiftUp (Finsupp.single (-1) (-c)) = Finsupp.single 0 (-c)
      rw [zero_add, shiftUp_single]
      rfl

private theorem koszul_bot_cob_iff (k : Type) [CommRing k] (c : k) :
    IsE2BotCoboundary (koszulP1 k) 2 (eBotP1 k c) ↔ c = 0 := by
  constructor
  · rintro ⟨b, hdv, hwb⟩
    let b' : (koszulP1 k).obj 1 0 := castObj (koszulP1 k) (by omega : (2 : Int) - 1 = 1) rfl b
    have hdv' : (koszulP1 k).d_v 1 0 b' = 0 := by
      have h1 := congrArg (castObj (koszulP1 k) (by omega : (2 : Int) - 1 = 1) rfl) hdv
      rw [← castObj_d_v (koszulP1 k) (by omega : (2 : Int) - 1 = 1) rfl, castObj_zero] at h1
      exact h1
    rw [koszulP1_dv_10, koszulP1_zero_11] at hdv'
    have hb1 : b'.1 = (⟨0, by simp⟩, ⟨0, by simp⟩) :=
      p1_h0_neg k (-1) (by omega) b'.1 (congrArg Prod.fst hdv')
    have hb2 : b'.2 = (⟨0, by simp⟩, ⟨0, by simp⟩) :=
      p1_h0_neg k (-1) (by omega) b'.2 (congrArg Prod.snd hdv')
    have hb'0 : b' = 0 := by
      rw [koszulP1_zero_10]
      exact Prod.ext hb1 hb2
    have hb0 : b = 0 :=
      castObj_injective (koszulP1 k) (by omega : (2 : Int) - 1 = 1) rfl (by rw [castObj_zero]; exact hb'0)
    rw [hb0, map_zero, castObj_zero, koszulP1_zero_20] at hwb
    have h0 := congrFun (congrArg (fun x : P1U0 k × P1U1 k 0 => (x.1.1 : ℤ → k)) hwb) 0
    change Finsupp.single (0 : ℤ) c 0 = 0 at h0
    simpa using h0
  · intro hc
    subst hc
    refine ⟨0, map_zero _, ?_⟩
    rw [map_zero, castObj_zero, koszulP1_zero_20]
    apply Prod.ext <;> apply Subtype.ext
    · exact Finsupp.single_zero (0 : ℤ)
    · exact Finsupp.single_zero (0 : ℤ)

private lemma koszulP1_eq_zero_of_out (k : Type) [CommRing k] {p : Int} {q : Nat}
    (h : p < 0 ∨ 2 < p ∨ 1 < q) (x : (koszulP1 k).obj p q) : x = 0 := by
  match p, q with
  | Int.ofNat 0, 0 => rcases h with h | h | h <;> exact absurd h (by decide)
  | Int.ofNat 0, 1 => rcases h with h | h | h <;> exact absurd h (by decide)
  | Int.ofNat 1, 0 => rcases h with h | h | h <;> exact absurd h (by decide)
  | Int.ofNat 1, 1 => rcases h with h | h | h <;> exact absurd h (by decide)
  | Int.ofNat 2, 0 => rcases h with h | h | h <;> exact absurd h (by decide)
  | Int.ofNat 2, 1 => rcases h with h | h | h <;> exact absurd h (by decide)
  | Int.ofNat (_ + 3), _ => exact PUnit.ext _ _
  | Int.negSucc _, _ => exact PUnit.ext _ _
  | Int.ofNat 0, _ + 2 => exact PUnit.ext _ _
  | Int.ofNat 1, _ + 2 => exact PUnit.ext _ _
  | Int.ofNat 2, _ + 2 => exact PUnit.ext _ _

private theorem koszul_acyclic (k : Type) [CommRing k] :
    ∀ (r : Int) (x : Tot (koszulP1 k) r), dTot (koszulP1 k) r x = 0 →
      ∃ y : Tot (koszulP1 k) (r - 1),
        x = castTot (koszulP1 k) (by omega : (r - 1 : Int) + 1 = r) (dTot (koszulP1 k) (r - 1) y) := by
  have hvc : VerticalConcentrated (koszulP1 k) := fun _ _ h1 h2 => by omega
  intro r x hx0
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, ?_⟩
    rw [dTot_zero]
    funext q
    rw [castTot_apply, Pi.zero_apply, castObj_zero]
    match q with
    | ⟨0, _⟩ =>
      apply castObj_injective (koszulP1 k) (by omega : (0 : Int) - (0 : Nat) = 0) rfl
      rw [castObj_zero]
      have hd := congrArg (castObj (koszulP1 k) (by omega : (0 : Int) + 1 - (1 : Nat) = 0) rfl)
        (congrFun hx0 ⟨1, by decide⟩)
      rw [Pi.zero_apply, castObj_zero] at hd
      simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul] at hd
      rw [castObj_add, castObj_neg, castObj_castObj, castObj_castObj] at hd
      have htop0 : castObj (koszulP1 k) (by omega : (0 : Int) - (1 : Nat) + 1 = 0) rfl
          ((koszulP1 k).d_h ((0 : Int) - (1 : Nat)) 1 (x ⟨1, by decide⟩)) = 0 := by
        have hsub : x ⟨1, by decide⟩ = 0 := koszulP1_eq_zero_of_out k (by dsimp only; omega) _
        rw [hsub, map_zero, castObj_zero]
      rw [htop0, neg_zero, zero_add] at hd
      rw [← castObj_d_v (koszulP1 k) (by omega : (0 : Int) - ((1 - 1 : Nat) : Int) = 0) (by decide : (1 - 1 : Nat) = 0),
        koszulP1_dv_00, koszulP1_zero_01] at hd
      rw [koszulP1_zero_00]
      exact p1_h0_neg k (-2) (by omega)
        (castObj (koszulP1 k) (by omega : (0 : Int) - ((1 - 1 : Nat) : Int) = 0)
          (by decide : (1 - 1 : Nat) = 0) (x ⟨1 - 1, by decide⟩)) hd
    | ⟨1, _⟩ => exact koszulP1_eq_zero_of_out k (by dsimp only; omega) _
  · by_cases hr1 : r = 1
    · subst hr1
      let xtopObj : (koszulP1 k).obj 0 1 :=
        castObj (koszulP1 k) (by omega : (1 : Int) - (1 : Nat) = 0) rfl (x ⟨1, by decide⟩)
      let xtop : ℤ →₀ k := xtopObj
      let c : k := xtop (-1)
      let f0 : ℤ →₀ k := xtop - Finsupp.single (-1) c
      have hf0 : f0 (-1) = 0 := by simp [f0, c]
      rcases (p1_h1_neg_two k f0).mpr hf0 with ⟨u, hu⟩
      let uObj : (koszulP1 k).obj 0 0 := u
      let y₀ : Tot (koszulP1 k) 0 :=
        singleTot (koszulP1 k) 0 0 (castObj (koszulP1 k) (by omega : (0 : Int) = (0 : Int) - (0 : Nat)) rfl uObj)
      let x₁ : Tot (koszulP1 k) 1 :=
        x - castTot (koszulP1 k) (by omega : (0 : Int) + 1 = 1) (dTot (koszulP1 k) 0 y₀)
      have hx₁0 : dTot (koszulP1 k) 1 x₁ = 0 := by
        dsimp only [x₁]
        rw [dTot_sub, hx0, ← castTot_dTot (koszulP1 k) (by omega : (0 : Int) + 1 = 1),
          dTot_sq, castTot_zero, sub_self]
      have hx₁top : castObj (koszulP1 k) (by omega : (1 : Int) - (1 : Nat) = 0) rfl (x₁ ⟨1, by decide⟩) =
          eTopP1 k c := by
        dsimp only [x₁]
        rw [Pi.sub_apply, castObj_sub, castTot_apply, castObj_castObj]
        simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul,
          y₀, singleTot_self, singleTot_ne (koszulP1 k) _ 0 _ ⟨1, by decide⟩ (by decide),
          map_zero, castObj_zero, neg_zero, zero_add]
        rw [castObj_castObj,
          ← castObj_d_v (koszulP1 k) (by omega : (0 : Int) - ((1 - 1 : Nat) : Int) = 0) (by decide : (1 - 1 : Nat) = 0)]
        have hcu : castObj (koszulP1 k) (by omega : (0 : Int) - ((1 - 1 : Nat) : Int) = 0) (by decide : (1 - 1 : Nat) = 0)
            (castObj (koszulP1 k) (by omega : (0 : Int) = (0 : Int) - ((1 - 1 : Nat) : Int)) (by decide : (0 : Nat) = 1 - 1) uObj) = uObj := by
          rw [castObj_castObj, castObj_rfl]
        rw [hcu, koszulP1_dv_00]
        have hu' : (checkDiff k (-2) uObj : (koszulP1 k).obj 0 1) = xtopObj - eTopP1 k c := by
          rw [koszulP1_sub_01]
          exact Eq.trans hu rfl
        rw [hu']
        exact sub_sub_cancel xtopObj (eTopP1 k c)
      have hs0 : IsStaircase (koszulP1 k) 0 (eTopP1 k c) 0 := by
        refine ⟨castTot (koszulP1 k) (by omega : (1 : Int) = 0 + (1 : Nat)) x₁, ?_, ?_, ?_⟩
        · rw [castTot_apply]
          exact hx₁top
        · intro q _
          have h1 : dTot (koszulP1 k) (0 + (1 : Nat))
              (castTot (koszulP1 k) (by omega : (1 : Int) = 0 + (1 : Nat)) x₁) = 0 := by
            rw [← castTot_dTot (koszulP1 k) (by omega : (1 : Int) = 0 + (1 : Nat)), hx₁0, castTot_zero]
          rw [h1]; rfl
        · have h1 : dTot (koszulP1 k) (0 + (1 : Nat))
              (castTot (koszulP1 k) (by omega : (1 : Int) = 0 + (1 : Nat)) x₁) = 0 := by
            rw [← castTot_dTot (koszulP1 k) (by omega : (1 : Int) = 0 + (1 : Nat)), hx₁0, castTot_zero]
          rw [h1, Pi.zero_apply, castObj_zero]
      have hcob0 : IsE2TopCoboundary (koszulP1 k) le_rfl 0 (eTopP1 k c - eTopP1 k c) := by
        rw [sub_self]
        exact ⟨0, 0, by simp [map_zero, castObj_zero]⟩
      have hbot_cob := staircase_well_defined le_rfl (koszulP1 k) hvc 0 (eTopP1 k c) (eTopP1 k c)
        (eBotP1 k (-c)) 0 (koszul_staircase k c) hs0 hcob0
      rw [sub_zero] at hbot_cob
      change IsE2BotCoboundary (koszulP1 k) 2 (eBotP1 k (-c)) at hbot_cob
      rw [koszul_bot_cob_iff] at hbot_cob
      have hc0 : c = 0 := neg_eq_zero.mp hbot_cob
      have hx₁top0 : x₁ ⟨1, by decide⟩ = 0 := by
        apply castObj_injective (koszulP1 k) (by omega : (1 : Int) - (1 : Nat) = 0) rfl
        rw [hx₁top, hc0, castObj_zero, koszulP1_zero_01]
        exact Finsupp.single_zero (-1 : ℤ)
      have hx₁bot0 : x₁ ⟨0, by decide⟩ = 0 := by
        apply castObj_injective (koszulP1 k) (by omega : (1 : Int) - (0 : Nat) = 1) rfl
        rw [castObj_zero]
        have hd := congrArg (castObj (koszulP1 k) (by omega : (1 : Int) + 1 - (1 : Nat) = 1) rfl)
          (congrFun hx₁0 ⟨1, by decide⟩)
        rw [Pi.zero_apply, castObj_zero] at hd
        simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul] at hd
        rw [hx₁top0, map_zero, castObj_zero, neg_zero, zero_add, castObj_castObj] at hd
        rw [← castObj_d_v (koszulP1 k) (by omega : (1 : Int) - ((1 - 1 : Nat) : Int) = 1) (by decide : (1 - 1 : Nat) = 0),
          koszulP1_dv_10, koszulP1_zero_11] at hd
        let xbObj : (koszulP1 k).obj 1 0 :=
          castObj (koszulP1 k) (by omega : (1 : Int) - ((1 - 1 : Nat) : Int) = 1)
            (by decide : (1 - 1 : Nat) = 0) (x₁ ⟨1 - 1, by decide⟩)
        let xb : (P1U0 k × P1U1 k (-1)) × (P1U0 k × P1U1 k (-1)) := xbObj
        have h1 : xb.1 = (⟨0, by simp⟩, ⟨0, by simp⟩) :=
          p1_h0_neg k (-1) (by omega) xb.1 (congrArg Prod.fst hd)
        have h2 : xb.2 = (⟨0, by simp⟩, ⟨0, by simp⟩) :=
          p1_h0_neg k (-1) (by omega) xb.2 (congrArg Prod.snd hd)
        rw [koszulP1_zero_10]
        exact Prod.ext h1 h2
      refine ⟨castTot (koszulP1 k) (by omega : (0 : Int) = (1 : Int) - 1) y₀, ?_⟩
      have hdy : castTot (koszulP1 k) (by omega : ((1 : Int) - 1) + 1 = 1)
          (dTot (koszulP1 k) ((1 : Int) - 1) (castTot (koszulP1 k) (by omega : (0 : Int) = (1 : Int) - 1) y₀)) =
          castTot (koszulP1 k) (by omega : (0 : Int) + 1 = 1) (dTot (koszulP1 k) 0 y₀) := by
        rw [← castTot_dTot (koszulP1 k) (by omega : (0 : Int) = (1 : Int) - 1)]
        funext q; rw [castTot_apply, castTot_apply, castObj_castObj]
      rw [hdy]
      funext q
      match q with
      | ⟨0, _⟩ => exact sub_eq_zero.mp hx₁bot0
      | ⟨1, _⟩ => exact sub_eq_zero.mp hx₁top0
    · by_cases hr2 : r = 2
      · subst hr2
        let xtopObj : (koszulP1 k).obj 1 1 :=
          castObj (koszulP1 k) (by omega : (2 : Int) - (1 : Nat) = 1) rfl (x ⟨1, by decide⟩)
        let xtop : (ℤ →₀ k) × (ℤ →₀ k) := xtopObj
        rcases p1_h1_ge_neg_one k (-1) le_rfl xtop.1 with ⟨u₁, hu₁⟩
        rcases p1_h1_ge_neg_one k (-1) le_rfl xtop.2 with ⟨u₂, hu₂⟩
        let uObj : (koszulP1 k).obj 1 0 := (u₁, u₂)
        let y₀ : Tot (koszulP1 k) 1 :=
          singleTot (koszulP1 k) 1 0 (castObj (koszulP1 k) (by omega : (1 : Int) = (1 : Int) - (0 : Nat)) rfl uObj)
        let x₁ : Tot (koszulP1 k) 2 :=
          x - castTot (koszulP1 k) (by omega : (1 : Int) + 1 = 2) (dTot (koszulP1 k) 1 y₀)
        have hx₁0 : dTot (koszulP1 k) 2 x₁ = 0 := by
          dsimp only [x₁]
          rw [dTot_sub, hx0, ← castTot_dTot (koszulP1 k) (by omega : (1 : Int) + 1 = 2),
            dTot_sq, castTot_zero, sub_self]
        have hx₁top : x₁ ⟨1, by decide⟩ = 0 := by
          apply castObj_injective (koszulP1 k) (by omega : (2 : Int) - (1 : Nat) = 1) rfl
          rw [castObj_zero]
          dsimp only [x₁]
          rw [Pi.sub_apply, castObj_sub, castTot_apply, castObj_castObj]
          simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul,
            y₀, singleTot_self, singleTot_ne (koszulP1 k) _ 0 _ ⟨1, by decide⟩ (by decide),
            map_zero, castObj_zero, neg_zero, zero_add]
          rw [castObj_castObj,
            ← castObj_d_v (koszulP1 k) (by omega : (1 : Int) - ((1 - 1 : Nat) : Int) = 1) (by decide : (1 - 1 : Nat) = 0)]
          have hcu : castObj (koszulP1 k) (by omega : (1 : Int) - ((1 - 1 : Nat) : Int) = 1) (by decide : (1 - 1 : Nat) = 0)
              (castObj (koszulP1 k) (by omega : (1 : Int) = (1 : Int) - ((1 - 1 : Nat) : Int)) (by decide : (0 : Nat) = 1 - 1) uObj) =
              uObj := by
            rw [castObj_castObj, castObj_rfl]
          rw [hcu, koszulP1_dv_10]
          have hu' : ((checkDiff k (-1) uObj.1, checkDiff k (-1) uObj.2) : (koszulP1 k).obj 1 1) = xtopObj :=
            Prod.ext hu₁ hu₂
          exact sub_eq_zero.mpr hu'.symm
        have hd0 := congrArg (castObj (koszulP1 k) (by omega : (2 : Int) + 1 - (1 : Nat) = 2) rfl)
          (congrFun hx₁0 ⟨1, by decide⟩)
        rw [Pi.zero_apply, castObj_zero] at hd0
        simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul] at hd0
        rw [hx₁top, map_zero, castObj_zero, neg_zero, zero_add, castObj_castObj] at hd0
        rw [← castObj_d_v (koszulP1 k) (by omega : (2 : Int) - ((1 - 1 : Nat) : Int) = 2) (by decide : (1 - 1 : Nat) = 0),
          koszulP1_dv_20, koszulP1_zero_21] at hd0
        let xbotObj : (koszulP1 k).obj 2 0 :=
          castObj (koszulP1 k) (by omega : (2 : Int) - ((1 - 1 : Nat) : Int) = 2)
            (by decide : (1 - 1 : Nat) = 0) (x₁ ⟨1 - 1, by decide⟩)
        let xbot : P1U0 k × P1U1 k 0 := xbotObj
        rcases (p1_h0_zero k xbot).mp hd0 with ⟨c, hc1, hc2⟩
        have hx₁bot : xbotObj = eBotP1 k c :=
          Prod.ext (Subtype.ext hc1) (Subtype.ext hc2)
        rcases koszul_staircase k (-c) with ⟨z, _, hzpos, hzbot⟩
        let z' : Tot (koszulP1 k) 1 := castTot (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) = 1) z
        have hx₁eq : x₁ = castTot (koszulP1 k) (by omega : (1 : Int) + 1 = 2) (dTot (koszulP1 k) 1 z') := by
          funext q
          match q with
          | ⟨0, _⟩ =>
            apply castObj_injective (koszulP1 k) (by omega : (2 : Int) - (0 : Nat) = 2) rfl
            change xbotObj = _
            rw [hx₁bot]
            have hdz : dTot (koszulP1 k) 1 z' =
                castTot (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) + 1 = 1 + 1)
                  (dTot (koszulP1 k) (0 + (1 : Nat)) z) := by
              dsimp only [z']
              exact (castTot_dTot (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) = 1) z).symm
            rw [hdz, castTot_apply, castTot_apply, castObj_castObj, castObj_castObj]
            have hzb : castObj (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) + 1 - (0 : Nat) = 2) rfl
                (dTot (koszulP1 k) (0 + (1 : Nat)) z ⟨0, by decide⟩) = eBotP1 k (- -c) := by
              have h := congrArg (castObj (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) + 1 = 2) rfl) hzbot
              rw [castObj_castObj] at h
              exact h
            rw [hzb, neg_neg]
          | ⟨1, _⟩ =>
            rw [hx₁top]
            have hdz : dTot (koszulP1 k) 1 z' =
                castTot (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) + 1 = 1 + 1)
                  (dTot (koszulP1 k) (0 + (1 : Nat)) z) := by
              dsimp only [z']
              exact (castTot_dTot (koszulP1 k) (by omega : (0 : Int) + (1 : Nat) = 1) z).symm
            rw [hdz, castTot_apply, castTot_apply, hzpos ⟨1, by decide⟩ (by decide), castObj_zero, castObj_zero]
        refine ⟨castTot (koszulP1 k) (by omega : (1 : Int) = (2 : Int) - 1) (y₀ + z'), ?_⟩
        have hdy : castTot (koszulP1 k) (by omega : ((2 : Int) - 1) + 1 = 2)
            (dTot (koszulP1 k) ((2 : Int) - 1) (castTot (koszulP1 k) (by omega : (1 : Int) = (2 : Int) - 1) (y₀ + z'))) =
            castTot (koszulP1 k) (by omega : (1 : Int) + 1 = 2) (dTot (koszulP1 k) 1 (y₀ + z')) := by
          rw [← castTot_dTot (koszulP1 k) (by omega : (1 : Int) = (2 : Int) - 1)]
          funext q; rw [castTot_apply, castTot_apply, castObj_castObj]
        rw [hdy, dTot_add, castTot_add, add_comm]
        exact eq_add_of_sub_eq hx₁eq
      · by_cases hr3 : r = 3
        · subst hr3
          let xtopObj : (koszulP1 k).obj 2 1 :=
            castObj (koszulP1 k) (by omega : (3 : Int) - (1 : Nat) = 2) rfl (x ⟨1, by decide⟩)
          let xtop : ℤ →₀ k := xtopObj
          rcases p1_h1_ge_neg_one k 0 (by omega) xtop with ⟨u, hu⟩
          let uObj : (koszulP1 k).obj 2 0 := u
          let y : Tot (koszulP1 k) 2 :=
            singleTot (koszulP1 k) 2 0 (castObj (koszulP1 k) (by omega : (2 : Int) = (2 : Int) - (0 : Nat)) rfl uObj)
          refine ⟨castTot (koszulP1 k) (by omega : (2 : Int) = (3 : Int) - 1) y, ?_⟩
          have hdy : castTot (koszulP1 k) (by omega : ((3 : Int) - 1) + 1 = 3)
              (dTot (koszulP1 k) ((3 : Int) - 1) (castTot (koszulP1 k) (by omega : (2 : Int) = (3 : Int) - 1) y)) =
              castTot (koszulP1 k) (by omega : (2 : Int) + 1 = 3) (dTot (koszulP1 k) 2 y) := by
            rw [← castTot_dTot (koszulP1 k) (by omega : (2 : Int) = (3 : Int) - 1)]
            funext q; rw [castTot_apply, castTot_apply, castObj_castObj]
          rw [hdy]
          funext q
          match q with
          | ⟨0, _⟩ => exact koszulP1_eq_zero_of_out k (by dsimp only; omega) _
          | ⟨1, _⟩ =>
            apply castObj_injective (koszulP1 k) (by omega : (3 : Int) - (1 : Nat) = 2) rfl
            rw [castTot_apply, castObj_castObj]
            simp only [dTot, show (1 : Nat) ≠ 0 by decide, ↓reduceDIte, pow_one, neg_one_zsmul, y,
              singleTot_self, singleTot_ne (koszulP1 k) _ 0 _ ⟨1, by decide⟩ (by decide),
              map_zero, castObj_zero, neg_zero, zero_add]
            rw [castObj_castObj,
              ← castObj_d_v (koszulP1 k) (by omega : (2 : Int) - ((1 - 1 : Nat) : Int) = 2) (by decide : (1 - 1 : Nat) = 0)]
            have hcu : castObj (koszulP1 k) (by omega : (2 : Int) - ((1 - 1 : Nat) : Int) = 2) (by decide : (1 - 1 : Nat) = 0)
                (castObj (koszulP1 k) (by omega : (2 : Int) = (2 : Int) - ((1 - 1 : Nat) : Int)) (by decide : (0 : Nat) = 1 - 1) uObj) = uObj := by
              rw [castObj_castObj, castObj_rfl]
            rw [hcu, koszulP1_dv_20]
            exact hu.symm
        · refine ⟨0, ?_⟩
          rw [dTot_zero]
          funext q
          rw [castTot_apply, Pi.zero_apply, castObj_zero]
          exact koszulP1_eq_zero_of_out k (by have := q.2; omega) _

end OMA.P_mo_223309

theorem OMA.solution : type_of% @OMA.S_mo_223309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ N hN K hvc
    exact ⟨OMA.P_mo_223309.staircase_exists hN K hvc,
      OMA.P_mo_223309.staircase_well_defined hN K hvc,
      OMA.P_mo_223309.staircase_linear K⟩
  · intro R _ N K r x
    exact OMA.P_mo_223309.dTot_sq K r x
  · intro R _ N hN K hvc r
    exact OMA.P_mo_223309.hypercohom_exact hN K hvc r
  · intro k _
    refine ⟨OMA.P_mo_223309.p1_h0_neg k,
      OMA.P_mo_223309.p1_h1_ge_neg_one k,
      OMA.P_mo_223309.p1_h0_zero k,
      OMA.P_mo_223309.p1_h1_neg_two k,
      ⟨OMA.P_mo_223309.koszulP1 k, OMA.P_mo_223309.eTopP1 k, OMA.P_mo_223309.eBotP1 k,
        fun _ _ h1 h2 => by omega,
        OMA.P_mo_223309.koszul_staircase k,
        OMA.P_mo_223309.koszul_bot_cob_iff k,
        OMA.P_mo_223309.koszul_acyclic k⟩⟩
