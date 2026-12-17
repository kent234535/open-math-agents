import OMAStatements.S_mo_420131

namespace OMA.S_mo_420131.Proof

open OMA.S_mo_420131

/-! ### Part 1 helpers: Explicit `2I_0` elliptic fibration -/

private lemma field_pow_eq_zero {K : Type*} [Field K] {a : K} {n : ℕ} (hn : 0 < n)
    (h : a ^ n = 0) : a = 0 := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    rw [pow_succ] at h
    rcases mul_eq_zero.mp h with hk | ha
    · cases k with
      | zero =>
        simp at hk
      | succ k' =>
        exact ih (Nat.succ_pos k') hk
    · exact ha

private lemma smooth_E {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (x y : K) (h : y ^ 2 = x ^ 3 - x) : 3 * x ^ 2 - 1 ≠ 0 ∨ -(2 * y) ≠ 0 := by
  if hy : y = 0 then
    left
    have hcube : x * (x - 1) * (x + 1) = 0 := by
      calc
        x * (x - 1) * (x + 1) = x ^ 3 - x := by ring
        _ = y ^ 2 := h.symm
        _ = 0 := by rw [hy]; ring
    rcases mul_eq_zero.mp hcube with hx1 | hx2
    · rcases mul_eq_zero.mp hx1 with rfl | hx1'
      · intro h0
        have : (-1 : K) = 0 := by
          calc
            (-1 : K) = 3 * (0 : K) ^ 2 - 1 := by ring
            _ = 0 := h0
        exact neg_ne_zero.mpr one_ne_zero this
      · have hx : x = 1 := sub_eq_zero.mp hx1'
        rw [hx]
        intro h0
        have : (2 : K) = 0 := by
          calc
            (2 : K) = 3 * (1 : K) ^ 2 - 1 := by ring
            _ = 0 := h0
        exact h2 this
    · have hx : x = -1 := eq_neg_of_add_eq_zero_left hx2
      rw [hx]
      intro h0
      have : (2 : K) = 0 := by
        calc
          (2 : K) = 3 * (-1 : K) ^ 2 - 1 := by ring
          _ = 0 := h0
      exact h2 this
  else
    right
    exact neg_ne_zero.mpr (mul_ne_zero h2 hy)

private lemma smooth_E' {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (X Y : K) (h : Y ^ 2 = X ^ 3 + 4 * X) : 3 * X ^ 2 + 4 ≠ 0 ∨ -(2 * Y) ≠ 0 := by
  if hY : Y = 0 then
    left
    have hfact : X * (X ^ 2 + 4) = 0 := by
      calc
        X * (X ^ 2 + 4) = X ^ 3 + 4 * X := by ring
        _ = Y ^ 2 := h.symm
        _ = 0 := by rw [hY]; ring
    rcases mul_eq_zero.mp hfact with rfl | hX2
    · intro h0
      have h4 : (2 : K) * 2 = 0 := by
        calc
          (2 : K) * 2 = 3 * (0 : K) ^ 2 + 4 := by ring
          _ = 0 := h0
      exact mul_ne_zero h2 h2 h4
    · have hsq : X ^ 2 = -4 := eq_neg_of_add_eq_zero_left hX2
      intro h0
      have h8 : (2 : K) * (2 * 2) = 0 := by
        calc
          (2 : K) * (2 * 2) = -(3 * (-4 : K) + 4) := by ring
          _ = -(3 * X ^ 2 + 4) := by rw [hsq]
          _ = -0 := by rw [h0]
          _ = 0 := by ring
      exact mul_ne_zero h2 (mul_ne_zero h2 h2) h8
  else
    right
    exact neg_ne_zero.mpr (mul_ne_zero h2 hY)

private lemma tauP_invol {K : Type*} [Field K] [DecidableEq K] (Q : EPoint K) :
    tauP (tauP Q) = Q := by
  have h := (eOrbSetoid K).iseqv.symm (Or.inr rfl : (eOrbSetoid K).r Q (tauP Q))
  rcases h with h1 | h2
  · rw [h1, h1]
  · exact h2.symm

private lemma tauP_ne_self {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (Q : EPoint K) : tauP Q ≠ Q := by
  cases Q with
  | infty =>
    simp [tauP]
  | affine x y hy =>
    if hx : x = 0 then
      simp [tauP, hx]
    else
      simp only [tauP, hx, ↓reduceDIte]
      intro heq
      have hx_eq : -x⁻¹ = x := by
        injection heq
      have hy_eq : y * x⁻¹ ^ 2 = y := by
        injection heq
      have hx2 : x ^ 2 = -1 := by
        have hmul : (-x⁻¹) * x = x * x := congrArg (· * x) hx_eq
        rw [neg_mul, inv_mul_cancel₀ hx] at hmul
        calc
          x ^ 2 = x * x := by ring
          _ = -1 := hmul.symm
      have hy0 : y = 0 := by
        have hinv2 : x⁻¹ ^ 2 = -1 := by
          have h1 : x⁻¹ ^ 2 * x ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
          rw [hx2] at h1
          calc
            x⁻¹ ^ 2 = -(x⁻¹ ^ 2 * (-1)) := by ring
            _ = -1 := by rw [h1]
        rw [hinv2] at hy_eq
        have h2y : 2 * y = 0 := by
          calc
            2 * y = y - y * (-1) := by ring
            _ = y - y := by rw [hy_eq]
            _ = 0 := by ring
        rcases mul_eq_zero.mp h2y with h2z | hyz
        · exact False.elim (h2 h2z)
        · exact hyz
      have hx2_one : x ^ 2 = 1 := by
        have hcube : x * (x ^ 2 - 1) = 0 := by
          calc
            x * (x ^ 2 - 1) = x ^ 3 - x := by ring
            _ = y ^ 2 := hy.symm
            _ = 0 := by rw [hy0]; ring
        rcases mul_eq_zero.mp hcube with hxz | hsub
        · exact False.elim (hx hxz)
        · exact sub_eq_zero.mp hsub
      have h1neg1 : (1 : K) = -1 := hx2_one.symm.trans hx2
      have h2z : (2 : K) = 0 := by
        calc
          (2 : K) = 1 - (-1) := by ring
          _ = 1 - 1 := by rw [← h1neg1]
          _ = 0 := by ring
      exact h2 h2z

private lemma part1_explicit_2I0 (K : Type) [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    (∀ x y : K, y ^ 2 = x ^ 3 - x → 3 * x ^ 2 - 1 ≠ 0 ∨ -(2 * y) ≠ 0) ∧
    (∀ X Y : K, Y ^ 2 = X ^ 3 + 4 * X → 3 * X ^ 2 + 4 ≠ 0 ∨ -(2 * Y) ≠ 0) ∧
    (∀ p : EPoint K × K, involution (involution p) = p ∧ involution p ≠ p) ∧
    (∀ t₀ : K, t₀ ≠ 0 → Function.Bijective (generalFiberMap2I0 t₀)) ∧
    Function.Bijective (centralFiberMap2I0 (K := K)) ∧
    (∀ x y t : K, x ≠ 0 → y ^ 2 = x ^ 3 - x →
      let X := x - x⁻¹
      let Y := y * (1 + x⁻¹ ^ 2)
      let w := t * (x + x⁻¹)
      let u := t ^ 2
      (-x⁻¹) - (-x⁻¹)⁻¹ = X ∧
      (y * x⁻¹ ^ 2) * (1 + (-x⁻¹)⁻¹ ^ 2) = Y ∧
      Y ^ 2 = X ^ 3 + 4 * X ∧
      (-t) * ((-x⁻¹) + (-x⁻¹)⁻¹) = w ∧
      w ^ 2 = u * (X ^ 2 + 4)) := by
  refine ⟨smooth_E h2, smooth_E' h2, ?_, ?_, ?_, ?_⟩
  · intro ⟨Q, t⟩
    refine ⟨?_, ?_⟩
    · simp only [involution, tauP_invol, neg_neg]
    · intro h
      have hQ : tauP Q = Q := congrArg Prod.fst h
      exact tauP_ne_self h2 Q hQ
  · intro t₀ ht₀
    refine ⟨?_, ?_⟩
    · intro Q₁ Q₂ heq
      have hq : Quotient.mk (surfOrbSetoid K) (Q₁, t₀) = Quotient.mk (surfOrbSetoid K) (Q₂, t₀) :=
        congrArg Subtype.val heq
      rcases Quotient.exact hq with h1 | h2'
      · exact congrArg Prod.fst h1
      · have ht : t₀ = -t₀ := congrArg Prod.snd h2'
        have h2t : 2 * t₀ = 0 := by
          calc
            2 * t₀ = t₀ - (-t₀) := by ring
            _ = t₀ - t₀ := by rw [← ht]
            _ = 0 := by ring
        exact False.elim (mul_ne_zero h2 ht₀ h2t)
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      change t ^ 2 = t₀ ^ 2 at hs
      have hfac : (t - t₀) * (t + t₀) = 0 := by
        calc
          (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
          _ = t₀ ^ 2 - t₀ ^ 2 := by rw [hs]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have ht : t = t₀ := sub_eq_zero.mp hsub
        refine ⟨Q, ?_⟩
        apply Subtype.ext
        dsimp only [generalFiberMap2I0]
        rw [ht]
      · have ht : t = -t₀ := eq_neg_of_add_eq_zero_left hadd
        refine ⟨tauP Q, ?_⟩
        apply Subtype.ext
        apply Quotient.sound
        right
        simp only [involution, tauP_invol, ht]
  · refine ⟨?_, ?_⟩
    · intro q₁ q₂ heq
      refine Quotient.inductionOn₂ q₁ q₂ (fun Q₁ Q₂ heq => ?_) heq
      have hq : Quotient.mk (surfOrbSetoid K) (Q₁, 0) = Quotient.mk (surfOrbSetoid K) (Q₂, 0) :=
        congrArg Subtype.val heq
      apply Quotient.sound
      rcases Quotient.exact hq with h1 | h2'
      · exact Or.inl (congrArg Prod.fst h1)
      · exact Or.inr (congrArg Prod.fst h2')
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      change t ^ 2 = 0 at hs
      have ht : t = 0 := field_pow_eq_zero (by decide) hs
      refine ⟨Quotient.mk (eOrbSetoid K) Q, ?_⟩
      apply Subtype.ext
      dsimp only [centralFiberMap2I0]
      rw [ht]
      rfl
  · intro x y t hx hy
    have hinv : (-x⁻¹)⁻¹ = -x := by rw [inv_neg, inv_inv]
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    have hxx' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv]; ring
    · rw [hinv]
      calc
        y * x⁻¹ ^ 2 * (1 + (-x) ^ 2)
            = y * (x⁻¹ ^ 2 + (x⁻¹ * x) ^ 2) := by ring
        _ = y * (x⁻¹ ^ 2 + 1 ^ 2) := by rw [hxx']
        _ = y * (1 + x⁻¹ ^ 2) := by ring
    · calc
        (y * (1 + x⁻¹ ^ 2)) ^ 2
            = y ^ 2 * (1 + x⁻¹ ^ 2) ^ 2 := by ring
        _ = (x ^ 3 - x) * (1 + x⁻¹ ^ 2) ^ 2 := by rw [hy]
        _ = x ^ 3 - x + 2 * x * (x * x⁻¹) ^ 2 - 2 * x⁻¹ * (x * x⁻¹)
            + x⁻¹ * (x * x⁻¹) ^ 3 - x⁻¹ ^ 3 * (x * x⁻¹) := by ring
        _ = x ^ 3 - x + 2 * x * 1 ^ 2 - 2 * x⁻¹ * 1
            + x⁻¹ * 1 ^ 3 - x⁻¹ ^ 3 * 1 := by rw [hxx]
        _ = x ^ 3 - 3 * x * (x * x⁻¹) + 3 * x⁻¹ * (x * x⁻¹) - x⁻¹ ^ 3 + 4 * (x - x⁻¹) := by
            rw [hxx]; ring
        _ = (x - x⁻¹) ^ 3 + 4 * (x - x⁻¹) := by ring
    · rw [hinv]; ring
    · calc
        (t * (x + x⁻¹)) ^ 2
            = t ^ 2 * ((x - x⁻¹) ^ 2 + 4 * (x * x⁻¹)) := by ring
        _ = t ^ 2 * ((x - x⁻¹) ^ 2 + 4 * 1) := by rw [hxx]
        _ = t ^ 2 * ((x - x⁻¹) ^ 2 + 4) := by ring

/-! ### Part 2a helpers: General `mI_0` multiple fiber for every `m ≥ 2` -/

private lemma part2a_general_mI0 (K : Type) [Field K] (m : ℕ) (hm : 2 ≤ m) (E : Type)
    (A : FreeCyclicAction m E) (ζ : K) (hζ : IsPrimitiveRootGen m ζ) :
    let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    (∀ k : ℕ, ∀ p : E × K, (A.act k p.1, ζ ^ k * p.2) = p → m ∣ k) ∧
    (∀ t₀ : K, t₀ ≠ 0 →
      Function.Bijective (fun Q : E =>
        (⟨Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q, t₀), rfl⟩ :
          {s : Quotient (prodCyclicSetoid hm0 A ζ hζ.1) // piGeneral hm0 A ζ hζ.1 s = t₀ ^ m}))) ∧
    Function.Bijective
      (Quotient.lift
        (fun Q : E =>
          (⟨Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q, 0), by
            simp [piGeneral, zero_pow (Nat.ne_of_gt hm0)]⟩ :
            {s : Quotient (prodCyclicSetoid hm0 A ζ hζ.1) // piGeneral hm0 A ζ hζ.1 s = 0}))
        (by
          intro a b ⟨k, hk, hab⟩
          apply Subtype.ext
          apply Quotient.sound
          exact ⟨k, hk, by simp [hab]⟩) :
        Quotient (cyclicOrbSetoid hm0 A) →
          {s : Quotient (prodCyclicSetoid hm0 A ζ hζ.1) // piGeneral hm0 A ζ hζ.1 s = 0}) := by
  intro hm0
  refine ⟨?_, ?_, ?_⟩
  · intro k ⟨Q, t⟩ h
    exact A.act_free k Q (congrArg Prod.fst h)
  · intro t₀ ht₀
    refine ⟨?_, ?_⟩
    · intro Q₁ Q₂ heq
      have hq : Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q₁, t₀) =
          Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q₂, t₀) := congrArg Subtype.val heq
      rcases Quotient.exact hq with ⟨k, hk, hpair⟩
      have ht : t₀ = ζ ^ k * t₀ := congrArg Prod.snd hpair
      have hzk : ζ ^ k = 1 := by
        have hmul : t₀ * t₀⁻¹ = (ζ ^ k * t₀) * t₀⁻¹ := congrArg (· * t₀⁻¹) ht
        rw [mul_inv_cancel₀ ht₀, mul_assoc, mul_inv_cancel₀ ht₀, mul_one] at hmul
        exact hmul.symm
      cases k with
      | zero =>
        have hQ : Q₂ = A.act 0 Q₁ := congrArg Prod.fst hpair
        rw [A.act_zero] at hQ
        exact hQ.symm
      | succ k' =>
        exact False.elim (hζ.2.1 (k' + 1) (Nat.succ_pos k') hk hzk)
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      change t ^ m = t₀ ^ m at hs
      have hr : (t * t₀⁻¹) ^ m = 1 := by
        rw [mul_pow, hs, ← mul_pow, mul_inv_cancel₀ ht₀, one_pow]
      rcases hζ.2.2 (t * t₀⁻¹) hr with ⟨k, hk, hrt⟩
      have ht : t = ζ ^ k * t₀ := by
        have hmul : (t * t₀⁻¹) * t₀ = ζ ^ k * t₀ := congrArg (· * t₀) hrt
        rw [mul_assoc, inv_mul_cancel₀ ht₀, mul_one] at hmul
        exact hmul
      let k' : ℕ := (m - k) % m
      refine ⟨A.act k' Q, ?_⟩
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨k, hk, ?_⟩
      ext
      · dsimp only
        rw [A.act_add]
        cases k with
        | zero =>
          simp [k', A.act_zero]
        | succ k₀ =>
          have hmk : m - (k₀ + 1) < m := Nat.sub_lt hm0 (Nat.succ_pos k₀)
          have hk' : k' = m - (k₀ + 1) := Nat.mod_eq_of_lt hmk
          rw [hk', Nat.add_sub_of_le (Nat.le_of_lt hk), A.act_period]
      · exact ht
  · refine ⟨?_, ?_⟩
    · intro q₁ q₂ heq
      refine Quotient.inductionOn₂ q₁ q₂ (fun Q₁ Q₂ heq => ?_) heq
      have hq : Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q₁, 0) =
          Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q₂, 0) := congrArg Subtype.val heq
      rcases Quotient.exact hq with ⟨k, hk, hpair⟩
      apply Quotient.sound
      exact ⟨k, hk, congrArg Prod.fst hpair⟩
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      change t ^ m = 0 at hs
      have ht : t = 0 := field_pow_eq_zero hm0 hs
      refine ⟨Quotient.mk (cyclicOrbSetoid hm0 A) Q, ?_⟩
      apply Subtype.ext
      dsimp only
      rw [ht]
      rfl

/-! ### Part 2b helpers: General `mI_v` Néron `mv`-gon quotient & minimality -/

private lemma finSum_zero (n : ℕ) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih, add_zero]

private lemma finSum_ext {n : ℕ} {f g : Fin n → ℤ} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h]

private lemma finSum_add {n : ℕ} (f g : Fin n → ℤ) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma finSum_single {n : ℕ} (a : Fin n) (c : ℤ) :
    finSum n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [finSum]
    if ha : a.val = k then
      have ha_eq : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
      have hleft : finSum k (fun i : Fin k => if i.castSucc = a then c else 0) = 0 := by
        rw [finSum_ext (g := fun _ => 0)]
        · exact finSum_zero k
        · intro i
          have hne : i.castSucc ≠ a := by
            intro heq
            have : i.val = k := by
              have := congrArg Fin.val heq
              simpa [ha] using this
            exact Nat.ne_of_lt i.isLt this
          simp [hne]
      rw [hleft, ha_eq]
      simp
    else
      have hlt : a.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) ha
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      have hright : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro heq
        exact ha (congrArg Fin.val heq).symm
      have hleft : finSum k (fun i : Fin k => if i.castSucc = a then c else 0) = c := by
        rw [finSum_ext (g := fun i : Fin k => if i = a' then c else 0)]
        · exact ih a'
        · intro i
          have hiff : i.castSucc = a ↔ i = a' :=
            ⟨fun h => Fin.ext (by simpa [a'] using congrArg Fin.val h),
             fun h => by rw [ha_eq, h]⟩
          if h : i = a' then
            simp [h, ha_eq]
          else
            have h' : i.castSucc ≠ a := fun hc => h (hiff.mp hc)
            simp [h, h']
      rw [hleft]
      simp [hright]

private lemma kodaira_row_sum {v : ℕ} (hv : 1 ≤ v) (i : Fin v) :
    finSum v (fun j => kodairaInter v i j) = 0 := by
  if hv1 : v = 1 then
    subst hv1
    rw [finSum_ext (g := fun _ => 0)]
    · exact finSum_zero 1
    · intro j
      simp [kodairaInter]
  else if hv2 : v = 2 then
    subst hv2
    rcases i with ⟨iv, hiv⟩
    have hiv' : iv = 0 ∨ iv = 1 := by omega
    rcases hiv' with rfl | rfl <;> rfl
  else
    have hv3 : 3 ≤ v := by omega
    let next : Fin v := ⟨(i.val + 1) % v, Nat.mod_lt _ (by omega)⟩
    let prev : Fin v := ⟨(i.val + v - 1) % v, Nat.mod_lt _ (by omega)⟩
    have hni : next ≠ i := by
      intro h
      have hv_eq : (i.val + 1) % v = i.val := congrArg Fin.val h
      have : i.val < v := i.isLt
      by_cases hlast : i.val + 1 < v
      · rw [Nat.mod_eq_of_lt hlast] at hv_eq
        omega
      · have : i.val + 1 = v := by omega
        rw [this, Nat.mod_self] at hv_eq
        omega
    have hpi : prev ≠ i := by
      intro h
      have hv_eq : (i.val + v - 1) % v = i.val := congrArg Fin.val h
      have : i.val < v := i.isLt
      by_cases hzero : i.val = 0
      · rw [hzero] at hv_eq
        simp only [Nat.zero_add] at hv_eq
        rw [Nat.mod_eq_of_lt (by omega : v - 1 < v)] at hv_eq
        omega
      · have hrew : i.val + v - 1 = v + (i.val - 1) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < v)] at hv_eq
        omega
    have hnp : next ≠ prev := by
      intro h
      have hv_eq : (i.val + 1) % v = (i.val + v - 1) % v := congrArg Fin.val h
      have hi : i.val < v := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0] at hv_eq
        simp only [Nat.zero_add] at hv_eq
        rw [Nat.mod_eq_of_lt (by omega : 1 < v), Nat.mod_eq_of_lt (by omega : v - 1 < v)] at hv_eq
        omega
      · by_cases hl : i.val + 1 = v
        · rw [hl, Nat.mod_self] at hv_eq
          have hrew : i.val + v - 1 = v + (i.val - 1) := by omega
          rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < v)] at hv_eq
          omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < v)] at hv_eq
          have hrew : i.val + v - 1 = v + (i.val - 1) := by omega
          rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < v)] at hv_eq
          omega
    have hprev_adj : (prev.val + 1) % v = i.val := by
      dsimp only [prev]
      have hi : i.val < v := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0]
        simp only [Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : v - 1 < v)]
        have : v - 1 + 1 = v := by omega
        rw [this, Nat.mod_self]
      · have hrew : i.val + v - 1 = v + (i.val - 1) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < v)]
        have : i.val - 1 + 1 = i.val := by omega
        rw [this, Nat.mod_eq_of_lt hi]
    have hsplit : ∀ j : Fin v, kodairaInter v i j =
        (if j = i then (-2 : ℤ) else 0) +
        (if j = next then (1 : ℤ) else 0) +
        (if j = prev then (1 : ℤ) else 0) := by
      intro j
      simp only [kodairaInter, hv1, hv2, ↓reduceIte]
      if hji : j = i then
        rw [hji]
        have h1 : i ≠ next := hni.symm
        have h2 : i ≠ prev := hpi.symm
        simp [h1, h2]
      else
        have hij : i ≠ j := fun h => hji h.symm
        simp only [hij, hji, ↓reduceIte]
        if hjn : j = next then
          rw [hjn]
          have h1 : (i.val + 1) % v = next.val := rfl
          simp [neronAdj, h1, hnp]
        else if hjp : j = prev then
          rw [hjp]
          have hpn : prev ≠ next := hnp.symm
          simp [neronAdj, hprev_adj, hpn]
        else
          have hna : ¬ neronAdj v i j := by
            rintro (h1 | h2)
            · exact hjn (Fin.ext h1.symm)
            · have hj : j.val < v := j.isLt
              have hi : i.val < v := i.isLt
              apply hjp
              apply Fin.ext
              dsimp only [prev]
              by_cases hjlast : j.val + 1 = v
              · rw [hjlast, Nat.mod_self] at h2
                rw [← h2]
                simp only [Nat.zero_add]
                rw [Nat.mod_eq_of_lt (by omega : v - 1 < v)]
                omega
              · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < v)] at h2
                have hrew : i.val + v - 1 = v + j.val := by omega
                rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
          simp [hna, hjn, hjp]
    rw [finSum_ext hsplit, finSum_add, finSum_add, finSum_single i (-2),
      finSum_single next 1, finSum_single prev 1]
    ring

private lemma part2b_general_mIv (m v : ℕ) (hm : 2 ≤ m) (hv : 1 ≤ v) :
    (∃ A : FreeCyclicAction m (Fin (m * v)),
      (∀ k i, (A.act k i).val % v = i.val % v) ∧
      (∀ k i j, neronAdj (m * v) i j → neronAdj (m * v) (A.act k i) (A.act k j)) ∧
      (∀ i j : Fin (m * v), i.val % v = j.val % v → ∃ k < m, j = A.act k i)) ∧
    (∀ i : Fin v,
      (m : ℤ) * finSum v (fun j => kodairaInter v i j) = 0 ∧
      kodairaInter v i i ≠ -1) ∧
    (m : ℤ) * (m : ℤ) * finSum v (fun i => finSum v (fun j => kodairaInter v i j)) = 0 := by
  have hm0 : 0 < m := by omega
  have hv0 : 0 < v := by omega
  have hmv : 0 < m * v := Nat.mul_pos hm0 hv0
  let A : FreeCyclicAction m (Fin (m * v)) := {
    act := fun k i => ⟨(i.val + k * v) % (m * v), Nat.mod_lt _ hmv⟩
    act_zero := fun i => by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt i.isLt]
    act_add := fun a b i => by
      apply Fin.ext
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul, Nat.add_comm b a]
    act_period := fun i => by
      apply Fin.ext
      dsimp only
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    act_free := fun k i h => by
      have hval : (i.val + k * v) % (m * v) = i.val := congrArg Fin.val h
      have hmod0 : (k * v) % (m * v) = 0 := by
        have h1 : (i.val + k * v) % (m * v) = (i.val + (k * v) % (m * v)) % (m * v) :=
          (Nat.add_mod_mod i.val (k * v) (m * v)).symm
        rw [h1] at hval
        have hlt1 : i.val < m * v := i.isLt
        have hlt2 : (k * v) % (m * v) < m * v := Nat.mod_lt _ hmv
        by_cases hsum : i.val + (k * v) % (m * v) < m * v
        · rw [Nat.mod_eq_of_lt hsum] at hval
          omega
        · have hsub : i.val + (k * v) % (m * v) = m * v + (i.val + (k * v) % (m * v) - m * v) := by
            omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
          omega
      have hdvd : m * v ∣ k * v := Nat.dvd_of_mod_eq_zero hmod0
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have : k * v = (m * q) * v := by
        calc
          k * v = m * v * q := hq
          _ = (m * q) * v := by ring
      exact Nat.eq_of_mul_eq_mul_right hv0 this
  }
  refine ⟨⟨A, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k i
    dsimp only [A]
    have hdv : v ∣ m * v := ⟨m, Nat.mul_comm m v⟩
    rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mul_mod_self_right]
  · intro k i j hij
    dsimp only [A]
    rcases hij with h1 | h2
    · left
      rw [Nat.mod_add_mod]
      have hre : i.val + k * v + 1 = (i.val + 1) + k * v := by omega
      rw [hre, Nat.add_mod, h1, Nat.add_mod_mod]
    · right
      rw [Nat.mod_add_mod]
      have hre : j.val + k * v + 1 = (j.val + 1) + k * v := by omega
      rw [hre, Nat.add_mod, h2, Nat.add_mod_mod]
  · intro i j hmod
    let q₁ := i.val / v
    let q₂ := j.val / v
    have hi_lt : i.val < v * m := Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m v)
    have hj_lt : j.val < v * m := Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m v)
    have hq₁ : q₁ < m := Nat.div_lt_of_lt_mul hi_lt
    have hq₂ : q₂ < m := Nat.div_lt_of_lt_mul hj_lt
    let k := (m + q₂ - q₁) % m
    refine ⟨k, Nat.mod_lt _ hm0, ?_⟩
    apply Fin.ext
    dsimp only [A]
    have hi_eq : i.val = q₁ * v + i.val % v := by
      calc
        i.val = v * q₁ + i.val % v := (Nat.div_add_mod i.val v).symm
        _ = q₁ * v + i.val % v := by rw [Nat.mul_comm v q₁]
    have hj_eq : j.val = q₂ * v + j.val % v := by
      calc
        j.val = v * q₂ + j.val % v := (Nat.div_add_mod j.val v).symm
        _ = q₂ * v + j.val % v := by rw [Nat.mul_comm v q₂]
    have hk_mod : (q₁ + k) % m = q₂ := by
      dsimp only [k]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hq₁_le : q₁ ≤ m + q₂ := Nat.le_trans (Nat.le_of_lt hq₁) (Nat.le_add_right m q₂)
      rw [Nat.add_sub_of_le hq₁_le, Nat.add_mod_left, Nat.mod_eq_of_lt hq₂]
    have hdiv_step : (q₁ + k) * v % (m * v) = q₂ * v := by
      rw [Nat.mul_mod_mul_right, hk_mod]
    have hlt_j : q₂ * v + i.val % v < m * v := by
      rw [hmod, ← hj_eq]
      exact j.isLt
    calc
      j.val = q₂ * v + j.val % v := hj_eq
      _ = q₂ * v + i.val % v := by rw [hmod]
      _ = (q₂ * v + i.val % v) % (m * v) := (Nat.mod_eq_of_lt hlt_j).symm
      _ = ((q₁ + k) * v % (m * v) + i.val % v) % (m * v) := by rw [hdiv_step]
      _ = ((q₁ + k) * v + i.val % v) % (m * v) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + k * v) % (m * v) := by
          congr 1
          calc
            (q₁ + k) * v + i.val % v = (q₁ * v + i.val % v) + k * v := by ring
            _ = i.val + k * v := by rw [← hi_eq]
  · intro i
    refine ⟨?_, ?_⟩
    · rw [kodaira_row_sum hv i, mul_zero]
    · simp only [kodairaInter]
      split_ifs <;> decide
  · have hzero : finSum v (fun i => finSum v (fun j => kodairaInter v i j)) = 0 := by
      rw [finSum_ext (g := fun _ => 0) (fun i => kodaira_row_sum hv i)]
      exact finSum_zero v
    rw [hzero, mul_zero]

/-! ### Part 3 helpers: No-section obstruction for multiple fibers -/

private lemma part3_no_section (B R : Type) [CommRing B] [CommRing R] (V : BaseValuation B)
    (piStar : B →+* R) (sigmaStar : R →+* B)
    (hsec : ∀ b : B, sigmaStar (piStar b) = b)
    (m : ℕ) (w : R) (e : Rˣ)
    (hmult : piStar V.u = w ^ m * (e : R)) : m = 1 := by
  have h1_ne : (1 : B) ≠ 0 := by
    intro h10
    apply V.u_ne_zero
    calc
      V.u = V.u * 1 := (mul_one V.u).symm
      _ = V.u * 0 := by rw [h10]
      _ = 0 := mul_zero V.u
  have hord1 : V.ord 1 = 0 := by
    have h := V.ord_mul 1 1 h1_ne h1_ne
    rw [mul_one] at h
    omega
  let x : B := sigmaStar w
  let ε : B := sigmaStar (e : R)
  let ε' : B := sigmaStar ((e⁻¹ : Rˣ) : R)
  have hε_inv : ε * ε' = 1 := by
    dsimp only [ε, ε']
    rw [← map_mul, Units.mul_inv, map_one]
  have hε_ne : ε ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hε_inv
    exact h1_ne hε_inv.symm
  have hε'_ne : ε' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hε_inv
    exact h1_ne hε_inv.symm
  have hord_ε : V.ord ε = 0 := by
    have h := V.ord_mul ε ε' hε_ne hε'_ne
    rw [hε_inv, hord1] at h
    omega
  have hu_eq : V.u = x ^ m * ε := by
    calc
      V.u = sigmaStar (piStar V.u) := (hsec V.u).symm
      _ = sigmaStar (w ^ m * (e : R)) := by rw [hmult]
      _ = sigmaStar (w ^ m) * sigmaStar (e : R) := map_mul sigmaStar _ _
      _ = x ^ m * ε := by rw [map_pow]
  have hxm_ne : x ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu_eq
    exact V.u_ne_zero hu_eq
  have hord_pow : ∀ n : ℕ, x ^ n ≠ 0 → V.ord (x ^ n) = n * V.ord x := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hord1]
    | succ k ih =>
      intro hne
      rw [pow_succ] at hne ⊢
      have hxk_ne : x ^ k ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hne
        exact hne rfl
      have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hne
        exact hne rfl
      rw [V.ord_mul (x ^ k) x hxk_ne hx_ne, ih hxk_ne, Nat.succ_mul]
  have h1_eq : 1 = m * V.ord x := by
    calc
      1 = V.ord V.u := V.ord_u.symm
      _ = V.ord (x ^ m * ε) := by rw [hu_eq]
      _ = V.ord (x ^ m) + V.ord ε := V.ord_mul (x ^ m) ε hxm_ne hε_ne
      _ = m * V.ord x + 0 := by rw [hord_pow m hxm_ne, hord_ε]
      _ = m * V.ord x := Nat.add_zero _
  exact Nat.eq_one_of_mul_eq_one_right h1_eq.symm

end OMA.S_mo_420131.Proof

theorem OMA.solution : type_of% @OMA.S_mo_420131.main :=
  ⟨OMA.S_mo_420131.Proof.part1_explicit_2I0,
   OMA.S_mo_420131.Proof.part2a_general_mI0,
   OMA.S_mo_420131.Proof.part2b_general_mIv,
   OMA.S_mo_420131.Proof.part3_no_section⟩
