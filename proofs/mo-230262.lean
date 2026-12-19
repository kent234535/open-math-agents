import OMAStatements.S_mo_230262

namespace OMA.P_mo_230262

open OMA.S_mo_230262

-- ============================================================================
-- Section 1: Basic CommRing and finSum Helpers
-- ============================================================================

private theorem pow_add_nat {R : Type} [CommRing R] (a : R) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]

private theorem pow_mul_nat {R : Type} [CommRing R] (a : R) (m n : Nat) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add_nat, ih, pow_succ]

private theorem finSum_zero {R : Type} [CommRing R] (n : Nat) :
    finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

private theorem finSum_congr {R : Type} [CommRing R] {n : Nat} {g₁ g₂ : Nat → R}
    (h : ∀ i, i < n → g₁ i = g₂ i) : finSum n g₁ = finSum n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSum_add {R : Type} [CommRing R] (n : Nat) (g₁ g₂ : Nat → R) :
    finSum n (fun i => g₁ i + g₂ i) = finSum n g₁ + finSum n g₂ := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
      simp only [finSum, ih]
      calc (finSum n g₁ + finSum n g₂) + (g₁ n + g₂ n)
          = finSum n g₁ + (finSum n g₂ + (g₁ n + g₂ n)) := add_assoc _ _ _
        _ = finSum n g₁ + ((finSum n g₂ + g₁ n) + g₂ n) := by rw [← add_assoc (finSum n g₂)]
        _ = finSum n g₁ + ((g₁ n + finSum n g₂) + g₂ n) := by rw [add_comm (finSum n g₂) (g₁ n)]
        _ = finSum n g₁ + (g₁ n + (finSum n g₂ + g₂ n)) := by rw [add_assoc (g₁ n)]
        _ = (finSum n g₁ + g₁ n) + (finSum n g₂ + g₂ n) := (add_assoc _ _ _).symm

private theorem finSum_mul_left {R : Type} [CommRing R] (n : Nat) (c : R) (g : Nat → R) :
    c * finSum n g = finSum n (fun i => c * g i) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih => simp only [finSum, mul_add, ih]

private theorem finSum_mul_right {R : Type} [CommRing R] (n : Nat) (g : Nat → R) (c : R) :
    finSum n g * c = finSum n (fun i => g i * c) := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih => simp only [finSum, add_mul, ih]

private theorem finSum_comm {R : Type} [CommRing R] (m n : Nat) (F : Nat → Nat → R) :
    finSum m (fun i => finSum n (fun j => F i j)) =
      finSum n (fun j => finSum m (fun i => F i j)) := by
  induction m with
  | zero => simp only [finSum]; exact (finSum_zero n).symm
  | succ m ih => simp only [finSum, ih, ← finSum_add]

private theorem finSum_eq_single {R : Type} [CommRing R] {n k : Nat} {g : Nat → R}
    (hk : k < n) (h0 : ∀ i, i < n → i ≠ k → g i = 0) :
    finSum n g = g k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
      simp only [finSum]
      by_cases hkn : k = n
      · subst hkn
        have hz : finSum k g = 0 := by
          rw [finSum_congr (g₂ := fun _ => (0 : R)) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega))]
          exact finSum_zero k
        rw [hz, zero_add]
      · rw [h0 n (Nat.lt_succ_self n) (fun h => hkn h.symm), add_zero]
        exact ih (by omega) (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

private theorem finSum_map_hom {R : Type} [CommRing R] (τ : R → R)
    (h0 : τ 0 = 0) (hadd : ∀ a b, τ (a + b) = τ a + τ b) (n : Nat) (g : Nat → R) :
    τ (finSum n g) = finSum n (fun i => τ (g i)) := by
  induction n with
  | zero => exact h0
  | succ n ih => simp only [finSum, hadd, ih]

-- ============================================================================
-- Section 2: Part 1 — Cartier Operators on Formal Curves of G_a_hat
-- ============================================================================

private theorem part1_cartier_curves (R : Type) [CommRing R] (p : Nat) (hp : 1 ≤ p)
    (a : R) (γ : Nat → R) :
    (∀ n, curveFrobenius p (curveVerschiebung p γ) n = (p : R) * γ n) ∧
    (∀ n, curveFrobenius p (curveHomothety a γ) n = curveHomothety (a ^ p) (curveFrobenius p γ) n) ∧
    (∀ n, curveHomothety a (curveVerschiebung p γ) n = curveVerschiebung p (curveHomothety (a ^ p) γ) n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold curveFrobenius curveVerschiebung
    have hsub : p * (n + 1) - 1 + 1 = p * (n + 1) := by
      have : 1 ≤ p * (n + 1) := Nat.mul_pos hp (Nat.succ_pos n)
      omega
    rw [hsub, if_pos ⟨n + 1, rfl⟩, Nat.mul_div_cancel_left (n + 1) hp, Nat.add_sub_cancel]
  · intro n
    unfold curveFrobenius curveHomothety
    have hsub : p * (n + 1) - 1 + 1 = p * (n + 1) := by
      have : 1 ≤ p * (n + 1) := Nat.mul_pos hp (Nat.succ_pos n)
      omega
    rw [hsub, pow_mul_nat, ← mul_assoc, mul_comm (p : R) ((a ^ p) ^ (n + 1)), mul_assoc]
  · intro n
    unfold curveHomothety curveVerschiebung
    by_cases hd : p ∣ (n + 1)
    · rw [if_pos hd, if_pos hd]
      rcases hd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp only [Nat.mul_zero] at hk; omega
        | succ m => omega
      have hdiv : (n + 1) / p = k := by
        rw [hk, Nat.mul_div_cancel_left k hp]
      have hsub : k - 1 + 1 = k := by omega
      dsimp only
      rw [hdiv, hsub, hk, pow_mul_nat]
    · rw [if_neg hd, if_neg hd, mul_zero]

-- ============================================================================
-- Section 3: Part 2 — Dieudonne Ring D(W, sigma, p) and Anti-Involution tau
-- ============================================================================

section DieudonneRingSection

variable {W : Type} [CommRing W] (σ σInv : W → W) (p : W)

private theorem σInv_zero (hσ0 : σ 0 = 0) (hInvσ : ∀ a, σInv (σ a) = a) : σInv 0 = 0 := by
  calc σInv 0 = σInv (σ 0) := by rw [hσ0]
    _ = 0 := hInvσ 0

private theorem σInv_one (hσ1 : σ 1 = 1) (hInvσ : ∀ a, σInv (σ a) = a) : σInv 1 = 1 := by
  calc σInv 1 = σInv (σ 1) := by rw [hσ1]
    _ = 1 := hInvσ 1

private theorem σInv_add (hσadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (a b : W) :
    σInv (a + b) = σInv a + σInv b := by
  have h : σ (σInv a + σInv b) = a + b := by rw [hσadd, hσInv, hσInv]
  rw [← h, hInvσ]

private theorem σInv_mul (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (a b : W) :
    σInv (a * b) = σInv a * σInv b := by
  have h : σ (σInv a * σInv b) = a * b := by rw [hσmul, hσInv, hσInv]
  rw [← h, hInvσ]

omit [CommRing W] in
private theorem σInv_p (hσp : σ p = p) (hInvσ : ∀ a, σInv (σ a) = a) : σInv p = p := by
  calc σInv p = σInv (σ p) := by rw [hσp]
    _ = p := hInvσ p

private theorem repeat_hom (f : W → W) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) (k : Nat) :
    Nat.repeat f k 0 = 0 ∧ Nat.repeat f k 1 = 1 ∧
    (∀ a b, Nat.repeat f k (a + b) = Nat.repeat f k a + Nat.repeat f k b) ∧
    (∀ a b, Nat.repeat f k (a * b) = Nat.repeat f k a * Nat.repeat f k b) := by
  induction k with
  | zero => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change f (Nat.repeat f k 0) = 0; rw [ih.1, h0]
      · change f (Nat.repeat f k 1) = 1; rw [ih.2.1, h1]
      · intro a b; change f (Nat.repeat f k (a + b)) = f (Nat.repeat f k a) + f (Nat.repeat f k b)
        rw [ih.2.2.1, hadd]
      · intro a b; change f (Nat.repeat f k (a * b)) = f (Nat.repeat f k a) * f (Nat.repeat f k b)
        rw [ih.2.2.2, hmul]

omit [CommRing W] in
private theorem repeat_fixed (f : W → W) (x : W) (hfx : f x = x) (k : Nat) :
    Nat.repeat f k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => change f (Nat.repeat f k x) = x; rw [ih, hfx]

private theorem repeat_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    Nat.repeat f (m + n) x = Nat.repeat f m (Nat.repeat f n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, Nat.repeat]
  | succ m ih =>
      rw [Nat.succ_add]
      change f (Nat.repeat f (m + n) x) = f (Nat.repeat f m (Nat.repeat f n x))
      rw [ih]

private theorem repeat_cancel_left {α : Type} (f g : α → α) (hfg : ∀ x, f (g x) = x) (m n : Nat) (x : α) :
    Nat.repeat f m (Nat.repeat g n x) =
      if n ≤ m then Nat.repeat f (m - n) x else Nat.repeat g (n - m) x := by
  induction m generalizing n x with
  | zero =>
      cases n with
      | zero => rfl
      | succ n => rw [if_neg (by omega), Nat.sub_zero]; rfl
  | succ m ih =>
      cases n with
      | zero => simp only [Nat.repeat, Nat.zero_le, if_true, Nat.sub_zero]
      | succ n =>
          have hstep : Nat.repeat f (m + 1) (Nat.repeat g (n + 1) x) =
              Nat.repeat f m (Nat.repeat g n x) := by
            rw [repeat_add f m 1]
            change Nat.repeat f m (f (g (Nat.repeat g n x))) = _
            rw [hfg]
          rw [hstep, ih n x]
          by_cases hle : n ≤ m
          · rw [if_pos hle, if_pos (by omega)]
            have hsub : m + 1 - (n + 1) = m - n := by omega
            rw [hsub]
          · rw [if_neg hle, if_neg (by omega)]
            have hsub : n + 1 - (m + 1) = n - m := by omega
            rw [hsub]

private theorem iterAut_hom (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (n : Int) :
    iterAut σ σInv n 0 = 0 ∧ iterAut σ σInv n 1 = 1 ∧
    (∀ a b, iterAut σ σInv n (a + b) = iterAut σ σInv n a + iterAut σ σInv n b) ∧
    (∀ a b, iterAut σ σInv n (a * b) = iterAut σ σInv n a * iterAut σ σInv n b) := by
  cases n with
  | ofNat k => exact repeat_hom σ hσ0 hσ1 hσadd hσmul k
  | negSucc k =>
      exact repeat_hom σInv (σInv_zero σ σInv hσ0 hInvσ) (σInv_one σ σInv hσ1 hInvσ)
        (σInv_add σ σInv hσadd hσInv hInvσ) (σInv_mul σ σInv hσmul hσInv hInvσ) (k + 1)

omit [CommRing W] in
private theorem iterAut_p (hσp : σ p = p) (hInvσ : ∀ a, σInv (σ a) = a) (n : Int) :
    iterAut σ σInv n p = p := by
  cases n with
  | ofNat k => exact repeat_fixed σ p hσp k
  | negSucc k => exact repeat_fixed σInv p (σInv_p σ σInv p hσp hInvσ) (k + 1)

private theorem iterAut_pow (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    (n : Int) (a : W) (k : Nat) :
    iterAut σ σInv n (a ^ k) = (iterAut σ σInv n a) ^ k := by
  have hh := iterAut_hom σ σInv hσ0 hσ1 hσadd hσmul hσInv hInvσ n
  induction k with
  | zero => simp only [pow_zero, hh.2.1]
  | succ k ih => rw [pow_succ, hh.2.2.2, ih, pow_succ]

omit [CommRing W] in
private theorem iterAut_comp (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    (m n : Int) (x : W) :
    iterAut σ σInv m (iterAut σ σInv n x) = iterAut σ σInv (m + n) x := by
  cases m with
  | ofNat a =>
      cases n with
      | ofNat b =>
          change Nat.repeat σ a (Nat.repeat σ b x) = Nat.repeat σ (a + b) x
          exact (repeat_add σ a b x).symm
      | negSucc b =>
          change Nat.repeat σ a (Nat.repeat σInv (b + 1) x) = iterAut σ σInv (Int.ofNat a + Int.negSucc b) x
          rw [repeat_cancel_left σ σInv hσInv a (b + 1) x]
          by_cases hle : b + 1 ≤ a
          · rw [if_pos hle]
            have hsum : Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) := by simp only [Int.ofNat_eq_natCast]; omega
            rw [hsum]; rfl
          · rw [if_neg hle]
            have hsum : Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) := by simp only [Int.ofNat_eq_natCast]; omega
            have hsub : b + 1 - a = (b - a) + 1 := by omega
            rw [hsum, hsub]; rfl
  | negSucc a =>
      cases n with
      | ofNat b =>
          change Nat.repeat σInv (a + 1) (Nat.repeat σ b x) = iterAut σ σInv (Int.negSucc a + Int.ofNat b) x
          rw [repeat_cancel_left σInv σ hInvσ (a + 1) b x]
          by_cases hle : b ≤ a + 1
          · rw [if_pos hle]
            by_cases heq : b = a + 1
            · subst heq
              have hsum : Int.negSucc a + Int.ofNat (a + 1) = Int.ofNat 0 := by simp only [Int.ofNat_eq_natCast]; omega
              rw [hsum, Nat.sub_self]; rfl
            · have hsum : Int.negSucc a + Int.ofNat b = Int.negSucc (a - b) := by simp only [Int.ofNat_eq_natCast]; omega
              have hsub : a + 1 - b = (a - b) + 1 := by omega
              rw [hsum, hsub]; rfl
          · rw [if_neg hle]
            have hsum : Int.negSucc a + Int.ofNat b = Int.ofNat (b - (a + 1)) := by simp only [Int.ofNat_eq_natCast]; omega
            rw [hsum]; rfl
      | negSucc b =>
          change Nat.repeat σInv (a + 1) (Nat.repeat σInv (b + 1) x) =
            iterAut σ σInv (Int.negSucc a + Int.negSucc b) x
          have hsum : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
          have hadd : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
          rw [hsum, ← repeat_add, hadd]; rfl

private theorem dOverlap_even (m n : Int) :
    2 * dOverlap m n = m.natAbs + n.natAbs - (m + n).natAbs := by
  unfold dOverlap
  omega

private theorem dOverlap_assoc (m n k : Int) :
    dOverlap m n + dOverlap (m + n) k = dOverlap m (n + k) + dOverlap n k := by
  have h1 := dOverlap_even m n
  have h2 := dOverlap_even (m + n) k
  have h3 := dOverlap_even m (n + k)
  have h4 := dOverlap_even n k
  have hass : m + n + k = m + (n + k) := Int.add_assoc m n k
  omega

private theorem dOverlap_neg (m n : Int) :
    dOverlap (-n) (-m) = dOverlap m n := by
  unfold dOverlap
  have h1 : (-n + -m).natAbs = (m + n).natAbs := by
    have : -n + -m = -(m + n) := by omega
    rw [this, Int.natAbs_neg]
  rw [Int.natAbs_neg, Int.natAbs_neg, h1, Nat.add_comm]

private theorem dOverlap_zero_left (n : Int) : dOverlap 0 n = 0 := by
  unfold dOverlap; simp only [Int.natAbs_zero, Nat.zero_add, Int.zero_add, Nat.sub_self]

private theorem dOverlap_zero_right (m : Int) : dOverlap m 0 = 0 := by
  unfold dOverlap; simp only [Int.natAbs_zero, Nat.add_zero, Int.add_zero, Nat.sub_self]

private theorem dCoeff_dAdd (x y : RawD W) (k : Int) :
    dCoeff (dAdd x y) k = dCoeff x k + dCoeff y k := by
  induction x with
  | nil => simp only [dAdd, List.nil_append, dCoeff, zero_add]
  | cons t rest ih =>
      change (if t.1 = k then t.2 else 0) + dCoeff (dAdd rest y) k =
        ((if t.1 = k then t.2 else 0) + dCoeff rest k) + dCoeff y k
      rw [ih, add_assoc]

private theorem dCoeff_dMul_cons (t : Int × W) (rest y : RawD W) (k : Int) :
    dCoeff (dMul σ σInv p (t :: rest) y) k =
      dCoeff (y.map (fun t₂ => (t.1 + t₂.1, p ^ dOverlap t.1 t₂.1 * t.2 * iterAut σ σInv t.1 t₂.2))) k +
      dCoeff (dMul σ σInv p rest y) k := by
  change dCoeff (dAdd (y.map (fun t₂ => (t.1 + t₂.1, p ^ dOverlap t.1 t₂.1 * t.2 * iterAut σ σInv t.1 t₂.2)))
    (dMul σ σInv p rest y)) k = _
  exact dCoeff_dAdd _ _ k

private theorem dCoeff_dMul_single_left (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    (m : Int) (a : W) (y : RawD W) (k : Int) :
    dCoeff (y.map (fun t => (m + t.1, p ^ dOverlap m t.1 * a * iterAut σ σInv m t.2))) k =
      p ^ dOverlap m (k - m) * a * iterAut σ σInv m (dCoeff y (k - m)) := by
  have hh := iterAut_hom σ σInv hσ0 hσ1 hσadd hσmul hσInv hInvσ m
  induction y with
  | nil => simp only [List.map_nil, dCoeff, hh.1, mul_zero]
  | cons t rest ih =>
      simp only [List.map_cons, dCoeff, ih, hh.2.2.1, mul_add]
      congr 1
      by_cases h : t.1 = k - m
      · have h' : m + t.1 = k := by omega
        rw [if_pos h', if_pos h, h]
      · have h' : m + t.1 ≠ k := by omega
        rw [if_neg h', if_neg h, hh.1, mul_zero]

private theorem dMul_assoc_single (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p)
    (t₁ t₂ t₃ : Int × W) (k : Int) :
    dCoeff (dMul σ σInv p (dMul σ σInv p [t₁] [t₂]) [t₃]) k =
      dCoeff (dMul σ σInv p [t₁] (dMul σ σInv p [t₂] [t₃])) k := by
  unfold dMul
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, dCoeff, add_zero]
  have hass : t₁.1 + t₂.1 + t₃.1 = t₁.1 + (t₂.1 + t₃.1) := Int.add_assoc t₁.1 t₂.1 t₃.1
  rw [hass]
  by_cases h : t₁.1 + (t₂.1 + t₃.1) = k
  · rw [if_pos h, if_pos h]
    have hh := iterAut_hom σ σInv hσ0 hσ1 hσadd hσmul hσInv hInvσ t₁.1
    rw [hh.2.2.2, hh.2.2.2, iterAut_pow σ σInv hσ0 hσ1 hσadd hσmul hσInv hInvσ,
        iterAut_p σ σInv p hσp hInvσ, iterAut_comp σ σInv hσInv hInvσ]
    have hov := dOverlap_assoc t₁.1 t₂.1 t₃.1
    calc p ^ dOverlap (t₁.1 + t₂.1) t₃.1 * (p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2) *
          iterAut σ σInv (t₁.1 + t₂.1) t₃.2
        = (p ^ dOverlap t₁.1 t₂.1 * p ^ dOverlap (t₁.1 + t₂.1) t₃.1) *
          (t₁.2 * (iterAut σ σInv t₁.1 t₂.2 * iterAut σ σInv (t₁.1 + t₂.1) t₃.2)) := by
            rw [← mul_assoc (p ^ dOverlap (t₁.1 + t₂.1) t₃.1),
                ← mul_assoc (p ^ dOverlap (t₁.1 + t₂.1) t₃.1),
                mul_comm (p ^ dOverlap (t₁.1 + t₂.1) t₃.1) (p ^ dOverlap t₁.1 t₂.1),
                mul_assoc (p ^ dOverlap t₁.1 t₂.1 * p ^ dOverlap (t₁.1 + t₂.1) t₃.1),
                mul_assoc (p ^ dOverlap t₁.1 t₂.1 * p ^ dOverlap (t₁.1 + t₂.1) t₃.1),
                mul_assoc t₁.2]
      _ = p ^ (dOverlap t₁.1 t₂.1 + dOverlap (t₁.1 + t₂.1) t₃.1) *
          (t₁.2 * (iterAut σ σInv t₁.1 t₂.2 * iterAut σ σInv (t₁.1 + t₂.1) t₃.2)) := by
            rw [← pow_add_nat]
      _ = p ^ (dOverlap t₁.1 (t₂.1 + t₃.1) + dOverlap t₂.1 t₃.1) *
          (t₁.2 * (iterAut σ σInv t₁.1 t₂.2 * iterAut σ σInv (t₁.1 + t₂.1) t₃.2)) := by
            rw [hov]
      _ = (p ^ dOverlap t₁.1 (t₂.1 + t₃.1) * p ^ dOverlap t₂.1 t₃.1) *
          (t₁.2 * (iterAut σ σInv t₁.1 t₂.2 * iterAut σ σInv (t₁.1 + t₂.1) t₃.2)) := by
            rw [pow_add_nat]
      _ = p ^ dOverlap t₁.1 (t₂.1 + t₃.1) * t₁.2 *
          (p ^ dOverlap t₂.1 t₃.1 * iterAut σ σInv t₁.1 t₂.2 * iterAut σ σInv (t₁.1 + t₂.1) t₃.2) := by
            rw [mul_assoc (p ^ dOverlap t₁.1 (t₂.1 + t₃.1)),
                ← mul_assoc (p ^ dOverlap t₂.1 t₃.1) t₁.2,
                mul_comm (p ^ dOverlap t₂.1 t₃.1) t₁.2,
                mul_assoc t₁.2, ← mul_assoc (p ^ dOverlap t₁.1 (t₂.1 + t₃.1)) t₁.2,
                ← mul_assoc (p ^ dOverlap t₂.1 t₃.1)]
  · rw [if_neg h, if_neg h]

private theorem dMul_add_left (x y z : RawD W) :
    DEq (dMul σ σInv p (dAdd x y) z) (dAdd (dMul σ σInv p x z) (dMul σ σInv p y z)) := by
  intro k
  unfold dMul dAdd
  rw [List.flatMap_append]

private theorem dMul_add_right (x y z : RawD W) :
    DEq (dMul σ σInv p x (dAdd y z)) (dAdd (dMul σ σInv p x y) (dMul σ σInv p x z)) := by
  intro k
  induction x with
  | nil => simp only [dMul, List.flatMap_nil, dAdd, List.nil_append, dCoeff]
  | cons t rest ih =>
      rw [dCoeff_dMul_cons, dCoeff_dAdd, dCoeff_dMul_cons, dCoeff_dMul_cons]
      have hmap : dCoeff ((dAdd y z).map (fun t₂ => (t.1 + t₂.1, p ^ dOverlap t.1 t₂.1 * t.2 * iterAut σ σInv t.1 t₂.2))) k =
          dCoeff (y.map (fun t₂ => (t.1 + t₂.1, p ^ dOverlap t.1 t₂.1 * t.2 * iterAut σ σInv t.1 t₂.2))) k +
          dCoeff (z.map (fun t₂ => (t.1 + t₂.1, p ^ dOverlap t.1 t₂.1 * t.2 * iterAut σ σInv t.1 t₂.2))) k := by
        unfold dAdd
        rw [List.map_append]
        exact dCoeff_dAdd _ _ k
      rw [hmap, ih, dCoeff_dAdd]
      calc (dCoeff (y.map _) k + dCoeff (z.map _) k) + (dCoeff (dMul σ σInv p rest y) k + dCoeff (dMul σ σInv p rest z) k)
          = dCoeff (y.map _) k + (dCoeff (z.map _) k + (dCoeff (dMul σ σInv p rest y) k + dCoeff (dMul σ σInv p rest z) k)) := add_assoc _ _ _
        _ = dCoeff (y.map _) k + ((dCoeff (z.map _) k + dCoeff (dMul σ σInv p rest y) k) + dCoeff (dMul σ σInv p rest z) k) := by
            rw [← add_assoc (dCoeff (z.map _) k)]
        _ = dCoeff (y.map _) k + ((dCoeff (dMul σ σInv p rest y) k + dCoeff (z.map _) k) + dCoeff (dMul σ σInv p rest z) k) := by
            rw [add_comm (dCoeff (z.map _) k) (dCoeff (dMul σ σInv p rest y) k)]
        _ = dCoeff (y.map _) k + (dCoeff (dMul σ σInv p rest y) k + (dCoeff (z.map _) k + dCoeff (dMul σ σInv p rest z) k)) := by
            rw [add_assoc (dCoeff (dMul σ σInv p rest y) k)]
        _ = (dCoeff (y.map _) k + dCoeff (dMul σ σInv p rest y) k) + (dCoeff (z.map _) k + dCoeff (dMul σ σInv p rest z) k) :=
            (add_assoc _ _ _).symm

private theorem dMul_assoc (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p)
    (x y z : RawD W) :
    DEq (dMul σ σInv p (dMul σ σInv p x y) z) (dMul σ σInv p x (dMul σ σInv p y z)) := by
  induction x with
  | nil => intro k; rfl
  | cons t₁ rest₁ ih₁ =>
      have hx : t₁ :: rest₁ = dAdd [t₁] rest₁ := rfl
      rw [hx]
      intro k
      have h1 : dCoeff (dMul σ σInv p (dMul σ σInv p (dAdd [t₁] rest₁) y) z) k =
          dCoeff (dMul σ σInv p (dMul σ σInv p [t₁] y) z) k +
          dCoeff (dMul σ σInv p (dMul σ σInv p rest₁ y) z) k := by
        have h' : dMul σ σInv p (dAdd [t₁] rest₁) y = dAdd (dMul σ σInv p [t₁] y) (dMul σ σInv p rest₁ y) := by
          unfold dMul dAdd; exact List.flatMap_append
        rw [h', dMul_add_left σ σInv p _ _ z k, dCoeff_dAdd]
      rw [h1, dMul_add_left σ σInv p [t₁] rest₁ _ k, dCoeff_dAdd, ih₁ k]
      congr 1
      clear ih₁ h1
      induction y with
      | nil =>
          simp only [dMul, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, dCoeff]
      | cons t₂ rest₂ ih₂ =>
          have hy : t₂ :: rest₂ = dAdd [t₂] rest₂ := rfl
          rw [hy]
          have h2 : dMul σ σInv p [t₁] (dAdd [t₂] rest₂) =
              dAdd (dMul σ σInv p [t₁] [t₂]) (dMul σ σInv p [t₁] rest₂) := by
            unfold dMul dAdd
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
          rw [h2, dMul_add_left σ σInv p _ _ z k, dCoeff_dAdd, ih₂]
          have h3 : dMul σ σInv p (dAdd [t₂] rest₂) z =
              dAdd (dMul σ σInv p [t₂] z) (dMul σ σInv p rest₂ z) := by
            unfold dMul dAdd; exact List.flatMap_append
          rw [h3, dMul_add_right σ σInv p [t₁] _ _ k, dCoeff_dAdd]
          congr 1
          clear ih₂ h2 h3
          induction z with
          | nil =>
              simp only [dMul, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, dCoeff]
          | cons t₃ rest₃ ih₃ =>
              have hz : t₃ :: rest₃ = dAdd [t₃] rest₃ := rfl
              rw [hz, dMul_add_right σ σInv p _ [t₃] rest₃ k, dCoeff_dAdd, ih₃]
              have h4 : dMul σ σInv p [t₂] (dAdd [t₃] rest₃) =
                  dAdd (dMul σ σInv p [t₂] [t₃]) (dMul σ σInv p [t₂] rest₃) := by
                unfold dMul dAdd
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
              rw [h4, dMul_add_right σ σInv p [t₁] _ _ k, dCoeff_dAdd,
                  dMul_assoc_single σ σInv p hσ0 hσ1 hσadd hσmul hσInv hInvσ hσp t₁ t₂ t₃ k]

private theorem dMul_one_left (x : RawD W) :
    DEq (dMul σ σInv p (dOne W) x) x := by
  intro k
  induction x with
  | nil => rfl
  | cons t rest _ =>
      unfold dOne dMul
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, dCoeff,
                 Int.zero_add, dOverlap_zero_left, pow_zero, one_mul]
      dsimp only [iterAut, Nat.repeat]
      have hmap : ∀ l : RawD W, List.map (fun t₂ : Int × W => (t₂.1, t₂.2)) l = l := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ihl => simp only [List.map_cons, ihl]
      rw [hmap]

private theorem dMul_one_right (hσ1 : σ 1 = 1) (hInvσ : ∀ a, σInv (σ a) = a) (x : RawD W) :
    DEq (dMul σ σInv p x (dOne W)) x := by
  intro k
  induction x with
  | nil => rfl
  | cons t rest ih =>
      rw [dCoeff_dMul_cons]
      have hd1 : dCoeff ((dOne W).map (fun t₂ => (t.1 + t₂.1, p ^ dOverlap t.1 t₂.1 * t.2 * iterAut σ σInv t.1 t₂.2))) k =
          if t.1 = k then t.2 else 0 := by
        simp only [dOne, List.map_cons, List.map_nil, dCoeff, add_zero, Int.add_zero,
                   dOverlap_zero_right, pow_zero, one_mul]
        have h1 : iterAut σ σInv t.1 1 = 1 := by
          cases t.1 with
          | ofNat m => exact repeat_fixed σ 1 hσ1 m
          | negSucc m => exact repeat_fixed σInv 1 (σInv_one σ σInv hσ1 hInvσ) (m + 1)
        rw [h1, mul_one]
      rw [hd1, ih]; rfl

private theorem dTau_dAdd (x y : RawD W) :
    DEq (dTau σ σInv (dAdd x y)) (dAdd (dTau σ σInv x) (dTau σ σInv y)) := by
  intro k
  unfold dTau dAdd
  rw [List.map_append]

private theorem dTau_invol (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (x : RawD W) :
    DEq (dTau σ σInv (dTau σ σInv x)) x := by
  intro k
  induction x with
  | nil => rfl
  | cons t rest ih =>
      unfold dTau
      simp only [List.map_cons, dCoeff, Int.neg_neg, iterAut_comp σ σInv hσInv hInvσ]
      have hz : t.1 + -t.1 = 0 := by omega
      rw [hz]
      change (if t.1 = k then t.2 else 0) + dCoeff (dTau σ σInv (dTau σ σInv rest)) k =
        (if t.1 = k then t.2 else 0) + dCoeff rest k
      rw [ih]

private theorem dTau_dMul (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p)
    (x y : RawD W) :
    DEq (dTau σ σInv (dMul σ σInv p x y))
      (dMul σ σInv p (dTau σ σInv y) (dTau σ σInv x)) := by
  induction x with
  | nil =>
      intro k
      have hlhs : dCoeff (dTau σ σInv (dMul σ σInv p [] y)) k = 0 := rfl
      have hrhs : ∀ z : RawD W, dCoeff (dMul σ σInv p z []) k = 0 := by
        intro z
        induction z with
        | nil => rfl
        | cons _ r ihr =>
            change dCoeff (dAdd ([] : RawD W) (dMul σ σInv p r [])) k = 0
            rw [dCoeff_dAdd, ihr]; simp only [dCoeff, zero_add]
      have htnil : dTau σ σInv [] = [] := rfl
      rw [hlhs, htnil, hrhs]
  | cons t₁ rest₁ ih₁ =>
      intro k
      have hx : t₁ :: rest₁ = dAdd [t₁] rest₁ := rfl
      rw [hx]
      have h1 : dMul σ σInv p (dAdd [t₁] rest₁) y =
          dAdd (dMul σ σInv p [t₁] y) (dMul σ σInv p rest₁ y) := by
        unfold dMul dAdd; exact List.flatMap_append
      rw [h1, dTau_dAdd σ σInv _ _ k, dCoeff_dAdd, ih₁ k]
      have h2 : dTau σ σInv (dAdd [t₁] rest₁) = dAdd (dTau σ σInv [t₁]) (dTau σ σInv rest₁) := by
        unfold dTau dAdd; exact List.map_append
      rw [h2, dMul_add_right σ σInv p _ _ _ k, dCoeff_dAdd]
      congr 1
      clear ih₁ h1 h2
      induction y with
      | nil => rfl
      | cons t₂ rest₂ ih₂ =>
          have hy : t₂ :: rest₂ = dAdd [t₂] rest₂ := rfl
          rw [hy]
          have h3 : dMul σ σInv p [t₁] (dAdd [t₂] rest₂) =
              dAdd (dMul σ σInv p [t₁] [t₂]) (dMul σ σInv p [t₁] rest₂) := by
            unfold dMul dAdd
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
          rw [h3, dTau_dAdd σ σInv _ _ k, dCoeff_dAdd, ih₂]
          have h4 : dTau σ σInv (dAdd [t₂] rest₂) = dAdd (dTau σ σInv [t₂]) (dTau σ σInv rest₂) := by
            unfold dTau dAdd; exact List.map_append
          rw [h4, dMul_add_left σ σInv p _ _ _ k, dCoeff_dAdd]
          congr 1
          clear ih₂ h3 h4
          unfold dTau dMul
          simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                     List.append_nil, dCoeff, add_zero]
          have hneg : -(t₁.1 + t₂.1) = -t₂.1 + -t₁.1 := by omega
          rw [hneg]
          by_cases h : -t₂.1 + -t₁.1 = k
          · rw [if_pos h, if_pos h]
            have hh := iterAut_hom σ σInv hσ0 hσ1 hσadd hσmul hσInv hInvσ (-t₂.1 + -t₁.1)
            rw [hh.2.2.2, hh.2.2.2, iterAut_pow σ σInv hσ0 hσ1 hσadd hσmul hσInv hInvσ,
                iterAut_p σ σInv p hσp hInvσ, iterAut_comp σ σInv hσInv hInvσ,
                iterAut_comp σ σInv hσInv hInvσ, dOverlap_neg]
            have hsum1 : -t₂.1 + -t₁.1 + t₁.1 = -t₂.1 := by omega
            rw [hsum1, mul_assoc (p ^ dOverlap t₁.1 t₂.1),
                mul_comm (iterAut σ σInv (-t₂.1 + -t₁.1) t₁.2) (iterAut σ σInv (-t₂.1) t₂.2),
                ← mul_assoc (p ^ dOverlap t₁.1 t₂.1)]
          · rw [if_neg h, if_neg h]

-- ============================================================================
-- Section 4: Part 3 — Cartier-Witt Duality, Biduality, Pairing, and D-Action
-- ============================================================================

private theorem applySemi_add {h : Nat} (τ : W → W)
    (hadd : ∀ a b, τ (a + b) = τ a + τ b)
    (M : Fin h → Fin h → W) (u v : Fin h → W) (i : Fin h) :
    applySemi τ M (fun j => u j + v j) i = applySemi τ M u i + applySemi τ M v i := by
  unfold applySemi
  rw [← finSum_add]
  refine finSum_congr (fun j _ => ?_)
  by_cases hj : j < h
  · rw [dif_pos hj, dif_pos hj, dif_pos hj, hadd, mul_add]
  · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]

private theorem applySemi_smul {h : Nat} (τ : W → W)
    (hmul : ∀ a b, τ (a * b) = τ a * τ b)
    (M : Fin h → Fin h → W) (a : W) (v : Fin h → W) (i : Fin h) :
    applySemi τ M (fun j => a * v j) i = τ a * applySemi τ M v i := by
  unfold applySemi
  rw [finSum_mul_left]
  refine finSum_congr (fun j _ => ?_)
  by_cases hj : j < h
  · rw [dif_pos hj, dif_pos hj, hmul, ← mul_assoc, mul_comm (M i ⟨j, hj⟩) (τ a), mul_assoc]
  · rw [dif_neg hj, dif_neg hj, mul_zero]

private theorem stdPairing_dualF {h : Nat}
    (hσ0 : σ 0 = 0) (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (Vm : Fin h → Fin h → W) (u v : Fin h → W) :
    stdPairing (applySemi σ (dualFMat σ Vm) u) v = σ (stdPairing u (applySemi σInv Vm v)) := by
  unfold stdPairing applySemi dualFMat
  rw [finSum_map_hom σ hσ0 hσadd]
  have hlhs : finSum h (fun i => if hi : i < h then
      finSum h (fun j => if hj : j < h then σ (Vm ⟨j, hj⟩ ⟨i, hi⟩) * σ (u ⟨j, hj⟩) else 0) * v ⟨i, hi⟩ else 0) =
      finSum h (fun i => finSum h (fun j =>
        if hi : i < h then if hj : j < h then σ (Vm ⟨j, hj⟩ ⟨i, hi⟩) * σ (u ⟨j, hj⟩) * v ⟨i, hi⟩ else 0 else 0)) := by
    refine finSum_congr (fun i hi => ?_)
    rw [dif_pos hi, finSum_mul_right]
    refine finSum_congr (fun j hj => ?_)
    rw [dif_pos hi, dif_pos hj, dif_pos hj]
  have hrhs : finSum h (fun j => σ (if hj : j < h then
      u ⟨j, hj⟩ * finSum h (fun i => if hi : i < h then Vm ⟨j, hj⟩ ⟨i, hi⟩ * σInv (v ⟨i, hi⟩) else 0) else 0)) =
      finSum h (fun j => finSum h (fun i =>
        if hi : i < h then if hj : j < h then σ (Vm ⟨j, hj⟩ ⟨i, hi⟩) * σ (u ⟨j, hj⟩) * v ⟨i, hi⟩ else 0 else 0)) := by
    refine finSum_congr (fun j hj => ?_)
    rw [dif_pos hj, hσmul, finSum_map_hom σ hσ0 hσadd, finSum_mul_left]
    refine finSum_congr (fun i hi => ?_)
    rw [dif_pos hi, dif_pos hi, dif_pos hj, hσmul, hσInv]
    rw [← mul_assoc, mul_comm (σ (u ⟨j, hj⟩)) (σ (Vm ⟨j, hj⟩ ⟨i, hi⟩))]
  rw [hlhs, hrhs, finSum_comm]

private theorem stdPairing_dualV {h : Nat}
    (hσ0 : σ 0 = 0) (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    (Fm : Fin h → Fin h → W) (u v : Fin h → W) :
    stdPairing (applySemi σInv (dualVMat σInv Fm) u) v = σInv (stdPairing u (applySemi σ Fm v)) :=
  stdPairing_dualF σInv σ (σInv_zero σ σInv hσ0 hInvσ)
    (σInv_add σ σInv hσadd hσInv hInvσ) (σInv_mul σ σInv hσmul hσInv hInvσ) hInvσ Fm u v

private theorem stdPairing_basis_right {h : Nat} (u : Fin h → W) (k : Fin h) :
    stdPairing u (fun i => if i = k then 1 else 0) = u k := by
  unfold stdPairing
  rw [finSum_eq_single k.isLt]
  · rw [dif_pos k.isLt]; dsimp only; rw [if_pos rfl, mul_one]
  · intro i hi hne
    rw [dif_pos hi]; dsimp only; rw [if_neg (fun heq => hne (congrArg Fin.val heq)), mul_zero]

private theorem dual_isDieudonneMat {h : Nat}
    (hσ0 : σ 0 = 0) (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    {Fm Vm : Fin h → Fin h → W} (hD : IsDieudonneMat σ σInv p Fm Vm) :
    IsDieudonneMat σ σInv p (dualFMat σ Vm) (dualVMat σInv Fm) := by
  constructor
  · intro u
    funext k
    let ek : Fin h → W := fun i => if i = k then 1 else 0
    have h1 := stdPairing_dualF σ σInv hσ0 hσadd hσmul hσInv Vm (applySemi σInv (dualVMat σInv Fm) u) ek
    rw [stdPairing_basis_right, stdPairing_dualV σ σInv hσ0 hσadd hσmul hσInv hInvσ Fm u (applySemi σInv Vm ek),
        hσInv, hD.1 ek] at h1
    rw [h1]
    unfold stdPairing
    rw [finSum_eq_single k.isLt]
    · rw [dif_pos k.isLt]
      change u k * (p * (if k = k then 1 else 0)) = p * u k
      rw [if_pos rfl, mul_one, mul_comm]
    · intro i hi hne
      rw [dif_pos hi]
      change u ⟨i, hi⟩ * (p * (if (⟨i, hi⟩ : Fin h) = k then 1 else 0)) = 0
      rw [if_neg (fun heq => hne (congrArg Fin.val heq)), mul_zero, mul_zero]
  · intro u
    funext k
    let ek : Fin h → W := fun i => if i = k then 1 else 0
    have h1 := stdPairing_dualV σ σInv hσ0 hσadd hσmul hσInv hInvσ Fm (applySemi σ (dualFMat σ Vm) u) ek
    rw [stdPairing_basis_right, stdPairing_dualF σ σInv hσ0 hσadd hσmul hσInv Vm u (applySemi σ Fm ek),
        hInvσ, hD.2 ek] at h1
    rw [h1]
    unfold stdPairing
    rw [finSum_eq_single k.isLt]
    · rw [dif_pos k.isLt]
      change u k * (p * (if k = k then 1 else 0)) = p * u k
      rw [if_pos rfl, mul_one, mul_comm]
    · intro i hi hne
      rw [dif_pos hi]
      change u ⟨i, hi⟩ * (p * (if (⟨i, hi⟩ : Fin h) = k then 1 else 0)) = 0
      rw [if_neg (fun heq => hne (congrArg Fin.val heq)), mul_zero, mul_zero]

private theorem repeat_applySemi_add {h : Nat} (τ : W → W)
    (hadd : ∀ a b, τ (a + b) = τ a + τ b) (M : Fin h → Fin h → W) (k : Nat) (u v : Fin h → W) :
    Nat.repeat (applySemi τ M) k (fun i => u i + v i) =
      fun i => Nat.repeat (applySemi τ M) k u i + Nat.repeat (applySemi τ M) k v i := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change applySemi τ M (Nat.repeat (applySemi τ M) k (fun i => u i + v i)) = _
      rw [ih]
      funext i
      exact applySemi_add τ hadd M _ _ i

private theorem repeat_applySemi_smul {h : Nat} (τ : W → W)
    (hmul : ∀ a b, τ (a * b) = τ a * τ b) (M : Fin h → Fin h → W) (k : Nat) (a : W) (v : Fin h → W) :
    Nat.repeat (applySemi τ M) k (fun i => a * v i) =
      fun i => Nat.repeat τ k a * Nat.repeat (applySemi τ M) k v i := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change applySemi τ M (Nat.repeat (applySemi τ M) k (fun i => a * v i)) = _
      rw [ih]
      funext i
      exact applySemi_smul τ hmul M _ _ i

private theorem iterOp_add_vec {h : Nat}
    (hσadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (n : Int) (u v : Fin h → W) :
    iterOp σ σInv Fm Vm n (fun i => u i + v i) =
      fun i => iterOp σ σInv Fm Vm n u i + iterOp σ σInv Fm Vm n v i := by
  cases n with
  | ofNat k => exact repeat_applySemi_add σ hσadd Fm k u v
  | negSucc k =>
      exact repeat_applySemi_add σInv (σInv_add σ σInv hσadd hσInv hInvσ) Vm (k + 1) u v

private theorem iterOp_smul_vec {h : Nat}
    (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (n : Int) (a : W) (v : Fin h → W) :
    iterOp σ σInv Fm Vm n (fun i => a * v i) =
      fun i => iterAut σ σInv n a * iterOp σ σInv Fm Vm n v i := by
  cases n with
  | ofNat k => exact repeat_applySemi_smul σ hσmul Fm k a v
  | negSucc k =>
      exact repeat_applySemi_smul σInv (σInv_mul σ σInv hσmul hσInv hInvσ) Vm (k + 1) a v

private theorem repeat_semi_cancel {h : Nat}
    (τ₁ τ₂ : W → W) (hτ₁mul : ∀ a b, τ₁ (a * b) = τ₁ a * τ₁ b) (hτ₁p : τ₁ p = p)
    (M₁ M₂ : Fin h → Fin h → W)
    (hcomp : ∀ v, applySemi τ₁ M₁ (applySemi τ₂ M₂ v) = fun i => p * v i)
    (m n : Nat) (v : Fin h → W) :
    Nat.repeat (applySemi τ₁ M₁) m (Nat.repeat (applySemi τ₂ M₂) n v) =
      fun i => p ^ (min m n) *
        (if n ≤ m then Nat.repeat (applySemi τ₁ M₁) (m - n) v i
         else Nat.repeat (applySemi τ₂ M₂) (n - m) v i) := by
  induction m generalizing n v with
  | zero =>
      funext i
      simp only [Nat.zero_min, pow_zero, one_mul, Nat.repeat]
      cases n with
      | zero => rfl
      | succ n => rw [if_neg (by omega), Nat.sub_zero]
  | succ m ih =>
      cases n with
      | zero =>
          funext i
          simp only [Nat.min_zero, pow_zero, one_mul, Nat.zero_le, if_true, Nat.sub_zero, Nat.repeat]
      | succ n =>
          have hstep : Nat.repeat (applySemi τ₁ M₁) (m + 1) (Nat.repeat (applySemi τ₂ M₂) (n + 1) v) =
              fun i => p * Nat.repeat (applySemi τ₁ M₁) m (Nat.repeat (applySemi τ₂ M₂) n v) i := by
            rw [repeat_add (applySemi τ₁ M₁) m 1]
            change Nat.repeat (applySemi τ₁ M₁) m
              (applySemi τ₁ M₁ (applySemi τ₂ M₂ (Nat.repeat (applySemi τ₂ M₂) n v))) = _
            rw [hcomp, repeat_applySemi_smul τ₁ hτ₁mul M₁ m p, repeat_fixed τ₁ p hτ₁p m]
          rw [hstep, ih n v]
          funext i
          have hmin : min (m + 1) (n + 1) = min m n + 1 := by omega
          rw [hmin, pow_succ, mul_comm (p ^ min m n) p, mul_assoc]
          by_cases hle : n ≤ m
          · dsimp only; rw [if_pos hle, if_pos (by omega)]
            have hsub : m + 1 - (n + 1) = m - n := by omega
            rw [hsub]
          · dsimp only; rw [if_neg hle, if_neg (by omega)]
            have hsub : n + 1 - (m + 1) = n - m := by omega
            rw [hsub]

private theorem iterOp_compose {h : Nat}
    (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p)
    {Fm Vm : Fin h → Fin h → W} (hD : IsDieudonneMat σ σInv p Fm Vm)
    (m n : Int) (v : Fin h → W) :
    iterOp σ σInv Fm Vm m (iterOp σ σInv Fm Vm n v) =
      fun i => p ^ dOverlap m n * iterOp σ σInv Fm Vm (m + n) v i := by
  cases m with
  | ofNat a =>
      cases n with
      | ofNat b =>
          have hov : dOverlap (Int.ofNat a) (Int.ofNat b) = 0 := by unfold dOverlap; simp only [Int.ofNat_eq_natCast]; omega
          rw [hov]
          funext i
          simp only [pow_zero, one_mul]
          exact congrFun (repeat_add (applySemi σ Fm) a b v).symm i
      | negSucc b =>
          have hov : dOverlap (Int.ofNat a) (Int.negSucc b) = min a (b + 1) := by unfold dOverlap; simp only [Int.ofNat_eq_natCast]; omega
          rw [hov]
          change Nat.repeat (applySemi σ Fm) a (Nat.repeat (applySemi σInv Vm) (b + 1) v) = _
          rw [repeat_semi_cancel p σ σInv hσmul hσp Fm Vm hD.1 a (b + 1) v]
          funext i
          congr 1
          by_cases hle : b + 1 ≤ a
          · rw [if_pos hle]
            have hsum : Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) := by simp only [Int.ofNat_eq_natCast]; omega
            rw [hsum]; rfl
          · rw [if_neg hle]
            have hsum : Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) := by simp only [Int.ofNat_eq_natCast]; omega
            have hsub : b + 1 - a = (b - a) + 1 := by omega
            rw [hsum, hsub]; rfl
  | negSucc a =>
      cases n with
      | ofNat b =>
          have hov : dOverlap (Int.negSucc a) (Int.ofNat b) = min (a + 1) b := by unfold dOverlap; simp only [Int.ofNat_eq_natCast]; omega
          rw [hov]
          change Nat.repeat (applySemi σInv Vm) (a + 1) (Nat.repeat (applySemi σ Fm) b v) = _
          rw [repeat_semi_cancel p σInv σ (σInv_mul σ σInv hσmul hσInv hInvσ)
                (σInv_p σ σInv p hσp hInvσ) Vm Fm hD.2 (a + 1) b v]
          funext i
          congr 1
          by_cases hle : b ≤ a + 1
          · rw [if_pos hle]
            by_cases heq : b = a + 1
            · subst heq
              have hsum : Int.negSucc a + Int.ofNat (a + 1) = Int.ofNat 0 := by simp only [Int.ofNat_eq_natCast]; omega
              rw [hsum, Nat.sub_self]; rfl
            · have hsum : Int.negSucc a + Int.ofNat b = Int.negSucc (a - b) := by simp only [Int.ofNat_eq_natCast]; omega
              have hsub : a + 1 - b = (a - b) + 1 := by omega
              rw [hsum, hsub]; rfl
          · rw [if_neg hle]
            have hsum : Int.negSucc a + Int.ofNat b = Int.ofNat (b - (a + 1)) := by simp only [Int.ofNat_eq_natCast]; omega
            rw [hsum]; rfl
      | negSucc b =>
          have hov : dOverlap (Int.negSucc a) (Int.negSucc b) = 0 := by unfold dOverlap; omega
          rw [hov]
          funext i
          simp only [pow_zero, one_mul]
          have hsum : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
          have hadd : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
          rw [hsum]
          change Nat.repeat (applySemi σInv Vm) (a + 1) (Nat.repeat (applySemi σInv Vm) (b + 1) v) i =
            Nat.repeat (applySemi σInv Vm) ((a + b + 1) + 1) v i
          rw [← hadd]
          exact congrFun (repeat_add (applySemi σInv Vm) (a + 1) (b + 1) v).symm i

private def listSumW : List W → W
  | [] => 0
  | a :: l => a + listSumW l

private theorem listSumW_zero {α : Type} (l : List α) (g : α → W) (h : ∀ a ∈ l, g a = 0) :
    listSumW (l.map g) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, listSumW, h a (List.Mem.head l), zero_add]
      exact ih (fun x hx => h x (List.Mem.tail a hx))

private theorem listSumW_map_add {α : Type} (l : List α) (g₁ g₂ : α → W) :
    listSumW (l.map (fun x => g₁ x + g₂ x)) = listSumW (l.map g₁) + listSumW (l.map g₂) := by
  induction l with
  | nil => simp only [List.map_nil, listSumW, add_zero]
  | cons a l ih =>
      simp only [List.map_cons, listSumW, ih]
      calc (g₁ a + g₂ a) + (listSumW (l.map g₁) + listSumW (l.map g₂))
          = g₁ a + (g₂ a + (listSumW (l.map g₁) + listSumW (l.map g₂))) := add_assoc _ _ _
        _ = g₁ a + ((g₂ a + listSumW (l.map g₁)) + listSumW (l.map g₂)) := by rw [← add_assoc (g₂ a)]
        _ = g₁ a + ((listSumW (l.map g₁) + g₂ a) + listSumW (l.map g₂)) := by rw [add_comm (g₂ a) (listSumW (l.map g₁))]
        _ = g₁ a + (listSumW (l.map g₁) + (g₂ a + listSumW (l.map g₂))) := by rw [add_assoc (listSumW (l.map g₁))]
        _ = (g₁ a + listSumW (l.map g₁)) + (g₂ a + listSumW (l.map g₂)) := (add_assoc _ _ _).symm

private theorem listSumW_congr {α : Type} (l : List α) (g₁ g₂ : α → W) (h : ∀ x ∈ l, g₁ x = g₂ x) :
    listSumW (l.map g₁) = listSumW (l.map g₂) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, listSumW, h a (List.Mem.head l), ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem listSumW_eq_single_mem {α : Type} {l : List α} {a : α} {g : α → W}
    (hl : l.Nodup) (ha : a ∈ l) (h0 : ∀ x ∈ l, x ≠ a → g x = 0) :
    listSumW (l.map g) = g a := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b l ih =>
      cases hl with
      | cons hb hl' =>
          simp only [List.map_cons, listSumW]
          cases ha with
          | head =>
              have hrest : listSumW (l.map g) = 0 :=
                listSumW_zero l g (fun x hx => h0 x (List.Mem.tail _ hx) (fun h => hb x hx h.symm))
              rw [hrest, add_zero]
          | tail _ ha' =>
              rw [h0 b (List.Mem.head l) (hb a ha'), zero_add]
              exact ih hl' ha' (fun x hx hxne => h0 x (List.Mem.tail b hx) hxne)

private def dedupInt : List Int → List Int
  | [] => []
  | a :: l => if a ∈ l then dedupInt l else a :: dedupInt l

private theorem mem_dedupInt_iff (l : List Int) (x : Int) : x ∈ dedupInt l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupInt]
  | cons a l ih =>
      simp only [dedupInt]
      by_cases ha : a ∈ l
      · rw [if_pos ha, ih]
        exact ⟨fun hx => List.Mem.tail a hx, fun hx => by cases hx with | head => exact ha | tail _ h => exact h⟩
      · rw [if_neg ha]
        exact ⟨fun hx => by cases hx with | head => exact List.Mem.head l | tail _ h => exact List.Mem.tail a (ih.1 h),
               fun hx => by cases hx with | head => exact List.Mem.head _ | tail _ h => exact List.Mem.tail a (ih.2 h)⟩

private theorem dedupInt_nodup (l : List Int) : (dedupInt l).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
      simp only [dedupInt]
      by_cases ha : a ∈ l
      · rw [if_pos ha]; exact ih
      · rw [if_neg ha]
        exact List.Pairwise.cons (fun b hb hba => ha (hba ▸ (mem_dedupInt_iff l b).1 hb)) ih

private theorem dAct_congr {h : Nat} (Fm Vm : Fin h → Fin h → W)
    {x y : RawD W} (hxy : DEq x y) (v : Fin h → W) :
    dAct σ σInv Fm Vm x v = dAct σ σInv Fm Vm y v := by
  funext i
  let supp : List Int := dedupInt ((x ++ y).map Prod.fst)
  have hsum : ∀ A : RawD W, (∀ t ∈ A, t.1 ∈ supp) →
      dAct σ σInv Fm Vm A v i =
      listSumW (supp.map (fun k => dCoeff A k * iterOp σ σInv Fm Vm k v i)) := by
    intro A hA
    induction A with
    | nil =>
        change (0 : W) = _
        symm
        exact listSumW_zero supp _ (fun k _ => by simp only [dCoeff, zero_mul])
    | cons t rest ih =>
        change t.2 * iterOp σ σInv Fm Vm t.1 v i + dAct σ σInv Fm Vm rest v i = _
        rw [ih (fun s hs => hA s (List.Mem.tail t hs))]
        have hmem : t.1 ∈ supp := hA t (List.Mem.head rest)
        have hhead : t.2 * iterOp σ σInv Fm Vm t.1 v i =
            listSumW (supp.map (fun k => (if t.1 = k then t.2 else 0) * iterOp σ σInv Fm Vm k v i)) := by
          symm
          rw [listSumW_eq_single_mem (dedupInt_nodup _) hmem]
          · rw [if_pos rfl]
          · intro k _ hne; rw [if_neg (fun heq => hne heq.symm), zero_mul]
        rw [hhead, ← listSumW_map_add]
        refine listSumW_congr supp _ _ (fun k _ => ?_)
        simp only [dCoeff, add_mul]
  rw [hsum x (fun t ht => (mem_dedupInt_iff _ _).2 (List.mem_map.2 ⟨t, List.mem_append_left y ht, rfl⟩)),
      hsum y (fun t ht => (mem_dedupInt_iff _ _).2 (List.mem_map.2 ⟨t, List.mem_append_right x ht, rfl⟩))]
  exact listSumW_congr supp _ _ (fun k _ => by rw [hxy k])

private theorem dAct_dAdd {h : Nat} (Fm Vm : Fin h → Fin h → W) (x y : RawD W) (v : Fin h → W) (i : Fin h) :
    dAct σ σInv Fm Vm (dAdd x y) v i = dAct σ σInv Fm Vm x v i + dAct σ σInv Fm Vm y v i := by
  induction x with
  | nil => simp only [dAdd, List.nil_append, dAct, zero_add]
  | cons t rest ih =>
      change t.2 * iterOp σ σInv Fm Vm t.1 v i + dAct σ σInv Fm Vm (dAdd rest y) v i =
        (t.2 * iterOp σ σInv Fm Vm t.1 v i + dAct σ σInv Fm Vm rest v i) + dAct σ σInv Fm Vm y v i
      rw [ih, add_assoc]

private theorem dAct_dMul {h : Nat}
    (hσ0 : σ 0 = 0) (hσadd : ∀ a b, σ (a + b) = σ a + σ b) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p)
    {Fm Vm : Fin h → Fin h → W} (hD : IsDieudonneMat σ σInv p Fm Vm)
    (x y : RawD W) (v : Fin h → W) :
    dAct σ σInv Fm Vm (dMul σ σInv p x y) v =
      dAct σ σInv Fm Vm x (dAct σ σInv Fm Vm y v) := by
  induction x with
  | nil => rfl
  | cons t₁ rest₁ ih₁ =>
      funext i
      have h1 : dMul σ σInv p (t₁ :: rest₁) y =
          dAdd (y.map (fun t₂ => (t₁.1 + t₂.1, p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2)))
            (dMul σ σInv p rest₁ y) := rfl
      rw [h1, dAct_dAdd, ih₁]
      change dAct σ σInv Fm Vm
          (y.map (fun t₂ => (t₁.1 + t₂.1, p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2))) v i +
          dAct σ σInv Fm Vm rest₁ (dAct σ σInv Fm Vm y v) i =
        t₁.2 * iterOp σ σInv Fm Vm t₁.1 (dAct σ σInv Fm Vm y v) i +
          dAct σ σInv Fm Vm rest₁ (dAct σ σInv Fm Vm y v) i
      congr 1
      clear ih₁ h1
      induction y with
      | nil =>
          simp only [List.map_nil, dAct]
          have h0 : iterOp σ σInv Fm Vm t₁.1 (fun _ => (0 : W)) i = 0 := by
            have h0v : (fun _ : Fin h => (0 : W)) = fun j => (0 : W) * (fun _ : Fin h => (0 : W)) j := by
              funext j; rw [zero_mul]
            rw [h0v, iterOp_smul_vec σ σInv hσmul hσInv hInvσ Fm Vm t₁.1 0]
            have hz : iterAut σ σInv t₁.1 0 = 0 := by
              cases t₁.1 with
              | ofNat k => exact repeat_fixed σ 0 hσ0 k
              | negSucc k => exact repeat_fixed σInv 0 (σInv_zero σ σInv hσ0 hInvσ) (k + 1)
            dsimp only; rw [hz, zero_mul]
          rw [h0, mul_zero]
      | cons t₂ rest₂ ih₂ =>
          simp only [List.map_cons]
          change (p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2) *
              iterOp σ σInv Fm Vm (t₁.1 + t₂.1) v i +
            dAct σ σInv Fm Vm
              (rest₂.map (fun s => (t₁.1 + s.1, p ^ dOverlap t₁.1 s.1 * t₁.2 * iterAut σ σInv t₁.1 s.2))) v i =
            t₁.2 * iterOp σ σInv Fm Vm t₁.1
              (fun j => t₂.2 * iterOp σ σInv Fm Vm t₂.1 v j + dAct σ σInv Fm Vm rest₂ v j) i
          rw [iterOp_add_vec σ σInv hσadd hσInv hInvσ Fm Vm t₁.1, mul_add, ← ih₂]
          congr 1
          rw [iterOp_smul_vec σ σInv hσmul hσInv hInvσ Fm Vm t₁.1 t₂.2,
              iterOp_compose σ σInv p hσmul hσInv hInvσ hσp hD t₁.1 t₂.1 v]
          calc (p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2) *
                iterOp σ σInv Fm Vm (t₁.1 + t₂.1) v i
              = (t₁.2 * p ^ dOverlap t₁.1 t₂.1) *
                (iterAut σ σInv t₁.1 t₂.2 * iterOp σ σInv Fm Vm (t₁.1 + t₂.1) v i) := by
                  rw [mul_comm (p ^ dOverlap t₁.1 t₂.1) t₁.2, mul_assoc (t₁.2 * p ^ dOverlap t₁.1 t₂.1)]
            _ = t₁.2 * (p ^ dOverlap t₁.1 t₂.1 *
                (iterAut σ σInv t₁.1 t₂.2 * iterOp σ σInv Fm Vm (t₁.1 + t₂.1) v i)) := mul_assoc _ _ _
            _ = t₁.2 * (iterAut σ σInv t₁.1 t₂.2 *
                (p ^ dOverlap t₁.1 t₂.1 * iterOp σ σInv Fm Vm (t₁.1 + t₂.1) v i)) := by
                  rw [← mul_assoc (p ^ dOverlap t₁.1 t₂.1),
                      mul_comm (p ^ dOverlap t₁.1 t₂.1) (iterAut σ σInv t₁.1 t₂.2),
                      mul_assoc (iterAut σ σInv t₁.1 t₂.2)]

-- ============================================================================
-- Section 5: Part 4 — Honda Modules, Height-2 Self-Duality, Height-1 Separation
-- ============================================================================

private theorem applySemi_hondaF {h : Nat} (hh : 1 ≤ h) (v : Fin h → W) (i : Fin h) :
    applySemi σ (hondaFMat p h) v i =
      if _ : i.val = 0 then p * σ (v ⟨h - 1, by omega⟩)
      else σ (v ⟨i.val - 1, by omega⟩) := by
  unfold applySemi hondaFMat
  by_cases hi0 : i.val = 0
  · rw [dif_pos hi0, finSum_eq_single (k := h - 1) (by omega)]
    · rw [dif_pos (by omega)]; dsimp only; rw [if_pos ⟨hi0, by omega⟩]
    · intro j hj hne
      rw [dif_pos hj]; dsimp only; rw [if_neg (fun h' => hne (by omega)), if_neg (by omega), zero_mul]
  · rw [dif_neg hi0, finSum_eq_single (k := i.val - 1) (by omega)]
    · rw [dif_pos (by omega)]; dsimp only; rw [if_neg (fun h' => hi0 h'.1), if_pos (by omega), one_mul]
    · intro j hj hne
      rw [dif_pos hj]; dsimp only; rw [if_neg (fun h' => hi0 h'.1), if_neg (by omega), zero_mul]

private theorem applySemi_hondaV {h : Nat} (hh : 1 ≤ h) (v : Fin h → W) (i : Fin h) :
    applySemi σInv (hondaVMat p h) v i =
      if hih : i.val + 1 = h then σInv (v ⟨0, by omega⟩)
      else p * σInv (v ⟨i.val + 1, by omega⟩) := by
  unfold applySemi hondaVMat
  by_cases hih : i.val + 1 = h
  · rw [dif_pos hih, finSum_eq_single (k := 0) (by omega)]
    · rw [dif_pos (by omega)]; dsimp only; rw [if_pos ⟨hih, rfl⟩, one_mul]
    · intro j hj hne
      rw [dif_pos hj]; dsimp only; rw [if_neg (fun h' => hne h'.2), if_neg (by omega), zero_mul]
  · rw [dif_neg hih, finSum_eq_single (k := i.val + 1) (by omega)]
    · rw [dif_pos (by omega)]; dsimp only; rw [if_neg (fun h' => hih h'.1), if_pos rfl]
    · intro j hj hne
      rw [dif_pos hj]; dsimp only; rw [if_neg (fun h' => hih h'.1), if_neg (by omega), zero_mul]

private theorem honda_isDieudonneMat {h : Nat} (hh : 1 ≤ h)
    (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hσInv : ∀ a, σ (σInv a) = a) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p) :
    IsDieudonneMat σ σInv p (hondaFMat p h) (hondaVMat p h) := by
  constructor
  · intro v
    funext i
    rw [applySemi_hondaF σ p hh]
    by_cases hi0 : i.val = 0
    · rw [dif_pos hi0, applySemi_hondaV σInv p hh]; dsimp only; rw [dif_pos (by omega), hσInv]
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [← hi_eq]
    · rw [dif_neg hi0, applySemi_hondaV σInv p hh]; dsimp only; rw [dif_neg (by omega), hσmul, hσp, hσInv]
      have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
  · intro v
    funext i
    rw [applySemi_hondaV σInv p hh]
    by_cases hih : i.val + 1 = h
    · rw [dif_pos hih, applySemi_hondaF σ p hh]; dsimp only; rw [dif_pos rfl,
          σInv_mul σ σInv hσmul hσInv hInvσ, σInv_p σ σInv p hσp hInvσ, hInvσ]
      have hi_eq : (⟨h - 1, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
    · rw [dif_neg hih, applySemi_hondaF σ p hh]; dsimp only; rw [dif_neg (by omega), hInvσ]
      have hi_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
      rw [hi_eq]

private theorem honda2_self_dual
    (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1) (hInvσ : ∀ a, σInv (σ a) = a) (hσp : σ p = p) :
    ∃ Φ : (Fin 2 → W) → (Fin 2 → W),
      (∀ u, Φ (Φ u) = u) ∧
      (∀ a u v i, Φ (fun j => a * u j + v j) i = a * Φ u i + Φ v i) ∧
      (∀ u, Φ (applySemi σ (dualFMat σ (hondaVMat p 2)) u) = applySemi σ (hondaFMat p 2) (Φ u)) ∧
      (∀ u, Φ (applySemi σInv (dualVMat σInv (hondaFMat p 2)) u) = applySemi σInv (hondaVMat p 2) (Φ u)) := by
  let Φ : (Fin 2 → W) → (Fin 2 → W) :=
    fun u i => if i.val = 0 then u ⟨1, by omega⟩ else u ⟨0, by omega⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro u
    funext i
    rcases i with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro a u v i
    rcases i with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro u
    funext i
    have hdualF0 : applySemi σ (dualFMat σ (hondaVMat p 2)) u ⟨0, by omega⟩ = σ (u ⟨1, by omega⟩) := by
      unfold applySemi dualFMat hondaVMat
      rw [finSum_eq_single (k := 1) (by omega)]
      · rw [dif_pos (by omega)]
        change σ (if (1 : Nat) + 1 = 2 ∧ (0 : Nat) = 0 then (1 : W) else if (1 : Nat) + 1 = 0 then p else 0) * σ (u ⟨1, by omega⟩) = _
        rw [if_pos ⟨rfl, rfl⟩, hσ1, one_mul]
      · intro j hj hne
        have hj0 : j = 0 := by omega
        subst hj0
        rw [dif_pos hj]
        change σ (if (0 : Nat) + 1 = 2 ∧ (0 : Nat) = 0 then (1 : W) else if (0 : Nat) + 1 = 0 then p else 0) * σ (u ⟨0, by omega⟩) = 0
        rw [if_neg (by omega), if_neg (by omega), hσ0, zero_mul]
    have hdualF1 : applySemi σ (dualFMat σ (hondaVMat p 2)) u ⟨1, by omega⟩ = p * σ (u ⟨0, by omega⟩) := by
      unfold applySemi dualFMat hondaVMat
      rw [finSum_eq_single (k := 0) (by omega)]
      · rw [dif_pos (by omega)]
        change σ (if (0 : Nat) + 1 = 2 ∧ (1 : Nat) = 0 then (1 : W) else if (0 : Nat) + 1 = 1 then p else 0) * σ (u ⟨0, by omega⟩) = _
        rw [if_neg (by omega), if_pos rfl, hσp]
      · intro j hj hne
        have hj1 : j = 1 := by omega
        subst hj1
        rw [dif_pos hj]
        change σ (if (1 : Nat) + 1 = 2 ∧ (1 : Nat) = 0 then (1 : W) else if (1 : Nat) + 1 = 1 then p else 0) * σ (u ⟨1, by omega⟩) = 0
        rw [if_neg (by omega), if_neg (by omega), hσ0, zero_mul]
    rw [applySemi_hondaF σ p (by omega)]
    rcases i with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ =>
        dsimp only
        rw [dif_pos rfl]
        exact hdualF1
    | 1, _ =>
        dsimp only
        rw [dif_neg (by omega)]
        exact hdualF0
  · intro u
    funext i
    have hInv0 := σInv_zero σ σInv hσ0 hInvσ
    have hInv1 := σInv_one σ σInv hσ1 hInvσ
    have hInvp := σInv_p σ σInv p hσp hInvσ
    have hdualV0 : applySemi σInv (dualVMat σInv (hondaFMat p 2)) u ⟨0, by omega⟩ = σInv (u ⟨1, by omega⟩) := by
      unfold applySemi dualVMat hondaFMat
      rw [finSum_eq_single (k := 1) (by omega)]
      · rw [dif_pos (by omega)]
        change σInv (if (1 : Nat) = 0 ∧ (0 : Nat) + 1 = 2 then p else if (0 : Nat) + 1 = 1 then (1 : W) else 0) * σInv (u ⟨1, by omega⟩) = _
        rw [if_neg (by omega), if_pos rfl, hInv1, one_mul]
      · intro j hj hne
        have hj0 : j = 0 := by omega
        subst hj0
        rw [dif_pos hj]
        change σInv (if (0 : Nat) = 0 ∧ (0 : Nat) + 1 = 2 then p else if (0 : Nat) + 1 = 0 then (1 : W) else 0) * σInv (u ⟨0, by omega⟩) = 0
        rw [if_neg (by omega), if_neg (by omega), hInv0, zero_mul]
    have hdualV1 : applySemi σInv (dualVMat σInv (hondaFMat p 2)) u ⟨1, by omega⟩ = p * σInv (u ⟨0, by omega⟩) := by
      unfold applySemi dualVMat hondaFMat
      rw [finSum_eq_single (k := 0) (by omega)]
      · rw [dif_pos (by omega)]
        change σInv (if (0 : Nat) = 0 ∧ (1 : Nat) + 1 = 2 then p else if (1 : Nat) + 1 = 0 then (1 : W) else 0) * σInv (u ⟨0, by omega⟩) = _
        rw [if_pos ⟨rfl, rfl⟩, hInvp]
      · intro j hj hne
        have hj1 : j = 1 := by omega
        subst hj1
        rw [dif_pos hj]
        change σInv (if (1 : Nat) = 0 ∧ (1 : Nat) + 1 = 2 then p else if (1 : Nat) + 1 = 1 then (1 : W) else 0) * σInv (u ⟨1, by omega⟩) = 0
        rw [if_neg (by omega), if_neg (by omega), hInv0, zero_mul]
    rw [applySemi_hondaV σInv p (by omega)]
    rcases i with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ =>
        dsimp only
        rw [dif_neg (by omega)]
        exact hdualV1
    | 1, _ =>
        dsimp only
        rw [dif_pos rfl]
        exact hdualV0

private theorem honda1_non_iso
    (hσ1 : σ 1 = 1) (hσmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hp_nonunit : ¬ ∃ q : W, p * q = 1) :
    ¬ ∃ Φ Ψ : (Fin 1 → W) → (Fin 1 → W),
      (∀ u, Φ (Ψ u) = u) ∧
      (∀ a u i, Φ (fun j => a * u j) i = a * Φ u i) ∧
      (∀ u, Φ (applySemi σ (hondaFMat p 1) u) =
        applySemi σ (dualFMat σ (hondaVMat p 1)) (Φ u)) := by
  rintro ⟨Φ, Ψ, hΦΨ, hlin, hF⟩
  let e0 : Fin 1 → W := fun _ => 1
  let w : W := Ψ e0 ⟨0, by omega⟩
  let u : W := Φ e0 ⟨0, by omega⟩
  have hΨ_eq : Ψ e0 = fun j => w * e0 j := by
    funext j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hj]
    change w = w * 1
    exact (mul_one w).symm
  have hwu : w * u = 1 := by
    have h1 := congrFun (hΦΨ e0) ⟨0, by omega⟩
    rw [hΨ_eq, hlin w e0 ⟨0, by omega⟩] at h1
    exact h1
  have hFe0 : applySemi σ (hondaFMat p 1) e0 = fun j => p * e0 j := by
    funext j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hj, applySemi_hondaF σ p (by omega), dif_pos rfl]
    change p * σ 1 = p * 1
    rw [hσ1]
  have hFstar : applySemi σ (dualFMat σ (hondaVMat p 1)) (Φ e0) ⟨0, by omega⟩ = σ u := by
    unfold applySemi dualFMat hondaVMat
    simp only [finSum, dif_pos (by omega : 0 < 1), zero_add]
    change σ (if (0 : Nat) + 1 = 1 ∧ (0 : Nat) = 0 then (1 : W) else if (0 : Nat) + 1 = 0 then p else 0) * σ u = σ u
    rw [if_pos ⟨rfl, rfl⟩, hσ1, one_mul]
  have hpu : p * u = σ u := by
    have h2 := congrFun (hF e0) ⟨0, by omega⟩
    rw [hFe0, hlin p e0 ⟨0, by omega⟩, hFstar] at h2
    exact h2
  apply hp_nonunit
  refine ⟨u * σ w, ?_⟩
  calc p * (u * σ w)
      = (p * u) * σ w := (mul_assoc p u (σ w)).symm
    _ = σ u * σ w := by rw [hpu]
    _ = σ (u * w) := (hσmul u w).symm
    _ = σ (w * u) := by rw [mul_comm]
    _ = σ 1 := by rw [hwu]
    _ = 1 := hσ1

end DieudonneRingSection

-- Concrete non-commutativity witness: W = Int x Int with swap Frobenius sigma(x, y) = (y, x)
private theorem part4c_noncomm_witness :
    ∃ (W : Type) (_ : CommRing W) (σ σInv : W → W) (p a : W),
      σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      (∀ x, σ (σInv x) = x) ∧ (∀ x, σInv (σ x) = x) ∧ σ p = p ∧
      (¬ ∃ q : W, p * q = 1) ∧
      ¬ DEq (dMul σ σInv p (dF W) (dScalar a)) (dMul σ σInv p (dScalar a) (dF W)) := by
  let intPairCommRing : CommRing (Int × Int) := {
    add := fun a b => (a.1 + b.1, a.2 + b.2)
    add_assoc := fun a b c => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
    zero := (0, 0)
    zero_add := fun a => Prod.ext (Int.zero_add _) (Int.zero_add _)
    add_zero := fun a => Prod.ext (Int.add_zero _) (Int.add_zero _)
    nsmul := fun n a => ((n : Int) * a.1, (n : Int) * a.2)
    nsmul_zero := fun a => Prod.ext (Int.zero_mul _) (Int.zero_mul _)
    nsmul_succ := fun n a => Prod.ext
      (by change ((n + 1 : Nat) : Int) * a.1 = (n : Int) * a.1 + a.1; rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul])
      (by change ((n + 1 : Nat) : Int) * a.2 = (n : Int) * a.2 + a.2; rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul])
    add_comm := fun a b => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
    neg := fun a => (-a.1, -a.2)
    sub := fun a b => (a.1 - b.1, a.2 - b.2)
    sub_eq_add_neg := fun a b => Prod.ext Int.sub_eq_add_neg Int.sub_eq_add_neg
    zsmul := fun z a => (z * a.1, z * a.2)
    zsmul_zero' := fun a => Prod.ext (Int.zero_mul _) (Int.zero_mul _)
    zsmul_succ' := fun n a => Prod.ext
      (by change ((n + 1 : Nat) : Int) * a.1 = (n : Int) * a.1 + a.1; rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul])
      (by change ((n + 1 : Nat) : Int) * a.2 = (n : Int) * a.2 + a.2; rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul])
    zsmul_neg' := fun n a => Prod.ext
      (by change (Int.negSucc n) * a.1 = -(((n + 1 : Nat) : Int) * a.1); rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one])
      (by change (Int.negSucc n) * a.2 = -(((n + 1 : Nat) : Int) * a.2); rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one])
    neg_add_cancel := fun a => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
    mul := fun a b => (a.1 * b.1, a.2 * b.2)
    left_distrib := fun a b c => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
    right_distrib := fun a b c => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)
    zero_mul := fun a => Prod.ext (Int.zero_mul _) (Int.zero_mul _)
    mul_zero := fun a => Prod.ext (Int.mul_zero _) (Int.mul_zero _)
    mul_assoc := fun a b c => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
    one := (1, 1)
    one_mul := fun a => Prod.ext (Int.one_mul _) (Int.one_mul _)
    mul_one := fun a => Prod.ext (Int.mul_one _) (Int.mul_one _)
    mul_comm := fun a b => Prod.ext (Int.mul_comm _ _) (Int.mul_comm _ _)
  }
  let σ : Int × Int → Int × Int := fun x => (x.2, x.1)
  refine ⟨Int × Int, intPairCommRing, σ, σ, (2, 2), (1, 0), rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have h1 : (2 : Int) * q.1 = 1 := congrArg Prod.fst hq
    omega
  · intro heq
    have h1 := heq 1
    simp only [dMul, dF, dScalar, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.append_nil, dCoeff, add_zero, Int.add_zero, Int.zero_add,
               dOverlap_zero_right, dOverlap_zero_left, pow_zero, one_mul, if_true] at h1
    have h2 : ((0 : Int), (1 : Int)) = ((1 : Int), (0 : Int)) := h1
    have h3 : (0 : Int) = 1 := congrArg Prod.fst h2
    omega

-- ============================================================================
-- Section 6: Final Assembly of OMA.solution
-- ============================================================================

private theorem main_proof :
    (∀ (R : Type) [CommRing R] (p : Nat), 1 ≤ p →
      ∀ (a : R) (γ : Nat → R),
        (∀ n, curveFrobenius p (curveVerschiebung p γ) n = (p : R) * γ n) ∧
        (∀ n, curveFrobenius p (curveHomothety a γ) n = curveHomothety (a ^ p) (curveFrobenius p γ) n) ∧
        (∀ n, curveHomothety a (curveVerschiebung p γ) n = curveVerschiebung p (curveHomothety (a ^ p) γ) n)) ∧
    (∀ (W : Type) [CommRing W] (σ σInv : W → W) (p : W),
      σ 0 = 0 → σ 1 = 1 → (∀ a b, σ (a + b) = σ a + σ b) → (∀ a b, σ (a * b) = σ a * σ b) →
      (∀ a, σ (σInv a) = a) → (∀ a, σInv (σ a) = a) → σ p = p →
      (∀ x y z, DEq (dMul σ σInv p (dMul σ σInv p x y) z) (dMul σ σInv p x (dMul σ σInv p y z))) ∧
      (∀ x, DEq (dMul σ σInv p (dOne W) x) x ∧ DEq (dMul σ σInv p x (dOne W)) x) ∧
      (∀ x y z, DEq (dMul σ σInv p x (dAdd y z)) (dAdd (dMul σ σInv p x y) (dMul σ σInv p x z))) ∧
      (∀ x y z, DEq (dMul σ σInv p (dAdd x y) z) (dAdd (dMul σ σInv p x z) (dMul σ σInv p y z))) ∧
      (∀ a, DEq (dMul σ σInv p (dF W) (dScalar a)) (dMul σ σInv p (dScalar (σ a)) (dF W))) ∧
      (∀ a, DEq (dMul σ σInv p (dScalar a) (dV W)) (dMul σ σInv p (dV W) (dScalar (σ a)))) ∧
      DEq (dMul σ σInv p (dF W) (dV W)) (dScalar p) ∧
      DEq (dMul σ σInv p (dV W) (dF W)) (dScalar p) ∧
      (∀ x, DEq (dTau σ σInv (dTau σ σInv x)) x) ∧
      (∀ x y, DEq (dTau σ σInv (dAdd x y)) (dAdd (dTau σ σInv x) (dTau σ σInv y))) ∧
      (∀ x y, DEq (dTau σ σInv (dMul σ σInv p x y))
        (dMul σ σInv p (dTau σ σInv y) (dTau σ σInv x))) ∧
      (∀ a, DEq (dTau σ σInv (dScalar a)) (dScalar a)) ∧
      DEq (dTau σ σInv (dF W)) (dV W) ∧
      DEq (dTau σ σInv (dV W)) (dF W) ∧
      (∀ (h : Nat) (Fm Vm : Fin h → Fin h → W),
        IsDieudonneMat σ σInv p Fm Vm →
        IsDieudonneMat σ σInv p (dualFMat σ Vm) (dualVMat σInv Fm) ∧
        dualFMat σ (dualVMat σInv Fm) = Fm ∧
        dualVMat σInv (dualFMat σ Vm) = Vm ∧
        (∀ u v, stdPairing (applySemi σ (dualFMat σ Vm) u) v = σ (stdPairing u (applySemi σInv Vm v))) ∧
        (∀ u v, stdPairing (applySemi σInv (dualVMat σInv Fm) u) v = σInv (stdPairing u (applySemi σ Fm v))) ∧
        (∀ x y, DEq x y → ∀ v, dAct σ σInv Fm Vm x v = dAct σ σInv Fm Vm y v) ∧
        (∀ v, dAct σ σInv Fm Vm (dZero W) v = fun _ => 0) ∧
        (∀ v, dAct σ σInv Fm Vm (dOne W) v = v) ∧
        (∀ x y v, dAct σ σInv Fm Vm (dMul σ σInv p x y) v =
          dAct σ σInv Fm Vm x (dAct σ σInv Fm Vm y v))) ∧
      (∀ h : Nat, 1 ≤ h → IsDieudonneMat σ σInv p (hondaFMat p h) (hondaVMat p h)) ∧
      (∃ Φ : (Fin 2 → W) → (Fin 2 → W),
        (∀ u, Φ (Φ u) = u) ∧
        (∀ a u v i, Φ (fun j => a * u j + v j) i = a * Φ u i + Φ v i) ∧
        (∀ u, Φ (applySemi σ (dualFMat σ (hondaVMat p 2)) u) = applySemi σ (hondaFMat p 2) (Φ u)) ∧
        (∀ u, Φ (applySemi σInv (dualVMat σInv (hondaFMat p 2)) u) = applySemi σInv (hondaVMat p 2) (Φ u))) ∧
      ((¬ ∃ q : W, p * q = 1) →
        ¬ ∃ Φ Ψ : (Fin 1 → W) → (Fin 1 → W),
          (∀ u, Φ (Ψ u) = u) ∧
          (∀ a u i, Φ (fun j => a * u j) i = a * Φ u i) ∧
          (∀ u, Φ (applySemi σ (hondaFMat p 1) u) =
            applySemi σ (dualFMat σ (hondaVMat p 1)) (Φ u)))) ∧
    (∃ (W : Type) (_ : CommRing W) (σ σInv : W → W) (p a : W),
      σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      (∀ x, σ (σInv x) = x) ∧ (∀ x, σInv (σ x) = x) ∧ σ p = p ∧
      (¬ ∃ q : W, p * q = 1) ∧
      ¬ DEq (dMul σ σInv p (dF W) (dScalar a)) (dMul σ σInv p (dScalar a) (dF W))) := by
  refine ⟨part1_cartier_curves, ?_, part4c_noncomm_witness⟩
  intro W _ σ σInv p hσ0 hσ1 hσadd hσmul hσInv hInvσ hσp
  refine ⟨dMul_assoc σ σInv p hσ0 hσ1 hσadd hσmul hσInv hInvσ hσp,
    fun x => ⟨dMul_one_left σ σInv p x, dMul_one_right σ σInv p hσ1 hInvσ x⟩,
    dMul_add_right σ σInv p,
    dMul_add_left σ σInv p,
    ?_, ?_, ?_, ?_,
    dTau_invol σ σInv hσInv hInvσ,
    dTau_dAdd σ σInv,
    dTau_dMul σ σInv p hσ0 hσ1 hσadd hσmul hσInv hInvσ hσp,
    ?_, ?_, ?_, ?_,
    fun h hh => honda_isDieudonneMat σ σInv p hh hσmul hσInv hInvσ hσp,
    honda2_self_dual σ σInv p hσ0 hσ1 hInvσ hσp,
    fun hpnu => honda1_non_iso σ p hσ1 hσmul hpnu⟩
  · -- F * a = sigma(a) * F
    intro a k
    unfold dMul dF dScalar
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
               dCoeff, add_zero, Int.add_zero, Int.zero_add, dOverlap_zero_right, dOverlap_zero_left,
               pow_zero, one_mul]
    change (if (1 : Int) = k then σ a else 0) = if (1 : Int) = k then σ a * 1 else 0
    rw [mul_one]
  · -- a * V = V * sigma(a)
    intro a k
    unfold dMul dV dScalar
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
               dCoeff, add_zero, Int.add_zero, Int.zero_add, dOverlap_zero_right, dOverlap_zero_left,
               pow_zero, one_mul]
    change (if (-1 : Int) = k then a * 1 else 0) = if (-1 : Int) = k then σInv (σ a) else 0
    rw [mul_one, hInvσ]
  · -- F * V = p
    intro k
    unfold dMul dF dV dScalar
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
               dCoeff, add_zero]
    have h1 : (1 : Int) + (-1 : Int) = 0 := rfl
    have h2 : dOverlap 1 (-1) = 1 := rfl
    rw [h1, h2, pow_one, mul_one]
    change (if (0 : Int) = k then p * σ 1 else 0) = if (0 : Int) = k then p else 0
    rw [hσ1, mul_one]
  · -- V * F = p
    intro k
    unfold dMul dF dV dScalar
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
               dCoeff, add_zero]
    have h1 : (-1 : Int) + (1 : Int) = 0 := rfl
    have h2 : dOverlap (-1) 1 = 1 := rfl
    rw [h1, h2, pow_one, mul_one]
    change (if (0 : Int) = k then p * σInv 1 else 0) = if (0 : Int) = k then p else 0
    rw [σInv_one σ σInv hσ1 hInvσ, mul_one]
  · -- tau(a) = a
    intro a k; rfl
  · -- tau(F) = V
    intro k
    unfold dTau dF dV
    simp only [List.map_cons, List.map_nil, dCoeff, add_zero]
    change (if (-1 : Int) = k then σInv 1 else 0) = if (-1 : Int) = k then 1 else 0
    rw [σInv_one σ σInv hσ1 hInvσ]
  · -- tau(V) = F
    intro k
    unfold dTau dF dV
    simp only [List.map_cons, List.map_nil, dCoeff, add_zero]
    change (if (1 : Int) = k then σ 1 else 0) = if (1 : Int) = k then 1 else 0
    rw [hσ1]
  · -- Part 3: duality, biduality, pairing, D-action
    intro h Fm Vm hD
    refine ⟨dual_isDieudonneMat σ σInv p hσ0 hσadd hσmul hσInv hInvσ hD,
      by funext i j; exact hσInv (Fm i j),
      by funext i j; exact hInvσ (Vm i j),
      fun u v => stdPairing_dualF σ σInv hσ0 hσadd hσmul hσInv Vm u v,
      fun u v => stdPairing_dualV σ σInv hσ0 hσadd hσmul hσInv hInvσ Fm u v,
      fun x y hxy v => dAct_congr σ σInv Fm Vm hxy v,
      fun _ => rfl,
      fun v => by funext i; change (1 : W) * v i + 0 = v i; rw [one_mul, add_zero],
      fun x y v => dAct_dMul σ σInv p hσ0 hσadd hσmul hσInv hInvσ hσp hD x y v⟩

end OMA.P_mo_230262

theorem OMA.solution : type_of% @OMA.S_mo_230262.main :=
  OMA.P_mo_230262.main_proof
