import OMAStatements.S_mo_225703

namespace OMA.P_mo_225703

open OMA.S_mo_225703

/-! ### Part 1: Line bundles with connection on connected graphs -/

private theorem add_right_zero {K : Type} (F : FieldData K) (a : K) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_right_neg {K : Type} (F : FieldData K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem mul_right_one {K : Type} (F : FieldData K) (a : K) :
    F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem mul_zero {K : Type} (F : FieldData K) (a : K) :
    F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.neg (F.mul a F.zero)) (F.add (F.mul a F.zero) (F.mul a F.zero)) =
      F.add (F.neg (F.mul a F.zero)) (F.mul a F.zero) := congrArg (F.add (F.neg (F.mul a F.zero))) h1
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem zero_mul {K : Type} (F : FieldData K) (a : K) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem mul_neg {K : Type} (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h1 : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, add_right_neg, mul_zero]
  have h2 : F.add (F.neg (F.mul a b)) (F.add (F.mul a b) (F.mul a (F.neg b))) =
      F.add (F.neg (F.mul a b)) F.zero := congrArg (F.add (F.neg (F.mul a b))) h1
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_right_zero] at h2
  exact h2

private theorem neg_mul {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

private theorem neg_ne_zero {K : Type} (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.neg a ≠ F.zero := by
  intro hneg
  have h1 : F.add (F.neg a) a = F.zero := F.add_left_neg a
  rw [hneg, F.zero_add] at h1
  exact ha h1

private theorem mul_left_cancel {K : Type} (F : FieldData K) {a x y : K}
    (ha : a ≠ F.zero) (h : F.mul a x = F.mul a y) : x = y := by
  have h1 : F.mul (F.inv a) (F.mul a x) = F.mul (F.inv a) (F.mul a y) :=
    congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha,
      F.one_mul, F.one_mul] at h1
  exact h1

private theorem mul_ne_zero {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.mul a b = F.mul a F.zero := by rw [hab, mul_zero]
  exact hb (mul_left_cancel F ha h1)

private theorem powK_ne_zero {K : Type} (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    ∀ n : Nat, powK F a n ≠ F.zero
  | 0 => F.zero_ne_one.symm
  | n + 1 => mul_ne_zero F ha (powK_ne_zero F ha n)

private theorem powK_add {K : Type} (F : FieldData K) (a : K) :
    ∀ m n : Nat, powK F a (m + n) = F.mul (powK F a m) (powK F a n)
  | 0, n => by
      simp only [Nat.zero_add, powK, F.one_mul]
  | m + 1, n => by
      rw [Nat.succ_add, powK, powK, powK_add F a m n, F.mul_assoc]

private theorem powK_mul {K : Type} (F : FieldData K) (a b : K) :
    ∀ n : Nat, powK F (F.mul a b) n = F.mul (powK F a n) (powK F b n)
  | 0 => by
      simp only [powK, F.one_mul]
  | n + 1 => by
      simp only [powK]
      rw [powK_mul F a b n]
      rw [F.mul_assoc, F.mul_assoc]
      congr 1
      rw [← F.mul_assoc, F.mul_comm b (powK F a n), F.mul_assoc]

private theorem section_eq_along_path {V E K : Type} {F : FieldData K} {G : DirGraph V E}
    {phi : E → K} (hphi : ∀ e : E, phi e ≠ F.zero)
    {s₁ s₂ : V → K} (hs₁ : IsGlobalSection F G phi s₁) (hs₂ : IsGlobalSection F G phi s₂)
    {u w : V} (p : EdgePath G u w) : s₁ u = s₂ u → s₁ w = s₂ w := by
  induction p with
  | refl _ => intro h; exact h
  | fwd e hsrc htgt _ ih =>
      intro hu
      apply ih
      have h1 := hs₁ e
      have h2 := hs₂ e
      rw [hsrc, htgt] at h1 h2
      rw [← h1, ← h2, hu]
  | bwd e htgt hsrc _ ih =>
      intro hu
      apply ih
      have h1 := hs₁ e
      have h2 := hs₂ e
      rw [hsrc, htgt] at h1 h2
      apply mul_left_cancel F (hphi e)
      rw [h1, h2, hu]

private theorem section_ne_zero_along_path {V E K : Type} {F : FieldData K} {G : DirGraph V E}
    {phi : E → K} (hphi : ∀ e : E, phi e ≠ F.zero)
    {s : V → K} (hs : IsGlobalSection F G phi s)
    {u w : V} (p : EdgePath G u w) : s u ≠ F.zero → s w ≠ F.zero := by
  induction p with
  | refl _ => intro h; exact h
  | fwd e hsrc htgt _ ih =>
      intro hu
      apply ih
      have h1 := hs e
      rw [hsrc, htgt] at h1
      rw [← h1]
      exact mul_ne_zero F (hphi e) hu
  | bwd e htgt hsrc _ ih =>
      intro hu
      apply ih
      intro hv
      have h1 := hs e
      rw [hsrc, htgt, hv, mul_zero] at h1
      exact hu h1.symm

private theorem part1_thm (V E K : Type) (F : FieldData K)
    (hdec : ∀ a : K, a = F.zero ∨ a ≠ F.zero)
    (G : DirGraph V E) (v₀ : V) (hconn : IsConnected G v₀) (L : LineBundle F G) :
    (∀ (n : Nat) (s₁ s₂ : V → K),
      IsGlobalSection F G (tensorPow L n) s₁ →
      IsGlobalSection F G (tensorPow L n) s₂ →
      s₁ v₀ = s₂ v₀ → ∀ v : V, s₁ v = s₂ v) ∧
    (∀ (n : Nat) (s₁ s₂ : V → K),
      IsGlobalSection F G (tensorPow L n) s₁ →
      IsGlobalSection F G (tensorPow L n) s₂ →
      ∃ c₁ c₂ : K, (c₁ ≠ F.zero ∨ c₂ ≠ F.zero) ∧
        ∀ v : V, F.add (F.mul c₁ (s₁ v)) (F.mul c₂ (s₂ v)) = F.zero) ∧
    (∀ (n : Nat),
      (IsGaugeTrivial F G (tensorPow L n) ↔
        ∃ s : V → K, IsGlobalSection F G (tensorPow L n) s ∧ s v₀ ≠ F.zero) ∧
      (IsGaugeTrivial F G (tensorPow L n) →
        ∀ c : K, ∃ s : V → K, IsGlobalSection F G (tensorPow L n) s ∧ s v₀ = c) ∧
      (¬ IsGaugeTrivial F G (tensorPow L n) →
        ∀ s : V → K, IsGlobalSection F G (tensorPow L n) s → ∀ v : V, s v = F.zero)) ∧
    (∀ (m n : Nat) (s₁ s₂ : V → K),
      IsGlobalSection F G (tensorPow L m) s₁ →
      IsGlobalSection F G (tensorPow L n) s₂ →
      IsGlobalSection F G (tensorPow L (m + n)) (fun v => F.mul (s₁ v) (s₂ v))) ∧
    (IsGaugeTrivial F G L.transport → ∀ n : Nat, IsGaugeTrivial F G (tensorPow L n)) := by
  have hphi_nz : ∀ n e, tensorPow L n e ≠ F.zero := fun n e =>
    powK_ne_zero F (L.transport_ne_zero e) n
  have hzero_sec : ∀ n, IsGlobalSection F G (tensorPow L n) (fun _ => F.zero) := by
    intro n e
    exact mul_zero F (tensorPow L n e)
  have h1a : ∀ (n : Nat) (s₁ s₂ : V → K),
      IsGlobalSection F G (tensorPow L n) s₁ →
      IsGlobalSection F G (tensorPow L n) s₂ →
      s₁ v₀ = s₂ v₀ → ∀ v : V, s₁ v = s₂ v := by
    intro n s₁ s₂ hs₁ hs₂ heq v
    exact section_eq_along_path (hphi_nz n) hs₁ hs₂ (hconn v) heq
  refine ⟨h1a, ?_, ?_, ?_, ?_⟩
  · -- (1b) Linear dependence of any two global sections
    intro n s₁ s₂ hs₁ hs₂
    rcases hdec (s₁ v₀) with hz | hnz
    · refine ⟨F.one, F.zero, Or.inl F.zero_ne_one.symm, fun v => ?_⟩
      have hv : s₁ v = F.zero := h1a n s₁ (fun _ => F.zero) hs₁ (hzero_sec n) hz v
      rw [hv, F.one_mul, zero_mul, F.zero_add]
    · refine ⟨s₂ v₀, F.neg (s₁ v₀), Or.inr (neg_ne_zero F hnz), fun v => ?_⟩
      have hcomb : IsGlobalSection F G (tensorPow L n)
          (fun w => F.add (F.mul (s₂ v₀) (s₁ w)) (F.mul (F.neg (s₁ v₀)) (s₂ w))) := by
        intro e
        rw [F.left_distrib]
        have hA : F.mul (tensorPow L n e) (F.mul (s₂ v₀) (s₁ (G.src e))) =
            F.mul (s₂ v₀) (s₁ (G.tgt e)) := by
          rw [← F.mul_assoc, F.mul_comm (tensorPow L n e) (s₂ v₀), F.mul_assoc, hs₁ e]
        have hB : F.mul (tensorPow L n e) (F.mul (F.neg (s₁ v₀)) (s₂ (G.src e))) =
            F.mul (F.neg (s₁ v₀)) (s₂ (G.tgt e)) := by
          rw [← F.mul_assoc, F.mul_comm (tensorPow L n e) (F.neg (s₁ v₀)), F.mul_assoc, hs₂ e]
        rw [hA, hB]
      have hv0 : F.add (F.mul (s₂ v₀) (s₁ v₀)) (F.mul (F.neg (s₁ v₀)) (s₂ v₀)) = F.zero := by
        rw [neg_mul, F.mul_comm (s₂ v₀) (s₁ v₀), add_right_neg]
      exact h1a n _ (fun _ => F.zero) hcomb (hzero_sec n) hv0 v
  · -- (1c) Monodromy dichotomy
    intro n
    have hiff : IsGaugeTrivial F G (tensorPow L n) ↔
        ∃ s : V → K, IsGlobalSection F G (tensorPow L n) s ∧ s v₀ ≠ F.zero := by
      constructor
      · rintro ⟨g, hgnz, hgs⟩
        exact ⟨g, hgs, hgnz v₀⟩
      · rintro ⟨s, hs, hsv0⟩
        exact ⟨s, fun v => section_ne_zero_along_path (hphi_nz n) hs (hconn v) hsv0, hs⟩
    refine ⟨hiff, ?_, ?_⟩
    · rintro ⟨g, hgnz, hgs⟩ c
      refine ⟨fun v => F.mul (F.mul c (F.inv (g v₀))) (g v), ?_, ?_⟩
      · intro e
        rw [← F.mul_assoc, F.mul_comm (tensorPow L n e), F.mul_assoc, hgs e]
      · dsimp only
        rw [F.mul_assoc, F.mul_comm (F.inv (g v₀)) (g v₀),
            F.mul_inv_cancel (g v₀) (hgnz v₀), mul_right_one]
    · intro hnt s hs v
      rcases hdec (s v₀) with hz | hnz
      · exact h1a n s (fun _ => F.zero) hs (hzero_sec n) hz v
      · exact False.elim (hnt (hiff.mpr ⟨s, hs, hnz⟩))
  · -- (1d1) Graded multiplicativity
    intro m n s₁ s₂ hs₁ hs₂ e
    rw [tensorPow, powK_add]
    have hstep : F.mul (F.mul (tensorPow L m e) (tensorPow L n e))
        (F.mul (s₁ (G.src e)) (s₂ (G.src e))) =
        F.mul (F.mul (tensorPow L m e) (s₁ (G.src e)))
          (F.mul (tensorPow L n e) (s₂ (G.src e))) := by
      rw [F.mul_assoc, F.mul_assoc]
      congr 1
      rw [← F.mul_assoc, F.mul_comm (tensorPow L n e) (s₁ (G.src e)), F.mul_assoc]
    rw [← tensorPow, ← tensorPow, hstep, hs₁ e, hs₂ e]
  · -- (1d2) Gauge-triviality preserved under tensor powers
    rintro ⟨g, hgnz, hgs⟩ n
    refine ⟨fun v => powK F (g v) n, fun v => powK_ne_zero F (hgnz v) n, fun e => ?_⟩
    rw [tensorPow, ← powK_mul, hgs e]

/-! ### Part 2: Baker–Norine divisors and Riemann–Roch on cycle graphs `C_m` -/

private theorem finSum_congr : {n : Nat} → {f g : Fin n → Int} →
    (∀ i : Fin n, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero : {n : Nat} → finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [finSum]
      rw [finSum_zero]
      omega

private theorem finSum_add : {n : Nat} → (f g : Fin n → Int) →
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add]
      omega

private theorem finSum_sub : {n : Nat} → (f g : Fin n → Int) →
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_sub]
      omega

private theorem finSum_neg : {n : Nat} → (f : Fin n → Int) →
    finSum (fun i => -f i) = -finSum f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finSum]
      rw [finSum_neg]
      omega

private theorem finSum_const_mul : {n : Nat} → (c : Int) → (f : Fin n → Int) →
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by simp only [finSum, Int.mul_zero]
  | n + 1, c, f => by
      simp only [finSum]
      rw [finSum_const_mul, Int.mul_add]

private theorem finSum_nonneg : {n : Nat} → {f : Fin n → Int} →
    (∀ i : Fin n, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => by simp only [finSum]; omega
  | n + 1, f, hf => by
      simp only [finSum]
      have h1 := finSum_nonneg (fun i : Fin n => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 := hf ⟨n, Nat.lt_succ_self n⟩
      omega

private theorem finSum_eq_zero_of_nonneg : {n : Nat} → {f : Fin n → Int} →
    (∀ i : Fin n, 0 ≤ f i) → finSum f = 0 → ∀ i : Fin n, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, f, hf, hsum, i => by
      simp only [finSum] at hsum
      have h1 := finSum_nonneg (fun j : Fin n => hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have h2 := hf ⟨n, Nat.lt_succ_self n⟩
      have hsub : finSum (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
      by_cases hi : i.val < n
      · exact finSum_eq_zero_of_nonneg
          (fun j : Fin n => hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hsub ⟨i.val, hi⟩
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [heq]
        exact hlast

/-- Prefix sum `∑_{j < k} f(j)` for `k ≤ m`. -/
private def partSum {m : Nat} (f : Fin m → Int) : (k : Nat) → k ≤ m → Int
  | 0, _ => 0
  | k + 1, hk => partSum f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

private theorem partSum_eq_finSum_aux {m : Nat} (f : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      partSum f k hk = finSum (fun i : Fin k => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [partSum, finSum]
      rw [partSum_eq_finSum_aux f k (Nat.le_of_succ_le hk)]

private theorem partSum_full {m : Nat} (f : Fin m → Int) :
    partSum f m (Nat.le_refl m) = finSum f := by
  rw [partSum_eq_finSum_aux]

private theorem prev_next_id {m : Nat} (hm : 0 < m) (i : Fin m) :
    prevIdx hm (nextIdx hm i) = i := by
  apply Fin.ext
  simp only [prevIdx, nextIdx]
  have hi := i.isLt
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have h2 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega

private theorem next_prev_id {m : Nat} (hm : 0 < m) (i : Fin m) :
    nextIdx hm (prevIdx hm i) = i := by
  apply Fin.ext
  simp only [nextIdx, prevIdx]
  have hi := i.isLt
  by_cases h : i.val = 0
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private theorem nextIdx_of_lt {m : Nat} (hm : 0 < m) {k : Nat} (hk : k + 1 < m) :
    nextIdx hm ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩ := by
  apply Fin.ext
  simp only [nextIdx]
  exact Nat.mod_eq_of_lt hk

private theorem nextIdx_last {m : Nat} (hm : 0 < m) :
    nextIdx hm ⟨m - 1, Nat.sub_lt hm (by decide : 0 < 1)⟩ = ⟨0, hm⟩ := by
  apply Fin.ext
  simp only [nextIdx]
  have h : m - 1 + 1 = m := by omega
  rw [h, Nat.mod_self]

private theorem prevIdx_zero {m : Nat} (hm : 0 < m) :
    prevIdx hm ⟨0, hm⟩ = ⟨m - 1, Nat.sub_lt hm (by decide : 0 < 1)⟩ := by
  apply Fin.ext
  simp only [prevIdx]
  rw [Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

private theorem prevIdx_succ {m : Nat} (hm : 0 < m) {k : Nat} (hk : k + 1 < m) :
    prevIdx hm ⟨k + 1, hk⟩ = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  apply Fin.ext
  simp only [prevIdx]
  have h : k + 1 + m - 1 = k + m := by omega
  rw [h, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk)

private theorem partSum_shift_next {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    ∀ (k : Nat) (hk : k < m),
      partSum (fun i => f (nextIdx hm i)) k (Nat.le_of_lt hk) =
      partSum f (k + 1) hk - f ⟨0, hm⟩
  | 0, _ => by
      simp only [partSum]
      omega
  | k + 1, hk => by
      change partSum (fun i => f (nextIdx hm i)) k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) +
          f (nextIdx hm ⟨k, Nat.lt_of_succ_lt hk⟩) =
          (partSum f (k + 1) (Nat.lt_of_succ_lt hk) + f ⟨k + 1, hk⟩) - f ⟨0, hm⟩
      rw [partSum_shift_next hm f k (Nat.lt_of_succ_lt hk), nextIdx_of_lt hm hk]
      omega

private theorem finSum_shift_next {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    finSum (fun i : Fin m => f (nextIdx hm i)) = finSum f := by
  rw [← partSum_full, ← partSum_full]
  have hm1 : m = (m - 1) + 1 := by omega
  have h1 : partSum (fun i : Fin m => f (nextIdx hm i)) m (Nat.le_refl m) =
      partSum (fun i : Fin m => f (nextIdx hm i)) (m - 1) (by omega) +
      f (nextIdx hm ⟨m - 1, by omega⟩) := by
    cases m with
    | zero => omega
    | succ n => rfl
  rw [h1, partSum_shift_next hm f (m - 1) (by omega), nextIdx_last hm]
  have h2 : partSum f ((m - 1) + 1) (by omega) = partSum f m (Nat.le_refl m) := by
    cases m with
    | zero => omega
    | succ n => rfl
  rw [h2]
  omega

private theorem finSum_shift_prev {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    finSum (fun i : Fin m => f (prevIdx hm i)) = finSum f := by
  have h := finSum_shift_next hm (fun i : Fin m => f (prevIdx hm i))
  have hcongr : finSum (fun i : Fin m => f (prevIdx hm (nextIdx hm i))) = finSum f :=
    finSum_congr (fun i => congrArg f (prev_next_id hm i))
  omega

private theorem divDeg_laplacian {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    divDeg (cycleLaplacian hm f) = 0 := by
  unfold divDeg cycleLaplacian
  rw [finSum_sub, finSum_sub, finSum_const_mul, finSum_shift_prev, finSum_shift_next]
  omega

private theorem partSum_moment_next {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    ∀ (k : Nat) (hk : k < m),
      partSum (fun i : Fin m => (i.val : Int) * f (nextIdx hm i)) k (Nat.le_of_lt hk) =
      partSum (fun i : Fin m => (i.val : Int) * f i) (k + 1) hk -
      partSum f (k + 1) hk + f ⟨0, hm⟩
  | 0, _ => by
      simp only [partSum]
      omega
  | k + 1, hk => by
      change partSum (fun i : Fin m => (i.val : Int) * f (nextIdx hm i)) k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) +
          (k : Int) * f (nextIdx hm ⟨k, Nat.lt_of_succ_lt hk⟩) =
          (partSum (fun i : Fin m => (i.val : Int) * f i) (k + 1) (Nat.lt_of_succ_lt hk) +
            ((k + 1 : Nat) : Int) * f ⟨k + 1, hk⟩) -
          (partSum f (k + 1) (Nat.lt_of_succ_lt hk) + f ⟨k + 1, hk⟩) + f ⟨0, hm⟩
      rw [partSum_moment_next hm f k (Nat.lt_of_succ_lt hk), nextIdx_of_lt hm hk]
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      omega

private theorem partSum_moment_prev {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    ∀ (k : Nat) (hk : k < m),
      partSum (fun i : Fin m => (i.val : Int) * f (prevIdx hm i)) (k + 1) hk =
      partSum (fun i : Fin m => (i.val : Int) * f i) k (Nat.le_of_lt hk) +
      partSum f k (Nat.le_of_lt hk)
  | 0, _ => by
      simp only [partSum]
      omega
  | k + 1, hk => by
      change partSum (fun i : Fin m => (i.val : Int) * f (prevIdx hm i)) (k + 1) (Nat.lt_of_succ_lt hk) +
          ((k + 1 : Nat) : Int) * f (prevIdx hm ⟨k + 1, hk⟩) =
          (partSum (fun i : Fin m => (i.val : Int) * f i) k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) +
            (k : Int) * f ⟨k, Nat.lt_of_succ_lt hk⟩) +
          (partSum f k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) + f ⟨k, Nat.lt_of_succ_lt hk⟩)
      rw [partSum_moment_prev hm f k (Nat.lt_of_succ_lt hk), prevIdx_succ hm hk]
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      omega

private theorem cycleMoment_laplacian {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    cycleMoment (cycleLaplacian hm f) =
      (m : Int) * (f ⟨m - 1, Nat.sub_lt hm (by decide : 0 < 1)⟩ - f ⟨0, hm⟩) := by
  have hnext : finSum (fun i : Fin m => (i.val : Int) * f (nextIdx hm i)) =
      cycleMoment f - finSum f + (m : Int) * f ⟨0, hm⟩ := by
    rw [← partSum_full, cycleMoment, ← partSum_full, ← partSum_full]
    have hsplit : partSum (fun i : Fin m => (i.val : Int) * f (nextIdx hm i)) m (Nat.le_refl m) =
        partSum (fun i : Fin m => (i.val : Int) * f (nextIdx hm i)) (m - 1) (by omega) +
        ((m - 1 : Nat) : Int) * f (nextIdx hm ⟨m - 1, by omega⟩) := by
      cases m with
      | zero => omega
      | succ n => rfl
    rw [hsplit, partSum_moment_next hm f (m - 1) (by omega), nextIdx_last hm]
    have hA : partSum (fun i : Fin m => (i.val : Int) * f i) ((m - 1) + 1) (by omega) =
        partSum (fun i : Fin m => (i.val : Int) * f i) m (Nat.le_refl m) := by
      cases m with
      | zero => omega
      | succ n => rfl
    have hB : partSum f ((m - 1) + 1) (by omega) = partSum f m (Nat.le_refl m) := by
      cases m with
      | zero => omega
      | succ n => rfl
    rw [hA, hB]
    have hcast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    rw [hcast, Int.sub_mul, Int.one_mul]
    omega
  have hprev : finSum (fun i : Fin m => (i.val : Int) * f (prevIdx hm i)) =
      cycleMoment f + finSum f - (m : Int) * f ⟨m - 1, by omega⟩ := by
    rw [← partSum_full, cycleMoment, ← partSum_full, ← partSum_full]
    have hA : partSum (fun i : Fin m => (i.val : Int) * f (prevIdx hm i)) m (Nat.le_refl m) =
        partSum (fun i : Fin m => (i.val : Int) * f (prevIdx hm i)) ((m - 1) + 1) (by omega) := by
      cases m with
      | zero => omega
      | succ n => rfl
    rw [hA, partSum_moment_prev hm f (m - 1) (by omega)]
    have hB : partSum (fun i : Fin m => (i.val : Int) * f i) m (Nat.le_refl m) =
        partSum (fun i : Fin m => (i.val : Int) * f i) (m - 1) (by omega) +
        ((m - 1 : Nat) : Int) * f ⟨m - 1, by omega⟩ := by
      cases m with
      | zero => omega
      | succ n => rfl
    have hC : partSum f m (Nat.le_refl m) =
        partSum f (m - 1) (by omega) + f ⟨m - 1, by omega⟩ := by
      cases m with
      | zero => omega
      | succ n => rfl
    rw [hB, hC]
    have hcast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    rw [hcast, Int.sub_mul, Int.one_mul]
    omega
  have hmain : cycleMoment (cycleLaplacian hm f) =
      2 * cycleMoment f -
      finSum (fun i : Fin m => (i.val : Int) * f (prevIdx hm i)) -
      finSum (fun i : Fin m => (i.val : Int) * f (nextIdx hm i)) := by
    simp only [cycleMoment, cycleLaplacian]
    have h1 : finSum (fun i : Fin m => (i.val : Int) * (2 * f i - f (prevIdx hm i) - f (nextIdx hm i))) =
        finSum (fun i : Fin m => 2 * ((i.val : Int) * f i) -
          (i.val : Int) * f (prevIdx hm i) - (i.val : Int) * f (nextIdx hm i)) := by
      apply finSum_congr
      intro i
      rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (i.val : Int) 2, Int.mul_assoc]
    rw [h1, finSum_sub, finSum_sub, finSum_const_mul]
  rw [hmain, hprev, hnext, Int.mul_sub]
  omega

private theorem cycleLaplacian_eq_zero_iff {m : Nat} (hm : 0 < m) (f : Fin m → Int) :
    (∀ i : Fin m, cycleLaplacian hm f i = 0) ↔ ∀ i j : Fin m, f i = f j := by
  constructor
  · intro hzero
    let d₀ : Int := f (nextIdx hm ⟨0, hm⟩) - f ⟨0, hm⟩
    have hstep : ∀ k (hk : k < m),
        f ⟨k, hk⟩ = f ⟨0, hm⟩ + (k : Int) * d₀ ∧
        f (nextIdx hm ⟨k, hk⟩) - f ⟨k, hk⟩ = d₀ := by
      intro k
      induction k with
      | zero =>
          intro _
          refine ⟨by omega, rfl⟩
      | succ k ih =>
          intro hk
          have hk' : k < m := Nat.lt_of_succ_lt hk
          obtain ⟨hfk, hdk⟩ := ih hk'
          have hnxt : nextIdx hm ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := nextIdx_of_lt hm hk
          rw [hnxt] at hdk
          have hfk1 : f ⟨k + 1, hk⟩ = f ⟨0, hm⟩ + ((k + 1 : Nat) : Int) * d₀ := by
            have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [hcast, Int.add_mul, Int.one_mul]
            omega
          have hlap := hzero ⟨k + 1, hk⟩
          simp only [cycleLaplacian] at hlap
          rw [prevIdx_succ hm hk] at hlap
          exact ⟨hfk1, by omega⟩
    obtain ⟨hflast, hdlast⟩ := hstep (m - 1) (by omega)
    rw [nextIdx_last hm] at hdlast
    have hmd : (m : Int) * d₀ = 0 := by
      have hcast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
      rw [hcast, Int.sub_mul, Int.one_mul] at hflast
      omega
    have hd0 : d₀ = 0 := by
      rcases Int.mul_eq_zero.mp hmd with hm0 | hd
      · omega
      · exact hd
    have hconst : ∀ i : Fin m, f i = f ⟨0, hm⟩ := by
      intro i
      obtain ⟨hfi, _⟩ := hstep i.val i.isLt
      rw [hd0, Int.mul_zero, Int.add_zero] at hfi
      exact hfi
    intro i j
    rw [hconst i, hconst j]
  · intro hconst i
    simp only [cycleLaplacian]
    rw [hconst (prevIdx hm i) i, hconst (nextIdx hm i) i]
    omega

private theorem sum_prefixSums {m : Nat} (E : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      partSum (fun i : Fin m => partSum E (i.val + 1) i.isLt) k hk =
      (k : Int) * partSum E k hk - partSum (fun i : Fin m => (i.val : Int) * E i) k hk
  | 0, _ => by
      simp only [partSum]
      omega
  | k + 1, hk => by
      change partSum (fun i : Fin m => partSum E (i.val + 1) i.isLt) k (Nat.le_of_succ_le hk) +
          (partSum E k (Nat.le_of_succ_le hk) + E ⟨k, hk⟩) =
          ((k + 1 : Nat) : Int) * (partSum E k (Nat.le_of_succ_le hk) + E ⟨k, hk⟩) -
          (partSum (fun i : Fin m => (i.val : Int) * E i) k (Nat.le_of_succ_le hk) + (k : Int) * E ⟨k, hk⟩)
      rw [sum_prefixSums E k (Nat.le_of_succ_le hk)]
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.mul_add]
      omega

private theorem cycleLinEq_iff {m : Nat} (hm : 0 < m) (D₁ D₂ : Fin m → Int) :
    CycleLinEq hm D₁ D₂ ↔
      divDeg D₁ = divDeg D₂ ∧
      ∃ q : Int, cycleMoment D₂ - cycleMoment D₁ = (m : Int) * q := by
  constructor
  · rintro ⟨f, hf⟩
    have hdeg : divDeg D₂ = divDeg D₁ + divDeg (cycleLaplacian hm f) := by
      simp only [divDeg]
      rw [← finSum_add]
      exact finSum_congr hf
    rw [divDeg_laplacian] at hdeg
    have hmom : cycleMoment D₂ - cycleMoment D₁ = cycleMoment (cycleLaplacian hm f) := by
      simp only [cycleMoment]
      rw [← finSum_sub]
      apply finSum_congr
      intro i
      rw [hf i, Int.mul_add]
      omega
    rw [cycleMoment_laplacian] at hmom
    exact ⟨by omega, ⟨f ⟨m - 1, by omega⟩ - f ⟨0, hm⟩, hmom⟩⟩
  · rintro ⟨hdeg, q, hmom⟩
    let E : Fin m → Int := fun i => D₂ i - D₁ i
    have hEdeg : finSum E = 0 := by
      simp only [E, finSum_sub]
      simp only [divDeg] at hdeg
      omega
    have hEmom : cycleMoment E = (m : Int) * q := by
      simp only [cycleMoment, E]
      have h1 : finSum (fun i : Fin m => (i.val : Int) * (D₂ i - D₁ i)) =
          finSum (fun i : Fin m => (i.val : Int) * D₂ i - (i.val : Int) * D₁ i) :=
        finSum_congr (fun i => Int.mul_sub _ _ _)
      rw [h1, finSum_sub]
      exact hmom
    let u : Fin m → Int := fun i => -q - partSum E (i.val + 1) i.isLt
    have hu_sum : finSum u = 0 := by
      rw [← partSum_full]
      have hsplit : partSum u m (Nat.le_refl m) =
          partSum (fun _ : Fin m => -q) m (Nat.le_refl m) -
          partSum (fun i : Fin m => partSum E (i.val + 1) i.isLt) m (Nat.le_refl m) := by
        rw [partSum_full, partSum_full, partSum_full, ← finSum_sub]
      have hconst : partSum (fun _ : Fin m => -q) m (Nat.le_refl m) = (m : Int) * (-q) := by
        have haux : ∀ (k : Nat) (hk : k ≤ m),
            partSum (fun _ : Fin m => -q) k hk = (k : Int) * (-q) := by
          intro k
          induction k with
          | zero => intro _; simp only [partSum]; omega
          | succ k ih =>
              intro hk
              simp only [partSum]
              rw [ih (Nat.le_of_succ_le hk)]
              have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
              rw [hcast, Int.add_mul, Int.one_mul]
        exact haux m (Nat.le_refl m)
      rw [hsplit, hconst, sum_prefixSums E m (Nat.le_refl m), partSum_full, partSum_full]
      change (m : Int) * (-q) - ((m : Int) * finSum E - cycleMoment E) = 0
      rw [hEdeg, hEmom, Int.mul_zero, Int.mul_neg]
      omega
    let f : Fin m → Int := fun i => partSum u i.val (Nat.le_of_lt i.isLt)
    have hf_diff : ∀ i : Fin m, f (nextIdx hm i) - f i = u i := by
      intro i
      by_cases h : i.val + 1 < m
      · have hnxt : nextIdx hm i = ⟨i.val + 1, h⟩ := by
          apply Fin.ext
          simp only [nextIdx]
          exact Nat.mod_eq_of_lt h
        rw [hnxt]
        change (partSum u i.val (Nat.le_of_lt i.isLt) + u i) - partSum u i.val (Nat.le_of_lt i.isLt) = u i
        omega
      · have hi : i = ⟨m - 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [hi, nextIdx_last hm]
        have hfull : partSum u m (Nat.le_refl m) =
            partSum u (m - 1) (by omega) + u ⟨m - 1, by omega⟩ := by
          cases m with
          | zero => omega
          | succ n => rfl
        rw [partSum_full, hu_sum] at hfull
        simp only [f, partSum]
        omega
    refine ⟨f, fun i => ?_⟩
    have hlap : cycleLaplacian hm f i = u (prevIdx hm i) - u i := by
      have h1 := hf_diff i
      have h2 := hf_diff (prevIdx hm i)
      rw [next_prev_id hm i] at h2
      simp only [cycleLaplacian]
      omega
    rw [hlap]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [hi, prevIdx_zero hm]
      simp only [u]
      have hfull : partSum E ((m - 1) + 1) (by omega) = finSum E := by
        rw [← partSum_full]
        cases m with
        | zero => omega
        | succ n => rfl
      rw [hfull, hEdeg]
      simp only [partSum, E]
      omega
    · have hk : i.val - 1 + 1 < m := by omega
      have hi : i = ⟨i.val - 1 + 1, hk⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [hi, prevIdx_succ hm hk]
      simp only [u, partSum, E]
      omega

private def deltaDiv {m : Nat} (v : Fin m) : Fin m → Int :=
  fun i => if i = v then 1 else 0

private theorem partSum_deltaDiv {m : Nat} (v : Fin m) :
    ∀ (k : Nat) (hk : k ≤ m),
      partSum (deltaDiv v) k hk = if v.val < k then 1 else 0
  | 0, _ => by simp only [partSum]; omega
  | k + 1, hk => by
      simp only [partSum]
      rw [partSum_deltaDiv v k (Nat.le_of_succ_le hk)]
      simp only [deltaDiv]
      by_cases hv : (⟨k, hk⟩ : Fin m) = v
      · have hval : k = v.val := congrArg Fin.val hv
        rw [if_pos hv, if_neg (by omega), if_pos (by omega)]
        omega
      · have hval : k ≠ v.val := fun heq => hv (Fin.ext heq)
        rw [if_neg hv]
        by_cases hlt : v.val < k
        · rw [if_pos hlt, if_pos (by omega)]
          omega
        · rw [if_neg hlt, if_neg (by omega)]
          omega

private theorem divDeg_deltaDiv {m : Nat} (v : Fin m) :
    divDeg (deltaDiv v) = 1 := by
  simp only [divDeg, ← partSum_full, partSum_deltaDiv, if_pos v.isLt]

private theorem partSum_moment_deltaDiv {m : Nat} (v : Fin m) :
    ∀ (k : Nat) (hk : k ≤ m),
      partSum (fun i : Fin m => (i.val : Int) * deltaDiv v i) k hk =
        if v.val < k then (v.val : Int) else 0
  | 0, _ => by simp only [partSum]; omega
  | k + 1, hk => by
      simp only [partSum]
      rw [partSum_moment_deltaDiv v k (Nat.le_of_succ_le hk)]
      simp only [deltaDiv]
      by_cases hv : (⟨k, hk⟩ : Fin m) = v
      · have hval : k = v.val := congrArg Fin.val hv
        rw [if_pos hv, if_neg (by omega), if_pos (by omega), hval]
        omega
      · have hval : k ≠ v.val := fun heq => hv (Fin.ext heq)
        rw [if_neg hv, Int.mul_zero]
        by_cases hlt : v.val < k
        · rw [if_pos hlt, if_pos (by omega)]
          omega
        · rw [if_neg hlt, if_neg (by omega)]
          omega

private theorem cycleMoment_deltaDiv {m : Nat} (v : Fin m) :
    cycleMoment (deltaDiv v) = (v.val : Int) := by
  simp only [cycleMoment, ← partSum_full, partSum_moment_deltaDiv, if_pos v.isLt]

private theorem exists_effective_of_pos_deg {m : Nat} (hm : 0 < m)
    (D : Fin m → Int) (hpos : 1 ≤ divDeg D) :
    ∃ D' : Fin m → Int, IsEffective D' ∧ CycleLinEq hm D D' := by
  have hmZ : (0 : Int) < (m : Int) := by omega
  have hrem_nn : 0 ≤ cycleMoment D % (m : Int) := Int.emod_nonneg _ (by omega)
  have hrem_lt : cycleMoment D % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hmZ
  let r : Nat := (cycleMoment D % (m : Int)).toNat
  have hr : r < m := by omega
  have hr_cast : (r : Int) = cycleMoment D % (m : Int) := by omega
  let D' : Fin m → Int := fun i => (divDeg D - 1) * deltaDiv ⟨0, hm⟩ i + deltaDiv ⟨r, hr⟩ i
  refine ⟨D', ?_, ?_⟩
  · intro i
    simp only [D', deltaDiv]
    split <;> split <;> omega
  · rw [cycleLinEq_iff hm]
    refine ⟨?_, ?_⟩
    · have hdegD' : divDeg D' = divDeg D := by
        simp only [divDeg, D']
        rw [finSum_add, finSum_const_mul]
        have h1 := divDeg_deltaDiv (⟨0, hm⟩ : Fin m)
        have h2 := divDeg_deltaDiv (⟨r, hr⟩ : Fin m)
        simp only [divDeg] at h1 h2
        rw [h1, h2]
        omega
      exact hdegD'.symm
    · have hmomD' : cycleMoment D' = (r : Int) := by
        simp only [cycleMoment, D']
        have h1 : finSum (fun i : Fin m =>
            (i.val : Int) * ((divDeg D - 1) * deltaDiv ⟨0, hm⟩ i + deltaDiv ⟨r, hr⟩ i)) =
            finSum (fun i : Fin m =>
              (divDeg D - 1) * ((i.val : Int) * deltaDiv ⟨0, hm⟩ i) +
              (i.val : Int) * deltaDiv ⟨r, hr⟩ i) := by
          apply finSum_congr
          intro i
          rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (i.val : Int) (divDeg D - 1), Int.mul_assoc]
        rw [h1, finSum_add, finSum_const_mul]
        have hm0 := cycleMoment_deltaDiv (⟨0, hm⟩ : Fin m)
        have hmr := cycleMoment_deltaDiv (⟨r, hr⟩ : Fin m)
        simp only [cycleMoment] at hm0 hmr
        rw [hm0, hmr]
        omega
      refine ⟨-(cycleMoment D / (m : Int)), ?_⟩
      rw [hmomD', hr_cast]
      have hdiv := Int.mul_ediv_add_emod (cycleMoment D) (m : Int)
      rw [Int.mul_neg]
      omega

private theorem not_eff_of_deg_zero_nondiv {m : Nat} (hm : 0 < m)
    (D : Fin m → Int) (hdeg : divDeg D = 0)
    (hndiv : cycleMoment D % (m : Int) ≠ 0) :
    ¬ ∃ D' : Fin m → Int, IsEffective D' ∧ CycleLinEq hm D D' := by
  rintro ⟨D', heff, heq⟩
  rw [cycleLinEq_iff hm] at heq
  obtain ⟨hdeg', q, hmom⟩ := heq
  have hD'zero : ∀ i : Fin m, D' i = 0 :=
    finSum_eq_zero_of_nonneg heff (by simp only [divDeg] at hdeg hdeg'; omega)
  have hmomD' : cycleMoment D' = 0 := by
    simp only [cycleMoment]
    rw [finSum_congr (fun i => by rw [hD'zero i, Int.mul_zero]), finSum_zero]
  have hmul : cycleMoment D = (m : Int) * (-q) := by
    rw [Int.mul_neg]
    omega
  rw [hmul, Int.mul_emod_right] at hndiv
  exact hndiv rfl

private theorem rankAtLeast_neg_one {m : Nat} (hm : 0 < m) (D : Fin m → Int) :
    RankAtLeast hm D (-1) := by
  intro E hE hdegE
  have hnn : 0 ≤ divDeg E := finSum_nonneg hE
  omega

private theorem not_rankAtLeast_of_gt_deg {m : Nat} (hm : 0 < m)
    (D : Fin m → Int) (k : Int) (hk0 : 0 ≤ k) (hgt : divDeg D < k) :
    ¬ RankAtLeast hm D k := by
  intro hr
  let E : Fin m → Int := fun i => k * deltaDiv ⟨0, hm⟩ i
  have hEeff : IsEffective E := by
    intro i
    simp only [E, deltaDiv]
    split <;> omega
  have hEdeg : divDeg E = k := by
    simp only [divDeg, E, finSum_const_mul]
    have h1 := divDeg_deltaDiv (⟨0, hm⟩ : Fin m)
    simp only [divDeg] at h1
    rw [h1, Int.mul_one]
  obtain ⟨D', hD'eff, heq⟩ := hr E hEeff hEdeg
  rw [cycleLinEq_iff hm] at heq
  have hD'deg : divDeg D' = divDeg D - k := by
    rw [← heq.1]
    simp only [divDeg, finSum_sub]
    simp only [divDeg] at hEdeg
    omega
  have hnn : 0 ≤ divDeg D' := finSum_nonneg hD'eff
  omega

private theorem exactRank_pos_deg {m : Nat} (hm : 3 ≤ m)
    (D : Fin m → Int) (hpos : 1 ≤ divDeg D) :
    IsExactRank (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) D (divDeg D - 1) := by
  let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm
  constructor
  · intro E _ hEdeg
    apply exists_effective_of_pos_deg hm0 (fun i => D i - E i)
    simp only [divDeg, finSum_sub]
    simp only [divDeg] at hEdeg
    omega
  · intro hr
    have hsub : divDeg D - 1 + 1 = divDeg D := by omega
    rw [hsub] at hr
    let v : Fin m := if cycleMoment D % (m : Int) = 0 then ⟨1, by omega⟩ else ⟨0, hm0⟩
    let E : Fin m → Int := fun i => (divDeg D - 1) * deltaDiv ⟨0, hm0⟩ i + deltaDiv v i
    have hEeff : IsEffective E := by
      intro i
      simp only [E, deltaDiv]
      split <;> split <;> omega
    have hEdeg : divDeg E = divDeg D := by
      simp only [divDeg, E]
      rw [finSum_add, finSum_const_mul]
      have h1 := divDeg_deltaDiv (⟨0, hm0⟩ : Fin m)
      have h2 := divDeg_deltaDiv v
      simp only [divDeg] at h1 h2
      rw [h1, h2]
      omega
    have hEmom : cycleMoment E = (v.val : Int) := by
      simp only [cycleMoment, E]
      have h1 : finSum (fun i : Fin m =>
          (i.val : Int) * ((divDeg D - 1) * deltaDiv ⟨0, hm0⟩ i + deltaDiv v i)) =
          finSum (fun i : Fin m =>
            (divDeg D - 1) * ((i.val : Int) * deltaDiv ⟨0, hm0⟩ i) +
            (i.val : Int) * deltaDiv v i) := by
        apply finSum_congr
        intro i
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (i.val : Int) (divDeg D - 1), Int.mul_assoc]
      rw [h1, finSum_add, finSum_const_mul]
      have hm0' := cycleMoment_deltaDiv (⟨0, hm0⟩ : Fin m)
      have hmv := cycleMoment_deltaDiv v
      simp only [cycleMoment] at hm0' hmv
      rw [hm0', hmv]
      omega
    have hdiff_deg : divDeg (fun i => D i - E i) = 0 := by
      simp only [divDeg, finSum_sub]
      simp only [divDeg] at hEdeg
      omega
    have hdiff_mom : cycleMoment (fun i => D i - E i) = cycleMoment D - (v.val : Int) := by
      simp only [cycleMoment]
      have h1 : finSum (fun i : Fin m => (i.val : Int) * (D i - E i)) =
          finSum (fun i : Fin m => (i.val : Int) * D i - (i.val : Int) * E i) :=
        finSum_congr (fun i => Int.mul_sub _ _ _)
      rw [h1, finSum_sub]
      simp only [cycleMoment] at hEmom
      omega
    have hndiv : cycleMoment (fun i => D i - E i) % (m : Int) ≠ 0 := by
      rw [hdiff_mom]
      by_cases h0 : cycleMoment D % (m : Int) = 0
      · have hv : v.val = 1 := by simp only [v, if_pos h0]
        rw [hv]
        intro hmod
        have hdiv1 := Int.mul_ediv_add_emod (cycleMoment D) (m : Int)
        have hdiv2 := Int.mul_ediv_add_emod (cycleMoment D - 1) (m : Int)
        rw [h0] at hdiv1
        change (cycleMoment D - 1) % (m : Int) = 0 at hmod
        rw [hmod] at hdiv2
        have hdiff : (m : Int) * (cycleMoment D / (m : Int) - (cycleMoment D - 1) / (m : Int)) = 1 := by
          rw [Int.mul_sub]
          omega
        have hq : (cycleMoment D / (m : Int) - (cycleMoment D - 1) / (m : Int)) = 0 ∨
            1 ≤ (cycleMoment D / (m : Int) - (cycleMoment D - 1) / (m : Int)) ∨
            (cycleMoment D / (m : Int) - (cycleMoment D - 1) / (m : Int)) ≤ -1 := by omega
        rcases hq with hq0 | hqp | hqn
        · rw [hq0, Int.mul_zero] at hdiff; omega
        · have hge := Int.mul_le_mul_of_nonneg_left hqp (by omega : (0 : Int) ≤ (m : Int))
          rw [Int.mul_one] at hge
          omega
        · have hle := Int.mul_le_mul_of_nonneg_left hqn (by omega : (0 : Int) ≤ (m : Int))
          rw [Int.mul_neg, Int.mul_one] at hle
          omega
      · have hv : v.val = 0 := by simp only [v, if_neg h0]
        rw [hv]
        have hsub0 : cycleMoment D - ((0 : Nat) : Int) = cycleMoment D := by omega
        rw [hsub0]
        exact h0
    exact not_eff_of_deg_zero_nondiv hm0 (fun i => D i - E i) hdiff_deg hndiv (hr E hEeff hEdeg)

private theorem part2_rr {m : Nat} (hm : 3 ≤ m) (D : Fin m → Int) :
    let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm
    ∃ r₁ r₂ : Int,
      IsExactRank hm0 D r₁ ∧
      IsExactRank hm0 (fun i => -D i) r₂ ∧
      r₁ - r₂ = divDeg D := by
  let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm
  have hneg_deg : divDeg (fun i => -D i) = -divDeg D := finSum_neg D
  have hneg_mom : cycleMoment (fun i => -D i) = -cycleMoment D := by
    simp only [cycleMoment]
    have h1 : finSum (fun i : Fin m => (i.val : Int) * (-D i)) =
        finSum (fun i : Fin m => -((i.val : Int) * D i)) :=
      finSum_congr (fun i => Int.mul_neg _ _)
    rw [h1, finSum_neg]
  by_cases hpos : 1 ≤ divDeg D
  · refine ⟨divDeg D - 1, -1, exactRank_pos_deg hm D hpos, ?_, by omega⟩
    refine ⟨rankAtLeast_neg_one hm0 _, ?_⟩
    have h0 : (-1 : Int) + 1 = 0 := by omega
    rw [h0]
    exact not_rankAtLeast_of_gt_deg hm0 (fun i => -D i) 0 (by omega) (by omega)
  · by_cases hneg : divDeg D ≤ -1
    · refine ⟨-1, -divDeg D - 1, ?_, ?_, by omega⟩
      · refine ⟨rankAtLeast_neg_one hm0 _, ?_⟩
        have h0 : (-1 : Int) + 1 = 0 := by omega
        rw [h0]
        exact not_rankAtLeast_of_gt_deg hm0 D 0 (by omega) (by omega)
      · have hpos2 : 1 ≤ divDeg (fun i => -D i) := by omega
        have hr2 := exactRank_pos_deg hm (fun i => -D i) hpos2
        rw [hneg_deg] at hr2
        exact hr2
    · have hzero : divDeg D = 0 := by omega
      have hzero2 : divDeg (fun i => -D i) = 0 := by omega
      by_cases hdiv : cycleMoment D % (m : Int) = 0
      · have hlinD : CycleLinEq hm0 D (fun _ => 0) := by
          rw [cycleLinEq_iff hm0]
          refine ⟨by rw [hzero]; exact finSum_zero.symm, -(cycleMoment D / (m : Int)), ?_⟩
          have hmom0 : cycleMoment (fun _ : Fin m => (0 : Int)) = 0 := by
            simp only [cycleMoment]
            rw [finSum_congr (fun _ => Int.mul_zero _), finSum_zero]
          have hdiv' := Int.mul_ediv_add_emod (cycleMoment D) (m : Int)
          rw [hmom0, Int.mul_neg]
          omega
        have hlinNegD : CycleLinEq hm0 (fun i => -D i) (fun _ => 0) := by
          rw [cycleLinEq_iff hm0]
          refine ⟨by rw [hzero2]; exact finSum_zero.symm, cycleMoment D / (m : Int), ?_⟩
          have hmom0 : cycleMoment (fun _ : Fin m => (0 : Int)) = 0 := by
            simp only [cycleMoment]
            rw [finSum_congr (fun _ => Int.mul_zero _), finSum_zero]
          have hdiv' := Int.mul_ediv_add_emod (cycleMoment D) (m : Int)
          rw [hmom0, hneg_mom]
          omega
        refine ⟨0, 0, ?_, ?_, by omega⟩
        · refine ⟨?_, not_rankAtLeast_of_gt_deg hm0 D 1 (by omega) (by omega)⟩
          intro E hE hEdeg
          have hE0 : ∀ i, E i = 0 := finSum_eq_zero_of_nonneg hE hEdeg
          refine ⟨fun _ => 0, fun _ => Int.le_refl 0, ?_⟩
          have heq : (fun i => D i - E i) = D := funext (fun i => by rw [hE0 i]; omega)
          rw [heq]
          exact hlinD
        · refine ⟨?_, not_rankAtLeast_of_gt_deg hm0 (fun i => -D i) 1 (by omega) (by omega)⟩
          intro E hE hEdeg
          have hE0 : ∀ i, E i = 0 := finSum_eq_zero_of_nonneg hE hEdeg
          refine ⟨fun _ => 0, fun _ => Int.le_refl 0, ?_⟩
          have heq : (fun i => -D i - E i) = (fun i => -D i) :=
            funext (fun i => by rw [hE0 i]; omega)
          rw [heq]
          exact hlinNegD
      · have hndiv2 : cycleMoment (fun i => -D i) % (m : Int) ≠ 0 := by
          rw [hneg_mom]
          intro hmod
          have hdiv1 := Int.mul_ediv_add_emod (-cycleMoment D) (m : Int)
          rw [hmod] at hdiv1
          have hmul : cycleMoment D = (m : Int) * (-((-cycleMoment D) / (m : Int))) := by
            rw [Int.mul_neg]
            omega
          rw [hmul, Int.mul_emod_right] at hdiv
          exact hdiv rfl
        refine ⟨-1, -1, ?_, ?_, by omega⟩
        · refine ⟨rankAtLeast_neg_one hm0 D, ?_⟩
          have h0 : (-1 : Int) + 1 = 0 := by omega
          rw [h0]
          intro hr
          have hzeroE : divDeg (fun _ : Fin m => (0 : Int)) = 0 := finSum_zero
          obtain ⟨D', hD'eff, heq⟩ := hr (fun _ => 0) (fun _ => Int.le_refl 0) hzeroE
          have hsub : (fun i => D i - (0 : Int)) = D := funext (fun i => by omega)
          rw [hsub] at heq
          exact not_eff_of_deg_zero_nondiv hm0 D hzero hdiv ⟨D', hD'eff, heq⟩
        · refine ⟨rankAtLeast_neg_one hm0 _, ?_⟩
          have h0 : (-1 : Int) + 1 = 0 := by omega
          rw [h0]
          intro hr
          have hzeroE : divDeg (fun _ : Fin m => (0 : Int)) = 0 := finSum_zero
          obtain ⟨D', hD'eff, heq⟩ := hr (fun _ => 0) (fun _ => Int.le_refl 0) hzeroE
          have hsub : (fun i => -D i - (0 : Int)) = (fun i => -D i) := funext (fun i => by omega)
          rw [hsub] at heq
          exact not_eff_of_deg_zero_nondiv hm0 (fun i => -D i) hzero2 hndiv2 ⟨D', hD'eff, heq⟩

end OMA.P_mo_225703

theorem OMA.solution : type_of% @OMA.S_mo_225703.main := by
  refine ⟨?_, ?_⟩
  · intro V E K F hdec G v₀ hconn L
    exact OMA.P_mo_225703.part1_thm V E K F hdec G v₀ hconn L
  · intro m hm
    let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm
    refine ⟨?_, ?_, ?_⟩
    · intro f
      exact ⟨OMA.P_mo_225703.divDeg_laplacian hm0 f,
        ⟨f ⟨m - 1, Nat.sub_lt hm0 (by decide : 0 < 1)⟩ - f ⟨0, hm0⟩,
          OMA.P_mo_225703.cycleMoment_laplacian hm0 f⟩,
        OMA.P_mo_225703.cycleLaplacian_eq_zero_iff hm0 f⟩
    · intro D₁ D₂
      exact OMA.P_mo_225703.cycleLinEq_iff hm0 D₁ D₂
    · intro D
      exact OMA.P_mo_225703.part2_rr hm D
