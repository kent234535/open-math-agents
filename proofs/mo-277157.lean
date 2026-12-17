/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_277157

open OMA.S_mo_277157

namespace OMA.S_mo_277157.Proof

/-! ### Part 1: Real Lefschetz Fixed-Point Bound & Parity Congruence -/

private theorem part1_lefschetz (N : Nat) (bPlus bMinus : Nat → Nat) :
    let L := altSumInt N (fun k => (bPlus k : Int) - (bMinus k : Int))
    let chiC := altSumInt N (fun k => (bPlus k : Int) + (bMinus k : Int))
    let totalB := (sumNat N (fun k => bPlus k + bMinus k) : Int)
    (-totalB ≤ L ∧ L ≤ totalB) ∧ (2 : Int) ∣ (L - chiC) := by
  induction N with
  | zero =>
    dsimp only [altSumInt, sumNat]
    refine ⟨⟨by omega, by omega⟩, ⟨-(bMinus 0 : Int), by omega⟩⟩
  | succ n ih =>
    dsimp only [altSumInt, sumNat] at ih ⊢
    rcases ih with ⟨⟨hlo, hhi⟩, ⟨q, hq⟩⟩
    split
    · refine ⟨⟨by omega, by omega⟩, ⟨q - (bMinus (n + 1) : Int), by omega⟩⟩
    · refine ⟨⟨by omega, by omega⟩, ⟨q + (bMinus (n + 1) : Int), by omega⟩⟩

/-! ### Basic `F_2^d` Vector Space Algebra & `countVec` Machinery -/

private theorem vecAdd_zero_left {d : Nat} (v : Vec d) : vecAdd (vecZero d) v = v := by
  funext i; simp [vecAdd, vecZero]

private theorem vecAdd_zero_right {d : Nat} (v : Vec d) : vecAdd v (vecZero d) = v := by
  funext i; simp [vecAdd, vecZero]

private theorem vecAdd_self {d : Nat} (v : Vec d) : vecAdd v v = vecZero d := by
  funext i; simp [vecAdd, vecZero]

private theorem vecAdd_comm {d : Nat} (u v : Vec d) : vecAdd u v = vecAdd v u := by
  funext i; simp [vecAdd, Bool.xor_comm]

private theorem vecAdd_assoc {d : Nat} (u v w : Vec d) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; simp [vecAdd]

private theorem vecAdd_eq_zero_iff {d : Nat} (u v : Vec d) :
    vecAdd u v = vecZero d ↔ u = v := by
  constructor
  · intro h
    calc
      u = vecAdd u (vecZero d) := (vecAdd_zero_right u).symm
      _ = vecAdd u (vecAdd v v) := by rw [vecAdd_self]
      _ = vecAdd (vecAdd u v) v := (vecAdd_assoc u v v).symm
      _ = vecAdd (vecZero d) v := by rw [h]
      _ = v := vecAdd_zero_left v
  · intro h; rw [h, vecAdd_self]

private theorem linear_zero {d e : Nat} {f : Vec d → Vec e} (hf : IsF2Linear f) :
    f (vecZero d) = vecZero e := by
  have h := hf (vecZero d) (vecZero d)
  rw [vecAdd_self, vecAdd_self] at h
  exact h

private theorem vecCons_eta {d : Nat} (v : Vec (d + 1)) :
    vecCons (v ⟨0, Nat.zero_lt_succ d⟩) (fun i : Fin d => v i.succ) = v := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ m => rfl

private theorem vecAdd_cons {d : Nat} (a b : Bool) (u v : Vec d) :
    vecAdd (vecCons a u) (vecCons b v) = vecCons (xor a b) (vecAdd u v) := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ m => rfl

private theorem vecZero_succ (d : Nat) :
    vecZero (d + 1) = vecCons false (vecZero d) := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ m => rfl

private theorem vecEq_iff : ∀ {d : Nat} (u v : Vec d), vecEq u v = true ↔ u = v
  | 0, u, v => by
    simp only [vecEq, true_iff]
    funext i
    exact Fin.elim0 i
  | d + 1, u, v => by
    simp only [vecEq, Bool.and_eq_true, beq_iff_eq, vecEq_iff]
    constructor
    · rintro ⟨h0, htail⟩
      funext ⟨k, hk⟩
      cases k with
      | zero => exact h0
      | succ m => exact congrFun htail ⟨m, Nat.lt_of_succ_lt_succ hk⟩
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

private theorem vecEq_self {d : Nat} (v : Vec d) : vecEq v v = true :=
  (vecEq_iff v v).2 rfl

private theorem existsVec_iff : ∀ (d : Nat) (P : Vec d → Bool),
    existsVec d P = true ↔ ∃ v : Vec d, P v = true
  | 0, P => by
    simp only [existsVec]
    constructor
    · intro h; exact ⟨fun i => Fin.elim0 i, h⟩
    · rintro ⟨v, hv⟩
      have h : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rwa [← h]
  | d + 1, P => by
    simp only [existsVec, Bool.or_eq_true, existsVec_iff]
    constructor
    · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
      · exact ⟨vecCons false v, hv⟩
      · exact ⟨vecCons true v, hv⟩
    · rintro ⟨v, hv⟩
      have hv' : P (vecCons (v ⟨0, Nat.zero_lt_succ d⟩) (fun i : Fin d => v i.succ)) = true := by
        rwa [vecCons_eta]
      cases hb : v ⟨0, Nat.zero_lt_succ d⟩ with
      | false =>
        rw [hb] at hv'
        exact Or.inl ⟨fun i => v i.succ, hv'⟩
      | true =>
        rw [hb] at hv'
        exact Or.inr ⟨fun i => v i.succ, hv'⟩

private def sumVec : ∀ (d : Nat), (Vec d → Nat) → Nat
  | 0, g => g (fun i => Fin.elim0 i)
  | d + 1, g =>
    sumVec d (fun v => g (vecCons false v)) +
    sumVec d (fun v => g (vecCons true v))

private theorem sumVec_congr : ∀ (d : Nat) (g h : Vec d → Nat),
    (∀ v, g v = h v) → sumVec d g = sumVec d h
  | 0, _, _, h => h _
  | d + 1, g, h, hgh => by
    simp only [sumVec]
    rw [sumVec_congr d _ _ (fun v => hgh _), sumVec_congr d _ _ (fun v => hgh _)]

private theorem sumVec_add : ∀ (d : Nat) (g h : Vec d → Nat),
    sumVec d (fun v => g v + h v) = sumVec d g + sumVec d h
  | 0, _, _ => rfl
  | d + 1, g, h => by
    simp only [sumVec, sumVec_add]
    omega

private theorem sumVec_swap : ∀ (d e : Nat) (F : Vec d → Vec e → Nat),
    sumVec d (fun u => sumVec e (fun y => F u y)) =
    sumVec e (fun y => sumVec d (fun u => F u y))
  | 0, _, _ => rfl
  | d + 1, e, F => by
    simp only [sumVec]
    rw [sumVec_swap d e (fun u y => F (vecCons false u) y),
        sumVec_swap d e (fun u y => F (vecCons true u) y),
        ← sumVec_add]

private theorem countVec_eq_sumVec : ∀ (d : Nat) (P : Vec d → Bool),
    countVec d P = sumVec d (fun v => if P v then 1 else 0)
  | 0, _ => rfl
  | d + 1, P => by
    simp only [countVec, sumVec, countVec_eq_sumVec]

private theorem sumVec_const_mul : ∀ (e : Nat) (Q : Vec e → Bool) (c : Nat),
    sumVec e (fun y => if Q y then c else 0) = c * countVec e Q
  | 0, Q, c => by
    simp only [sumVec, countVec]
    cases Q (fun i => Fin.elim0 i) <;> simp
  | e + 1, Q, c => by
    simp only [sumVec, countVec, sumVec_const_mul, Nat.mul_add]

private theorem countVec_congr : ∀ (d : Nat) (P Q : Vec d → Bool),
    (∀ v, P v = Q v) → countVec d P = countVec d Q
  | 0, _, _, h => by simp only [countVec, h]
  | d + 1, P, Q, h => by
    simp only [countVec]
    rw [countVec_congr d _ _ (fun v => h _), countVec_congr d _ _ (fun v => h _)]

private theorem countVec_mono : ∀ (d : Nat) (P Q : Vec d → Bool),
    (∀ v, P v = true → Q v = true) → countVec d P ≤ countVec d Q
  | 0, P, Q, h => by
    simp only [countVec]
    cases hP : P (fun i => Fin.elim0 i)
    · simp
    · rw [h _ hP]; simp
  | d + 1, P, Q, h => by
    simp only [countVec]
    have h1 := countVec_mono d (fun v => P (vecCons false v)) (fun v => Q (vecCons false v))
      (fun v hv => h _ hv)
    have h2 := countVec_mono d (fun v => P (vecCons true v)) (fun v => Q (vecCons true v))
      (fun v hv => h _ hv)
    omega

private theorem countVec_zero : ∀ (d : Nat) (P : Vec d → Bool),
    (∀ v, P v = false) → countVec d P = 0
  | 0, P, h => by simp [countVec, h]
  | d + 1, P, h => by
    simp only [countVec]
    rw [countVec_zero d _ (fun v => h _), countVec_zero d _ (fun v => h _)]

private theorem countVec_eq_one : ∀ (e : Nat) (x : Vec e),
    countVec e (fun y => vecEq x y) = 1
  | 0, _ => by simp [countVec, vecEq]
  | e + 1, x => by
    simp only [countVec]
    have h0 : ∀ b : Bool,
        countVec e (fun v => vecEq x (vecCons b v)) =
          if x ⟨0, Nat.zero_lt_succ e⟩ = b then 1 else 0 := by
      intro b
      by_cases hb : x ⟨0, Nat.zero_lt_succ e⟩ = b
      · rw [if_pos hb]
        have hcongr : countVec e (fun v => vecEq x (vecCons b v)) =
            countVec e (fun v => vecEq (fun i : Fin e => x i.succ) v) := by
          apply countVec_congr
          intro v
          change ((x ⟨0, Nat.zero_lt_succ e⟩ == b) && vecEq (fun i : Fin e => x i.succ) v) = _
          rw [hb, beq_self_eq_true, Bool.true_and]
        rw [hcongr, countVec_eq_one]
      · rw [if_neg hb]
        apply countVec_zero
        intro v
        have hneq : (x ⟨0, Nat.zero_lt_succ e⟩ == b) = false := beq_false_of_ne hb
        change ((x ⟨0, Nat.zero_lt_succ e⟩ == b) && vecEq (fun i : Fin e => x i.succ) v) = false
        rw [hneq, Bool.false_and]
    rw [h0 false, h0 true]
    cases x ⟨0, Nat.zero_lt_succ e⟩ <;> simp

private theorem countVec_translate : ∀ (d : Nat) (P : Vec d → Bool) (a : Vec d),
    countVec d (fun v => P (vecAdd v a)) = countVec d P
  | 0, P, a => by
    simp only [countVec]
    have h : vecAdd (fun i => Fin.elim0 i) a = (fun i => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    simp only [h]
  | d + 1, P, a => by
    simp only [countVec]
    let a0 := a ⟨0, Nat.zero_lt_succ d⟩
    let atail : Vec d := fun i => a i.succ
    have ha : a = vecCons a0 atail := (vecCons_eta a).symm
    have hstep : ∀ b : Bool,
        countVec d (fun v => P (vecAdd (vecCons b v) a)) =
        countVec d (fun v => P (vecCons (xor b a0) v)) := by
      intro b
      have hcongr : countVec d (fun v => P (vecAdd (vecCons b v) a)) =
          countVec d (fun v => P (vecCons (xor b a0) (vecAdd v atail))) := by
        apply countVec_congr
        intro v
        congr 1
        rw [ha, vecAdd_cons]
      rw [hcongr]
      exact countVec_translate d (fun v => P (vecCons (xor b a0) v)) atail
    rw [hstep false, hstep true]
    cases a0
    · simp
    · simp [Nat.add_comm]

/-! ### Subspace Predicates, Power-of-2 Cardinality & Generalized Rank–Nullity -/

private def IsSubspace {d : Nat} (W : Vec d → Bool) : Prop :=
  W (vecZero d) = true ∧ ∀ u v, W u = true → W v = true → W (vecAdd u v) = true

private theorem subspace_inter {d : Nat} {W1 W2 : Vec d → Bool}
    (h1 : IsSubspace W1) (h2 : IsSubspace W2) :
    IsSubspace (fun v => W1 v && W2 v) := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  intro u v hu hv
  simp only [Bool.and_eq_true] at hu hv ⊢
  exact ⟨h1.2 u v hu.1 hv.1, h2.2 u v hu.2 hv.2⟩

private theorem subspace_ker {d e : Nat} {W : Vec d → Bool} {f : Vec d → Vec e}
    (hW : IsSubspace W) (hf : IsF2Linear f) :
    IsSubspace (fun u => W u && vecEq (f u) (vecZero e)) := by
  refine ⟨by simp [hW.1, linear_zero hf, vecEq_self], ?_⟩
  intro u v hu hv
  simp only [Bool.and_eq_true, vecEq_iff] at hu hv ⊢
  exact ⟨hW.2 u v hu.1 hv.1, by rw [hf u v, hu.2, hv.2, vecAdd_self]⟩

private theorem subspace_im {d e : Nat} {W : Vec d → Bool} {f : Vec d → Vec e}
    (hW : IsSubspace W) (hf : IsF2Linear f) :
    IsSubspace (fun y => existsVec d (fun u => W u && vecEq (f u) y)) := by
  refine ⟨?_, ?_⟩
  · rw [existsVec_iff]
    exact ⟨vecZero d, by simp [hW.1, linear_zero hf, vecEq_self]⟩
  · intro y1 y2 hy1 hy2
    rw [existsVec_iff] at hy1 hy2 ⊢
    rcases hy1 with ⟨u1, hu1⟩
    rcases hy2 with ⟨u2, hu2⟩
    simp only [Bool.and_eq_true, vecEq_iff] at hu1 hu2
    refine ⟨vecAdd u1 u2, ?_⟩
    simp only [Bool.and_eq_true, vecEq_iff]
    exact ⟨hW.2 u1 u2 hu1.1 hu2.1, by rw [hf u1 u2, hu1.2, hu2.2]⟩

private theorem subspace_count_pow2 : ∀ (d : Nat) (W : Vec d → Bool),
    IsSubspace W → ∃ k : Nat, countVec d W = 2 ^ k
  | 0, W, hW => by
    refine ⟨0, ?_⟩
    simp only [countVec]
    have h0 : (fun i => Fin.elim0 i) = vecZero 0 := by funext i; exact Fin.elim0 i
    rw [h0, hW.1]
    rfl
  | d + 1, W, hW => by
    let W0 : Vec d → Bool := fun v => W (vecCons false v)
    let W1 : Vec d → Bool := fun v => W (vecCons true v)
    have hW0 : IsSubspace W0 := by
      refine ⟨?_, ?_⟩
      · change W (vecCons false (vecZero d)) = true
        rw [← vecZero_succ]
        exact hW.1
      · intro u v hu hv
        change W (vecCons false (vecAdd u v)) = true
        have hadd : vecCons false (vecAdd u v) = vecAdd (vecCons false u) (vecCons false v) := by
          rw [vecAdd_cons]; rfl
        rw [hadd]
        exact hW.2 _ _ hu hv
    rcases subspace_count_pow2 d W0 hW0 with ⟨k, hk⟩
    simp only [countVec]
    cases hex : existsVec d W1 with
    | false =>
      have hz : countVec d W1 = 0 := by
        apply countVec_zero
        intro v
        cases hv : W1 v with
        | false => rfl
        | true =>
          have : existsVec d W1 = true := (existsVec_iff d W1).2 ⟨v, hv⟩
          rw [hex] at this
          contradiction
      exact ⟨k, by rw [hk, hz]; simp⟩
    | true =>
      rcases (existsVec_iff d W1).1 hex with ⟨a, ha⟩
      have hW1 : countVec d W1 = countVec d W0 := by
        have hcongr : countVec d W1 = countVec d (fun v => W0 (vecAdd v a)) := by
          apply countVec_congr
          intro v
          cases hv : W1 v with
          | true =>
            have hsum : W (vecAdd (vecCons true v) (vecCons true a)) = true :=
              hW.2 _ _ hv ha
            rw [vecAdd_cons] at hsum
            simpa [W0] using hsum.symm
          | false =>
            cases hw : W0 (vecAdd v a) with
            | false => rfl
            | true =>
              have hsum : W (vecAdd (vecCons false (vecAdd v a)) (vecCons true a)) = true :=
                hW.2 _ _ hw ha
              rw [vecAdd_cons, vecAdd_assoc, vecAdd_self, vecAdd_zero_right] at hsum
              change W1 v = true at hsum
              rw [hv] at hsum
              contradiction
        rw [hcongr, countVec_translate]
      exact ⟨k + 1, by rw [hW1, hk, Nat.pow_succ]; omega⟩

private theorem rank_nullity_count {d e : Nat} {W : Vec d → Bool} {f : Vec d → Vec e}
    (hW : IsSubspace W) (hf : IsF2Linear f) :
    countVec d (fun u => W u && vecEq (f u) (vecZero e)) *
      countVec e (fun y => existsVec d (fun u => W u && vecEq (f u) y)) =
    countVec d W := by
  let kerN := countVec d (fun u => W u && vecEq (f u) (vecZero e))
  have hfiber : ∀ y : Vec e,
      countVec d (fun u => W u && vecEq (f u) y) =
        if existsVec d (fun u => W u && vecEq (f u) y) then kerN else 0 := by
    intro y
    cases hex : existsVec d (fun u => W u && vecEq (f u) y) with
    | false =>
      rw [if_neg (by simp)]
      apply countVec_zero
      intro u
      cases hu : (W u && vecEq (f u) y) with
      | false => rfl
      | true =>
        have : existsVec d (fun u => W u && vecEq (f u) y) = true :=
          (existsVec_iff d _).2 ⟨u, hu⟩
        rw [hex] at this
        contradiction
    | true =>
      rw [if_pos rfl]
      rcases (existsVec_iff d _).1 hex with ⟨u0, hu0⟩
      simp only [Bool.and_eq_true, vecEq_iff] at hu0
      have hcongr : countVec d (fun u => W u && vecEq (f u) y) =
          countVec d (fun u => W (vecAdd u u0) && vecEq (f (vecAdd u u0)) (vecZero e)) := by
        apply countVec_congr
        intro u
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, vecEq_iff]
        constructor
        · rintro ⟨hWu, hfu⟩
          refine ⟨hW.2 u u0 hWu hu0.1, ?_⟩
          rw [hf u u0, hfu, hu0.2, vecAdd_self]
        · rintro ⟨hWsum, hfsum⟩
          have hWu : W u = true := by
            have := hW.2 (vecAdd u u0) u0 hWsum hu0.1
            rwa [vecAdd_assoc, vecAdd_self, vecAdd_zero_right] at this
          refine ⟨hWu, ?_⟩
          rw [hf u u0, hu0.2] at hfsum
          exact (vecAdd_eq_zero_iff (f u) y).1 hfsum
      rw [hcongr]
      exact countVec_translate d (fun u => W u && vecEq (f u) (vecZero e)) u0
  calc
    kerN * countVec e (fun y => existsVec d (fun u => W u && vecEq (f u) y))
        = sumVec e (fun y => if existsVec d (fun u => W u && vecEq (f u) y) then kerN else 0) :=
          (sumVec_const_mul e _ kerN).symm
    _ = sumVec e (fun y => countVec d (fun u => W u && vecEq (f u) y)) := by
          apply sumVec_congr; intro y; exact (hfiber y).symm
    _ = sumVec e (fun y => sumVec d (fun u => if W u && vecEq (f u) y then 1 else 0)) := by
          apply sumVec_congr; intro y; exact countVec_eq_sumVec d _
    _ = sumVec d (fun u => sumVec e (fun y => if W u && vecEq (f u) y then 1 else 0)) :=
          (sumVec_swap d e _).symm
    _ = sumVec d (fun u => if W u then 1 else 0) := by
          apply sumVec_congr
          intro u
          cases hWu : W u with
          | false =>
            have h0 : sumVec e (fun _ => 0) = 0 := by
              have := sumVec_const_mul e (fun _ => false) 1
              simpa [countVec_zero] using this
            simpa using h0
          | true =>
            simpa [← countVec_eq_sumVec] using countVec_eq_one e (f u)
    _ = countVec d W := (countVec_eq_sumVec d W).symm

private theorem log2Nat_pow2 : ∀ k : Nat, log2Nat (2 ^ k) = k
  | 0 => by simp [log2Nat]
  | k + 1 => by
    have hpos : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k + 1) = m + 2 := ⟨2 ^ (k + 1) - 2, by omega⟩
    rw [hm, log2Nat, ← hm]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, log2Nat_pow2 k]
    omega

private theorem pow2_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun hlt => by
      have hba : b + 1 ≤ a := by omega
      have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hba
      have h2 : 2 ^ b < 2 ^ (b + 1) := by
        have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      omega
  · exact Nat.pow_le_pow_right (by omega)

private theorem log2Nat_mono_subspace {d : Nat} {W1 W2 : Vec d → Bool}
    (h1 : IsSubspace W1) (h2 : IsSubspace W2)
    (hsub : ∀ v, W1 v = true → W2 v = true) :
    log2Nat (countVec d W1) ≤ log2Nat (countVec d W2) := by
  rcases subspace_count_pow2 d W1 h1 with ⟨a, ha⟩
  rcases subspace_count_pow2 d W2 h2 with ⟨b, hb⟩
  have hle : countVec d W1 ≤ countVec d W2 := countVec_mono d W1 W2 hsub
  rw [ha, hb] at hle ⊢
  rw [log2Nat_pow2, log2Nat_pow2]
  exact pow2_le_iff.1 hle

private theorem log2Nat_rank_nullity {d e : Nat} {W : Vec d → Bool} {f : Vec d → Vec e}
    (hW : IsSubspace W) (hf : IsF2Linear f) :
    log2Nat (countVec d (fun u => W u && vecEq (f u) (vecZero e))) +
      log2Nat (countVec e (fun y => existsVec d (fun u => W u && vecEq (f u) y))) =
    log2Nat (countVec d W) := by
  rcases subspace_count_pow2 d _ (subspace_ker hW hf) with ⟨a, ha⟩
  rcases subspace_count_pow2 e _ (subspace_im hW hf) with ⟨b, hb⟩
  have hrn := rank_nullity_count hW hf
  rw [ha, hb, ← Nat.pow_add] at hrn
  rw [ha, hb, ← hrn, log2Nat_pow2, log2Nat_pow2, log2Nat_pow2]

/-! ### Involution `invMap`, Transfer Map `rho`, and Fixed Subcomplex `isFixedVec` -/

private def rho (f p : Nat) (v : Vec (f + p + p)) : Vec (f + p + p) :=
  vecAdd v (invMap f p v)

private def isImRho (f p : Nat) (v : Vec (f + p + p)) : Bool :=
  existsVec (f + p + p) (fun u => vecEq (rho f p u) v)

private def projF (f p : Nat) (v : Vec (f + p + p)) : Vec (f + p + p) :=
  fun i => if i.1 < f then v i else false

private theorem invMap_lin (f p : Nat) : IsF2Linear (invMap f p) := by
  intro u v
  funext i
  dsimp only [invMap, vecAdd]
  split
  · rfl
  · split <;> rfl

private theorem invMap_invol (f p : Nat) (v : Vec (f + p + p)) :
    invMap f p (invMap f p v) = v := by
  funext ⟨k, hk⟩
  dsimp only [invMap]
  split
  · simp
  · next h1 =>
    split
    · next h2 =>
      have h3 : ¬(k + p < f) := by omega
      have h4 : ¬(k + p < f + p) := by omega
      simp only [h3, h4, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · next h2 =>
      have h3 : ¬(k - p < f) := by omega
      have h4 : k - p < f + p := by omega
      simp only [h3, h4, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega

private theorem rho_lin (f p : Nat) : IsF2Linear (rho f p) := by
  intro u v
  dsimp only [rho]
  rw [invMap_lin f p u v]
  funext i
  simp [vecAdd, Bool.xor_left_comm]

private theorem projF_lin (f p : Nat) : IsF2Linear (projF f p) := by
  intro u v
  funext i
  dsimp only [projF, vecAdd]
  split <;> simp

private theorem isFixedVec_go_iff (f p : Nat) (v : Vec (f + p + p)) :
    ∀ (k : Nat) (hk : k ≤ f + p + p),
      isFixedVec.go f p v k hk = true ↔
        ∀ i : Fin (f + p + p), i.1 < k → f ≤ i.1 → v i = false
  | 0, _ => by
    simp only [isFixedVec.go, true_iff]
    intro i hi
    omega
  | k + 1, hk => by
    simp only [isFixedVec.go, Bool.and_eq_true, isFixedVec_go_iff]
    constructor
    · rintro ⟨hhead, htail⟩ ⟨j, hj⟩ hjk hfj
      by_cases hjeq : j = k
      · subst hjeq
        have hnotlt : ¬(j < f) := by omega
        rw [if_neg hnotlt] at hhead
        simpa using hhead
      · exact htail ⟨j, hj⟩ (by dsimp only at hjk ⊢; omega) hfj
    · intro hall
      refine ⟨?_, fun i hi hfi => hall i (by omega) hfi⟩
      by_cases hkf : k < f
      · rw [if_pos hkf]
      · rw [if_neg hkf]
        have := hall ⟨k, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        simp [this]

private theorem isFixedVec_iff (f p : Nat) (v : Vec (f + p + p)) :
    isFixedVec f p v = true ↔ ∀ i : Fin (f + p + p), f ≤ i.1 → v i = false := by
  rw [isFixedVec, isFixedVec_go_iff]
  exact ⟨fun h i hfi => h i i.2 hfi, fun h i _ hfi => h i hfi⟩

private theorem subspace_fixed (f p : Nat) : IsSubspace (isFixedVec f p) := by
  refine ⟨?_, ?_⟩
  · rw [isFixedVec_iff]; intro i _; rfl
  · intro u v hu hv
    rw [isFixedVec_iff] at hu hv ⊢
    intro i hfi
    simp [vecAdd, hu i hfi, hv i hfi]

private theorem subspace_imRho (f p : Nat) : IsSubspace (isImRho f p) := by
  have hall : IsSubspace (fun _ : Vec (f + p + p) => true) := ⟨rfl, fun _ _ _ _ => rfl⟩
  have him := subspace_im hall (rho_lin f p)
  refine ⟨?_, ?_⟩
  · simpa [isImRho] using him.1
  · intro u v hu hv
    simpa [isImRho] using him.2 u v (by simpa [isImRho] using hu) (by simpa [isImRho] using hv)

private theorem isImRho_iff (f p : Nat) (v : Vec (f + p + p)) :
    isImRho f p v = true ↔
      (∀ i : Fin (f + p + p), i.1 < f → v i = false) ∧ invMap f p v = v := by
  rw [isImRho, existsVec_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [vecEq_iff] at hu
    subst hu
    refine ⟨?_, ?_⟩
    · intro i hi
      simp [rho, vecAdd, invMap, hi]
    · dsimp only [rho]
      rw [invMap_lin, invMap_invol, vecAdd_comm]
  · rintro ⟨hzero, hinv⟩
    let u : Vec (f + p + p) := fun i => if i.1 < f + p then v i else false
    refine ⟨u, ?_⟩
    rw [vecEq_iff]
    funext ⟨k, hk⟩
    dsimp only [rho, vecAdd, invMap]
    by_cases h1 : k < f
    · have h2 : k < f + p := by omega
      simp [u, h1, h2, hzero ⟨k, hk⟩ h1]
    · by_cases h2 : k < f + p
      · have h3 : ¬(k + p < f + p) := by omega
        simp [u, h1, h2, h3]
      · have h3 : k - p < f + p := by omega
        have h4 : invMap f p v ⟨k, hk⟩ = v ⟨k, hk⟩ := congrFun hinv ⟨k, hk⟩
        dsimp only [invMap] at h4
        rw [dif_neg h1, dif_neg h2] at h4
        simp [u, h1, h2, h3, h4]

private theorem fixed_inter_imRho_zero (f p : Nat) (v : Vec (f + p + p))
    (hF : isFixedVec f p v = true) (hI : isImRho f p v = true) :
    v = vecZero (f + p + p) := by
  rw [isFixedVec_iff] at hF
  rw [isImRho_iff] at hI
  funext i
  by_cases hi : i.1 < f
  · exact hI.1 i hi
  · exact hF i (by omega)

private theorem projF_isFixed (f p : Nat) (v : Vec (f + p + p)) :
    isFixedVec f p (projF f p v) = true := by
  rw [isFixedVec_iff]
  intro i hfi
  dsimp only [projF]
  rw [if_neg (by omega)]

private theorem projF_of_fixed (f p : Nat) (v : Vec (f + p + p))
    (hF : isFixedVec f p v = true) : projF f p v = v := by
  rw [isFixedVec_iff] at hF
  funext i
  dsimp only [projF]
  split
  · rfl
  · next h => exact (hF i (by omega)).symm

private theorem rho_of_fixed (f p : Nat) (v : Vec (f + p + p))
    (hF : isFixedVec f p v = true) : rho f p v = vecZero (f + p + p) := by
  rw [rho, vecAdd_eq_zero_iff]
  rw [isFixedVec_iff] at hF
  funext ⟨k, hk⟩
  dsimp only [invMap]
  split
  · rfl
  · next h1 =>
    split
    · next h2 => rw [hF ⟨k, hk⟩ (by dsimp only; omega), hF ⟨k + p, by omega⟩ (by dsimp only; omega)]
    · next h2 => rw [hF ⟨k, hk⟩ (by dsimp only; omega), hF ⟨k - p, by omega⟩ (by dsimp only; omega)]

private theorem rho_of_imRho (f p : Nat) (v : Vec (f + p + p))
    (hI : isImRho f p v = true) : rho f p v = vecZero (f + p + p) := by
  rw [isImRho_iff] at hI
  rw [rho, hI.2, vecAdd_self]

private theorem add_projF_isImRho (f p : Nat) (v : Vec (f + p + p))
    (hker : rho f p v = vecZero (f + p + p)) :
    isImRho f p (vecAdd v (projF f p v)) = true := by
  rw [rho, vecAdd_eq_zero_iff] at hker
  rw [isImRho_iff]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp [vecAdd, projF, hi]
  · rw [invMap_lin]
    have hpf : invMap f p (projF f p v) = projF f p v := by
      have h := rho_of_fixed f p (projF f p v) (projF_isFixed f p v)
      rw [rho, vecAdd_eq_zero_iff] at h
      exact h.symm
    rw [← hker, hpf]

/-! ### Part 2: Smith–Thom Inequality & Mod-2 Congruences -/

private theorem subspace_cycle {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    IsSubspace (isCycle C k) := by
  cases k with
  | zero => exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | succ k =>
    have h := subspace_ker (W := fun _ => true) ⟨rfl, fun _ _ _ _ => rfl⟩ (C.bdry_lin k)
    refine ⟨by simpa [isCycle] using h.1, fun u v hu hv => ?_⟩
    simpa [isCycle] using h.2 u v (by simpa [isCycle] using hu) (by simpa [isCycle] using hv)

private theorem bdry_comm_rho {N : Nat} (C : Z2ChainComplex N) (k : Nat)
    (w : Vec (C.fDim (k + 1) + C.pDim (k + 1) + C.pDim (k + 1))) :
    C.bdry k (rho (C.fDim (k + 1)) (C.pDim (k + 1)) w) =
      rho (C.fDim k) (C.pDim k) (C.bdry k w) := by
  dsimp only [rho]
  rw [C.bdry_lin k, C.bdry_equiv k]

private theorem bdry_imRho {N : Nat} (C : Z2ChainComplex N) (k : Nat)
    (w : Vec (totalDim C (k + 1)))
    (hw : isImRho (C.fDim (k + 1)) (C.pDim (k + 1)) w = true) :
    isImRho (C.fDim k) (C.pDim k) (C.bdry k w) = true := by
  rw [isImRho, existsVec_iff] at hw ⊢
  rcases hw with ⟨u, hu⟩
  rw [vecEq_iff] at hu
  subst hu
  refine ⟨C.bdry k u, ?_⟩
  rw [vecEq_iff, bdry_comm_rho]

private theorem rho_cycle {N : Nat} (C : Z2ChainComplex N) (k : Nat)
    (v : Vec (totalDim C k)) (hv : isCycle C k v = true) :
    isCycle C k (rho (C.fDim k) (C.pDim k) v) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [isCycle, vecEq_iff] at hv ⊢
    rw [bdry_comm_rho, hv, linear_zero (rho_lin _ _)]

private theorem isCycle_projF {N : Nat} (C : Z2ChainComplex N) (k : Nat)
    (v : Vec (totalDim C k))
    (hker : rho (C.fDim k) (C.pDim k) v = vecZero _)
    (hcyc : isCycle C k v = true) :
    isCycle C k (projF (C.fDim k) (C.pDim k) v) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [isCycle, vecEq_iff] at hcyc ⊢
    let a := projF (C.fDim (k + 1)) (C.pDim (k + 1)) v
    let b := vecAdd v a
    have hv : v = vecAdd a b := by
      dsimp only [b]
      rw [vecAdd_comm v a, ← vecAdd_assoc, vecAdd_self, vecAdd_zero_left]
    have hba : C.bdry k a = C.bdry k b := by
      rw [← vecAdd_eq_zero_iff, ← C.bdry_lin k, ← hv, hcyc]
    have hF : isFixedVec (C.fDim k) (C.pDim k) (C.bdry k a) = true :=
      C.bdry_fixed k a (projF_isFixed _ _ v)
    have hI : isImRho (C.fDim k) (C.pDim k) (C.bdry k a) = true := by
      rw [hba]
      exact bdry_imRho C k b (add_projF_isImRho _ _ v hker)
    exact fixed_inter_imRho_zero _ _ _ hF hI

private def isImRhoBoundary {N : Nat} (C : Z2ChainComplex N) (k : Nat)
    (v : Vec (totalDim C k)) : Bool :=
  existsVec (totalDim C (k + 1)) (fun w =>
    isImRho (C.fDim (k + 1)) (C.pDim (k + 1)) w && vecEq (C.bdry k w) v)

private def isRhoCycle {N : Nat} (C : Z2ChainComplex N) (k : Nat)
    (v : Vec (totalDim C k)) : Bool :=
  existsVec (totalDim C k) (fun w =>
    isCycle C k w && vecEq (rho (C.fDim k) (C.pDim k) w) v)

private def zC {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (isCycle C k))

private def bC {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (isBoundary C k))

private def zF {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (fun v => isFixedVec (C.fDim k) (C.pDim k) v && isCycle C k v))

private def bF {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (isFixedBoundary C k))

private def zI {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (fun v => isImRho (C.fDim k) (C.pDim k) v && isCycle C k v))

private def bI {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (isImRhoBoundary C k))

private def rDim {N : Nat} (C : Z2ChainComplex N) (k : Nat) : Nat :=
  log2Nat (countVec (totalDim C k) (isRhoCycle C k))

private theorem subspace_boundary {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    IsSubspace (isBoundary C k) := by
  have him := subspace_im (W := fun _ => true) ⟨rfl, fun _ _ _ _ => rfl⟩ (C.bdry_lin k)
  refine ⟨by simpa [isBoundary] using him.1, fun u v hu hv => ?_⟩
  simpa [isBoundary] using him.2 u v (by simpa [isBoundary] using hu) (by simpa [isBoundary] using hv)

private theorem subspace_fixedBoundary {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    IsSubspace (isFixedBoundary C k) :=
  subspace_im (subspace_fixed _ _) (C.bdry_lin k)

private theorem subspace_imRhoBoundary {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    IsSubspace (isImRhoBoundary C k) :=
  subspace_im (subspace_imRho _ _) (C.bdry_lin k)

private theorem subspace_rhoCycle {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    IsSubspace (isRhoCycle C k) :=
  subspace_im (subspace_cycle C k) (rho_lin _ _)

private theorem bC_le_zC {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    bC C k ≤ zC C k := by
  apply log2Nat_mono_subspace (subspace_boundary C k) (subspace_cycle C k)
  intro v hv
  rw [isBoundary, existsVec_iff] at hv
  rcases hv with ⟨w, hw⟩
  rw [vecEq_iff] at hw
  subst hw
  cases k with
  | zero => rfl
  | succ k => simp [isCycle, C.bdry_sq, vecEq_self]

private theorem bF_le_zF {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    bF C k ≤ zF C k := by
  apply log2Nat_mono_subspace (subspace_fixedBoundary C k)
    (subspace_inter (subspace_fixed _ _) (subspace_cycle C k))
  intro v hv
  rw [isFixedBoundary, existsVec_iff] at hv
  rcases hv with ⟨w, hw⟩
  simp only [Bool.and_eq_true, vecEq_iff] at hw
  rcases hw with ⟨hwF, hweq⟩
  subst hweq
  simp only [Bool.and_eq_true]
  refine ⟨C.bdry_fixed k w hwF, ?_⟩
  cases k with
  | zero => rfl
  | succ k => simp [isCycle, C.bdry_sq, vecEq_self]

private theorem bI_le_rDim {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    bI C k ≤ rDim C k := by
  apply log2Nat_mono_subspace (subspace_imRhoBoundary C k) (subspace_rhoCycle C k)
  intro v hv
  rw [isImRhoBoundary, existsVec_iff] at hv
  rcases hv with ⟨w, hw⟩
  simp only [Bool.and_eq_true, vecEq_iff] at hw
  rcases hw with ⟨hwI, hweq⟩
  subst hweq
  rw [isImRho, existsVec_iff] at hwI
  rcases hwI with ⟨u, hu⟩
  rw [vecEq_iff] at hu
  subst hu
  rw [isRhoCycle, existsVec_iff]
  refine ⟨C.bdry k u, ?_⟩
  simp only [Bool.and_eq_true, vecEq_iff]
  refine ⟨?_, (bdry_comm_rho C k u).symm⟩
  cases k with
  | zero => rfl
  | succ k => simp [isCycle, C.bdry_sq, vecEq_self]

private theorem rDim_le_zI {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    rDim C k ≤ zI C k := by
  apply log2Nat_mono_subspace (subspace_rhoCycle C k)
    (subspace_inter (subspace_imRho _ _) (subspace_cycle C k))
  intro v hv
  rw [isRhoCycle, existsVec_iff] at hv
  rcases hv with ⟨w, hw⟩
  simp only [Bool.and_eq_true, vecEq_iff] at hw
  rcases hw with ⟨hwc, hweq⟩
  subst hweq
  simp only [Bool.and_eq_true]
  refine ⟨?_, rho_cycle C k w hwc⟩
  rw [isImRho, existsVec_iff]
  exact ⟨w, vecEq_self _⟩

private theorem zC_eq {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    zC C k = zF C k + zI C k + rDim C k := by
  have h1 := log2Nat_rank_nullity (subspace_cycle C k) (rho_lin (C.fDim k) (C.pDim k))
  let W := fun u => isCycle C k u && vecEq (rho (C.fDim k) (C.pDim k) u) (vecZero _)
  have hW : IsSubspace W := subspace_ker (subspace_cycle C k) (rho_lin _ _)
  have h2 := log2Nat_rank_nullity hW (projF_lin (C.fDim k) (C.pDim k))
  have hker : countVec (totalDim C k) (fun u => W u && vecEq (projF (C.fDim k) (C.pDim k) u) (vecZero _)) =
      countVec (totalDim C k) (fun v => isImRho (C.fDim k) (C.pDim k) v && isCycle C k v) := by
    apply countVec_congr
    intro u
    dsimp only [totalDim] at u
    apply Bool.eq_iff_iff.2
    simp only [W, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨⟨hcyc, hrho⟩, hpf⟩
      have hI := add_projF_isImRho _ _ u hrho
      rw [hpf, vecAdd_zero_right] at hI
      exact ⟨hI, hcyc⟩
    · rintro ⟨hI, hcyc⟩
      refine ⟨⟨hcyc, rho_of_imRho _ _ u hI⟩, ?_⟩
      rw [isImRho_iff] at hI
      funext i
      dsimp only [projF, vecZero]
      split
      · next hi => exact hI.1 i hi
      · rfl
  have him : countVec (totalDim C k) (fun y => existsVec (totalDim C k)
        (fun u => W u && vecEq (projF (C.fDim k) (C.pDim k) u) y)) =
      countVec (totalDim C k) (fun v => isFixedVec (C.fDim k) (C.pDim k) v && isCycle C k v) := by
    apply countVec_congr
    intro y
    apply Bool.eq_iff_iff.2
    simp only [W, existsVec_iff, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨u, ⟨hcyc, hrho⟩, hy⟩
      subst hy
      exact ⟨projF_isFixed _ _ u, isCycle_projF C k u hrho hcyc⟩
    · rintro ⟨hF, hcyc⟩
      exact ⟨y, ⟨hcyc, rho_of_fixed _ _ y hF⟩, projF_of_fixed _ _ y hF⟩
  dsimp only [totalDim] at h2 hker him
  rw [hker, him] at h2
  change zI C k + zF C k = log2Nat (countVec (totalDim C k) W) at h2
  change log2Nat (countVec (totalDim C k) W) + rDim C k = zC C k at h1
  omega

private theorem bC_eq {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    bC C k + rDim C (k + 1) = bF C k + 2 * bI C k + zI C (k + 1) := by
  -- Step 1: Rank-nullity of rho_k on B_C k
  have hrn1 := log2Nat_rank_nullity (subspace_boundary C k) (rho_lin (C.fDim k) (C.pDim k))
  have him1 : countVec (C.fDim k + C.pDim k + C.pDim k) (fun y => existsVec (totalDim C k)
        (fun u => isBoundary C k u && vecEq (rho (C.fDim k) (C.pDim k) u) y)) =
      countVec (C.fDim k + C.pDim k + C.pDim k) (isImRhoBoundary C k) := by
    apply countVec_congr
    intro y
    apply Bool.eq_iff_iff.2
    simp only [isBoundary, isImRhoBoundary, isImRho, totalDim, existsVec_iff, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨u, ⟨w, hwu⟩, huy⟩
      subst hwu; subst huy
      refine ⟨rho _ _ w, ⟨⟨w, rfl⟩, bdry_comm_rho C k w⟩⟩
    · rintro ⟨w, ⟨u, huw⟩, hwy⟩
      subst huw; subst hwy
      exact ⟨C.bdry k u, ⟨u, rfl⟩, (bdry_comm_rho C k u).symm⟩
  rw [him1] at hrn1
  -- Step 2: P_{k+1} = {w | isCycle (k+1) (rho w)} = {w | rho_k (bdry k w) = 0}
  let P : Vec (totalDim C (k + 1)) → Bool :=
    fun w => vecEq (rho (C.fDim k) (C.pDim k) (C.bdry k w)) (vecZero _)
  have hP : IsSubspace P := by
    refine ⟨?_, ?_⟩
    · simp only [P, vecEq_iff]
      change rho (C.fDim k) (C.pDim k) (C.bdry k (vecZero _)) = vecZero _
      rw [linear_zero (C.bdry_lin k), linear_zero (rho_lin _ _)]
    · intro u v hu hv
      dsimp only [totalDim] at u v
      simp only [P, vecEq_iff] at hu hv ⊢
      change rho (C.fDim k) (C.pDim k) (C.bdry k (vecAdd u v)) = vecZero _
      rw [C.bdry_lin k, rho_lin, hu, hv, vecAdd_self]
  -- Rank-nullity of bdry_k on P
  have hrn2 := log2Nat_rank_nullity hP (C.bdry_lin k)
  have hker2 : countVec (totalDim C (k + 1)) (fun w => P w && vecEq (C.bdry k w) (vecZero _)) =
      countVec (totalDim C (k + 1)) (isCycle C (k + 1)) := by
    apply countVec_congr
    intro w
    apply Bool.eq_iff_iff.2
    simp only [P, isCycle, Bool.and_eq_true, vecEq_iff]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by rw [h, linear_zero (rho_lin _ _)], h⟩
  have him2 : countVec (C.fDim k + C.pDim k + C.pDim k) (fun y => existsVec (totalDim C (k + 1))
        (fun w => P w && vecEq (C.bdry k w) y)) =
      countVec (C.fDim k + C.pDim k + C.pDim k) (fun u => isBoundary C k u && vecEq (rho (C.fDim k) (C.pDim k) u) (vecZero _)) := by
    apply countVec_congr
    intro y
    apply Bool.eq_iff_iff.2
    simp only [P, isBoundary, totalDim, existsVec_iff, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨w, hPw, hwy⟩
      subst hwy
      exact ⟨⟨w, rfl⟩, hPw⟩
    · rintro ⟨⟨w, hwy⟩, hry⟩
      subst hwy
      exact ⟨w, hry, rfl⟩
  rw [hker2, him2] at hrn2
  -- Step 3: Rank-nullity of rho_{k+1} on P
  have hrn3 := log2Nat_rank_nullity hP (rho_lin (C.fDim (k + 1)) (C.pDim (k + 1)))
  have hker3 : countVec (totalDim C (k + 1)) (fun w => P w && vecEq (rho (C.fDim (k + 1)) (C.pDim (k + 1)) w) (vecZero _)) =
      countVec (totalDim C (k + 1)) (fun w => vecEq (rho (C.fDim (k + 1)) (C.pDim (k + 1)) w) (vecZero _)) := by
    apply countVec_congr
    intro w
    dsimp only [totalDim] at w
    apply Bool.eq_iff_iff.2
    simp only [P, Bool.and_eq_true, vecEq_iff]
    constructor
    · intro h; exact h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← bdry_comm_rho, h, linear_zero (C.bdry_lin k)]
  have him3 : countVec (C.fDim (k + 1) + C.pDim (k + 1) + C.pDim (k + 1)) (fun y => existsVec (totalDim C (k + 1))
        (fun w => P w && vecEq (rho (C.fDim (k + 1)) (C.pDim (k + 1)) w) y)) =
      countVec (C.fDim (k + 1) + C.pDim (k + 1) + C.pDim (k + 1)) (fun v => isImRho (C.fDim (k + 1)) (C.pDim (k + 1)) v && isCycle C (k + 1) v) := by
    apply countVec_congr
    intro y
    apply Bool.eq_iff_iff.2
    simp only [P, isImRho, isCycle, totalDim, existsVec_iff, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨w, hPw, hwy⟩
      subst hwy
      exact ⟨⟨w, rfl⟩, by rw [bdry_comm_rho]; exact hPw⟩
    · rintro ⟨⟨w, hwy⟩, hby⟩
      subst hwy
      exact ⟨w, by rw [← bdry_comm_rho]; exact hby, rfl⟩
  rw [hker3, him3] at hrn3
  -- Step 4: dim ker(rho_{k+1}) = dim F_{k+1} + dim I_{k+1} via projF
  let K : Vec (totalDim C (k + 1)) → Bool :=
    fun w => vecEq (rho (C.fDim (k + 1)) (C.pDim (k + 1)) w) (vecZero _)
  have hK : IsSubspace K := by
    refine ⟨?_, ?_⟩
    · simp only [K, vecEq_iff]
      change rho (C.fDim (k + 1)) (C.pDim (k + 1)) (vecZero _) = vecZero _
      exact linear_zero (rho_lin _ _)
    · intro u v hu hv
      dsimp only [totalDim] at u v
      simp only [K, vecEq_iff] at hu hv ⊢
      change rho (C.fDim (k + 1)) (C.pDim (k + 1)) (vecAdd u v) = vecZero _
      rw [rho_lin, hu, hv, vecAdd_self]
  have hrn4 := log2Nat_rank_nullity hK (projF_lin (C.fDim (k + 1)) (C.pDim (k + 1)))
  have hker4 : countVec (totalDim C (k + 1)) (fun w => K w && vecEq (projF (C.fDim (k + 1)) (C.pDim (k + 1)) w) (vecZero _)) =
      countVec (totalDim C (k + 1)) (isImRho (C.fDim (k + 1)) (C.pDim (k + 1))) := by
    apply countVec_congr
    intro w
    dsimp only [totalDim] at w
    apply Bool.eq_iff_iff.2
    simp only [K, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨hKw, hpf⟩
      have hI := add_projF_isImRho _ _ w hKw
      rwa [hpf, vecAdd_zero_right] at hI
    · intro hI
      refine ⟨rho_of_imRho _ _ w hI, ?_⟩
      rw [isImRho_iff] at hI
      funext i
      dsimp only [projF, vecZero]
      split
      · next hi => exact hI.1 i hi
      · rfl
  have him4 : countVec (C.fDim (k + 1) + C.pDim (k + 1) + C.pDim (k + 1)) (fun y => existsVec (totalDim C (k + 1))
        (fun w => K w && vecEq (projF (C.fDim (k + 1)) (C.pDim (k + 1)) w) y)) =
      countVec (C.fDim (k + 1) + C.pDim (k + 1) + C.pDim (k + 1)) (isFixedVec (C.fDim (k + 1)) (C.pDim (k + 1))) := by
    apply countVec_congr
    intro y
    apply Bool.eq_iff_iff.2
    simp only [K, totalDim, existsVec_iff, Bool.and_eq_true, vecEq_iff]
    constructor
    · rintro ⟨w, _, hwy⟩
      subst hwy
      exact projF_isFixed _ _ w
    · intro hF
      exact ⟨y, rho_of_fixed _ _ y hF, projF_of_fixed _ _ y hF⟩
  rw [hker4, him4] at hrn4
  -- Step 5: Rank-nullity of bdry_k on F_{k+1} and I_{k+1}
  have hrnF := log2Nat_rank_nullity (subspace_fixed (C.fDim (k + 1)) (C.pDim (k + 1))) (C.bdry_lin k)
  have hrnI := log2Nat_rank_nullity (subspace_imRho (C.fDim (k + 1)) (C.pDim (k + 1))) (C.bdry_lin k)
  -- Combine with zC_eq at k + 1
  have hzC1 := zC_eq C (k + 1)
  change log2Nat (countVec (totalDim C k) (fun u => isBoundary C k u && vecEq (rho (C.fDim k) (C.pDim k) u) (vecZero _))) + bI C k = bC C k at hrn1
  change zC C (k + 1) + log2Nat (countVec (totalDim C k) (fun u => isBoundary C k u && vecEq (rho (C.fDim k) (C.pDim k) u) (vecZero _))) = log2Nat (countVec (totalDim C (k + 1)) P) at hrn2
  change log2Nat (countVec (totalDim C (k + 1)) K) + zI C (k + 1) = log2Nat (countVec (totalDim C (k + 1)) P) at hrn3
  change log2Nat (countVec (totalDim C (k + 1)) (isImRho (C.fDim (k + 1)) (C.pDim (k + 1)))) +
    log2Nat (countVec (totalDim C (k + 1)) (isFixedVec (C.fDim (k + 1)) (C.pDim (k + 1)))) =
    log2Nat (countVec (totalDim C (k + 1)) K) at hrn4
  change zF C (k + 1) + bF C k = log2Nat (countVec (totalDim C (k + 1)) (isFixedVec (C.fDim (k + 1)) (C.pDim (k + 1)))) at hrnF
  change zI C (k + 1) + bI C k = log2Nat (countVec (totalDim C (k + 1)) (isImRho (C.fDim (k + 1)) (C.pDim (k + 1)))) at hrnI
  omega

private theorem degree_identity {N : Nat} (C : Z2ChainComplex N) (k : Nat) :
    bettiTotal C k + (zI C (k + 1) - rDim C (k + 1)) =
      bettiFixed C k + 2 * (rDim C k - bI C k) + (zI C k - rDim C k) := by
  have hz := zC_eq C k
  have hb := bC_eq C k
  have h1 := bC_le_zC C k
  have h2 := bF_le_zF C k
  have h3 := bI_le_rDim C k
  have h4 := rDim_le_zI C k
  have h5 := rDim_le_zI C (k + 1)
  change (zC C k - bC C k) + (zI C (k + 1) - rDim C (k + 1)) =
    (zF C k - bF C k) + 2 * (rDim C k - bI C k) + (zI C k - rDim C k)
  omega

private theorem zI_zero_eq_rDim_zero {N : Nat} (C : Z2ChainComplex N) :
    zI C 0 = rDim C 0 := by
  dsimp only [zI, rDim]
  congr 1
  apply countVec_congr
  intro v
  simp [isImRho, isRhoCycle, isCycle, totalDim]

private theorem zI_gt_zero {N : Nat} (C : Z2ChainComplex N) :
    zI C (N + 1) = 0 ∧ rDim C (N + 1) = 0 := by
  have hdim : totalDim C (N + 1) = 0 := by
    rcases C.dim_zero_gt (N + 1) (Nat.lt_succ_self N) with ⟨hf, hp⟩
    simp [totalDim, hf, hp]
  have hzero : ∀ (P : Vec (totalDim C (N + 1)) → Bool), IsSubspace P →
      log2Nat (countVec (totalDim C (N + 1)) P) = 0 := by
    intro P hP
    have hle : countVec (totalDim C (N + 1)) P ≤ countVec (totalDim C (N + 1)) (fun _ => true) :=
      countVec_mono _ _ _ (fun _ _ => rfl)
    have h1 : countVec (totalDim C (N + 1)) (fun _ => true) = 1 := by
      generalize h : totalDim C (N + 1) = d at hdim ⊢
      subst hdim
      rfl
    rcases subspace_count_pow2 _ P hP with ⟨m, hm⟩
    rw [hm, h1] at hle
    have hm0 : m = 0 := by
      have : 2 ^ m ≤ 2 ^ 0 := hle
      have := pow2_le_iff.1 this
      omega
    rw [hm, hm0]
    exact log2Nat_pow2 0
  exact ⟨hzero _ (subspace_inter (subspace_imRho _ _) (subspace_cycle C (N + 1))),
         hzero _ (subspace_rhoCycle C (N + 1))⟩

private theorem sum_telescoping {N : Nat} (C : Z2ChainComplex N) :
    ∀ m : Nat,
      sumNat m (bettiTotal C) + (zI C (m + 1) - rDim C (m + 1)) =
        sumNat m (bettiFixed C) + 2 * sumNat m (fun k => rDim C k - bI C k)
  | 0 => by
    simp only [sumNat]
    have h0 := degree_identity C 0
    have hz0 := zI_zero_eq_rDim_zero C
    omega
  | m + 1 => by
    simp only [sumNat]
    have ih := sum_telescoping C m
    have hd := degree_identity C (m + 1)
    omega

private theorem smith_thom_exact {N : Nat} (C : Z2ChainComplex N) :
    sumNat N (bettiTotal C) =
      sumNat N (bettiFixed C) + 2 * sumNat N (fun k => rDim C k - bI C k) := by
  have ht := sum_telescoping C N
  rcases zI_gt_zero C with ⟨hz, hr⟩
  rw [hz, hr] at ht
  omega

private theorem altSumInt_mod2 : ∀ (N : Nat) (f : Nat → Nat),
    (2 : Int) ∣ (altSumInt N (fun k => (f k : Int)) - (sumNat N f : Int))
  | 0, f => ⟨0, by simp [altSumInt, sumNat]⟩
  | n + 1, f => by
    rcases altSumInt_mod2 n f with ⟨q, hq⟩
    simp only [altSumInt, sumNat]
    split
    · exact ⟨q, by omega⟩
    · exact ⟨q - (f (n + 1) : Int), by omega⟩

private theorem part2_smith_thom (N : Nat) (C : Z2ChainComplex N) :
    sumNat N (bettiFixed C) ≤ sumNat N (bettiTotal C) ∧
    2 ∣ (sumNat N (bettiTotal C) - sumNat N (bettiFixed C)) ∧
    (2 : Int) ∣ (altSumInt N (fun k => (bettiTotal C k : Int)) -
      altSumInt N (fun k => (bettiFixed C k : Int))) := by
  have hex := smith_thom_exact C
  refine ⟨by omega, ⟨sumNat N (fun k => rDim C k - bI C k), by omega⟩, ?_⟩
  rcases altSumInt_mod2 N (bettiTotal C) with ⟨q1, hq1⟩
  rcases altSumInt_mod2 N (bettiFixed C) with ⟨q2, hq2⟩
  exact ⟨q1 - q2 + (sumNat N (fun k => rDim C k - bI C k) : Int), by omega⟩

/-! ### Part 3: Harnack's Inequality & Maximal Equality (`pDim = 0`) -/

private theorem part3_harnack_and_maximal :
    (∀ (g c : Nat) (C : Z2ChainComplex 2),
      sumNat 2 (bettiFixed C) = 2 * c →
      sumNat 2 (bettiTotal C) = 2 + 2 * g →
      c ≤ g + 1) ∧
    (∀ (N : Nat) (C : Z2ChainComplex N),
      (∀ k : Nat, C.pDim k = 0) →
      sumNat N (bettiFixed C) = sumNat N (bettiTotal C)) := by
  constructor
  · intro g c C hfix htot
    have hle := (part2_smith_thom 2 C).1
    omega
  · intro N C hp
    have hfixed_all : ∀ k (v : Vec (totalDim C k)),
        isFixedVec (C.fDim k) (C.pDim k) v = true := by
      intro k v
      dsimp only [totalDim] at v
      rw [isFixedVec_iff]
      intro i hfi
      have hpk := hp k
      have hi : i.1 < C.fDim k + C.pDim k + C.pDim k := i.2
      omega
    have hbetti : ∀ k, bettiFixed C k = bettiTotal C k := by
      intro k
      dsimp only [bettiFixed, bettiTotal]
      have h1 : countVec (totalDim C k) (fun v => isFixedVec (C.fDim k) (C.pDim k) v && isCycle C k v) =
          countVec (totalDim C k) (isCycle C k) := by
        apply countVec_congr
        intro v
        rw [hfixed_all k v]
        rfl
      have h2 : countVec (totalDim C k) (isFixedBoundary C k) =
          countVec (totalDim C k) (isBoundary C k) := by
        apply countVec_congr
        intro v
        dsimp only [isFixedBoundary, isBoundary]
        apply Bool.eq_iff_iff.2
        simp only [existsVec_iff, Bool.and_eq_true]
        constructor
        · rintro ⟨w, _, hw⟩; exact ⟨w, hw⟩
        · rintro ⟨w, hw⟩; exact ⟨w, hfixed_all (k + 1) w, hw⟩
      rw [h1, h2]
    have hsum : ∀ m, sumNat m (bettiFixed C) = sumNat m (bettiTotal C) := by
      intro m
      induction m with
      | zero => exact hbetti 0
      | succ m ih => simp only [sumNat, ih, hbetti]
    exact hsum N

end OMA.S_mo_277157.Proof

theorem OMA.solution : type_of% @OMA.S_mo_277157.main :=
  ⟨OMA.S_mo_277157.Proof.part1_lefschetz,
   OMA.S_mo_277157.Proof.part2_smith_thom,
   OMA.S_mo_277157.Proof.part3_harnack_and_maximal⟩
