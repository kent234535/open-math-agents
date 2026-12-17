/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_314567

/-!
# Proof of Explicit Perverse Cohomology of Convolution on `Gr_{PGL₂}` (`mo-314567`)

Direct algebraic proof of the main theorem:
1. The inner spherical Hecke sum `∑_{i=0}^{a/2} h_{a-2i, b}^c(q)` telescopes by 2-step induction
   on `a` to a unified closed form `innerVal q a b c`; summing over `b - 2j` by 2-step induction
   on `b` matches `∑_{k=0}^{min(a,b)} q^k icTraceCoeff (a + b - 2k) c`.
2. Both sides of the Satake character product formula reduce via `intSum_interval` to explicit
   interval cardinalities that agree identically.
3. Linear independence of `{satakeChar c}` follows by induction on the top degree `N`, evaluating
   at the highest weight `n = N`.
-/

namespace OMA.S_mo_314567

private theorem intSum_zero_fun (n : Nat) : intSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intSum, ih]

private theorem intSum_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun i => f i + g i) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih]
    omega

private theorem intSum_comm (f : Nat → Nat → Int) (m n : Nat) :
    intSum (fun i => intSum (fun j => f i j) n) m =
    intSum (fun j => intSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [intSum]
    exact (intSum_zero_fun n).symm
  | succ m ih =>
    simp only [intSum]
    rw [ih, ← intSum_add]

private theorem intSum_succ_shift (f : Nat → Int) (n : Nat) :
    intSum f (n + 1) = f 0 + intSum (fun i => f (i + 1)) n := by
  induction n with
  | zero =>
    simp only [intSum]
    omega
  | succ n ih =>
    simp only [intSum] at ih ⊢
    omega

private theorem intSum_cutoff (f : Nat → Int) (m n : Nat) (h : m ≤ n) :
    intSum (fun k => if k < m then f k else 0) n = intSum f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · simp only [intSum]
      have hlt : ¬(n < m) := by omega
      simp only [hlt, ↓reduceIte, Int.add_zero]
      exact ih hmn
    · have hm : m = n + 1 := by omega
      subst hm
      apply intSum_congr
      intro i hi
      simp [hi]

private theorem intSum_interval (L R m : Nat) (hLR : L ≤ R + 1) :
    intSum (fun i => if L ≤ i ∧ i ≤ R then (1 : Int) else 0) m =
    (min m (R + 1) : Int) - (min m L : Int) := by
  induction m with
  | zero => simp only [intSum]; omega
  | succ m ih =>
    simp only [intSum, ih]
    split <;> omega

private def innerSum (q : Int) (a b c : Nat) : Int :=
  intSum (fun i => heckeStratumMul q (a - 2 * i) b c) (a / 2 + 1)

private def innerVal (q : Int) (a b c : Nat) : Int :=
  if (a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c then 0
  else if a < b + c then q ^ ((a + b - c) / 2)
  else if b = 0 then 1
  else q ^ b + q ^ (b - 1)

private theorem innerSum_step (q : Int) (a b c : Nat) :
    innerSum q (a + 2) b c = heckeStratumMul q (a + 2) b c + innerSum q a b c := by
  unfold innerSum
  have hdiv : (a + 2) / 2 + 1 = (a / 2 + 1) + 1 := by omega
  rw [hdiv, intSum_succ_shift]
  have h0 : a + 2 - 2 * 0 = a + 2 := by omega
  rw [h0]
  congr 1
  apply intSum_congr
  intro i _
  have hi : a + 2 - 2 * (i + 1) = a - 2 * i := by omega
  rw [hi]

private theorem innerSum_zero (q : Int) (b c : Nat) :
    innerSum q 0 b c = innerVal q 0 b c := by
  unfold innerSum innerVal heckeStratumMul
  simp only [Nat.zero_div, Nat.zero_add, intSum, Int.zero_add, Nat.mul_zero, Nat.sub_zero,
    ↓reduceIte]
  by_cases hcb : c = b
  · subst hcb
    have h1 : ¬((c + c) % 2 ≠ 0 ∨ c > c ∨ c > c) := by omega
    rw [if_pos rfl, if_neg h1]
    by_cases hc0 : c = 0
    · subst hc0
      simp
    · have h2 : 0 < c + c := by omega
      have h3 : (c - c) / 2 = 0 := by omega
      rw [if_pos h2, h3, Int.pow_zero]
  · have h1 : (b + c) % 2 ≠ 0 ∨ c > b ∨ b > c := by omega
    rw [if_neg hcb, if_pos h1]

private theorem innerSum_one (q : Int) (b c : Nat) :
    innerSum q 1 b c = innerVal q 1 b c := by
  have h0 : innerSum q 1 b c = heckeStratumMul q 1 b c := by
    unfold innerSum
    have hdiv : (1 : Nat) / 2 + 1 = 1 := rfl
    rw [hdiv]
    simp [intSum]
  rw [h0]
  unfold innerVal heckeStratumMul
  simp only [show (1 : Nat) ≠ 0 from by omega, ↓reduceIte]
  by_cases hb0 : b = 0
  · subst hb0
    by_cases hc1 : c = 1
    · subst hc1
      simp
    · have h1 : (1 + 0 + c) % 2 ≠ 0 ∨ c > 1 + 0 ∨ 0 > 1 + c := by omega
      simp only [hc1, h1, ↓reduceIte]
  · simp only [hb0, ↓reduceIte]
    by_cases hbad : (1 + b + c) % 2 ≠ 0 ∨ c > 1 + b ∨ b > 1 + c
    · have hbad' : c > 1 + b ∨ 1 > b + c ∨ b > 1 + c ∨ (1 + b + c) % 2 ≠ 0 := by omega
      simp only [hbad, hbad', ↓reduceIte]
    · have hbad' : ¬(c > 1 + b ∨ 1 > b + c ∨ b > 1 + c ∨ (1 + b + c) % 2 ≠ 0) := by omega
      simp only [hbad, hbad', ↓reduceIte]
      by_cases hcb : c = b + 1
      · subst hcb
        have hk : (1 + b - (b + 1)) / 2 = 0 := by omega
        have hlt : 1 < b + (b + 1) := by omega
        simp only [hk, hlt, ↓reduceIte, Int.pow_zero]
      · have hk : (1 + b - c) / 2 = 1 := by omega
        simp only [hk, show (1 : Nat) ≠ 0 from by omega, ↓reduceIte]
        by_cases hc0 : c = 0
        · have hb1 : b = 1 := by omega
          subst hb1 hc0
          simp only [↓reduceIte, Nat.sub_self, Int.pow_zero, Int.mul_one,
            show ¬((1 : Nat) < 1 + 0) from by omega, Int.pow_one]
        · have hmin : (1 : Nat) = min 1 b := by omega
          have hlt : 1 < b + c := by omega
          rw [if_neg hc0, if_pos hmin, if_pos hlt]

private theorem mul_sub_one_add (q x : Int) : (q - 1) * x + x = x * q := by
  rw [Int.sub_mul, Int.one_mul, Int.sub_add_cancel, Int.mul_comm]

private theorem mul_add_one_eq (q x : Int) : (q + 1) * x = x * q + x := by
  rw [Int.add_mul, Int.one_mul, Int.mul_comm]

private theorem nat_two_step_ind {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (hstep : ∀ n, P n → P (n + 2)) : ∀ n, P n := by
  have hpair : ∀ n, P n ∧ P (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hstep n ih.1⟩
  exact fun n => (hpair n).1

private theorem innerSum_eq (q : Int) (a b c : Nat) :
    innerSum q a b c = innerVal q a b c := by
  revert a
  refine nat_two_step_ind (innerSum_zero q b c) (innerSum_one q b c) (fun a ih => by
      rw [innerSum_step, ih]
      by_cases hbad2 : (a + 2 + b + c) % 2 ≠ 0 ∨ c > a + 2 + b ∨ b > a + 2 + c
      · have hbad0 : (a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c := by omega
        have hh : heckeStratumMul q (a + 2) b c = 0 := by
          unfold heckeStratumMul
          have ha2 : a + 2 ≠ 0 := by omega
          simp only [ha2, ↓reduceIte]
          by_cases hb0 : b = 0
          · subst hb0
            have hne : c ≠ a + 2 := by omega
            simp [hne]
          · have hcond : c > a + 2 + b ∨ a + 2 > b + c ∨ b > a + 2 + c ∨
                (a + 2 + b + c) % 2 ≠ 0 := by omega
            rw [if_neg hb0, if_pos hcond]
        simp only [hh, Int.zero_add, innerVal, hbad2, hbad0, ↓reduceIte]
      · by_cases hb0 : b = 0
        · subst hb0
          have hc : c ≤ a + 2 ∧ (a + 2 + c) % 2 = 0 := by omega
          by_cases hca : c = a + 2
          · subst hca
            unfold heckeStratumMul innerVal
            have hbad0 : (a + 0 + (a + 2)) % 2 ≠ 0 ∨ a + 2 > a + 0 ∨ 0 > a + (a + 2) := by omega
            have hlt2 : ¬(a + 2 < 0 + (a + 2)) := by omega
            simp only [show a + 2 ≠ 0 from by omega, ↓reduceIte, hbad2, hbad0, hlt2, Int.add_zero]
          · have hca' : c ≤ a := by omega
            unfold heckeStratumMul innerVal
            have hbad0 : ¬((a + 0 + c) % 2 ≠ 0 ∨ c > a + 0 ∨ 0 > a + c) := by omega
            have hlt2 : ¬(a + 2 < 0 + c) := by omega
            have hlt0 : ¬(a < 0 + c) := by omega
            simp only [show a + 2 ≠ 0 from by omega, hca, hbad2, hbad0, hlt2, hlt0, ↓reduceIte,
              Int.zero_add]
        · by_cases ha_gt : a + 2 > b + c
          · have hge0 : ¬(a < b + c) := by omega
            have hge2 : ¬(a + 2 < b + c) := by omega
            have hbad0 : ¬((a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c) := by omega
            have hh : heckeStratumMul q (a + 2) b c = 0 := by
              unfold heckeStratumMul
              have ha2 : a + 2 ≠ 0 := by omega
              have hcond : c > a + 2 + b ∨ a + 2 > b + c ∨ b > a + 2 + c ∨
                  (a + 2 + b + c) % 2 ≠ 0 := Or.inr (Or.inl ha_gt)
              simp only [ha2, hb0, hcond, ↓reduceIte]
            simp only [hh, Int.zero_add, innerVal, hbad2, hbad0, hge0, hge2, hb0, ↓reduceIte]
          · have hcond2 : ¬(c > a + 2 + b ∨ a + 2 > b + c ∨ b > a + 2 + c ∨
                (a + 2 + b + c) % 2 ≠ 0) := by omega
            unfold heckeStratumMul
            have ha2 : a + 2 ≠ 0 := by omega
            simp only [ha2, hb0, hcond2, ↓reduceIte]
            by_cases hk0 : (a + 2 + b - c) / 2 = 0
            · have hc : c = a + 2 + b := by omega
              have hbad0 : (a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c := by omega
              have hlt2 : a + 2 < b + c := by omega
              simp only [hk0, ↓reduceIte, innerVal, hbad0, hbad2, hlt2, Int.add_zero, Int.pow_zero]
            · simp only [hk0, ↓reduceIte]
              by_cases hc0 : c = 0
              · subst hc0
                have hab : b = a + 2 := by omega
                have hk : (a + 2 + b - 0) / 2 = b := by omega
                have hbad0 : (a + b + 0) % 2 ≠ 0 ∨ 0 > a + b ∨ b > a + 0 := by omega
                have hge2 : ¬(a + 2 < b + 0) := by omega
                simp only [↓reduceIte, hk, innerVal, hbad0, hbad2, hge2, hb0, Int.add_zero]
                rw [mul_add_one_eq]
                have hpow : q ^ b = q ^ (b - 1) * q := by
                  rw [← Int.pow_succ]
                  congr 1
                  omega
                rw [hpow]
              · simp only [hc0, ↓reduceIte]
                by_cases hkmin : (a + 2 + b - c) / 2 = min (a + 2) b
                · simp only [hkmin, ↓reduceIte]
                  by_cases hlt2 : a + 2 < b + c
                  · have hba : b = a + 2 + c := by omega
                    have hbad0 : (a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c := by omega
                    simp only [innerVal, hbad0, hbad2, hlt2, ↓reduceIte, Int.add_zero, hkmin]
                  · have habc : a + 2 = b + c := by omega
                    have hmin_eq : min (a + 2) b = b := by omega
                    have hbad0 : ¬((a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c) := by omega
                    have hlt0 : a < b + c := by omega
                    have hk0_val : (a + b - c) / 2 = b - 1 := by omega
                    simp only [innerVal, hbad0, hbad2, hlt2, hlt0, hb0, ↓reduceIte, hmin_eq, hk0_val]
                · simp only [hkmin, ↓reduceIte]
                  have hlt2 : a + 2 < b + c := by omega
                  have hbad0 : ¬((a + b + c) % 2 ≠ 0 ∨ c > a + b ∨ b > a + c) := by omega
                  have hlt0 : a < b + c := by omega
                  have hk_rel : (a + 2 + b - c) / 2 - 1 = (a + b - c) / 2 := by omega
                  have hk_succ : (a + 2 + b - c) / 2 = (a + b - c) / 2 + 1 := by omega
                  simp only [innerVal, hbad0, hbad2, hlt2, hlt0, ↓reduceIte, hk_rel]
                  rw [mul_sub_one_add, hk_succ, Int.pow_succ])

private def targetVal (q : Int) (a b c : Nat) : Int :=
  if (a + b + c) % 2 ≠ 0 ∨ c > a + b then 0
  else intSum (fun k => q ^ k) (min (min a b) ((a + b - c) / 2) + 1)

private theorem outerSum_eq_targetVal (q : Int) (a b c : Nat) :
    intSum (fun j => innerVal q a (b - 2 * j) c) (b / 2 + 1) = targetVal q a b c := by
  revert b
  refine nat_two_step_ind ?_ ?_ ?_
  ·
      simp only [Nat.zero_div, intSum, Int.zero_add, Nat.mul_zero, Nat.sub_zero]
      unfold innerVal targetVal
      by_cases hbad : (a + 0 + c) % 2 ≠ 0 ∨ c > a + 0
      · have hbad' : (a + 0 + c) % 2 ≠ 0 ∨ c > a + 0 ∨ 0 > a + c := by omega
        rw [if_pos hbad', if_pos hbad]
      · have hbad' : ¬((a + 0 + c) % 2 ≠ 0 ∨ c > a + 0 ∨ 0 > a + c) := by omega
        have hge : ¬(a < 0 + c) := by omega
        have hmin : min (min a 0) ((a + 0 - c) / 2) = 0 := by omega
        rw [if_neg hbad', if_neg hge, if_pos rfl, if_neg hbad, hmin]
        simp [intSum]
  ·
      have hdiv1 : (1 : Nat) / 2 + 1 = 1 := rfl
      rw [hdiv1]
      simp only [intSum, Int.zero_add, Nat.mul_zero, Nat.sub_zero]
      unfold innerVal targetVal
      by_cases hbad : (a + 1 + c) % 2 ≠ 0 ∨ c > a + 1
      · have hbad' : (a + 1 + c) % 2 ≠ 0 ∨ c > a + 1 ∨ 1 > a + c := by omega
        rw [if_pos hbad', if_pos hbad]
      · have hbad' : ¬((a + 1 + c) % 2 ≠ 0 ∨ c > a + 1 ∨ 1 > a + c) := by omega
        rw [if_neg hbad', if_neg hbad]
        by_cases hlt : a < 1 + c
        · have hk : (a + 1 - c) / 2 = 0 := by omega
          have hmin : min (min a 1) ((a + 1 - c) / 2) = 0 := by omega
          rw [if_pos hlt, hmin, hk]
          simp [intSum]
        · have hmin : min (min a 1) ((a + 1 - c) / 2) = 1 := by omega
          rw [if_neg hlt, if_neg (show (1 : Nat) ≠ 0 from by omega), hmin]
          simp only [intSum, Int.zero_add, Int.pow_zero, Int.pow_one, Nat.sub_self]
          omega
  ·
      intro b ih
      have hdiv : (b + 2) / 2 + 1 = (b / 2 + 1) + 1 := by omega
      rw [hdiv, intSum_succ_shift]
      have hshift :
          intSum (fun i => innerVal q a (b + 2 - 2 * (i + 1)) c) (b / 2 + 1) =
          intSum (fun j => innerVal q a (b - 2 * j) c) (b / 2 + 1) := by
        apply intSum_congr
        intro i _
        have hi : b + 2 - 2 * (i + 1) = b - 2 * i := by omega
        rw [hi]
      rw [Nat.mul_zero, Nat.sub_zero, hshift, ih]
      by_cases hbad2 : (a + (b + 2) + c) % 2 ≠ 0 ∨ c > a + (b + 2)
      · have hbad0 : (a + b + c) % 2 ≠ 0 ∨ c > a + b := by omega
        have hbad_in : (a + (b + 2) + c) % 2 ≠ 0 ∨ c > a + (b + 2) ∨ b + 2 > a + c := by omega
        simp only [innerVal, targetVal, hbad2, hbad0, hbad_in, ↓reduceIte, Int.zero_add]
      · by_cases hc_hi : c > a + b
        · have hc_eq : c = a + b + 2 := by omega
          have hbad0 : (a + b + c) % 2 ≠ 0 ∨ c > a + b := Or.inr hc_hi
          have hbad_in : ¬((a + (b + 2) + c) % 2 ≠ 0 ∨ c > a + (b + 2) ∨ b + 2 > a + c) := by omega
          have hlt : a < b + 2 + c := by omega
          have hk : (a + (b + 2) - c) / 2 = 0 := by omega
          have hmin : min (min a (b + 2)) ((a + (b + 2) - c) / 2) = 0 := by omega
          unfold innerVal targetVal
          rw [if_neg hbad_in, if_pos hlt, if_pos hbad0, if_neg hbad2, hmin, hk]
          simp [intSum]
        · have hbad0 : ¬((a + b + c) % 2 ≠ 0 ∨ c > a + b) := by omega
          simp only [targetVal, hbad2, hbad0, ↓reduceIte]
          by_cases hb_hi : b + 2 > a + c
          · have hbad_in : (a + (b + 2) + c) % 2 ≠ 0 ∨ c > a + (b + 2) ∨ b + 2 > a + c :=
              Or.inr (Or.inr hb_hi)
            have hmin_eq : min (min a (b + 2)) ((a + (b + 2) - c) / 2) =
                min (min a b) ((a + b - c) / 2) := by omega
            unfold innerVal
            rw [if_pos hbad_in, hmin_eq, Int.zero_add]
          · have hbad_in : ¬((a + (b + 2) + c) % 2 ≠ 0 ∨ c > a + (b + 2) ∨ b + 2 > a + c) := by
              omega
            simp only [innerVal, hbad_in, ↓reduceIte]
            by_cases hlt : a < b + 2 + c
            · simp only [hlt, ↓reduceIte]
              have hM2 : min (min a (b + 2)) ((a + (b + 2) - c) / 2) =
                  (a + (b + 2) - c) / 2 := by omega
              have hM1 : min (min a b) ((a + b - c) / 2) + 1 =
                  (a + (b + 2) - c) / 2 := by omega
              rw [hM2, ← hM1]
              simp only [intSum]
              omega
            · have hM2 : min (min a (b + 2)) ((a + (b + 2) - c) / 2) = b + 2 := by omega
              have hM1 : min (min a b) ((a + b - c) / 2) = b := by omega
              simp only [hlt, show b + 2 ≠ 0 from by omega, ↓reduceIte, hM2, hM1,
                show b + 2 - 1 = b + 1 from by omega]
              simp only [intSum]
              omega

private theorem rhs_eq_targetVal (q : Int) (a b c : Nat) :
    intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1) =
    targetVal q a b c := by
  unfold targetVal
  by_cases hbad : (a + b + c) % 2 ≠ 0 ∨ c > a + b
  · simp only [hbad, ↓reduceIte]
    rw [intSum_congr (g := fun _ => 0) (fun k hk => by
      unfold icTraceCoeff
      have hcond : ¬(c ≤ a + b - 2 * k ∧ (a + b - 2 * k + c) % 2 = 0) := by omega
      simp [hcond])]
    exact intSum_zero_fun _
  · simp only [hbad, ↓reduceIte]
    have hle : min (min a b) ((a + b - c) / 2) + 1 ≤ min a b + 1 := by omega
    rw [← intSum_cutoff (fun k => q ^ k) _ (min a b + 1) hle]
    apply intSum_congr
    intro k hk
    unfold icTraceCoeff
    by_cases hlt : k < min (min a b) ((a + b - c) / 2) + 1
    · have hcond : c ≤ a + b - 2 * k ∧ (a + b - 2 * k + c) % 2 = 0 := by omega
      rw [if_pos hcond, if_pos hlt, Int.mul_one]
    · have hcond : ¬(c ≤ a + b - 2 * k ∧ (a + b - 2 * k + c) % 2 = 0) := by omega
      rw [if_neg hcond, if_neg hlt, Int.mul_zero]

private theorem icBallConv_eq (q : Int) (a b c : Nat) :
    icBallConv q a b c =
    intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1) := by
  unfold icBallConv
  rw [intSum_comm]
  have h1 :
      intSum (fun j => intSum (fun i => heckeStratumMul q (a - 2 * i) (b - 2 * j) c) (a / 2 + 1))
        (b / 2 + 1) =
      intSum (fun j => innerVal q a (b - 2 * j) c) (b / 2 + 1) := by
    apply intSum_congr
    intro j _
    exact innerSum_eq q a (b - 2 * j) c
  rw [h1, outerSum_eq_targetVal, rhs_eq_targetVal]

private theorem satakeCharMul_eq (a b : Nat) (n : Int) :
    satakeCharMul a b n =
    intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) := by
  unfold satakeCharMul
  by_cases hbad : (n + (a : Int) + (b : Int)) % 2 ≠ 0 ∨
      n < -((a + b : Nat) : Int) ∨ n > ((a + b : Nat) : Int)
  · have hlhs :
        intSum (fun j => satakeChar b (n - (2 * (j : Int) - (a : Int)))) (a + 1) = 0 := by
      rw [intSum_congr (g := fun _ => 0) (fun j hj => by
        unfold satakeChar
        have hcond : ¬(-(b : Int) ≤ n - (2 * (j : Int) - (a : Int)) ∧
            n - (2 * (j : Int) - (a : Int)) ≤ (b : Int) ∧
            (n - (2 * (j : Int) - (a : Int)) + (b : Int)) % 2 = 0) := by omega
        simp [hcond])]
      exact intSum_zero_fun _
    have hrhs : intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) = 0 := by
      rw [intSum_congr (g := fun _ => 0) (fun k hk => by
        unfold satakeChar
        have hcond : ¬(-((a + b - 2 * k : Nat) : Int) ≤ n ∧
            n ≤ ((a + b - 2 * k : Nat) : Int) ∧
            (n + ((a + b - 2 * k : Nat) : Int)) % 2 = 0) := by omega
        simp [hcond])]
      exact intSum_zero_fun _
    rw [hlhs, hrhs]
  · let L : Nat := ((n + (a : Int) - (b : Int)) / 2).toNat
    let R : Nat := ((n + (a : Int) + (b : Int)) / 2).toNat
    let K : Nat := (((a + b : Nat) - (if 0 ≤ n then n else -n)) / 2).toNat
    have hLR : L ≤ R + 1 := by omega
    have hlhs :
        intSum (fun j => satakeChar b (n - (2 * (j : Int) - (a : Int)))) (a + 1) =
        intSum (fun j => if L ≤ j ∧ j ≤ R then (1 : Int) else 0) (a + 1) := by
      apply intSum_congr
      intro j _
      unfold satakeChar
      have hiff : (-(b : Int) ≤ n - (2 * (j : Int) - (a : Int)) ∧
          n - (2 * (j : Int) - (a : Int)) ≤ (b : Int) ∧
          (n - (2 * (j : Int) - (a : Int)) + (b : Int)) % 2 = 0) ↔ (L ≤ j ∧ j ≤ R) := by omega
      simp [hiff]
    have hrhs :
        intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) =
        intSum (fun k => if 0 ≤ k ∧ k ≤ K then (1 : Int) else 0) (min a b + 1) := by
      apply intSum_congr
      intro k hk
      unfold satakeChar
      have hiff : (-((a + b - 2 * k : Nat) : Int) ≤ n ∧
          n ≤ ((a + b - 2 * k : Nat) : Int) ∧
          (n + ((a + b - 2 * k : Nat) : Int)) % 2 = 0) ↔ (0 ≤ k ∧ k ≤ K) := by
        dsimp only [K]
        split <;> omega
      simp [hiff]
    rw [hlhs, hrhs, intSum_interval L R (a + 1) hLR, intSum_interval 0 K (min a b + 1) (by omega)]
    dsimp only [L, R, K]
    split <;> omega

private theorem satakeChar_linear_indep :
    ∀ (N : Nat) (m₁ m₂ : Nat → Int),
      (∀ n : Int,
        intSum (fun c => m₁ c * satakeChar c n) (N + 1) =
        intSum (fun c => m₂ c * satakeChar c n) (N + 1)) →
      ∀ c : Nat, c ≤ N → m₁ c = m₂ c := by
  intro N
  induction N with
  | zero =>
    intro m₁ m₂ h c hc
    have hc0 : c = 0 := by omega
    subst hc0
    have h0 := h 0
    simp [intSum, satakeChar] at h0
    exact h0
  | succ N ih =>
    intro m₁ m₂ h c hc
    have htop : m₁ (N + 1) = m₂ (N + 1) := by
      have hn :
          intSum (fun k => m₁ k * satakeChar k ((N + 1 : Nat) : Int)) (N + 1) +
            m₁ (N + 1) * satakeChar (N + 1) ((N + 1 : Nat) : Int) =
          intSum (fun k => m₂ k * satakeChar k ((N + 1 : Nat) : Int)) (N + 1) +
            m₂ (N + 1) * satakeChar (N + 1) ((N + 1 : Nat) : Int) := h ((N + 1 : Nat) : Int)
      have hz1 : intSum (fun k => m₁ k * satakeChar k ((N + 1 : Nat) : Int)) (N + 1) = 0 := by
        rw [intSum_congr (g := fun _ => 0) (fun k hk => by
          unfold satakeChar
          have hcond : ¬(-(k : Int) ≤ ((N + 1 : Nat) : Int) ∧
              ((N + 1 : Nat) : Int) ≤ (k : Int) ∧
              (((N + 1 : Nat) : Int) + (k : Int)) % 2 = 0) := by omega
          simp only [hcond, ↓reduceIte, Int.mul_zero])]
        exact intSum_zero_fun _
      have hz2 : intSum (fun k => m₂ k * satakeChar k ((N + 1 : Nat) : Int)) (N + 1) = 0 := by
        rw [intSum_congr (g := fun _ => 0) (fun k hk => by
          unfold satakeChar
          have hcond : ¬(-(k : Int) ≤ ((N + 1 : Nat) : Int) ∧
              ((N + 1 : Nat) : Int) ≤ (k : Int) ∧
              (((N + 1 : Nat) : Int) + (k : Int)) % 2 = 0) := by omega
          simp only [hcond, ↓reduceIte, Int.mul_zero])]
        exact intSum_zero_fun _
      have h1 : satakeChar (N + 1) ((N + 1 : Nat) : Int) = 1 := by
        unfold satakeChar
        have hcond : -((N + 1 : Nat) : Int) ≤ ((N + 1 : Nat) : Int) ∧
            ((N + 1 : Nat) : Int) ≤ ((N + 1 : Nat) : Int) ∧
            (((N + 1 : Nat) : Int) + ((N + 1 : Nat) : Int)) % 2 = 0 := by omega
        rw [if_pos hcond]
      rw [hz1, hz2, h1] at hn
      omega
    by_cases hceq : c = N + 1
    · subst hceq
      exact htop
    · apply ih m₁ m₂
      · intro n
        have hn :
            intSum (fun k => m₁ k * satakeChar k n) (N + 1) + m₁ (N + 1) * satakeChar (N + 1) n =
            intSum (fun k => m₂ k * satakeChar k n) (N + 1) + m₂ (N + 1) * satakeChar (N + 1) n :=
          h n
        rw [htop] at hn
        omega
      · omega

end OMA.S_mo_314567

theorem OMA.solution : type_of% @OMA.S_mo_314567.main :=
  ⟨OMA.S_mo_314567.icBallConv_eq, OMA.S_mo_314567.satakeCharMul_eq,
    OMA.S_mo_314567.satakeChar_linear_indep⟩
