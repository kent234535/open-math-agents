/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_239668

/-!
# Constructive Proof of `p`-adic Continued Fractions, Mahler's Dirichlet Theorem, and Padé Uniqueness (`mo-239668`)

Direct proof of the three pillars of `mo-239668`:
1. **Schneider's `p`-adic continued fractions**: determinant identity by induction on `n`,
   `p`-adic unit denominators via Bézout closure modulo `p`, and ultrametric Cauchy divisibility
   by two-step induction on `m ≥ n`.
2. **Mahler's `p`-adic Dirichlet approximation theorem**: constructive finite pigeonhole
   principle (`findVal` + induction on codomain size `M`) applied to `(u, v) ↦ (v * r - u) mod M`
   on `[0, H) × [0, H)`.
3. **`x`-adic Padé approximant uniqueness**: commutativity and associativity of Cauchy product
   `polyMulCoeff` via `intSum_rev`, `intSum_comm`, and `intSum_drop_prefix`, combined with degree
   vanishing for `k > m + n`.
-/

namespace OMA.S_mo_239668

/-! ### Part 1: Schneider's `p`-adic continued fractions -/

private theorem schneider_det (p : Int) (a : Nat → Int) (b : Nat → Nat) :
    ∀ n, schneiderP p a b (n + 1) * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b (n + 1) =
         (-1 : Int) ^ n * p ^ schneiderValSum b (n + 1) := by
  intro n
  induction n with
  | zero =>
    simp only [schneiderP, schneiderQ, schneiderValSum, Nat.zero_add, Int.pow_zero, Int.one_mul,
      Int.mul_one]
    omega
  | succ n ih =>
    simp only [schneiderP, schneiderQ, schneiderValSum]
    have hstep :
        (a (n + 2) * schneiderP p a b (n + 1) + p ^ b (n + 2) * schneiderP p a b n) *
          schneiderQ p a b (n + 1) -
        schneiderP p a b (n + 1) *
          (a (n + 2) * schneiderQ p a b (n + 1) + p ^ b (n + 2) * schneiderQ p a b n) =
        -(p ^ b (n + 2) *
          (schneiderP p a b (n + 1) * schneiderQ p a b n -
           schneiderP p a b n * schneiderQ p a b (n + 1))) := by
      have h1 :
          (a (n + 2) * schneiderP p a b (n + 1) + p ^ b (n + 2) * schneiderP p a b n) *
            schneiderQ p a b (n + 1) =
          a (n + 2) * (schneiderP p a b (n + 1) * schneiderQ p a b (n + 1)) +
            p ^ b (n + 2) * (schneiderP p a b n * schneiderQ p a b (n + 1)) := by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
      have h2 :
          schneiderP p a b (n + 1) *
            (a (n + 2) * schneiderQ p a b (n + 1) + p ^ b (n + 2) * schneiderQ p a b n) =
          a (n + 2) * (schneiderP p a b (n + 1) * schneiderQ p a b (n + 1)) +
            p ^ b (n + 2) * (schneiderP p a b (n + 1) * schneiderQ p a b n) := by
        rw [Int.mul_add, Int.mul_left_comm (schneiderP p a b (n + 1)) (a (n + 2)),
          Int.mul_left_comm (schneiderP p a b (n + 1)) (p ^ b (n + 2))]
      rw [h1, h2, Int.mul_sub]
      omega
    rw [hstep, ih]
    rw [Int.pow_succ (-1 : Int) n, Int.pow_add]
    have hneg : -(p ^ b (n + 2) * ((-1 : Int) ^ n * p ^ schneiderValSum b (n + 1))) =
        ((-1 : Int) ^ n * -1) * (p ^ schneiderValSum b (n + 1) * p ^ b (n + 2)) := by
      rw [Int.mul_neg, Int.mul_one, Int.neg_mul, ← Int.mul_assoc,
        Int.mul_comm (p ^ b (n + 2)) ((-1 : Int) ^ n), Int.mul_assoc,
        Int.mul_comm (p ^ b (n + 2)) (p ^ schneiderValSum b (n + 1))]
    exact hneg

private theorem schneider_unit_Q (p : Int) (a : Nat → Int) (b : Nat → Nat)
    (ha : ∀ k, 1 ≤ k → ∃ u v : Int, u * a k + v * p = 1)
    (hb : ∀ k, 1 ≤ k → 1 ≤ b k) :
    ∀ n, ∃ u v : Int, u * schneiderQ p a b n + v * p = 1 := by
  have hpair : ∀ n,
      (∃ u v : Int, u * schneiderQ p a b n + v * p = 1) ∧
      (∃ u v : Int, u * schneiderQ p a b (n + 1) + v * p = 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨1, 0, by simp [schneiderQ]⟩, ?_⟩
      simpa [schneiderQ] using ha 1 (by omega)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rcases ih.2 with ⟨u₁, v₁, h₁⟩
      rcases ha (n + 2) (by omega) with ⟨u₂, v₂, h₂⟩
      have hb2 : 1 ≤ b (n + 2) := hb (n + 2) (by omega)
      have hp_pow : p ^ b (n + 2) = p ^ (b (n + 2) - 1) * p := by
        rw [← Int.pow_succ]
        congr 1
        omega
      refine ⟨u₁ * u₂,
        v₂ * (u₁ * schneiderQ p a b (n + 1)) + v₁ -
          (u₁ * u₂) * (p ^ (b (n + 2) - 1) * schneiderQ p a b n), ?_⟩
      simp only [schneiderQ]
      rw [hp_pow]
      have hcalc :
          u₁ * u₂ * (a (n + 2) * schneiderQ p a b (n + 1) +
            p ^ (b (n + 2) - 1) * p * schneiderQ p a b n) +
          (v₂ * (u₁ * schneiderQ p a b (n + 1)) + v₁ -
            u₁ * u₂ * (p ^ (b (n + 2) - 1) * schneiderQ p a b n)) * p =
          (u₂ * a (n + 2) + v₂ * p) * (u₁ * schneiderQ p a b (n + 1)) + v₁ * p := by
        have ht1 :
            u₁ * u₂ * (a (n + 2) * schneiderQ p a b (n + 1)) =
            (u₂ * a (n + 2)) * (u₁ * schneiderQ p a b (n + 1)) := by
          rw [Int.mul_comm u₁ u₂, Int.mul_assoc u₂ u₁,
            Int.mul_left_comm u₁ (a (n + 2)) (schneiderQ p a b (n + 1)),
            ← Int.mul_assoc u₂ (a (n + 2))]
        have ht2 :
            u₁ * u₂ * (p ^ (b (n + 2) - 1) * p * schneiderQ p a b n) =
            (u₁ * u₂ * (p ^ (b (n + 2) - 1) * schneiderQ p a b n)) * p := by
          rw [Int.mul_assoc (p ^ (b (n + 2) - 1)) p, Int.mul_comm p (schneiderQ p a b n),
            ← Int.mul_assoc (p ^ (b (n + 2) - 1)), ← Int.mul_assoc]
        have ht3 :
            v₂ * (u₁ * schneiderQ p a b (n + 1)) * p =
            (v₂ * p) * (u₁ * schneiderQ p a b (n + 1)) := by
          rw [Int.mul_assoc, Int.mul_comm (u₁ * schneiderQ p a b (n + 1)) p, ← Int.mul_assoc]
        rw [Int.mul_add, ht1, ht2, Int.sub_mul, Int.add_mul, ht3, Int.add_mul]
        omega
      rw [hcalc, h₂, Int.one_mul, h₁]
  exact fun n => (hpair n).1

private theorem schneider_cauchy (p : Int) (a : Nat → Int) (b : Nat → Nat) :
    ∀ n m, n ≤ m →
      p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b m * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b m) := by
  intro n m hnm
  have hshift : ∀ d,
      (p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b (n + d) * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b (n + d))) ∧
      (p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b (n + d + 1) * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b (n + d + 1))) := by
    intro d
    induction d with
    | zero =>
      refine ⟨⟨0, by simp only [Nat.add_zero]; omega⟩, ?_⟩
      refine ⟨(-1 : Int) ^ n, ?_⟩
      have hd := schneider_det p a b n
      rw [Nat.add_zero, hd, Int.mul_comm]
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      rcases ih.1 with ⟨k₀, hk₀⟩
      rcases ih.2 with ⟨k₁, hk₁⟩
      refine ⟨a (n + d + 2) * k₁ + p ^ b (n + d + 2) * k₀, ?_⟩
      have hidx : n + (d + 1) + 1 = (n + d) + 2 := by omega
      rw [hidx]
      simp only [schneiderP, schneiderQ]
      have hstep :
          (a (n + d + 2) * schneiderP p a b (n + d + 1) +
            p ^ b (n + d + 2) * schneiderP p a b (n + d)) * schneiderQ p a b n -
          schneiderP p a b n *
            (a (n + d + 2) * schneiderQ p a b (n + d + 1) +
              p ^ b (n + d + 2) * schneiderQ p a b (n + d)) =
          a (n + d + 2) *
            (schneiderP p a b (n + d + 1) * schneiderQ p a b n -
             schneiderP p a b n * schneiderQ p a b (n + d + 1)) +
          p ^ b (n + d + 2) *
            (schneiderP p a b (n + d) * schneiderQ p a b n -
             schneiderP p a b n * schneiderQ p a b (n + d)) := by
        have h1 :
            (a (n + d + 2) * schneiderP p a b (n + d + 1) +
              p ^ b (n + d + 2) * schneiderP p a b (n + d)) * schneiderQ p a b n =
            a (n + d + 2) * (schneiderP p a b (n + d + 1) * schneiderQ p a b n) +
            p ^ b (n + d + 2) * (schneiderP p a b (n + d) * schneiderQ p a b n) := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        have h2 :
            schneiderP p a b n *
              (a (n + d + 2) * schneiderQ p a b (n + d + 1) +
                p ^ b (n + d + 2) * schneiderQ p a b (n + d)) =
            a (n + d + 2) * (schneiderP p a b n * schneiderQ p a b (n + d + 1)) +
            p ^ b (n + d + 2) * (schneiderP p a b n * schneiderQ p a b (n + d)) := by
          rw [Int.mul_add, Int.mul_left_comm (schneiderP p a b n) (a (n + d + 2)),
            Int.mul_left_comm (schneiderP p a b n) (p ^ b (n + d + 2))]
        rw [h1, h2, Int.mul_sub, Int.mul_sub]
        omega
      rw [hstep, hk₁, hk₀]
      have hl1 : a (n + d + 2) * (p ^ schneiderValSum b (n + 1) * k₁) =
          p ^ schneiderValSum b (n + 1) * (a (n + d + 2) * k₁) := by
        rw [← Int.mul_assoc, Int.mul_comm (a (n + d + 2)), Int.mul_assoc]
      have hl2 : p ^ b (n + d + 2) * (p ^ schneiderValSum b (n + 1) * k₀) =
          p ^ schneiderValSum b (n + 1) * (p ^ b (n + d + 2) * k₀) := by
        rw [← Int.mul_assoc, Int.mul_comm (p ^ b (n + d + 2)), Int.mul_assoc]
      rw [hl1, hl2, Int.mul_add]
  have hm : m = n + (m - n) := by omega
  rw [hm]
  exact (hshift (m - n)).1

/-! ### Part 2: Mahler's `p`-adic Dirichlet approximation theorem (constructive pigeonhole) -/

private def findVal (f : Nat → Nat) (v : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if f n = v then some n else findVal f v n

private theorem findVal_none (f : Nat → Nat) (v : Nat) :
    ∀ n, findVal f v n = none → ∀ i, i < n → f i ≠ v := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    simp only [findVal] at h
    if hfn : f n = v then
      simp [hfn] at h
    else
      simp only [hfn, ↓reduceIte] at h
      if hin : i = n then
        subst hin
        exact hfn
      else
        exact ih h i (by omega)

private theorem findVal_some (f : Nat → Nat) (v : Nat) :
    ∀ n k, findVal f v n = some k → k < n ∧ f k = v ∧ ∀ i, k < i → i < n → f i ≠ v := by
  intro n
  induction n with
  | zero =>
    intro k h
    simp [findVal] at h
  | succ n ih =>
    intro k h
    simp only [findVal] at h
    if hfn : f n = v then
      simp only [hfn, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨by omega, hfn, ?_⟩
      intro i hi1 hi2
      omega
    else
      simp only [hfn, ↓reduceIte] at h
      rcases ih k h with ⟨hk1, hk2, hk3⟩
      refine ⟨by omega, hk2, ?_⟩
      intro i hi1 hi2
      if hin : i = n then
        subst hin
        exact hfn
      else
        exact hk3 i hi1 (by omega)

private theorem pigeonhole :
    ∀ (M N : Nat) (f : Nat → Nat),
      M < N → (∀ i, i < N → f i < M) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j := by
  intro M
  induction M with
  | zero =>
    intro N f hMN hf
    have h0 := hf 0 hMN
    omega
  | succ M ih =>
    intro N f hMN hf
    match hfind : findVal f M N with
    | none =>
      have hne := findVal_none f M N hfind
      exact ih N f (by omega) (fun i hi => by
        have hlt := hf i hi
        have hneq := hne i hi
        omega)
    | some k =>
      rcases findVal_some f M N k hfind with ⟨hkN, hfk, hkgt⟩
      match hfind2 : findVal f M k with
      | some i =>
        rcases findVal_some f M k i hfind2 with ⟨hik, hfi, _⟩
        exact ⟨i, k, hik, hkN, hfi.trans hfk.symm⟩
      | none =>
        have hlt_k := findVal_none f M k hfind2
        let g : Nat → Nat := fun i => if i < k then f i else f (i + 1)
        have hg : ∀ i, i < N - 1 → g i < M := by
          intro i hi
          dsimp only [g]
          if hik : i < k then
            rw [if_pos hik]
            have h1 := hf i (by omega)
            have h2 := hlt_k i hik
            omega
          else
            rw [if_neg hik]
            have h1 := hf (i + 1) (by omega)
            have h2 := hkgt (i + 1) (by omega) (by omega)
            omega
        rcases ih (N - 1) g (by omega) hg with ⟨i, j, hij, hjN, hgeq⟩
        refine ⟨if i < k then i else i + 1, if j < k then j else j + 1, ?_, ?_, ?_⟩
        · if hik : i < k then
            if hjk : j < k then
              rw [if_pos hik, if_pos hjk]; omega
            else
              rw [if_pos hik, if_neg hjk]; omega
          else
            have hjk : ¬(j < k) := by omega
            rw [if_neg hik, if_neg hjk]; omega
        · if hjk : j < k then
            rw [if_pos hjk]; omega
          else
            rw [if_neg hjk]; omega
        · dsimp only [g] at hgeq
          if hik : i < k then
            if hjk : j < k then
              rw [if_pos hik, if_pos hjk] at hgeq ⊢; exact hgeq
            else
              rw [if_pos hik, if_neg hjk] at hgeq ⊢; exact hgeq
          else
            if hjk : j < k then
              rw [if_neg hik, if_pos hjk] at hgeq ⊢; exact hgeq
            else
              rw [if_neg hik, if_neg hjk] at hgeq ⊢; exact hgeq

private theorem mahler_dirichlet (M H : Nat) (r : Int)
    (hM : 1 ≤ M) (hH : 1 ≤ H) (hHM : M < H * H) :
    ∃ x y : Int,
      (x ≠ 0 ∨ y ≠ 0) ∧
      -(H : Int) < x ∧ x < (H : Int) ∧
      -(H : Int) < y ∧ y < (H : Int) ∧
      (M : Int) ∣ (y * r - x) := by
  let f : Nat → Nat := fun t =>
    ((((t / H : Nat) : Int) * r - ((t % H : Nat) : Int)) % (M : Int)).toNat
  have hf : ∀ t, t < H * H → f t < M := by
    intro t _
    dsimp only [f]
    have hmod_lt : (((t / H : Nat) : Int) * r - ((t % H : Nat) : Int)) % (M : Int) < (M : Int) :=
      Int.emod_lt_of_pos _ (by omega)
    have hmod_nn : 0 ≤ (((t / H : Nat) : Int) * r - ((t % H : Nat) : Int)) % (M : Int) :=
      Int.emod_nonneg _ (by omega)
    omega
  rcases pigeonhole M (H * H) f hHM hf with ⟨i, j, hij, hj, hfeq⟩
  have hu₁ : i % H < H := Nat.mod_lt i (by omega)
  have hu₂ : j % H < H := Nat.mod_lt j (by omega)
  have hv₁ : i / H < H := Nat.div_lt_of_lt_mul (by omega)
  have hv₂ : j / H < H := Nat.div_lt_of_lt_mul (by omega)
  have hv₁_nn : (0 : Int) ≤ ((i / H : Nat) : Int) := Int.natCast_nonneg _
  have hv₂_nn : (0 : Int) ≤ ((j / H : Nat) : Int) := Int.natCast_nonneg _
  have hv₁_lt : ((i / H : Nat) : Int) < (H : Int) := Int.ofNat_lt.mpr hv₁
  have hv₂_lt : ((j / H : Nat) : Int) < (H : Int) := Int.ofNat_lt.mpr hv₂
  have hi_decomp : i = H * (i / H) + i % H := (Nat.div_add_mod i H).symm
  have hj_decomp : j = H * (j / H) + j % H := (Nat.div_add_mod j H).symm
  refine ⟨((i % H : Nat) : Int) - ((j % H : Nat) : Int),
    ((i / H : Nat) : Int) - ((j / H : Nat) : Int), ?_, by omega, by omega,
    by omega, by omega, ?_⟩
  · if hne : ((i % H : Nat) : Int) - ((j % H : Nat) : Int) = 0 then
      right
      intro hv_eq
      have hu_eq : i % H = j % H := by omega
      have hv_nat : i / H = j / H := by omega
      rw [hu_eq, hv_nat] at hi_decomp
      omega
    else
      exact Or.inl hne
  · have hnn1 : 0 ≤ (((i / H : Nat) : Int) * r - ((i % H : Nat) : Int)) % (M : Int) :=
      Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ (((j / H : Nat) : Int) * r - ((j % H : Nat) : Int)) % (M : Int) :=
      Int.emod_nonneg _ (by omega)
    have hmod_eq : (((i / H : Nat) : Int) * r - ((i % H : Nat) : Int)) % (M : Int) =
        (((j / H : Nat) : Int) * r - ((j % H : Nat) : Int)) % (M : Int) := by
      dsimp only [f] at hfeq
      omega
    have hdiv_eq :
        (((i / H : Nat) : Int) - ((j / H : Nat) : Int)) * r -
          (((i % H : Nat) : Int) - ((j % H : Nat) : Int)) =
        (((i / H : Nat) : Int) * r - ((i % H : Nat) : Int)) -
          (((j / H : Nat) : Int) * r - ((j % H : Nat) : Int)) := by
      rw [Int.sub_mul]
      omega
    rw [hdiv_eq]
    refine ⟨(((i / H : Nat) : Int) * r - ((i % H : Nat) : Int)) / (M : Int) -
            (((j / H : Nat) : Int) * r - ((j % H : Nat) : Int)) / (M : Int), ?_⟩
    have h1 := Int.mul_ediv_add_emod (((i / H : Nat) : Int) * r - ((i % H : Nat) : Int)) (M : Int)
    have h2 := Int.mul_ediv_add_emod (((j / H : Nat) : Int) * r - ((j % H : Nat) : Int)) (M : Int)
    rw [Int.mul_sub]
    omega

/-! ### Part 3: `x`-adic Padé approximant uniqueness -/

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

private theorem intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    c * intSum f n = intSum (fun i => c * f i) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, Int.mul_add, ih]

private theorem intSum_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    intSum f n * c = intSum (fun i => f i * c) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, Int.add_mul, ih]

private theorem intSum_rev (f : Nat → Int) (n : Nat) :
    intSum (fun i => f (n - 1 - i)) n = intSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intSum_succ_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hshift :
        intSum (fun i => f (n + 1 - 1 - (i + 1))) n =
        intSum (fun i => f (n - 1 - i)) n := by
      apply intSum_congr
      intro i _
      congr 1
      omega
    rw [hshift, ih]
    simp only [intSum]
    omega

private theorem intSum_cutoff (f : Nat → Int) (m n : Nat) (h : m ≤ n) :
    intSum (fun k => if k < m then f k else 0) n = intSum f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rfl
  | succ n ih =>
    if hmn : m ≤ n then
      simp only [intSum]
      have hlt : ¬(n < m) := by omega
      rw [if_neg hlt, Int.add_zero]
      exact ih hmn
    else
      have hm : m = n + 1 := by omega
      subst hm
      apply intSum_congr
      intro i hi
      rw [if_pos hi]

private theorem intSum_drop_prefix (f : Nat → Int) (i m : Nat) :
    intSum (fun s => if i ≤ s then f (s - i) else 0) (i + m) = intSum f m := by
  induction m with
  | zero =>
    rw [Nat.add_zero]
    rw [intSum_congr (g := fun _ => 0) (fun s hs => by
      have hle : ¬(i ≤ s) := by omega
      rw [if_neg hle])]
    exact intSum_zero_fun i
  | succ m ih =>
    have hidx : i + (m + 1) = (i + m) + 1 := by omega
    rw [hidx]
    simp only [intSum]
    have hle : i ≤ i + m := by omega
    have hsub : i + m - i = m := by omega
    rw [ih, if_pos hle, hsub]

private theorem polyMulCoeff_comm (f g : Nat → Int) (k : Nat) :
    polyMulCoeff f g k = polyMulCoeff g f k := by
  unfold polyMulCoeff
  rw [← intSum_rev (fun i => g i * f (k - i)) (k + 1)]
  apply intSum_congr
  intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

private theorem polyMulCoeff_assoc (f g h : Nat → Int) (k : Nat) :
    polyMulCoeff (polyMulCoeff f g) h k = polyMulCoeff f (polyMulCoeff g h) k := by
  unfold polyMulCoeff
  have hlhs :
      intSum (fun s => intSum (fun i => f i * g (s - i)) (s + 1) * h (k - s)) (k + 1) =
      intSum (fun s =>
        intSum (fun i => if i ≤ s then (f i * g (s - i)) * h (k - s) else 0) (k + 1)) (k + 1) := by
    apply intSum_congr
    intro s hs
    rw [intSum_mul_right, ← intSum_cutoff (fun i => (f i * g (s - i)) * h (k - s)) (s + 1) (k + 1)
      (by omega)]
    apply intSum_congr
    intro i _
    if his : i ≤ s then
      have hlt : i < s + 1 := by omega
      rw [if_pos hlt, if_pos his]
    else
      have hlt : ¬(i < s + 1) := by omega
      rw [if_neg hlt, if_neg his]
  rw [hlhs, intSum_comm]
  apply intSum_congr
  intro i hi
  rw [intSum_mul_left]
  have hsplit : k + 1 = i + (k - i + 1) := by omega
  rw [hsplit]
  have hshift := intSum_drop_prefix (fun j => f i * (g j * h (k - i - j))) i (k - i + 1)
  rw [← hshift]
  apply intSum_congr
  intro s _
  if his : i ≤ s then
    rw [if_pos his, if_pos his, Int.mul_assoc]
    have hsub : k - s = k - i - (s - i) := by omega
    rw [hsub]
  else
    rw [if_neg his, if_neg his]

private theorem pade_unique (m n : Nat) (A P₁ P₂ Q₁ Q₂ : Nat → Int)
    (hP₁ : ∀ i, m < i → P₁ i = 0)
    (hP₂ : ∀ i, m < i → P₂ i = 0)
    (hQ₁ : ∀ j, n < j → Q₁ j = 0)
    (hQ₂ : ∀ j, n < j → Q₂ j = 0)
    (hA₁ : ∀ k, k ≤ m + n → polyMulCoeff Q₁ A k = P₁ k)
    (hA₂ : ∀ k, k ≤ m + n → polyMulCoeff Q₂ A k = P₂ k) :
    ∀ k, polyMulCoeff P₁ Q₂ k = polyMulCoeff P₂ Q₁ k := by
  intro k
  if hk : k ≤ m + n then
    have h1 : polyMulCoeff P₁ Q₂ k = polyMulCoeff (polyMulCoeff Q₁ A) Q₂ k := by
      show intSum (fun i => P₁ i * Q₂ (k - i)) (k + 1) =
        intSum (fun i => polyMulCoeff Q₁ A i * Q₂ (k - i)) (k + 1)
      apply intSum_congr
      intro i hi
      rw [hA₁ i (by omega)]
    have h2 : polyMulCoeff Q₁ (polyMulCoeff A Q₂) k = polyMulCoeff Q₁ (polyMulCoeff Q₂ A) k := by
      show intSum (fun i => Q₁ i * polyMulCoeff A Q₂ (k - i)) (k + 1) =
        intSum (fun i => Q₁ i * polyMulCoeff Q₂ A (k - i)) (k + 1)
      apply intSum_congr
      intro i _
      rw [polyMulCoeff_comm A Q₂]
    have h3 : polyMulCoeff Q₁ (polyMulCoeff Q₂ A) k = polyMulCoeff Q₁ P₂ k := by
      show intSum (fun i => Q₁ i * polyMulCoeff Q₂ A (k - i)) (k + 1) =
        intSum (fun i => Q₁ i * P₂ (k - i)) (k + 1)
      apply intSum_congr
      intro i hi
      rw [hA₂ (k - i) (by omega)]
    rw [h1, polyMulCoeff_assoc, h2, h3, polyMulCoeff_comm]
  else
    have hlhs : polyMulCoeff P₁ Q₂ k = 0 := by
      unfold polyMulCoeff
      rw [intSum_congr (g := fun _ => 0) (fun i hi => by
        if him : m < i then
          rw [hP₁ i him, Int.zero_mul]
        else
          rw [hQ₂ (k - i) (by omega), Int.mul_zero])]
      exact intSum_zero_fun _
    have hrhs : polyMulCoeff P₂ Q₁ k = 0 := by
      unfold polyMulCoeff
      rw [intSum_congr (g := fun _ => 0) (fun i hi => by
        if him : m < i then
          rw [hP₂ i him, Int.zero_mul]
        else
          rw [hQ₁ (k - i) (by omega), Int.mul_zero])]
      exact intSum_zero_fun _
    rw [hlhs, hrhs]

end OMA.S_mo_239668

theorem OMA.solution : type_of% @OMA.S_mo_239668.main :=
  ⟨fun p a b ha hb =>
    ⟨OMA.S_mo_239668.schneider_det p a b,
     OMA.S_mo_239668.schneider_unit_Q p a b ha hb,
     OMA.S_mo_239668.schneider_cauchy p a b⟩,
   OMA.S_mo_239668.mahler_dirichlet,
   OMA.S_mo_239668.pade_unique⟩
