/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_376499

/-!
# Proof for `mo-376499`: Possible cardinalities of spherical tiling

Constructs an explicit isometric tiling of `S^n` (`n >= 1`) by `2^(n - 1) * m` tiles (`m >= 5`)
strictly contained inside the right-angled spherical `n`-simplex, using `m`-fold rotational
subdivision in the `(x_0, x_1)`-plane combined with the `2^(n - 1)` orthant reflections in the
remaining `n - 1` coordinates.
-/

namespace OMA.P_mo_376499

open OMA.S_mo_376499

/-! ## Section 1: Binary Sign Encoding and Coordinate Splitting -/

private def signBit (s r : Nat) : Real :=
  if (s / 2 ^ r) % 2 = 0 then 1 else -1

private theorem signBit_sq (s r : Nat) : signBit s r * signBit s r = 1 := by
  unfold signBit
  split_ifs <;> norm_num

private noncomputable def encodeSigns : ∀ d : Nat, (Fin d → Real) → Nat
  | 0, _ => 0
  | d + 1, f => (if 0 ≤ f ⟨0, Nat.zero_lt_succ d⟩ then 0 else 1) +
      2 * encodeSigns d (fun i => f i.succ)

private theorem encodeSigns_lt : ∀ (d : Nat) (f : Fin d → Real), encodeSigns d f < 2 ^ d
  | 0, _ => by simp only [encodeSigns, Nat.pow_zero]; omega
  | d + 1, f => by
    simp only [encodeSigns, Nat.pow_succ]
    have ih := encodeSigns_lt d (fun i => f i.succ)
    split_ifs <;> omega

private theorem encodeSigns_bit :
    ∀ (d : Nat) (f : Fin d → Real) (r : Fin d),
      (encodeSigns d f / 2 ^ r.1) % 2 = if 0 ≤ f r then 0 else 1
  | 0, _, r => Fin.elim0 r
  | d + 1, f, r => by
    cases r using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, encodeSigns, Nat.add_mul_mod_self_left]
      change ((if 0 ≤ f ⟨0, Nat.zero_lt_succ d⟩ then 0 else 1) % 2) =
        if 0 ≤ f ⟨0, Nat.zero_lt_succ d⟩ then 0 else 1
      by_cases h : 0 ≤ f ⟨0, Nat.zero_lt_succ d⟩
      · simp only [if_pos h]
      · simp only [if_neg h]
    | succ r' =>
      simp only [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ r'.1) 2, ← Nat.div_div_eq_div_mul,
        encodeSigns]
      have hdiv : ((if 0 ≤ f ⟨0, Nat.zero_lt_succ d⟩ then 0 else 1) +
          2 * encodeSigns d (fun i => f i.succ)) / 2 = encodeSigns d (fun i => f i.succ) := by
        split_ifs
        · rw [Nat.zero_add, Nat.mul_div_right _ (by decide)]
        · rw [Nat.mul_comm 2, Nat.add_mul_div_right 1 _ (by decide), Nat.zero_add]
      rw [hdiv]
      exact encodeSigns_bit d (fun i => f i.succ) r'

private theorem signBit_encodeSigns_mul_nonneg {d : Nat} (f : Fin d → Real) (r : Fin d) :
    0 ≤ signBit (encodeSigns d f) r.1 * f r := by
  unfold signBit
  rw [encodeSigns_bit d f r]
  by_cases h : 0 ≤ f r
  · simp only [if_pos h, ↓reduceIte, one_mul]; exact h
  · simp only [if_neg h, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, neg_mul, one_mul]
    linarith

private theorem nat_eq_of_bits_eq :
    ∀ (d s1 s2 : Nat), s1 < 2 ^ d → s2 < 2 ^ d →
      (∀ r : Nat, r < d → (s1 / 2 ^ r) % 2 = (s2 / 2 ^ r) % 2) → s1 = s2
  | 0, s1, s2, h1, h2, _ => by
    simp only [Nat.pow_zero] at h1 h2
    omega
  | d + 1, s1, s2, h1, h2, hbits => by
    have h0 := hbits 0 (Nat.zero_lt_succ d)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv1 : s1 / 2 < 2 ^ d := by
      rw [Nat.pow_succ] at h1
      omega
    have hdiv2 : s2 / 2 < 2 ^ d := by
      rw [Nat.pow_succ] at h2
      omega
    have hdiv_eq : s1 / 2 = s2 / 2 := by
      apply nat_eq_of_bits_eq d (s1 / 2) (s2 / 2) hdiv1 hdiv2
      intro r hr
      have hsr := hbits (r + 1) (Nat.succ_lt_succ hr)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul] at hsr
      exact hsr
    omega

private theorem sum_fin_split2 {n : Nat} (hn : 1 ≤ n) (f : Fin (n + 1) → Real) :
    (Finset.univ.sum f) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      (Finset.univ.filter fun i : Fin (n + 1) => 2 ≤ i.1).sum f := by
  have hdisj : Disjoint
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (n + 1)))
      (Finset.univ.filter fun i : Fin (n + 1) => 2 ≤ i.1) := by
    rw [Finset.disjoint_left]
    intro i hi hge
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hge
    rcases hi with rfl | rfl <;> (dsimp only at hge; omega)
  have hunion :
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (n + 1))) ∪
      (Finset.univ.filter fun i : Fin (n + 1) => 2 ≤ i.1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases h0 : i.1 = 0
    · exact Or.inl (Or.inl (Fin.ext h0))
    · by_cases h1 : i.1 = 1
      · exact Or.inl (Or.inr (Fin.ext h1))
      · exact Or.inr (by omega)
  have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj, Finset.sum_pair hne]

/-! ## Section 2: Rotation-Reflection Isometries of `S^n` -/

private noncomputable def alpha (m : Nat) : Real :=
  2 * Real.pi / (m : Real)

private theorem alpha_pos {m : Nat} (hm : 5 ≤ m) : 0 < alpha m := by
  unfold alpha
  have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast (show 0 < m by omega)
  exact div_pos (by linarith [Real.pi_pos]) hmpos

private theorem alpha_lt_pi_div_two {m : Nat} (hm : 5 ≤ m) : alpha m < Real.pi / 2 := by
  unfold alpha
  have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (4 : Real) < (m : Real) := by exact_mod_cast (show 4 < m by omega)
  rw [div_lt_div_iff₀ hmpos (by norm_num : (0 : Real) < 2)]
  nlinarith [Real.pi_pos]

private theorem sin_alpha_pos {m : Nat} (hm : 5 ≤ m) : 0 < Real.sin (alpha m) :=
  Real.sin_pos_of_pos_of_lt_pi (alpha_pos hm) (by linarith [alpha_lt_pi_div_two hm, Real.pi_pos])

private theorem cos_alpha_pos {m : Nat} (hm : 5 ≤ m) : 0 < Real.cos (alpha m) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [alpha_pos hm, Real.pi_pos], alpha_lt_pi_div_two hm⟩

private theorem cos_alpha_lt_one {m : Nat} (hm : 5 ≤ m) : Real.cos (alpha m) < 1 := by
  have hs := sin_alpha_pos hm
  have hsq : Real.sin (alpha m) ^ 2 + Real.cos (alpha m) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  nlinarith [sq_pos_of_pos hs]

private noncomputable def rotSignRaw (n : Nat) (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x : Fin (n + 1) → Real) (i : Fin (n + 1)) : Real :=
  if i.1 = 0 then
    x ⟨0, by omega⟩ * Real.cos θ - x ⟨1, by omega⟩ * Real.sin θ
  else if i.1 = 1 then
    x ⟨0, by omega⟩ * Real.sin θ + x ⟨1, by omega⟩ * Real.cos θ
  else
    signBit s (i.1 - 2) * x i

private theorem rotSignRaw_dot {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x y : Fin (n + 1) → Real) :
    (Finset.univ.sum fun i => rotSignRaw n hn θ s x i * rotSignRaw n hn θ s y i) =
      Finset.univ.sum fun i => x i * y i := by
  rw [sum_fin_split2 hn, sum_fin_split2 hn]
  have h01 :
      rotSignRaw n hn θ s x ⟨0, by omega⟩ * rotSignRaw n hn θ s y ⟨0, by omega⟩ +
      rotSignRaw n hn θ s x ⟨1, by omega⟩ * rotSignRaw n hn θ s y ⟨1, by omega⟩ =
      x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + x ⟨1, by omega⟩ * y ⟨1, by omega⟩ := by
    simp only [rotSignRaw, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + x ⟨1, by omega⟩ * y ⟨1, by omega⟩) * hsc
  have hge2 :
      (Finset.univ.filter fun i : Fin (n + 1) => 2 ≤ i.1).sum
        (fun i => rotSignRaw n hn θ s x i * rotSignRaw n hn θ s y i) =
      (Finset.univ.filter fun i : Fin (n + 1) => 2 ≤ i.1).sum
        (fun i => x i * y i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne0 : i.1 ≠ 0 := by omega
    have hne1 : i.1 ≠ 1 := by omega
    simp only [rotSignRaw, if_neg hne0, if_neg hne1]
    have hsq := signBit_sq s (i.1 - 2)
    linear_combination (x i * y i) * hsq
  rw [h01, hge2]

private theorem rotSignRaw_norm_sq {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x : Fin (n + 1) → Real) :
    (Finset.univ.sum fun i => (rotSignRaw n hn θ s x i) ^ 2) =
      Finset.univ.sum fun i => (x i) ^ 2 := by
  have h := rotSignRaw_dot hn θ s x x
  simpa only [sq] using h

private theorem rotSignRaw_comp_neg {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x : Fin (n + 1) → Real) :
    rotSignRaw n hn θ s (rotSignRaw n hn (-θ) s x) = x := by
  funext i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
    simp only [rotSignRaw, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, Real.cos_neg, Real.sin_neg]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination x ⟨0, by omega⟩ * hsc
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
      simp only [rotSignRaw, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, Real.cos_neg, Real.sin_neg]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination x ⟨1, by omega⟩ * hsc
    · simp only [rotSignRaw, if_neg h0, if_neg h1]
      have hsq := signBit_sq s (i.1 - 2)
      linear_combination x i * hsq

private noncomputable def rotSign (n : Nat) (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x : SpherePoint n) : SpherePoint n :=
  ⟨rotSignRaw n hn θ s x.1, by rw [rotSignRaw_norm_sq]; exact x.2⟩

private theorem rotSign_isSphereIsometry {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat) :
    IsSphereIsometry n (rotSign n hn θ s) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    have h1 := congrArg (fun z : SpherePoint n => rotSignRaw n hn (-θ) s z.1) hxy
    have hx := rotSignRaw_comp_neg hn (-θ) s x.1
    have hy := rotSignRaw_comp_neg hn (-θ) s y.1
    rw [neg_neg] at hx hy
    simpa only [rotSign, hx, hy] using h1
  · intro y
    refine ⟨rotSign n hn (-θ) s y, ?_⟩
    apply Subtype.ext
    exact rotSignRaw_comp_neg hn θ s y.1
  · intro x y
    exact rotSignRaw_dot hn θ s x.1 y.1

/-! ## Section 3: Sector Tile, Strict Containment, Covering, and Disjoint Interiors -/

private def sectorTile (n m : Nat) (hn : 1 ≤ n) (x : SpherePoint n) : Prop :=
  RightAngledSimplex n x ∧
    x.1 ⟨1, by omega⟩ * Real.cos (alpha m) ≤ x.1 ⟨0, by omega⟩ * Real.sin (alpha m)

private def sectorInt (n m : Nat) (hn : 1 ≤ n) (x : SpherePoint n) : Prop :=
  (∀ i : Fin (n + 1), 0 < x.1 i) ∧
    x.1 ⟨1, by omega⟩ * Real.cos (alpha m) < x.1 ⟨0, by omega⟩ * Real.sin (alpha m)

private theorem sectorTile_strict {n m : Nat} (hn : 1 ≤ n) (hm : 5 ≤ m) :
    IsStrictSubSimplexTile n (sectorTile n m hn) (sectorInt n m hn) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x ⟨hpos, hlt⟩
    exact ⟨fun i => le_of_lt (hpos i), le_of_lt hlt⟩
  · let w : Fin (n + 1) → Real := fun i =>
      if i.1 = 0 then 2 else if i.1 = 1 then Real.sin (alpha m) else 1
    have hwpos : ∀ i : Fin (n + 1), 0 < w i := by
      intro i
      dsimp only [w]
      split_ifs
      · norm_num
      · exact sin_alpha_pos hm
      · norm_num
    let S : Real := Finset.univ.sum fun i : Fin (n + 1) => (w i) ^ 2
    have hSpos : 0 < S := by
      have h0 : 0 < (w ⟨0, by omega⟩) ^ 2 := sq_pos_of_pos (hwpos ⟨0, by omega⟩)
      have hle : (w ⟨0, by omega⟩) ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun i : Fin (n + 1) => (w i) ^ 2)
          (fun i _ => sq_nonneg (w i)) (Finset.mem_univ _)
      linarith
    let r : Real := Real.sqrt S
    have hrpos : 0 < r := Real.sqrt_pos.mpr hSpos
    let x : SpherePoint n := ⟨fun i => w i / r, by
      have hsum : (Finset.univ.sum fun i : Fin (n + 1) => (w i / r) ^ 2) = S / r ^ 2 := by
        simp only [div_pow]
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        rfl
      rw [hsum, Real.sq_sqrt (le_of_lt hSpos), div_self (ne_of_gt hSpos)]⟩
    refine ⟨x, fun i => div_pos (hwpos i) hrpos, ?_⟩
    have hx0 : x.1 ⟨0, by omega⟩ = 2 / r := by simp only [x, w, ↓reduceIte]
    have hx1 : x.1 ⟨1, by omega⟩ = Real.sin (alpha m) / r := by
      simp only [x, w, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [hx0, hx1]
    have hcos : Real.cos (alpha m) < 2 := by linarith [Real.cos_le_one (alpha m)]
    have hsin : 0 < Real.sin (alpha m) := sin_alpha_pos hm
    have hnum : Real.sin (alpha m) * Real.cos (alpha m) < 2 * Real.sin (alpha m) := by nlinarith
    have hrinv : 0 < r⁻¹ := inv_pos.mpr hrpos
    calc
      Real.sin (alpha m) / r * Real.cos (alpha m) =
          (Real.sin (alpha m) * Real.cos (alpha m)) * r⁻¹ := by ring
      _ < (2 * Real.sin (alpha m)) * r⁻¹ := mul_lt_mul_of_pos_right hnum hrinv
      _ = 2 / r * Real.sin (alpha m) := by ring
  · intro x hx
    exact hx.1
  · let e1 : Fin (n + 1) → Real := fun i => if i.1 = 1 then 1 else 0
    have he1_sum : (Finset.univ.sum fun i : Fin (n + 1) => (e1 i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp only [e1, ↓reduceIte]; norm_num
      · intro b _ hne
        have hne1 : b.1 ≠ 1 := fun h => hne (Fin.ext h)
        simp only [e1, if_neg hne1]; norm_num
      · intro h; exact absurd (Finset.mem_univ _) h
    let x : SpherePoint n := ⟨e1, he1_sum⟩
    refine ⟨x, ?_, ?_⟩
    · intro i
      simp only [x, e1]
      split_ifs <;> norm_num
    · intro hT
      have hle := hT.2
      simp only [x, e1, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, one_mul, zero_mul] at hle
      linarith [cos_alpha_pos hm]

private theorem plane_sector_cover {m : Nat} (hm : 5 ≤ m) (x0 x1 : Real) :
    ∃ j : Nat, j < m ∧
      0 ≤ x0 * Real.cos ((j : Real) * alpha m) + x1 * Real.sin ((j : Real) * alpha m) ∧
      0 ≤ -x0 * Real.sin ((j : Real) * alpha m) + x1 * Real.cos ((j : Real) * alpha m) ∧
      (-x0 * Real.sin ((j : Real) * alpha m) + x1 * Real.cos ((j : Real) * alpha m)) *
          Real.cos (alpha m) ≤
        (x0 * Real.cos ((j : Real) * alpha m) + x1 * Real.sin ((j : Real) * alpha m)) *
          Real.sin (alpha m) := by
  let a := alpha m
  let u : Nat → Real := fun j => x0 * Real.cos ((j : Real) * a) + x1 * Real.sin ((j : Real) * a)
  let v : Nat → Real := fun j => -x0 * Real.sin ((j : Real) * a) + x1 * Real.cos ((j : Real) * a)
  have hu_step : ∀ j : Nat, u (j + 1) = u j * Real.cos a + v j * Real.sin a := by
    intro j
    dsimp only [u, v]
    have harg : (((j + 1 : Nat) : Real) * a) = (j : Real) * a + a := by push_cast; ring
    rw [harg, Real.cos_add, Real.sin_add]
    ring
  have hv_step : ∀ j : Nat, v (j + 1) = -u j * Real.sin a + v j * Real.cos a := by
    intro j
    dsimp only [u, v]
    have harg : (((j + 1 : Nat) : Real) * a) = (j : Real) * a + a := by push_cast; ring
    rw [harg, Real.cos_add, Real.sin_add]
    ring
  have hma : (m : Real) * a = 2 * Real.pi := by
    dsimp only [a]
    unfold alpha
    have hmne : (m : Real) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp [hmne]
  have hu_per : u m = u 0 := by
    dsimp only [u]
    rw [hma, Real.cos_two_pi, Real.sin_two_pi, Nat.cast_zero, zero_mul, Real.cos_zero,
      Real.sin_zero]
  have hv_per : v m = v 0 := by
    dsimp only [v]
    rw [hma, Real.cos_two_pi, Real.sin_two_pi, Nat.cast_zero, zero_mul, Real.cos_zero,
      Real.sin_zero]
  have hsum_shift : ∀ f : Nat → Real, f m = f 0 →
      (Finset.range m).sum (fun j => f (j + 1)) = (Finset.range m).sum f := by
    intro f hper
    have h1 := Finset.sum_range_succ' f m
    have h2 := Finset.sum_range_succ f m
    linarith
  let U := (Finset.range m).sum u
  let V := (Finset.range m).sum v
  have hU_eq : U = U * Real.cos a + V * Real.sin a := by
    have hs := hsum_shift u hu_per
    calc
      U = (Finset.range m).sum (fun j => u (j + 1)) := hs.symm
      _ = (Finset.range m).sum (fun j => u j * Real.cos a + v j * Real.sin a) :=
        Finset.sum_congr rfl fun j _ => hu_step j
      _ = U * Real.cos a + V * Real.sin a := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hV_eq : V = -U * Real.sin a + V * Real.cos a := by
    have hs := hsum_shift v hv_per
    calc
      V = (Finset.range m).sum (fun j => v (j + 1)) := hs.symm
      _ = (Finset.range m).sum (fun j => -u j * Real.sin a + v j * Real.cos a) :=
        Finset.sum_congr rfl fun j _ => hv_step j
      _ = -U * Real.sin a + V * Real.cos a := by
        simp only [neg_mul]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hV_zero : V = 0 := by
    have hsc := Real.sin_sq_add_cos_sq a
    have hclt := cos_alpha_lt_one hm
    have hU2 : 2 * (1 - Real.cos a) * U = 0 := by
      have h1 : U * (1 - Real.cos a) = V * Real.sin a := by linarith
      have h2 : V * (1 - Real.cos a) = -U * Real.sin a := by linarith
      linear_combination (1 - Real.cos a) * h1 + Real.sin a * h2 - U * hsc
    have hU0 : U = 0 := by
      have hne : 2 * (1 - Real.cos a) ≠ 0 := by linarith
      exact (mul_eq_zero.mp hU2).resolve_left hne
    have hVs : V * Real.sin a = 0 := by linarith
    exact (mul_eq_zero.mp hVs).resolve_right (ne_of_gt (sin_alpha_pos hm))
  have hex_trans : ∃ j : Nat, j < m ∧ 0 ≤ v j ∧ v (j + 1) ≤ 0 := by
    by_contra hno
    push Not at hno
    have hv_mod : ∀ j : Nat, v (j + m) = v j := by
      intro j
      dsimp only [v]
      have harg : (((j + m : Nat) : Real) * a) = (j : Real) * a + 2 * Real.pi := by
        push_cast; rw [add_mul, hma]
      rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]
    by_cases hex_nonneg : ∃ j0 : Nat, j0 < m ∧ 0 ≤ v j0
    · obtain ⟨j0, hj0lt, hj0⟩ := hex_nonneg
      have hall_pos : ∀ k : Nat, 0 < v (j0 + k + 1) := by
        intro k
        induction k with
        | zero =>
          simpa only [Nat.add_zero] using hno j0 hj0lt hj0
        | succ k ih =>
          have hmod_lt : (j0 + k + 1) % m < m := Nat.mod_lt _ (by omega)
          have hv_eq : ∀ t : Nat, v t = v (t % m) := by
            intro t
            induction t using Nat.strong_induction_on with
            | h t iht =>
              by_cases htm : t < m
              · rw [Nat.mod_eq_of_lt htm]
              · have hlt : t - m < t := by omega
                have hsub : t = (t - m) + m := by omega
                have hmod : t % m = (t - m) % m := by
                  conv_lhs => rw [hsub]
                  exact Nat.add_mod_right _ _
                conv_lhs => rw [hsub]
                rw [hv_mod, iht (t - m) hlt, ← hmod]
          have hnonneg : 0 ≤ v ((j0 + k + 1) % m) := by
            rw [← hv_eq]; exact le_of_lt ih
          have hnext := hno ((j0 + k + 1) % m) hmod_lt hnonneg
          have hnext_eq : v ((j0 + k + 1) % m + 1) = v (j0 + (k + 1) + 1) := by
            rw [hv_eq ((j0 + k + 1) % m + 1), hv_eq (j0 + (k + 1) + 1)]
            congr 1
            have : (j0 + (k + 1) + 1) = (j0 + k + 1) + 1 := by omega
            rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [← hnext_eq]
          exact hnext
      have hall_range_pos : ∀ j ∈ Finset.range m, 0 < v j := by
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hgt : j0 < j
        · have hk : j = j0 + (j - j0 - 1) + 1 := by omega
          rw [hk]; exact hall_pos (j - j0 - 1)
        · have hk : j + m = j0 + (j + m - j0 - 1) + 1 := by omega
          rw [← hv_mod j, hk]; exact hall_pos (j + m - j0 - 1)
      have hVpos : 0 < V :=
        Finset.sum_pos hall_range_pos ⟨0, Finset.mem_range.mpr (by omega)⟩
      linarith
    · push Not at hex_nonneg
      have hVneg : V < 0 := by
        have hsum_neg : (Finset.range m).sum (fun j => -v j) > 0 :=
          Finset.sum_pos (fun j hj => by linarith [hex_nonneg j (Finset.mem_range.mp hj)])
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        rw [Finset.sum_neg_distrib] at hsum_neg
        linarith
      linarith
  obtain ⟨j, hjm, hvj, hvj1⟩ := hex_trans
  have hstep := hv_step j
  have hineq : v j * Real.cos a ≤ u j * Real.sin a := by linarith
  have huj : 0 ≤ u j := by
    have hcos : 0 < Real.cos a := cos_alpha_pos hm
    have hsin : 0 < Real.sin a := sin_alpha_pos hm
    nlinarith
  exact ⟨j, hjm, huj, hvj, hineq⟩

private theorem plane_sector_disjoint_aux {m : Nat} (hm : 5 ≤ m) (x0 x1 : Real)
    {j1 j2 : Nat} (hd_pos : 1 ≤ j2 - j1) (hd_le : 2 * (j2 - j1) ≤ m)
    (hu1 : 0 < x0 * Real.cos ((j1 : Real) * alpha m) + x1 * Real.sin ((j1 : Real) * alpha m))
    (hv1 : 0 < -x0 * Real.sin ((j1 : Real) * alpha m) + x1 * Real.cos ((j1 : Real) * alpha m))
    (hsec1 : (-x0 * Real.sin ((j1 : Real) * alpha m) + x1 * Real.cos ((j1 : Real) * alpha m)) *
        Real.cos (alpha m) <
      (x0 * Real.cos ((j1 : Real) * alpha m) + x1 * Real.sin ((j1 : Real) * alpha m)) *
        Real.sin (alpha m))
    (hv2 : 0 < -x0 * Real.sin ((j2 : Real) * alpha m) + x1 * Real.cos ((j2 : Real) * alpha m)) :
    False := by
  let a := alpha m
  let d := j2 - j1
  let u1 := x0 * Real.cos ((j1 : Real) * a) + x1 * Real.sin ((j1 : Real) * a)
  let v1 := -x0 * Real.sin ((j1 : Real) * a) + x1 * Real.cos ((j1 : Real) * a)
  have hj2 : (j2 : Real) * a = (j1 : Real) * a + (d : Real) * a := by
    have hnat : j2 = j1 + d := by omega
    rw [hnat]; push_cast; ring
  have hv2_eq : -x0 * Real.sin ((j2 : Real) * a) + x1 * Real.cos ((j2 : Real) * a) =
      v1 * Real.cos ((d : Real) * a) - u1 * Real.sin ((d : Real) * a) := by
    dsimp only [u1, v1]
    rw [hj2, Real.sin_add, Real.cos_add]
    ring
  rw [hv2_eq] at hv2
  have hda_pos : 0 < (d : Real) * a :=
    mul_pos (by exact_mod_cast (show 0 < d by omega)) (alpha_pos hm)
  have hda_le_pi : (d : Real) * a ≤ Real.pi := by
    dsimp only [a]
    unfold alpha
    have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast (show 0 < m by omega)
    have h2d : 2 * (d : Real) ≤ (m : Real) := by exact_mod_cast hd_le
    rw [mul_div_assoc', div_le_iff₀ hmpos]
    nlinarith [Real.pi_pos]
  by_cases hcos : Real.cos ((d : Real) * a) ≤ 0
  · by_cases hlt : (d : Real) * a < Real.pi
    · have hsin : 0 < Real.sin ((d : Real) * a) := Real.sin_pos_of_pos_of_lt_pi hda_pos hlt
      nlinarith
    · have heq : (d : Real) * a = Real.pi := le_antisymm hda_le_pi (not_lt.mp hlt)
      rw [heq, Real.cos_pi, Real.sin_pi] at hv2
      linarith
  · push Not at hcos
    have hca : 0 < Real.cos a := cos_alpha_pos hm
    have hprod : (v1 * Real.cos ((d : Real) * a) - u1 * Real.sin ((d : Real) * a)) * Real.cos a <
        u1 * (Real.sin a * Real.cos ((d : Real) * a) - Real.sin ((d : Real) * a) * Real.cos a) := by
      have hmul : v1 * Real.cos a * Real.cos ((d : Real) * a) <
          u1 * Real.sin a * Real.cos ((d : Real) * a) := mul_lt_mul_of_pos_right hsec1 hcos
      linarith
    have hsub : Real.sin a * Real.cos ((d : Real) * a) - Real.sin ((d : Real) * a) * Real.cos a =
        -Real.sin (((d : Real) - 1) * a) := by
      have harg : ((d : Real) - 1) * a = (d : Real) * a - a := by ring
      rw [harg, Real.sin_sub]
      ring
    have h1d : (1 : Real) ≤ (d : Real) := by exact_mod_cast hd_pos
    have hd1_nonneg : 0 ≤ ((d : Real) - 1) * a :=
      mul_nonneg (by linarith) (le_of_lt (alpha_pos hm))
    have hd1_le_pi : ((d : Real) - 1) * a ≤ Real.pi := by linarith [alpha_pos hm]
    have hsin_d1 : 0 ≤ Real.sin (((d : Real) - 1) * a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hd1_nonneg hd1_le_pi
    rw [hsub] at hprod
    nlinarith

private theorem plane_sector_unique {m : Nat} (hm : 5 ≤ m) (x0 x1 : Real)
    {j1 j2 : Nat} (hj1 : j1 < m) (hj2 : j2 < m)
    (hu1 : 0 < x0 * Real.cos ((j1 : Real) * alpha m) + x1 * Real.sin ((j1 : Real) * alpha m))
    (hv1 : 0 < -x0 * Real.sin ((j1 : Real) * alpha m) + x1 * Real.cos ((j1 : Real) * alpha m))
    (hsec1 : (-x0 * Real.sin ((j1 : Real) * alpha m) + x1 * Real.cos ((j1 : Real) * alpha m)) *
        Real.cos (alpha m) <
      (x0 * Real.cos ((j1 : Real) * alpha m) + x1 * Real.sin ((j1 : Real) * alpha m)) *
        Real.sin (alpha m))
    (hu2 : 0 < x0 * Real.cos ((j2 : Real) * alpha m) + x1 * Real.sin ((j2 : Real) * alpha m))
    (hv2 : 0 < -x0 * Real.sin ((j2 : Real) * alpha m) + x1 * Real.cos ((j2 : Real) * alpha m))
    (hsec2 : (-x0 * Real.sin ((j2 : Real) * alpha m) + x1 * Real.cos ((j2 : Real) * alpha m)) *
        Real.cos (alpha m) <
      (x0 * Real.cos ((j2 : Real) * alpha m) + x1 * Real.sin ((j2 : Real) * alpha m)) *
        Real.sin (alpha m)) :
    j1 = j2 := by
  by_contra hne
  have hma : (m : Real) * alpha m = 2 * Real.pi := by
    unfold alpha
    have hmne : (m : Real) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp [hmne]
  have hper_sin : ∀ k : Nat, Real.sin (((k + m : Nat) : Real) * alpha m) =
      Real.sin ((k : Real) * alpha m) := by
    intro k
    have harg : (((k + m : Nat) : Real) * alpha m) = (k : Real) * alpha m + 2 * Real.pi := by
      push_cast; rw [add_mul, hma]
    rw [harg, Real.sin_add_two_pi]
  have hper_cos : ∀ k : Nat, Real.cos (((k + m : Nat) : Real) * alpha m) =
      Real.cos ((k : Real) * alpha m) := by
    intro k
    have harg : (((k + m : Nat) : Real) * alpha m) = (k : Real) * alpha m + 2 * Real.pi := by
      push_cast; rw [add_mul, hma]
    rw [harg, Real.cos_add_two_pi]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hhalf : 2 * (j2 - j1) ≤ m
    · exact plane_sector_disjoint_aux hm x0 x1 (by omega) hhalf hu1 hv1 hsec1 hv2
    · have hv1' : 0 < -x0 * Real.sin (((j1 + m : Nat) : Real) * alpha m) +
          x1 * Real.cos (((j1 + m : Nat) : Real) * alpha m) := by
        rw [hper_sin, hper_cos]; exact hv1
      exact plane_sector_disjoint_aux hm x0 x1 (by omega) (by omega) hu2 hv2 hsec2 hv1'
  · by_cases hhalf : 2 * (j1 - j2) ≤ m
    · exact plane_sector_disjoint_aux hm x0 x1 (by omega) hhalf hu2 hv2 hsec2 hv1
    · have hv2' : 0 < -x0 * Real.sin (((j2 + m : Nat) : Real) * alpha m) +
          x1 * Real.cos (((j2 + m : Nat) : Real) * alpha m) := by
        rw [hper_sin, hper_cos]; exact hv2
      exact plane_sector_disjoint_aux hm x0 x1 (by omega) (by omega) hu1 hv1 hsec1 hv2'

/-! ## Section 4: Assembly of the Isometric Tiling and Unbounded Prime Divisors -/

private theorem hasIsometricTiling_pow2_mul (n m : Nat) (hn : 1 ≤ n) (hm : 5 ≤ m) :
    HasIsometricTiling n (2 ^ (n - 1) * m) := by
  let g : Fin (2 ^ (n - 1) * m) → SpherePoint n → SpherePoint n :=
    fun k => rotSign n hn (((k.1 % m : Nat) : Real) * alpha m) (k.1 / m)
  refine ⟨sectorTile n m hn, sectorInt n m hn, g, sectorTile_strict hn hm, ?_, ?_, ?_⟩
  · intro k
    exact rotSign_isSphereIsometry hn _ _
  · intro x
    let f : Fin (n - 1) → Real := fun r => x.1 ⟨r.1 + 2, by omega⟩
    let s : Nat := encodeSigns (n - 1) f
    have hslt : s < 2 ^ (n - 1) := encodeSigns_lt (n - 1) f
    obtain ⟨j, hjlt, hu, hv, hsec⟩ :=
      plane_sector_cover hm (x.1 ⟨0, by omega⟩) (x.1 ⟨1, by omega⟩)
    have hklt : s * m + j < 2 ^ (n - 1) * m := by
      have h1 : (s + 1) * m ≤ 2 ^ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    let k : Fin (2 ^ (n - 1) * m) := ⟨s * m + j, hklt⟩
    have hkmod : k.1 % m = j := by
      dsimp only [k]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
    have hkdiv : k.1 / m = s := by
      dsimp only [k]
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjlt, Nat.add_zero]
    let y : SpherePoint n := rotSign n hn (-((j : Real) * alpha m)) s x
    refine ⟨k, y, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        by_cases h0 : i.1 = 0
        · simp only [y, rotSign, rotSignRaw, if_pos h0, Real.cos_neg, Real.sin_neg]
          linarith
        · by_cases h1 : i.1 = 1
          · simp only [y, rotSign, rotSignRaw, if_neg h0, if_pos h1, Real.cos_neg, Real.sin_neg]
            linarith
          · simp only [y, rotSign, rotSignRaw, if_neg h0, if_neg h1]
            have hr : i.1 - 2 < n - 1 := by omega
            have hsign := signBit_encodeSigns_mul_nonneg f ⟨i.1 - 2, hr⟩
            have hi_eq : (⟨(i.1 - 2) + 2, by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by dsimp only; omega)
            dsimp only [f] at hsign
            rw [hi_eq] at hsign
            exact hsign
      · simp only [y, rotSign, rotSignRaw, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
          Real.cos_neg, Real.sin_neg]
        linarith
    · apply Subtype.ext
      dsimp only [g, k, y, rotSign]
      rw [hkmod, hkdiv]
      exact rotSignRaw_comp_neg hn ((j : Real) * alpha m) s x.1
  · intro k1 k2 hne y1 y2 hy1 hy2 heq
    apply hne
    let j1 := k1.1 % m
    let j2 := k2.1 % m
    let s1 := k1.1 / m
    let s2 := k2.1 / m
    have hj1lt : j1 < m := Nat.mod_lt _ (by omega)
    have hj2lt : j2 < m := Nat.mod_lt _ (by omega)
    have hs1lt : s1 < 2 ^ (n - 1) := by
      have : s1 * m ≤ k1.1 := Nat.div_mul_le_self k1.1 m
      have hk := k1.2
      nlinarith
    have hs2lt : s2 < 2 ^ (n - 1) := by
      have : s2 * m ≤ k2.1 := Nat.div_mul_le_self k2.1 m
      have hk := k2.2
      nlinarith
    have hs_eq : s1 = s2 := by
      apply nat_eq_of_bits_eq (n - 1) s1 s2 hs1lt hs2lt
      intro r hr
      let i : Fin (n + 1) := ⟨r + 2, by omega⟩
      have hi_eq := congrArg (fun z : SpherePoint n => z.1 i) heq
      have hne0 : i.1 ≠ 0 := by dsimp only [i]; omega
      have hne1 : i.1 ≠ 1 := by dsimp only [i]; omega
      have hsub : i.1 - 2 = r := by dsimp only [i]; omega
      simp only [g, rotSign, rotSignRaw, if_neg hne0, if_neg hne1, hsub] at hi_eq
      have hpos1 : 0 < y1.1 i := hy1.1 i
      have hpos2 : 0 < y2.1 i := hy2.1 i
      change signBit s1 r * y1.1 i = signBit s2 r * y2.1 i at hi_eq
      unfold signBit at hi_eq
      by_cases b1 : (s1 / 2 ^ r) % 2 = 0 <;> by_cases b2 : (s2 / 2 ^ r) % 2 = 0
      · rw [b1, b2]
      · simp only [if_pos b1, if_neg b2] at hi_eq
        nlinarith
      · simp only [if_neg b1, if_pos b2] at hi_eq
        nlinarith
      · omega
    let x := g k1 y1
    have hy1_eq : y1.1 = rotSignRaw n hn (-((j1 : Real) * alpha m)) s1 x.1 := by
      have h := rotSignRaw_comp_neg hn (-((j1 : Real) * alpha m)) s1 y1.1
      rw [neg_neg] at h
      exact h.symm
    have hy2_eq : y2.1 = rotSignRaw n hn (-((j2 : Real) * alpha m)) s2 x.1 := by
      have h := rotSignRaw_comp_neg hn (-((j2 : Real) * alpha m)) s2 y2.1
      rw [neg_neg] at h
      have hx2 : x = g k2 y2 := heq
      rw [hx2]
      exact h.symm
    have hu1 : 0 < x.1 ⟨0, by omega⟩ * Real.cos ((j1 : Real) * alpha m) +
        x.1 ⟨1, by omega⟩ * Real.sin ((j1 : Real) * alpha m) := by
      have h := hy1.1 ⟨0, by omega⟩
      rw [hy1_eq] at h
      simp only [rotSignRaw, ↓reduceIte, Real.cos_neg, Real.sin_neg] at h
      linarith
    have hv1 : 0 < -x.1 ⟨0, by omega⟩ * Real.sin ((j1 : Real) * alpha m) +
        x.1 ⟨1, by omega⟩ * Real.cos ((j1 : Real) * alpha m) := by
      have h := hy1.1 ⟨1, by omega⟩
      rw [hy1_eq] at h
      simp only [rotSignRaw, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
        Real.cos_neg, Real.sin_neg] at h
      linarith
    have hsec1 : (-x.1 ⟨0, by omega⟩ * Real.sin ((j1 : Real) * alpha m) +
        x.1 ⟨1, by omega⟩ * Real.cos ((j1 : Real) * alpha m)) * Real.cos (alpha m) <
        (x.1 ⟨0, by omega⟩ * Real.cos ((j1 : Real) * alpha m) +
          x.1 ⟨1, by omega⟩ * Real.sin ((j1 : Real) * alpha m)) * Real.sin (alpha m) := by
      have h := hy1.2
      rw [hy1_eq] at h
      simp only [rotSignRaw, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
        Real.cos_neg, Real.sin_neg] at h
      linarith
    have hu2 : 0 < x.1 ⟨0, by omega⟩ * Real.cos ((j2 : Real) * alpha m) +
        x.1 ⟨1, by omega⟩ * Real.sin ((j2 : Real) * alpha m) := by
      have h := hy2.1 ⟨0, by omega⟩
      rw [hy2_eq] at h
      simp only [rotSignRaw, ↓reduceIte, Real.cos_neg, Real.sin_neg] at h
      linarith
    have hv2 : 0 < -x.1 ⟨0, by omega⟩ * Real.sin ((j2 : Real) * alpha m) +
        x.1 ⟨1, by omega⟩ * Real.cos ((j2 : Real) * alpha m) := by
      have h := hy2.1 ⟨1, by omega⟩
      rw [hy2_eq] at h
      simp only [rotSignRaw, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
        Real.cos_neg, Real.sin_neg] at h
      linarith
    have hsec2 : (-x.1 ⟨0, by omega⟩ * Real.sin ((j2 : Real) * alpha m) +
        x.1 ⟨1, by omega⟩ * Real.cos ((j2 : Real) * alpha m)) * Real.cos (alpha m) <
        (x.1 ⟨0, by omega⟩ * Real.cos ((j2 : Real) * alpha m) +
          x.1 ⟨1, by omega⟩ * Real.sin ((j2 : Real) * alpha m)) * Real.sin (alpha m) := by
      have h := hy2.2
      rw [hy2_eq] at h
      simp only [rotSignRaw, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
        Real.cos_neg, Real.sin_neg] at h
      linarith
    have hj_eq : j1 = j2 :=
      plane_sector_unique hm (x.1 ⟨0, by omega⟩) (x.1 ⟨1, by omega⟩)
        hj1lt hj2lt hu1 hv1 hsec1 hu2 hv2 hsec2
    apply Fin.ext
    have h1 := Nat.div_add_mod k1.1 m
    have h2 := Nat.div_add_mod k2.1 m
    change m * s1 + j1 = k1.1 at h1
    change m * s2 + j2 = k2.1 at h2
    rw [← h1, ← h2, hs_eq, hj_eq]

private theorem exists_prime_gt (M : Nat) : ∃ p : Nat, Nat.Prime p ∧ M < p := by
  let k := Nat.factorial M + 1
  have hk1 : k ≠ 1 := by
    have hf : 1 ≤ Nat.factorial M := Nat.factorial_pos M
    omega
  refine ⟨k.minFac, Nat.minFac_prime hk1, ?_⟩
  by_contra hle
  push Not at hle
  have hp : Nat.Prime k.minFac := Nat.minFac_prime hk1
  have hdvd_fac : k.minFac ∣ Nat.factorial M := Nat.dvd_factorial hp.pos hle
  have hdvd_k : k.minFac ∣ Nat.factorial M + 1 := Nat.minFac_dvd k
  have hdvd_one : k.minFac ∣ 1 := (Nat.dvd_add_right hdvd_fac).mp hdvd_k
  exact hp.not_dvd_one hdvd_one

end OMA.P_mo_376499

theorem OMA.solution : type_of% @OMA.S_mo_376499.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_376499.hasIsometricTiling_pow2_mul
  · intro m hm
    exact OMA.P_mo_376499.hasIsometricTiling_pow2_mul 4 m (by decide) hm
  · intro n B hn
    obtain ⟨p, hp, hgt⟩ := OMA.P_mo_376499.exists_prime_gt (max B 4)
    have hBp : B < p := lt_of_le_of_lt (le_max_left B 4) hgt
    have h5p : 5 ≤ p := by
      have : 4 < p := lt_of_le_of_lt (le_max_right B 4) hgt
      omega
    exact ⟨p, 2 ^ (n - 1) * p, hp, hBp, Nat.dvd_mul_left p (2 ^ (n - 1)),
      OMA.P_mo_376499.hasIsometricTiling_pow2_mul n p hn h5p⟩
