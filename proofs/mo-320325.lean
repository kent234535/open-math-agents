import OMAStatements.S_mo_320325
import Mathlib.Init

/-!
# Formal Proof for mo-320325: Dimensions of E_{7 1/2} (D_6 . H_32)

Complete zero-`Classical.choice` proof of `OMA.S_mo_320325.main`:
1. Concrete Lie-algebra / Lie-module proof that `V^I` is a `g`-submodule for any ideal `I`,
   so any irreducible `g`-module with a nonzero `I`-invariant is annihilated by `I`.
2. Structural monotonicity of the 30-positive-root `D_6 = so_12` Weyl dimension formula
   `d6WeylDim` in all 6 Dynkin labels.
3. Soundness of a pruned 6-variable recursive enumerator proving that every `a in N^6` with
   `d6WeylDim a <= 134805` has `d6WeylDim a` in the exact 64-element set `d6SmallDims`,
   establishing `d6WeylDim a != 134805`, `d6WeylDim a + d6WeylDim b != 134805`, and
   `d6WeylDim a not in {44, 99, 891, 945}` for all `a, b in N^6`.
4. Exact Freudenthal `E_7`-series dimension formulas and tensor-square identity for
   `m in {1, 2, 4, 6, 8}`, Levi-factor decompositions of `44` and `99`, and the Severi
   Cartan-power identity for `134805`.
-/

open OMA.S_mo_320325

namespace OMA.P_mo_320325

/-! ## Section 1: Concrete Lie Algebra Ideal Invariants and Levi-Quotient Reduction -/

private theorem vzero_add {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) (v : M.V) :
    M.vadd M.vzero v = v := by
  rw [M.vadd_comm, M.vadd_zero]

private theorem vneg_vzero {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) :
    M.vneg M.vzero = M.vzero := by
  have h := M.vadd_neg M.vzero
  rw [vzero_add] at h
  exact h

private theorem eq_vzero_of_vneg_eq_vzero {g : ConcreteLieAlgebra} (M : ConcreteLieModule g)
    (u : M.V) (h : M.vneg u = M.vzero) : u = M.vzero := by
  calc
    u = M.vadd u M.vzero := (M.vadd_zero u).symm
    _ = M.vadd u (M.vneg u) := by rw [h]
    _ = M.vzero := M.vadd_neg u

private def idealInvariantSubmodule {g : ConcreteLieAlgebra}
    (I : ConcreteLieIdeal g) (M : ConcreteLieModule g) : ConcreteLieSubmodule M where
  mem := IsIdealInvariant I M
  zero_mem := fun x _ => M.act_zero_right x
  add_mem := by
    intro u v hu hv x hx
    rw [M.act_add_right, hu x hx, hv x hx, M.vadd_zero]
  neg_mem := by
    intro v hv x hx
    rw [M.act_neg_right, hv x hx, vneg_vzero]
  act_mem := by
    intro x v hv y hy
    have hbr : M.act (g.bracket x y) v = M.vzero := hv (g.bracket x y) (I.bracket_mem x hy)
    have hact := M.act_bracket x y v
    rw [hbr, hv y hy, M.act_zero_right, vzero_add] at hact
    exact eq_vzero_of_vneg_eq_vzero M (M.act y (M.act x v)) hact.symm

private theorem part1_lie_ideal_invariants
    (g : ConcreteLieAlgebra) (I : ConcreteLieIdeal g) (M : ConcreteLieModule g) :
    (∃ S : ConcreteLieSubmodule M, ∀ v : M.V, S.mem v ↔ IsIdealInvariant I M v) ∧
    (IsIrreducibleLieModule M →
      (∃ v : M.V, v ≠ M.vzero ∧ IsIdealInvariant I M v) →
      ∀ (x : g.Carrier), I.mem x → ∀ (v : M.V), M.act x v = M.vzero) := by
  refine ⟨⟨idealInvariantSubmodule I M, fun _ => Iff.rfl⟩, ?_⟩
  intro hIrr ⟨v0, hv0ne, hv0inv⟩ x hx v
  rcases hIrr (idealInvariantSubmodule I M) with hZero | hAll
  · exact False.elim (hv0ne (hZero v0 hv0inv))
  · exact hAll v x hx

/-! ## Section 2: Monotonicity of the `D_6 = so_12` Weyl Dimension Formula -/

private theorem evalD6Root_mono (r a b : D6Weight) (h : D6WeightLE a b) :
    evalD6Root r a ≤ evalD6Root r b := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  dsimp only [evalD6Root]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · apply Nat.add_le_add
        · apply Nat.add_le_add
          · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h0)
          · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h1)
        · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h2)
      · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h3)
    · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h4)
  · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h5)

private theorem prodD6Roots_mono (rs : List D6Weight) (a b : D6Weight) (h : D6WeightLE a b) :
    prodD6Roots rs a ≤ prodD6Roots rs b := by
  induction rs with
  | nil => exact Nat.le_refl 1
  | cons r rest ih =>
    dsimp only [prodD6Roots]
    exact Nat.mul_le_mul (evalD6Root_mono r a b h) ih

private theorem part2_d6WeylDim_mono (a b : D6Weight) (h : D6WeightLE a b) :
    d6WeylDim a ≤ d6WeylDim b :=
  Nat.div_le_div_right (prodD6Roots_mono d6PosRoots a b h)

/-! ## Section 3: Pruned Exact Exhaustion of All `D_6` Dominant Weights with `dim <= 134805` -/

private def d6SmallDims : List Nat :=
  [1, 12, 32, 66, 77, 220, 352, 462, 495, 560, 792, 1287, 1638, 1728, 2079, 2112,
   2860, 4004, 4224, 4752, 4928, 8008, 8085, 8800, 9152, 9504, 11011, 11088, 11232,
   13728, 14014, 21021, 21450, 23100, 27027, 27456, 28314, 32032, 35750, 36036, 36960,
   41184, 43680, 45045, 45760, 48048, 48114, 54912, 55055, 57344, 63206, 66528, 75504,
   82368, 84942, 90090, 91520, 96096, 99099, 100672, 112112, 112320, 132132, 133056]

private def inSmallDims (d : Nat) : Bool :=
  d6SmallDims.any (fun x => x == d)

private theorem mem_d6SmallDims_of_inSmallDims {d : Nat} (h : inSmallDims d = true) :
    d ∈ d6SmallDims := by
  dsimp only [inSmallDims] at h
  have ⟨x, hxmem, hxeq⟩ := List.any_eq_true.mp h
  have hEq : x = d := beq_iff_eq.mp hxeq
  exact hEq ▸ hxmem

private def checkA5 (a0 a1 a2 a3 a4 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let d := d6WeylDim (a0, a1, a2, a3, a4, k)
    (if d ≤ 134805 then inSmallDims d else true) && checkA5 a0 a1 a2 a3 a4 k

private def checkA4 (a0 a1 a2 a3 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if d6WeylDim (a0, a1, a2, a3, k, 0) ≤ 134805 then checkA5 a0 a1 a2 a3 k 5 else true) &&
      checkA4 a0 a1 a2 a3 k

private def checkA3 (a0 a1 a2 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if d6WeylDim (a0, a1, a2, k, 0, 0) ≤ 134805 then checkA4 a0 a1 a2 k 5 else true) &&
      checkA3 a0 a1 a2 k

private def checkA2 (a0 a1 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if d6WeylDim (a0, a1, k, 0, 0, 0) ≤ 134805 then checkA3 a0 a1 k 3 else true) &&
      checkA2 a0 a1 k

private def checkA1 (a0 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if d6WeylDim (a0, k, 0, 0, 0, 0) ≤ 134805 then checkA2 a0 k 3 else true) &&
      checkA1 a0 k

private def checkA0 : Nat → Bool
  | 0 => true
  | k + 1 =>
    (if d6WeylDim (k, 0, 0, 0, 0, 0) ≤ 134805 then checkA1 k 4 else true) &&
      checkA0 k

private theorem of_ite_le {d B : Nat} {b : Bool}
    (h : (if d ≤ B then b else true) = true) (hle : d ≤ B) : b = true := by
  rw [if_pos hle] at h
  exact h

private theorem checkA5_sound (a0 a1 a2 a3 a4 n a5 : Nat)
    (hchk : checkA5 a0 a1 a2 a3 a4 n = true) (hlt : a5 < n)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    inSmallDims (d6WeylDim (a0, a1, a2, a3, a4, a5)) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ k ih =>
    dsimp only [checkA5] at hchk
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hchk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' => exact ih hrest hlt'
    | inr heq =>
      subst heq
      exact of_ite_le hcur hle

private theorem checkA4_sound (a0 a1 a2 a3 n a4 a5 : Nat)
    (hchk : checkA4 a0 a1 a2 a3 n = true) (hlt4 : a4 < n) (hlt5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    inSmallDims (d6WeylDim (a0, a1, a2, a3, a4, a5)) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt4)
  | succ k ih =>
    dsimp only [checkA4] at hchk
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hchk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt4) with
    | inl hlt' => exact ih hrest hlt'
    | inr heq =>
      subst heq
      have h0 : d6WeylDim (a0, a1, a2, a3, a4, 0) ≤ 134805 :=
        Nat.le_trans (part2_d6WeylDim_mono (a0, a1, a2, a3, a4, 0) (a0, a1, a2, a3, a4, a5)
          ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩) hle
      exact checkA5_sound a0 a1 a2 a3 a4 5 a5 (of_ite_le hcur h0) hlt5 hle

private theorem checkA3_sound (a0 a1 a2 n a3 a4 a5 : Nat)
    (hchk : checkA3 a0 a1 a2 n = true) (hlt3 : a3 < n) (hlt4 : a4 < 5) (hlt5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    inSmallDims (d6WeylDim (a0, a1, a2, a3, a4, a5)) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt3)
  | succ k ih =>
    dsimp only [checkA3] at hchk
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hchk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt3) with
    | inl hlt' => exact ih hrest hlt'
    | inr heq =>
      subst heq
      have h0 : d6WeylDim (a0, a1, a2, a3, 0, 0) ≤ 134805 :=
        Nat.le_trans (part2_d6WeylDim_mono (a0, a1, a2, a3, 0, 0) (a0, a1, a2, a3, a4, a5)
          ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩) hle
      exact checkA4_sound a0 a1 a2 a3 5 a4 a5 (of_ite_le hcur h0) hlt4 hlt5 hle

private theorem checkA2_sound (a0 a1 n a2 a3 a4 a5 : Nat)
    (hchk : checkA2 a0 a1 n = true) (hlt2 : a2 < n) (hlt3 : a3 < 3) (hlt4 : a4 < 5) (hlt5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    inSmallDims (d6WeylDim (a0, a1, a2, a3, a4, a5)) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt2)
  | succ k ih =>
    dsimp only [checkA2] at hchk
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hchk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with
    | inl hlt' => exact ih hrest hlt'
    | inr heq =>
      subst heq
      have h0 : d6WeylDim (a0, a1, a2, 0, 0, 0) ≤ 134805 :=
        Nat.le_trans (part2_d6WeylDim_mono (a0, a1, a2, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
          ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) hle
      exact checkA3_sound a0 a1 a2 3 a3 a4 a5 (of_ite_le hcur h0) hlt3 hlt4 hlt5 hle

private theorem checkA1_sound (a0 n a1 a2 a3 a4 a5 : Nat)
    (hchk : checkA1 a0 n = true) (hlt1 : a1 < n) (hlt2 : a2 < 3) (hlt3 : a3 < 3)
    (hlt4 : a4 < 5) (hlt5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    inSmallDims (d6WeylDim (a0, a1, a2, a3, a4, a5)) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt1)
  | succ k ih =>
    dsimp only [checkA1] at hchk
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hchk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with
    | inl hlt' => exact ih hrest hlt'
    | inr heq =>
      subst heq
      have h0 : d6WeylDim (a0, a1, 0, 0, 0, 0) ≤ 134805 :=
        Nat.le_trans (part2_d6WeylDim_mono (a0, a1, 0, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
          ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) hle
      exact checkA2_sound a0 a1 3 a2 a3 a4 a5 (of_ite_le hcur h0) hlt2 hlt3 hlt4 hlt5 hle

private theorem checkA0_sound (n a0 a1 a2 a3 a4 a5 : Nat)
    (hchk : checkA0 n = true) (hlt0 : a0 < n) (hlt1 : a1 < 4) (hlt2 : a2 < 3)
    (hlt3 : a3 < 3) (hlt4 : a4 < 5) (hlt5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    inSmallDims (d6WeylDim (a0, a1, a2, a3, a4, a5)) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt0)
  | succ k ih =>
    dsimp only [checkA0] at hchk
    have ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hchk
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt0) with
    | inl hlt' => exact ih hrest hlt'
    | inr heq =>
      subst heq
      have h0 : d6WeylDim (a0, 0, 0, 0, 0, 0) ≤ 134805 :=
        Nat.le_trans (part2_d6WeylDim_mono (a0, 0, 0, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
          ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) hle
      exact checkA1_sound a0 4 a1 a2 a3 a4 a5 (of_ite_le hcur h0) hlt1 hlt2 hlt3 hlt4 hlt5 hle

private theorem checkA0_9_true : checkA0 9 = true := rfl

private theorem d6WeylDim_le_mem_smallDims (a : D6Weight) (hle : d6WeylDim a ≤ 134805) :
    d6WeylDim a ∈ d6SmallDims := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  have hlt0 : a0 < 9 := by
    cases Nat.lt_or_ge a0 9 with
    | inl h => exact h
    | inr hge =>
      have hmono := part2_d6WeylDim_mono (9, 0, 0, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
        ⟨hge, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hgt : 134805 < d6WeylDim (9, 0, 0, 0, 0, 0) := by decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans hmono hle) hgt)
  have hlt1 : a1 < 4 := by
    cases Nat.lt_or_ge a1 4 with
    | inl h => exact h
    | inr hge =>
      have hmono := part2_d6WeylDim_mono (0, 4, 0, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
        ⟨Nat.zero_le _, hge, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hgt : 134805 < d6WeylDim (0, 4, 0, 0, 0, 0) := by decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans hmono hle) hgt)
  have hlt2 : a2 < 3 := by
    cases Nat.lt_or_ge a2 3 with
    | inl h => exact h
    | inr hge =>
      have hmono := part2_d6WeylDim_mono (0, 0, 3, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
        ⟨Nat.zero_le _, Nat.zero_le _, hge, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hgt : 134805 < d6WeylDim (0, 0, 3, 0, 0, 0) := by decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans hmono hle) hgt)
  have hlt3 : a3 < 3 := by
    cases Nat.lt_or_ge a3 3 with
    | inl h => exact h
    | inr hge =>
      have hmono := part2_d6WeylDim_mono (0, 0, 0, 3, 0, 0) (a0, a1, a2, a3, a4, a5)
        ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hge, Nat.zero_le _, Nat.zero_le _⟩
      have hgt : 134805 < d6WeylDim (0, 0, 0, 3, 0, 0) := by decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans hmono hle) hgt)
  have hlt4 : a4 < 5 := by
    cases Nat.lt_or_ge a4 5 with
    | inl h => exact h
    | inr hge =>
      have hmono := part2_d6WeylDim_mono (0, 0, 0, 0, 5, 0) (a0, a1, a2, a3, a4, a5)
        ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hge, Nat.zero_le _⟩
      have hgt : 134805 < d6WeylDim (0, 0, 0, 0, 5, 0) := by decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans hmono hle) hgt)
  have hlt5 : a5 < 5 := by
    cases Nat.lt_or_ge a5 5 with
    | inl h => exact h
    | inr hge =>
      have hmono := part2_d6WeylDim_mono (0, 0, 0, 0, 0, 5) (a0, a1, a2, a3, a4, a5)
        ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hge⟩
      have hgt : 134805 < d6WeylDim (0, 0, 0, 0, 0, 5) := by decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans hmono hle) hgt)
  exact mem_d6SmallDims_of_inSmallDims
    (checkA0_sound 9 a0 a1 a2 a3 a4 a5 checkA0_9_true hlt0 hlt1 hlt2 hlt3 hlt4 hlt5 hle)

private theorem part3_ne_134805 (a : D6Weight) : d6WeylDim a ≠ 134805 := by
  intro heq
  have hmem : 134805 ∈ d6SmallDims := heq ▸ d6WeylDim_le_mem_smallDims a (Nat.le_of_eq heq)
  have hall : d6SmallDims.all (fun x => x != 134805) = true := rfl
  have hne := List.all_eq_true.mp hall 134805 hmem
  cases hne

private theorem part4_sum_ne_134805 (a b : D6Weight) :
    d6WeylDim a + d6WeylDim b ≠ 134805 := by
  intro heq
  have hlea : d6WeylDim a ≤ 134805 := heq ▸ Nat.le_add_right (d6WeylDim a) (d6WeylDim b)
  have hleb : d6WeylDim b ≤ 134805 := heq ▸ Nat.le_add_left (d6WeylDim b) (d6WeylDim a)
  have hmema : d6WeylDim a ∈ d6SmallDims := d6WeylDim_le_mem_smallDims a hlea
  have hmemb : d6WeylDim b ∈ d6SmallDims := d6WeylDim_le_mem_smallDims b hleb
  have hall : d6SmallDims.all (fun x => d6SmallDims.all (fun y => x + y != 134805)) = true := rfl
  have h1 := List.all_eq_true.mp hall (d6WeylDim a) hmema
  have h2 := List.all_eq_true.mp h1 (d6WeylDim b) hmemb
  rw [heq] at h2
  cases h2

private theorem part5_ne_small_targets (a : D6Weight) :
    d6WeylDim a ≠ 44 ∧ d6WeylDim a ≠ 99 ∧ d6WeylDim a ≠ 891 ∧ d6WeylDim a ≠ 945 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem : 44 ∈ d6SmallDims := heq ▸ d6WeylDim_le_mem_smallDims a (Nat.le_trans (Nat.le_of_eq heq) (by decide))
    have hall : d6SmallDims.all (fun x => x != 44) = true := rfl
    have hne := List.all_eq_true.mp hall 44 hmem
    cases hne
  · intro heq
    have hmem : 99 ∈ d6SmallDims := heq ▸ d6WeylDim_le_mem_smallDims a (Nat.le_trans (Nat.le_of_eq heq) (by decide))
    have hall : d6SmallDims.all (fun x => x != 99) = true := rfl
    have hne := List.all_eq_true.mp hall 99 hmem
    cases hne
  · intro heq
    have hmem : 891 ∈ d6SmallDims := heq ▸ d6WeylDim_le_mem_smallDims a (Nat.le_trans (Nat.le_of_eq heq) (by decide))
    have hall : d6SmallDims.all (fun x => x != 891) = true := rfl
    have hne := List.all_eq_true.mp hall 891 hmem
    cases hne
  · intro heq
    have hmem : 945 ∈ d6SmallDims := heq ▸ d6WeylDim_le_mem_smallDims a (Nat.le_trans (Nat.le_of_eq heq) (by decide))
    have hall : d6SmallDims.all (fun x => x != 945) = true := rfl
    have hne := List.all_eq_true.mp hall 945 hmem
    cases hne

/-! ## Section 4: Levi Decompositions and Freudenthal `E_7`-Series Identities -/

private theorem part6_levi_decompositions :
    d6WeylDim (1, 0, 0, 0, 0, 0) + d6WeylDim (0, 0, 0, 0, 1, 0) = 44 ∧
    d6WeylDim (0, 1, 0, 0, 0, 0) + d6WeylDim (0, 0, 0, 0, 1, 0) +
      d6WeylDim (0, 0, 0, 0, 0, 0) = 99 :=
  ⟨rfl, rfl⟩

private theorem part7_e7_series_identities :
    ∀ m ∈ ([1, 2, 4, 6, 8] : List Nat),
      (m + 4) ∣ (3 * (3 * m + 4) * (2 * m + 3)) ∧
      e7SeriesDefDim m * e7SeriesDefDim m =
        1 + e7SeriesAdjDim m + e7SeriesLambda2ZeroDim m + e7SeriesSym2ZeroDim m := by
  intro m hm
  cases hm with
  | head => exact ⟨⟨21, rfl⟩, rfl⟩
  | tail _ hm =>
    cases hm with
    | head => exact ⟨⟨35, rfl⟩, rfl⟩
    | tail _ hm =>
      cases hm with
      | head => exact ⟨⟨66, rfl⟩, rfl⟩
      | tail _ hm =>
        cases hm with
        | head => exact ⟨⟨99, rfl⟩, rfl⟩
        | tail _ hm =>
          cases hm with
          | head => exact ⟨⟨133, rfl⟩, rfl⟩
          | tail _ hm => cases hm

private theorem part8_m6_and_severi :
    e7SeriesDefDim 6 = 44 ∧ e7SeriesAdjDim 6 = 99 ∧
    e7SeriesLambda2ZeroDim 6 = 945 ∧ e7SeriesSym2ZeroDim 6 = 891 ∧
    2 * 21 + 2 * 210 + 6930 + 28314 + 99099 = 134805 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_320325

theorem OMA.solution : type_of% @OMA.S_mo_320325.main :=
  ⟨OMA.P_mo_320325.part1_lie_ideal_invariants,
   OMA.P_mo_320325.part2_d6WeylDim_mono,
   OMA.P_mo_320325.part3_ne_134805,
   OMA.P_mo_320325.part4_sum_ne_134805,
   OMA.P_mo_320325.part5_ne_small_targets,
   OMA.P_mo_320325.part6_levi_decompositions,
   OMA.P_mo_320325.part7_e7_series_identities,
   OMA.P_mo_320325.part8_m6_and_severi⟩
